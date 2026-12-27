import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2272159 : Store4 := (node (node (node (node (node (lf 286739) (lf 1515685) (lf 130857387475110) (lf 819207)) (node (lf 46731190509587) (lf 12819325087) (lf 1085498367650955440) (lf 117660227125306)) (node (lf 12819095703) (lf 7315496973) (lf 3547567) (lf 126458870415456)) (node (lf 8560118009301034107016) (lf 123709622509721) (lf 3342667) (lf 8560118009301034107016))) (node (node (lf 40134926082057) (lf 1581241) (lf 132506789404873) (lf 10201530392)) (node (lf 18143619768329) (lf 869299194305052832) (lf 13872496543862660726840) (lf 126456722931776)) (node (lf 123708011454623) (lf 1958095) (lf 3473689) (lf 1015928)) (node (lf 90673421238059478307651596) (lf 68725987057749) (lf 3490139) (lf 90673421238059478307651596))) (node (node (lf 112710479126669) (lf 1548349) (lf 68727060930661) (lf 10469998620)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 17114579134) (lf 123158724870216)) (node (lf 55528357404707) (lf 12544200349672429731908) (lf 3424553) (lf 55528357404707)) (node (lf 11745452199) (lf 140202699612375) (lf 3391851) (lf 11745452199))) (node (node (lf 10805715085) (lf 103916399599773) (lf 140203907735783) (lf 105564659515436)) (node (lf 121506572230805) (lf 7969930299079227113608) (lf 8389402689) (lf 17046683727)) (node (lf 126455515512999) (lf 48934106603593) (lf 3522881) (lf 126455515512999)) (node (lf 132504104607919) (lf 7181475939) (lf 3539321) (lf 132504104607919)))) (node (node (node (lf 1613961) (lf 12819308695) (lf 57731273498665) (lf 17046683655)) (node (lf 1286293) (lf 17114325151) (lf 1007715) (lf 131953878499386)) (node (lf 1318945) (lf 14832738501) (lf 3178765) (lf 139653010145376)) (node (lf 58827831877675) (lf 119311374549144) (lf 3375445) (lf 58827831877675))) (node (node (lf 13490266249) (lf 12953526425) (lf 128108541313192) (lf 94568469331996)) (node (lf 84628054252200188107210772) (lf 581699) (lf 8523833403) (lf 139650862661696)) (node (lf 123705863938193) (lf 132505178579089) (lf 3277083) (lf 123705863938193)) (node (lf 6936768500368374268044) (lf 51132995575837) (lf 3375461) (lf 6936768500368374268044))) (node (node (lf 647185) (lf 33539064438813) (lf 68726792429613) (lf 105564391079976)) (node (lf 10404368998033204142098) (lf 117661570236615) (lf 8523849841) (lf 13422788680)) (node (lf 1384613) (lf 12544200349672429617172) (lf 3244331) (lf 1384613)) (node (lf 16040452263) (lf 1843297) (lf 3285391) (lf 16040452263))) (node (node (lf 11879456905) (lf 12684992669) (lf 140203773452463) (lf 117659287601196)) (node (lf 6936696433977169445004) (lf 647245) (lf 3162371) (lf 819284)) (node (lf 26940786647049) (lf 66526426882121) (lf 3211591) (lf 26940786647049)) (node (lf 106114751766673) (lf 13134568226422340206660) (lf 3416479) (lf 106114751766673)))) (node (node (node (lf 882795696851353736) (lf 12752191638) (lf 66528037642341) (lf 102264782405656)) (node (lf 10256777031044682629126) (lf 4362575929) (lf 811059) (lf 12885450816)) (node (lf 35736342732825) (lf 15906480269) (lf 3244303) (lf 17046683748)) (node (lf 129205167038635) (lf 104576584825608357357961242) (lf 3490133) (lf 129205167038635))) (node (node (lf 110512261243017) (lf 12416524441) (lf 7449960491) (lf 13892812828)) (node (lf 88520954929289) (lf 55531042054213) (lf 8389500989) (lf 819267)) (node (lf 123708011454617) (lf 132506252353681) (lf 3457315) (lf 123708011454617)) (node (lf 1433647) (lf 123709890863261) (lf 3506533) (lf 1433647))) (node (node (lf 1302673) (lf 68723839311917) (lf 132507057627309) (lf 117659019165736)) (node (lf 119859250970779) (lf 99135754527527676485877828) (lf 8523817057) (lf 14362001487)) (node (lf 56628003282983) (lf 103367511432038939215151126) (lf 3522861) (lf 56628003282983)) (node (lf 35737416622121) (lf 123710025179345) (lf 3391859) (lf 35737416622121))) (node (node (lf 14027202705) (lf 106115691405471) (lf 132507192107217) (lf 11543740460)) (node (lf 1302559) (lf 1794253) (lf 3252619) (lf 17046683732)) (node (lf 89464347826474012186542088) (lf 53332287332377) (lf 3408201) (lf 89464347826474012186542088)) (node (lf 132504104607913) (lf 1892455) (lf 3383707) (lf 132504104607913)))) (node (node (node (lf 581639) (lf 35737953443865) (lf 66527500738601) (lf 10201235480)) (node (lf 117658348617879) (lf 106115691421857) (lf 8121147495) (lf 12885590080)) (node (lf 106113677910173) (lf 909391) (lf 3522835) (lf 139653412798566)) (node (lf 59926403964965) (lf 1810525) (lf 3473751) (lf 59926403964965))) (node (node (lf 1207006484530069517) (lf 94905178124558541550665754) (lf 130857723322538) (lf 10469802012)) (node (lf 7969822186296669536392) (lf 13758963909) (lf 115457101795695841518534718) (lf 17046683715)) (node (lf 87650737709102135901454371) (lf 5704933395) (lf 3309863) (lf 87650737709102135901454371)) (node (lf 7449468967) (lf 140202833862875) (lf 3457383) (lf 7449468967))) (node (node (lf 1187857) (lf 106115557187757) (lf 110621361578709332567638062) (lf 11275272232)) (node (lf 51131384569877) (lf 99135754527527676485861384) (lf 8389599329) (lf 983119)) (node (lf 11745435815) (lf 999917878962077846) (lf 3350935) (lf 11745435815)) (node (lf 106114751783085) (lf 1013431976714698912) (lf 3424633) (lf 106114751783085))) (node (node (lf 82814444134824463330082835) (lf 17114341567) (lf 132507057856689) (lf 109963645616186)) (node (lf 12819112095) (lf 1679437) (lf 3350935) (lf 14362280022)) (node (lf 6789194545579406164104) (lf 66526963769417) (lf 3195211) (lf 6789194545579406164104)) (node (lf 8855234388183685070992) (lf 131407277777063) (lf 12885426183) (lf 8855234388183685070992))))) (node (node (node (node (lf 1161964990027153414) (lf 1548453) (lf 1908841) (lf 16107044871)) (node (lf 46731190542357) (lf 17114325179) (lf 1085497268139327664) (lf 123157785346106)) (node (lf 14966579351) (lf 14832771277) (lf 3178761) (lf 131956428636256)) (node (lf 1400875) (lf 119311441666201) (lf 3211601) (lf 1400875))) (node (node (lf 9740061028098951421958) (lf 1515689) (lf 132506789404841) (lf 10201563160)) (node (lf 18143619751945) (lf 869299194036617376) (lf 8523849851) (lf 131954281152576)) (node (lf 106113677893785) (lf 1712209) (lf 3490073) (lf 17046683768)) (node (lf 90673421238057828838834188) (lf 53332555767837) (lf 3277149) (lf 90673421238057828838834188))) (node (node (lf 112711552868493) (lf 35738222026797) (lf 62129722662957) (lf 139648446742556)) (node (lf 32437539397651) (lf 98531217785703672605851654) (lf 140203706269886) (lf 13422592072)) (node (lf 55528357437477) (lf 12544200349672429731860) (lf 3457321) (lf 55528357437477)) (node (lf 12819226795) (lf 140202699579551) (lf 3309933) (lf 12819226795))) (node (node (lf 11879456909) (lf 12953559213) (lf 132507192058031) (lf 109962706092076)) (node (lf 121508719730843) (lf 8560226109437932765320) (lf 8121098337) (lf 17047347326)) (node (lf 1384489) (lf 66526426882133) (lf 3547567) (lf 1384489)) (node (lf 106114751766697) (lf 6778806307) (lf 3187075) (lf 106114751766697)))) (node (node (node (lf 1220749) (lf 12819161239) (lf 66527500755017) (lf 85772107743256)) (node (lf 1237015) (lf 9371810785588751483038) (lf 1007699) (lf 12483231802)) (node (lf 18144022470681) (lf 15906480325) (lf 3195149) (lf 16107044964)) (node (lf 58827831894059) (lf 123159866572952) (lf 3391829) (lf 58827831894059))) (node (node (lf 92919001391241) (lf 12416524441) (lf 1925227) (lf 102265050841116)) (node (lf 84628054252196339615170568) (lf 680003) (lf 8255266875) (lf 13422362691)) (node (lf 123708011454621) (lf 132506252353737) (lf 3522845) (lf 123708011454621)) (node (lf 8707655931444491223180) (lf 68725718556701) (lf 3391845) (lf 8707655931444491223180))) (node (node (lf 647199) (lf 68723570860077) (lf 59930162339885) (lf 109962437656616)) (node (lf 102815008792731) (lf 126457663258823) (lf 8523849825) (lf 139651399532616)) (node (lf 1417381) (lf 1761367) (lf 3375405) (lf 1417381)) (node (lf 16040583343) (lf 123710025212121) (lf 3342703) (lf 16040583343))) (node (node (lf 14026940553) (lf 1564735) (lf 9372022478413690945710) (lf 123156845821996)) (node (lf 8117288054694580748428) (lf 745551) (lf 3187075) (lf 16107044948)) (node (lf 89462576903014139050622984) (lf 66526426882073) (lf 3227975) (lf 89462576903014139050622984)) (node (lf 132504104607917) (lf 13134568226422340206628) (lf 3441021) (lf 132504104607917)))) (node (node (node (lf 73735) (lf 12349390998) (lf 62129454227529) (lf 105563317338136)) (node (lf 10671562903) (lf 4362543153) (lf 679987) (lf 109964048269376)) (node (lf 53328528777241) (lf 663631) (lf 3260687) (lf 131956831289446)) (node (lf 128654538801323) (lf 14967087323) (lf 3539285) (lf 128654538801323))) (node (node (lf 1155085) (lf 106115288604825) (lf 109412288176133265261609002) (lf 10469670940)) (node (lf 119307280507017) (lf 55531042086981) (lf 14020088513050138345532) (lf 16107044931)) (node (lf 123708011454609) (lf 8265082710607389065360) (lf 3522851) (lf 123708011454609)) (node (lf 3288719399) (lf 121510666272924) (lf 3539301) (lf 3288719399))) (node (node (lf 1433745) (lf 68723839311901) (lf 131957302051020) (lf 123156577386536)) (node (lf 1286173) (lf 99135754491495030974873608) (lf 8523817025) (lf 15033172047)) (node (lf 56628003266595) (lf 103367511405016791359471638) (lf 3359035) (lf 56628003266595)) (node (lf 35737416605737) (lf 123710025113761) (lf 3252619) (lf 35737416605737))) (node (node (lf 7674638256168252833928) (lf 140200686117051) (lf 132507192074449) (lf 139649520484396)) (node (lf 2080595991) (lf 1925325) (lf 3260675) (lf 123159664394326)) (node (lf 89464347826477860678582280) (lf 66526426865737) (lf 3457353) (lf 89464347826477860678582280)) (node (lf 132503030800529) (lf 108203214782563847118798918) (lf 3408255) (lf 132503030800529)))) (node (node (node (lf 1122313) (lf 66524816023593) (lf 57731139051561) (lf 123155503644696)) (node (lf 1253401) (lf 7121298999747529801888) (lf 8121147479) (lf 117660629778496)) (node (lf 123705863954589) (lf 1712335) (lf 3277079) (lf 16107110512)) (node (lf 59927477723173) (lf 53332555817045) (lf 3490135) (lf 59927477723173))) (node (node (lf 10537279629) (lf 94905178124558541550600218) (lf 1941613) (lf 126454307012636)) (node (lf 7969822190145161576584) (lf 13691846853) (lf 140203773386943) (lf 13422420040)) (node (lf 1351717) (lf 6107619411) (lf 3326247) (lf 1351717)) (node (lf 11879702695) (lf 123710025195679) (lf 3506535) (lf 11879702695))) (node (node (lf 5435957261) (lf 106115557187741) (lf 110621361578709332299202606) (lf 11275305000)) (node (lf 85837127663781805736280084) (lf 114912455614661) (lf 8389599297) (lf 1695864)) (node (lf 127005338443943) (lf 122060287959190) (lf 3375425) (lf 127005338443943)) (node (lf 132503030849709) (lf 1013431976446263456) (lf 3449251) (lf 132503030849709))) (node (node (lf 1220629) (lf 140200686117039) (lf 1085498367919587536) (lf 12482895930)) (node (lf 14966595743) (lf 6241755205) (lf 3416479) (lf 14362312790)) (node (lf 8560118009301034123428) (lf 66526963769369) (lf 3244363) (lf 8560118009301034123428)) (node (lf 3959840803) (lf 130857454854342) (lf 13422362631) (lf 3959840803))))) (node (node (node (node (lf 1220745) (lf 103366442385556) (lf 66527500755045) (lf 983047)) (node (lf 10537345173) (lf 140200551866543) (lf 974947) (lf 12483067962)) (node (lf 14966841503) (lf 15906513101) (lf 3293449) (lf 15033368672)) (node (lf 32438747504683) (lf 123709622395033) (lf 3244369) (lf 32438747504683))) (node (node (lf 11342585993) (lf 1515673) (lf 128108608430249) (lf 139648178307096)) (node (lf 31337759285257) (lf 869298094524989600) (lf 8389615707) (lf 12885884992)) (node (lf 123705863938201) (lf 101553901350691461298487312) (lf 3522841) (lf 17046683772)) (node (lf 90673421238059478307602444) (lf 68725987057693) (lf 3318163) (lf 90673421238059478307602444))) (node (node (lf 11611119757) (lf 35738222026781) (lf 68727060930605) (lf 94569274638376)) (node (lf 50031738724379) (lf 98531217821735768159698950) (lf 140203706269886) (lf 131954818023496)) (node (lf 11611218085) (lf 12544182333624451366932) (lf 3506473) (lf 11611218085)) (node (lf 16040452267) (lf 8265145767599913156766) (lf 3162479) (lf 16040452267))) (node (node (lf 14026940557) (lf 12953559197) (lf 140203907735727) (lf 11543371820)) (node (lf 121508719730837) (lf 8560262142083443769480) (lf 8121098305) (lf 14362001492)) (node (lf 22542605918217) (lf 48934106603545) (lf 3178821) (lf 22542605918217)) (node (lf 97318390276241) (lf 7181492323) (lf 3219847) (lf 97318390276241)))) (node (node (node (lf 1613965) (lf 104465954029718) (lf 66527500754985) (lf 92369177608216)) (node (lf 47830433718291) (lf 1581121) (lf 1007667) (lf 12483264570)) (node (lf 35736342749209) (lf 15906611405) (lf 3244301) (lf 983140)) (node (lf 10994736874783114616866) (lf 1794139) (lf 3424597) (lf 10994736874783114616866))) (node (node (lf 110511187435657) (lf 12953526441) (lf 7449976939) (lf 105563585773596)) (node (lf 84628054252200188107210760) (lf 811075) (lf 8255135803) (lf 14362001475)) (node (lf 106113677861009) (lf 123709085524113) (lf 3277089) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 105181121531399715726917660) (lf 3424613) (lf 8707709976289488486540))) (node (node (lf 647215) (lf 68723570860061) (lf 110016824881924623630434348) (lf 11274936360)) (node (lf 120409073885339) (lf 126458200178887) (lf 8523849793) (lf 688207)) (node (lf 1368103) (lf 103367511432038939215151174) (lf 3391789) (lf 1368103)) (node (lf 1450033) (lf 123710025212113) (lf 3482023) (lf 1450033))) (node (node (lf 11879587985) (lf 12953575611) (lf 1974385) (lf 131952938975276)) (node (lf 8117414157133615939724) (lf 876623) (lf 3195139) (lf 983124)) (node (lf 89464347826477860678582308) (lf 53332287332425) (lf 3342663) (lf 89464347826477860678582308)) (node (lf 132503030833297) (lf 13134550210374361710628) (lf 3473789) (lf 132503030833297)))) (node (node (node (lf 188423) (lf 12752044182) (lf 62129454227497) (lf 109961363914776)) (node (lf 14429659287) (lf 96716463925156082222497824) (lf 13651140118577370775602) (lf 12885549120)) (node (lf 35736342700049) (lf 647239) (lf 3293455) (lf 15436021862)) (node (lf 128655344124075) (lf 14832853147) (lf 3359063) (lf 128655344124075))) (node (node (lf 24740957921293) (lf 94902964506261946789871642) (lf 16040960235) (lf 117658213859356)) (node (lf 6789122479188201341064) (lf 11953868503918762827842) (lf 2089087) (lf 983107)) (node (lf 2617548835) (lf 5839167571) (lf 3211559) (lf 2617548835)) (node (lf 7449485359) (lf 1826911) (lf 3359079) (lf 7449485359))) (node (node (lf 1433759) (lf 68723570745373) (lf 130307833036972) (lf 11275108392)) (node (lf 51129505521685) (lf 99135754527523827993837576) (lf 8523620417) (lf 819279)) (node (lf 10846892702916925472774) (lf 103367511432038939215052822) (lf 3391803) (lf 10846892702916925472774)) (node (lf 26941055115281) (lf 1013431976714764496) (lf 3375481) (lf 26941055115281))) (node (node (lf 1543675923) (lf 12953575599) (lf 132507192074417) (lf 105565599039546)) (node (lf 6375596055) (lf 1925339) (lf 3285391) (lf 126458199326806)) (node (lf 89464347826477860678565896) (lf 48933972287513) (lf 3490121) (lf 89464347826477860678565896)) (node (lf 132504104607889) (lf 108203214782563847118798886) (lf 3506559) (lf 132504104607889)))) (node (node (node (lf 22541666230281) (lf 66524816023577) (lf 66528037642281) (lf 10201366552)) (node (lf 18143619768341) (lf 869299194305118384) (lf 8523800679) (lf 123158187999296)) (node (lf 106113677910169) (lf 1695943) (lf 3375385) (lf 16107143280)) (node (lf 59926403915789) (lf 68725718605909) (lf 3539287) (lf 59926403915789))) (node (node (lf 11611021453) (lf 104466222637226) (lf 68726792478821) (lf 131951865233436)) (node (lf 7969822190145161560200) (lf 1630279) (lf 17114710238) (lf 13422461000)) (node (lf 24741763391523) (lf 5839151123) (lf 3375401) (lf 24741763391523)) (node (lf 12819243183) (lf 140202833862871) (lf 3539303) (lf 12819243183))) (node (node (lf 5435957257) (lf 12685107373) (lf 132507192090855) (lf 139649252048936)) (node (lf 85837127663780156267462668) (lf 119311039013063) (lf 8389533793) (lf 1015887)) (node (lf 15503532199) (lf 122060220711062) (lf 3408193) (lf 15503532199)) (node (lf 106114751783081) (lf 1013430876934635680) (lf 3473785) (lf 106114751783081))) (node (node (lf 15944596496403) (lf 140200686117023) (lf 1085498367919587504) (lf 13893058618)) (node (lf 10671579287) (lf 7315497029) (lf 3482023) (lf 139652339056726)) (node (lf 8560118005452542083208) (lf 66526426767385) (lf 3260747) (lf 8560118005452542083208)) (node (lf 3959840787) (lf 130857454854310) (lf 14362001415) (lf 3959840787))))) (node (node (node (node (lf 1351817) (lf 12819308711) (lf 57731273498697) (lf 1015815)) (node (lf 1253525) (lf 17114325167) (lf 974931) (lf 126456320278586)) (node (lf 8191210140627843104918) (lf 14027432077) (lf 3326217) (lf 15033401440)) (node (lf 32438613270563) (lf 123159866687688) (lf 3342673) (lf 32438613270563))) (node (node (lf 11342651529) (lf 12953526441) (lf 132506789159081) (lf 92369446043676)) (node (lf 84628054144109948558278664) (lf 565315) (lf 8389615675) (lf 12885917760)) (node (lf 106113677893777) (lf 132506252353741) (lf 3244315) (lf 106113677893777)) (node (lf 130304812884109) (lf 68725718556749) (lf 3514795) (lf 130304812884109))) (node (node (lf 112711552966797) (lf 68723839311931) (lf 68726792429645) (lf 102265856147496)) (node (lf 10404224882845128286226) (lf 127008023060679) (lf 8523849849) (lf 13422755912)) (node (lf 11611218085) (lf 12544200348022960848916) (lf 3522857) (lf 11611218085)) (node (lf 12819226791) (lf 9371950412022486253726) (lf 3211631) (lf 12819226791))) (node (node (lf 10805715081) (lf 106115557073053) (lf 140203773485287) (lf 11543412780)) (node (lf 121508719730829) (lf 8560262142083443753096) (lf 8120967233) (lf 15033172052)) (node (lf 26940786663433) (lf 66526963769431) (lf 3227973) (lf 26940786663433)) (node (lf 132503030833321) (lf 6913024035) (lf 3391869) (lf 132503030833321)))) (node (node (node (lf 1613989) (lf 12752191654) (lf 57731273269289) (lf 94568200896536)) (node (lf 47830836387863) (lf 4362592313) (lf 811091) (lf 139650460008506)) (node (lf 18143888220177) (lf 14832738445) (lf 3211535) (lf 1015908)) (node (lf 102816082665643) (lf 6376104027) (lf 3473749) (lf 102816082665643))) (node (node (lf 110512261177481) (lf 12953526425) (lf 7449960547) (lf 109961632350236)) (node (lf 84628054252200188107194376) (lf 1613893) (lf 8389501021) (lf 15033172035)) (node (lf 123705863905425) (lf 132505178546321) (lf 3359011) (lf 123705863905425)) (node (lf 8707709976289488437388) (lf 123709890977949) (lf 3457381) (lf 8707709976289488437388))) (node (node (lf 9961593105864873607174) (lf 35738221912093) (lf 132507057873069) (lf 11274977320)) (node (lf 119857371906203) (lf 1646665) (lf 8523817073) (lf 1695828)) (node (lf 56627600613411) (lf 103366625961301253300994070) (lf 3440941) (lf 56627600613411)) (node (lf 35737416622125) (lf 123710025212065) (lf 3359091) (lf 35737416622125))) (node (node (lf 14027071633) (lf 106115691405487) (lf 132507192107241) (lf 11543707692)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 3227907) (lf 1015892)) (node (lf 89464347790445215167578120) (lf 66526963769429) (lf 3375433) (lf 89464347790445215167578120)) (node (lf 106114751733905) (lf 13134568226422339960868) (lf 3539325) (lf 106114751733905)))) (node (node (node (lf 319495) (lf 1515577) (lf 66527500738633) (lf 10201194520)) (node (lf 14429708439) (lf 106115691421873) (lf 8523817079) (lf 13893107776)) (node (lf 87046201075363972919787536) (lf 778319) (lf 3326223) (lf 15436054630)) (node (lf 1417261) (lf 14967070875) (lf 3408215) (lf 1417261))) (node (node (lf 1207006483456327693) (lf 94905178124558541550665770) (lf 16040943787) (lf 123155772080156)) (node (lf 7969822190145161576596) (lf 11953940561512800755778) (lf 8523735135) (lf 1015875)) (node (lf 2886000675) (lf 6107603027) (lf 3227943) (lf 2886000675)) (node (lf 7449468971) (lf 53332690034775) (lf 3408231) (lf 7449468971))) (node (node (lf 113261375897744) (lf 12953559227) (lf 1957999) (lf 131952670539816)) (node (lf 51129237020685) (lf 99135754527527676485877768) (lf 8389599345) (lf 16107044943)) (node (lf 10847144907794593103878) (lf 122060287959238) (lf 3522875) (lf 10847144907794593103878)) (node (lf 35737416572945) (lf 1013431976714764448) (lf 3408249) (lf 35737416572945))) (node (node (lf 1812127763) (lf 12953575583) (lf 132507191877809) (lf 12482797626)) (node (lf 10805829783) (lf 128657491869900) (lf 3326211) (lf 131955757547606)) (node (lf 97318121824393) (lf 66526426865689) (lf 3162443) (lf 97318121824393)) (node (lf 7084346957107568115856) (lf 108203214755541699262988326) (lf 12482723847) (lf 7084346957107568115856)))) (node (node (node (lf 40134926016521) (lf 66524279021593) (lf 66527500509225) (lf 131951596797976)) (node (lf 13745439023113) (lf 869299194305118368) (lf 7986798679) (lf 12885721152)) (node (lf 123705863954585) (lf 1827023) (lf 3408153) (lf 139654083887216)) (node (lf 90673421238059478307651620) (lf 51133398294557) (lf 3359067) (lf 90673421238059478307651620))) (node (node (lf 95118293082253) (lf 104466222637210) (lf 59930565189677) (lf 10469965852)) (node (lf 1269787) (lf 56630687899719) (lf 17114710206) (lf 117661166649416)) (node (lf 55528088969251) (lf 46734814781461) (lf 3408169) (lf 55528088969251)) (node (lf 16040468655) (lf 140202833862815) (lf 3359083) (lf 16040468655))) (node (node (lf 9731940489) (lf 12685107357) (lf 140203907735787) (lf 102266124582956)) (node (lf 85837127663781805736230924) (lf 8560262142083443769540) (lf 8389533761) (lf 1695868)) (node (lf 15503581351) (lf 1777753) (lf 3440961) (lf 15503581351)) (node (lf 132503030849705) (lf 6913040483) (lf 3506553) (lf 132503030849705))) (node (node (lf 46730922074131) (lf 12819325103) (lf 1085498367919390896) (lf 12482936890)) (node (lf 14966579355) (lf 5167947789) (lf 3514795) (lf 15033204832)) (node (lf 8560118009301034123400) (lf 123709622509769) (lf 3293515) (lf 8560118009301034123400)) (node (lf 1548473) (lf 127558852591782) (lf 15033171975) (lf 1548473))))))
set_option maxRecDepth 524288 in
private def p2272159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4228ac5f10a2912562e88494886716fc219452f8b8210ca1c8c59f072114662d0839085df15fc17741398a6604e228ac52f02711446298813880f3146403c404f8a2a013a279c511009d000e279800289ef13dc001473d84921cf23c4c22b0f111f8619587ec8ee71f9c3f943e5855a0f922c5c3630b151d5621387e088b719f43aa442f880a10ba22cc2270ee50cce18c845a82af005c0ab4155802e055215bc31908b10ad615382b680470a9c15a40138026008a162c01905890b0e00c82c285830064160432586260c92048c015012106fe19081be81f70c7c07d431b86360cca1b3c80306cd0f1e18f83c6878b0c7c1e2446b864211aa3f1c1c50fc5208e1ef83f4904309e4151481f858e0fea289c513009d13b62768002903b00940bc441d88321074385477988ae0fd23a7c5dd0e6e0fba2abc5630aad154e2f885528a4f01b43bc44ef8be21d3a0edc1ed03b6015a064c0c9000613bc293481b80561fa400580bc9033025c1084817841e05643a5481589ae204e263871e86b302541ac481184c2203e0c8823c86070c0c186847e901b105c250480b819e08fa404c46108f9201e23384be8fdf1fbc34045138b92144a402c36f06ee186a401c36f06c61bca400c45108fd1d563aa862a8fff108423084808ffb034c1d947fb88be113c23f47ef86fe1fba3fcc23305490cfe247833f07d91fde19a83428f13084410780930f111fd60ac820e8fe71204241830d086a0bda3dac4970f691fc613b827500ad1fbe1de83db065a1faa3d2c78d0f491fb6098838507b60efc0f0477183de1dc2399c2870e651fae3c684c08fd300ac03947e786420c6c24047e5866a0d4a222c449088a1c2a003c00701691f8e21b81928fc307cc1dbc02f02fd0cee19d83b7069913a62f184e90005159e2e985668fbf022c1a947638ec60d023eec2bd06991f6e23083fa8eeb089c3ba47d989b21c923ebc22d040916062c082ee8fab085c1084777842608440e387768fa7136c35447d184ca08123e7c33506c20ac41a2877b07d10f961f283e70e5d1f361d083428f97122c1a147c9829a084a3b0c2b10ec11e5e2598797068517b615f83f68b5f07a40ec80568a4b17b42d745018a021492287c50f009d150e1ef83f289fb13f42a147c7812a02e23e2c4e70e11176e2ea84a08b570574107458b89360cd42508763068515062ed854089f7162c27d85d70942121424383ed0ef60d122bdc57b05dd162e2c585ab0f7d1f0e2a185cd0a411d463a8858a8f831dbc29f476187be0fa22e7c3df066a127c1a287610b1217c42e744138562104c1f747bb87461eea3dfc3ed091e0d123ddc36d0f751ef615887688f770ac41a447b9812a08423dbc375004202ba3dac4990e31011e02380ee8f6712641b987b188161282058c0b102f115f6213848289eb0bbc27a857c8f5f07040ca45238152177c2d385228f5b136c39247ab896612241f5463b812a084a2cac5f10b2918c6136823e8c5f04b40f78233054503ee07d806d00ad15de2bb86310c5e105c31c4633877a12f2318c6330c6e15dc20186310c82135c26384db0c7a190c316832b0c761ea623084810f4f078413e87a5877e130a3c1c12102661e0a3d1c2df00130024172463b8c76101431c472d88ba0fea31ac09300ad077e0ef80568aef15dc31b863389b219022bbc633093618d424c863b092e190c2bb83bd0c7a118425e46338c66190c26386408c671284396863506c618ca0f0c1f503c2015a396c72d0c6e0dbc31947a1865e015a396c3bd0e5a15dc31e472d8e5a18b43cfc4db0c811cb61af8631097a1304232827d0e5a015a2bbc4d70c8106fe03681bf00ad13ae275857705dd10be1ef83ea885b10b421783e88f3b0cd41a8405d85aa0174168479b895208da3ccc123024a1a723cbc5eb0b1b176c2c6428181960a0411f427f831e09fa3cac12b054515e62bc82ee8f27097411f427f84fe08f23c8c2430d1909c61de84c084df09bc138478f850608423c6c27b04fa015a3c5c26d04211e260ac80568f0f077c0bf4785851208420bec15d02f91e0e232805689fb13f42ee47818e7e0fda2f6c5cd0bd91dfe1ef840507d91df613c84be84e309c402b477b8b5e17342c7477582b21dd23bcc1bd0eef03e402b477584ea08323b9c1dd02b205fa295c5010a551ca639485aa8ee3077402b476f8bd216aa3b6c25504921a323afc449034a1d7c1f7476b86c61da619a83448a9b17a42a647678ece078c0f386a28ecf19840f8866c8ecb175c25047638e62175a3b0c33509291d7e2a785ad8bb616b23aec22f046219223adc1f109011d6604c821081ff03fc0674757809e0bbc28785e50af117662ed85d88eab0ec41d782f68ea7094434947518bd2147a3a7c5cf09291d36117874d0545145e2b684f9809e13e428b474d823a04b402b474b824204cc02b4749875e0f623a3c2af068916460f9802b02fd13fe27f85908e8b06540d645e78bd2179a3a1c33107b11d06116829c8e7f16a42dac5f10b691cf606d80c301821cee001804f09da1794287473981be036c01c80c30a1a13c600184ef89e213ba39bc5cd0b5d1cd614a85618a021582399c28900ad1cc62f4858a8e5f000c17784ef0ba615ea396c33102660f6a395c33103e61202394c5e90bad046e094811b00ad1c9e211815d02fd0d9e37283670dcd) (ReplayFast.packedGroup 6 0x1a0c26b8689098e1a3c18e8675054207ac32f84490d090a8644386750cfa10ec1e982a10d0a1124131865e87a71d2c232847f07a6130a18ec31d0cfd14d6276853502a917de217845b8e52128218ec68b098e1a3c26d867509ae1a2426c86830cfa17dc0fa878d063a09c4340431d8d16136434184d70d12136c33a84c70d1e17dc33e81e102420efc0fa878d098611dc1ec81f10c8e1184343840d08be116c18e83db06960e24117867781261e1218ec3990cfa078409081f10c8e1a2c3f0831d0c22087c041858a8bef17dc34584c70d1e136c33a84d70d121364341867d0e9a0efc1dc83bd0d02126c1b1867906561ffc24084830d0e0b3422f8465097619dc17b874b00ae0a8c32f830b042e0b8c342802f080a0f7c323867b094119e61de8681066a1a2c1b1849b077e0ed433e86790f061ea4240868708ca12ec15f874b05460d3410b85950baa1eca3c1c67d06621e3402b8465097d1d362fb868b098e1a3c26d867509ae1a2426c86830cfa1e0c3a683310fd51d3634584c70d1e136c33a84d70d121364341867d090211943a583db04f21d3413883888f071a2c263868f09b619d426b868909b21a0c33e832b0ffe1a1c13c88170f06103411686468bef1a2c263868f09b619d413c85f68cf7175c3b788588bef1a2c26b86890cfa136434184db0cea131c34787a50f2a19e4342832b0ffe1a1c1ef8499084e191c2018817076a0efc1dc83bd0d020d8c2fb847f0cee197c42c876f0bae128410b821f054604c430846778cfa1fec44745f78d160d8c1ef84990cfa1e9420185f70cee19ec22b84650e96015c1518059042e08a425086110baa175c2ca85b50ede209c1fa855902a21cea40bc32b0d1619f43c184c3042e117c232874b0b460f6c1cc831d08b60e142c580830c211e960fa81e108ea1e923cac68b09b21a0c26d86750f2a18441148131098e208434747958f2a1a2c26d82210ce91e9e24584b28f2b1a2c26c868309ae1a2426d8675098e1a3c40b8647080619f444a84610f4e1a2c10f84c70d1e136c33a84d90d0609e43ca84c30c560ef41d580830b161a0244ac68b09b21a0c26b868909b619d4263868f102e0b3c214478385461e0c26148178cfa07c413c88168a431cdc2904893887a04fc397489180fe13b2447c45105ed17961f485e505a122362db888b8e620d02444c5330b1d21761da885c910f09e433a488581ee0842440c12702321fc44404883887a1d5a440c5af053921fe0a4817a90fb0574109487b866a0d3243cc2d107e616d42b7486187da006c43048778b6a0fca439c40707be21ca43ac2bf07e521ce2cb85990ede14c429983ed05aa05941fb4871866a0d0c436834c90df0d0c436c7310b2d21ae1f488698ef60d02433c11106861d4405445d386a2174c05448658abe0a523e1c7c30159217642e84bc8ad3071c0e484be8583121c19a833907ee13b42b482c090c707040c941df83e6077a40bc8170545218615782e08a2f0fd41f981510a2e0b0231ac2290fe2083c108815f0c69212e21f884a90bf0894109473b811e023439d480183da0ca4400485d88ae0fca42dc1eb04c60a9242cc4490bc5215e158841b10ab0fa4247834083d3098c0f448538cd6099c31b476986ca1da23fbc3650fed042e060810b01b521462f5858d0691213e2f5858d0681213638486cb0dfa0cac1bf83dc90970f842f141e9853e0a940f4878c892b07ec1f18494909307f419c8494908f0f841f4484588be12f2421c57b07c613c215ac0210569210619b8340907f0df435e483d84f20842314c26504c618a23a3c2ab054e0d022acc3e30ab11ac603d87468c031b5435886010ead20ee13c84c28fe7088415287f3053d20e613c8221053d20de08a84f2906b0ef43a18733098520ce0ba813502e50636218818c906300dc0d0482f844209e4107482d8dbe0bda367c6cf05ed07560ea817490570c9c1ec410f803a043c057482789361e722d1c32b07b1156609f83ea875b0bec1d644f5804205c2275c58109d613dc2b281fb0ab20ad217dc34305f60d121d6c4f50b460eb21c8c337018a0e7c413839090530aac1538344904f0cdc1c78342904b07ec09f83e3067e13ba401c14b04091fce13b81e08fdf0224320439b866e0e6c1a147ed82da05341fe41a5834a067c01b81890a1313ac28447e7829a022c10a45f18d2e0bda2f4c4f70b0d17963b785708bc7050c1f545d38b2a14722e8c731069117361f881608b9313cc2b582c28a2b0f7c1fb43e7830e0f9c28a403583aa00d40d245c586720d0a209c443082503b606880ec8b83061439d45bf80a207e22dcc14302e9169e23383fa8b4b1bfc20c86528b430cc41ee459f8662120a2cdc02d065e01ca2bfc02500e515661f184ee863b19f43f742cd863a0b32164c31d05910b2e18e82ca858b0c5416242c3862a0b0a160c31505810b1615482c485870aa416142c185520b0227bc55909ed14ee2ac853a8a0f156428342ef8b4a0bba027c5a5009d14162d285048007172400145378ba614da2b5c5d30ad515e62f2857889db1794276450b8bca142a2b1c5e30b8904e62b1813880f3158c03c45478ac6151a2a8c5630aa112562f484948a5f17a429745558bd2155228cc5a70a3115d62d3859a8ae7169c2ba45118b9a1442299c5cd0b7114c62e68572886717c421943918be2)) (q (ReplayFast.packedGroup 6 0xb2a434c8d105c1146619b85188dbf101c4344469882e1b7a190c49908d1098624f8320808f09840234469881222ba1aac49f06a90ab61568468800f0404003491584522382190c40706410d1624f83449147127c48a45c9803217222f6c49f0bd90de61bc88a2900b0f2440246db84c61b6a48ec09700ad203e08880830151011e066823d031e064407480471155122e04587e4875b122c1d647ef8c82097c40787ef123a011e1d88046924304ec1128204815b1f9c05647df8f8a03f43c947bd866a1ef428a85888bd310ec23d4515857e16543ef8514822b043408a454986c21ef20dbc3e30bd1063627880c90a9208ec0db818c906f043441b491f810e02f248ec0cd10591b8e0a886e292370bdc1d880ee913322640ef891102f5246621381df0f4a05640bd47a5884e077c3d280568f93134c266c4cd0e4114562da87c90a29245e1d482b30681245619a83610f010d1620383449227218c405c2f5101524460a48658921f0cd41b18342921b05240a586449217131c3824115822a143a484c44f05ed17462e8851e920f088c32d49058c46087439047458432086c3104091811218fa00ac015012107160e2874482d702840b543ad875a1f2a481c89903be05e22c3c1d30b71141e2838586900b0dec40286188fd702143f5442d882e10b22a1c4050a8524063bf86a08cbf19c4123865e91ff16241a0456d810e200a161c56d05851ca63d982b10e5123f6158877e91f714c42ee48f7845623da1aac79d06aa0afc35e48f9844a23de04380b890b30f7c20488588173025405c80b700ce09ba47ac3df0e1923ce19e807506a523c601380b490d30f7c158886907d921ce158887291df076c0d748ed802a00641aa47c5842a08f40e0816089ab135447684d50f8a134c26a48ed8d52134434e45c9862a1722475c01500321f942fe4727829a0b4a26ac7050d4a1354391400781f2001a059c22b02ba084c44c80b30e4d23a600d80b480270b5402e801291cf136c273870691cb136c272871c91c708ac0ae820c91c319dc0f048df873a069246ec12d023a015a46dc66f08a2113c45543c1878212f246cc3af10591dee243848507d21dec1a3472783be1c9a46bc7330e952356399820f0422057c469c09300ad23460168056907f0ddc41f48cf89be1c6a3dac7b50e451bd6467849909361bd2467c6f9093e1c52466c2830429232e20f84190d852326230877c918f0b1c46048c588c218ca461c5270985230621087da917f1ccc26084bf078622ce2328056912f0b2c1ab41bf837e1df23b8c6ff0ec21c0218fc31f0ee120d618f8896902f0c7c459425b863e096a0f7c31f03dd1fce18f881684cf0c7c13343d3863e0f4a08cc31f023107a618f81e88c6b0c7c31a41df863e077a3f8c31f10691e3618f87f285ef0c7c17b45af863e16ba3c4c31f0fe1149e18f85268e670c7c3994777863e1e323a5c31f0f11076e18f81da84df0c7c3bb41e1863e07820bfc31f0e95046e18f826e80af0c7c02b40e9863e046a068c0e901de0e54068406b80d601c40bf43eb882a0faa45ec3750d8d15b627b856c912302243e8474f845a05243a7483b8112088c1024781857e0d323a7c0850fa11b8e448850e8db705143eb431f863e1b6a36fc37305621d3c250431f863e1b7a34bc76f0ec10c861ef82bf0f021d8218fc31f0642136c263869710761b8a45dc221053922e632b841d0e35151627f8544916f151c0b947298e521dfa220c70d0e36110439045c580fe1712182c481060a11f22ecc5d9094122d60c2823a8acb0ac41b9856491670a9414f81f50f1922c6224851b8562221a066c0cd047d0246289851b012122be1ef845b0bc5229e114821090cb150443245b9883616e2433c451089e20b240bc227102d0b0615582c089d7020c43342a7854e13aa160c48f0581220624f88a684cf099c440473b802a1cea1c8c4ad0721008e1538022915b0a2444243e783f60f9a40ec1e510391d862038760904f0d8c413467d884219f2455c6db05ed219e1d5886691530e4c1e3434587be0cd415f836105620fdc4448344914f0d8415f833507be101c15883ed0b5216c42ca857309fe0d4c16a83450116006c03d80b8914b10fc15b41cf839e1d5a292c5250965228e1b686ec91430ac41a2489f84da083a40ec147103906560ca81aa83df1fc440c8056804b07bc01281808f77020c3dd4515880e145244ec5e7096517b620383df0bd9226e15883ec9133084c080820e912f0a9414e827b0231225619a83ab01061e5a447c5750b61221e25985eb0b1a16b442a484382b20a1c10747e38616120a262c7e30989096e12d81190535207e136829c902f09e410782a302b20462014c02903011fae13482048fc310d423547a9806206023d2c02f030103f607e80988f4315ec0c584f28f2b0ee4260478588ba10023c1c0b7000a02ea3a6c3ab0fed1a1e347824d0c851a1612482388d0309e414e4565868a123c1f444e9829a05e2234c3e110850b4e0b684fd0941008e274856500450b16234827b097d05f6115817c836b02f407b80b8836706d40d983f483530b6416983690589049e0d781a9089e065208cc127023119f622e881e8cf707c4116817a8cf311741fe41198232015a1e9c7ff063a1e820dfc279053e0a7444281be863b118425e8105097d0a8634584db09b2) (ReplayFast.packedGroup 6 0x62e44485a08193019c37c870d0e2a0ed443186c707720f7c37a83e1066201641b283350d6a1b64302823f097e0a0c34584a7105619643c880c909d61e742e9859d0b2e04342ab87310ede125442487f705f6216427b84f1073a12bc0c685810f4214ba064c409047e065414a8111014203242c9854703a10326047808d0812129c1b283350fee1da417d839d03a214f429f8553054e1254064873b031608ea0e8c83302e6054439d4195811e023420484a707be0cd42ad855d0aa616d4398876f092a16843fb88590e760e740a8818d07e9019e033872111ca019c390870f11ce0ddc1de88c50c660f84422871708ae1194198849907be101425085d50bc216d428083f3057a0d74045880f0c8204a435688d907b1019e1a7806711ce16e4033c4db04e20a0c319846508ae0ef442288c5047e1c3438a868b117e016419885c90c7e044404183e506be0dd41ab835b07b60f5436382bd0412082c293806700c21d5432c840903a206540e9859f10b1065634586b50c0a19bc0a5830108760652180c3ab094e12cc3bd85ef0bd60acc29585ad0ab21ce20e8c4090756020c08884a707be1ad436c8605047e152c1f988ab0b7a16dc1c685610a56179c14a80df021612cc0e8830111050f961de88450c66119445f85c90c7e0eac462871507be115c13883e506fe0d5c1ad82bd01160824105880f09d61d5428e84870cb216d420483f287cb020c16586c706ba0ac404583e50691172607486ad124e1d0a2d0c0830e99167e39a85b280d7118421181df00d612022bec32f0af90f963a8880e839f137c390416781060ddc26d86fb066208fc088849b00a2159c0b383e5066a0e641cf83a90b3e12ec0e78481052a100c2ec855e8b3f0cc437d849b06ee026c25e85a307aa11bc033838905c60abc3b587310bae1284202870e839f016424d86b70dba181c1dc88cd105a219c047842b039e19c21f2c43b06161144387867107be101419087cf0cb61b24213853682cf0cc426d86fb09361b7430383770106044411f809b0b3e11fc2018457097612842c585d50bc20e641cf83a90b6a158428083d5052a203c0578389011a109c1f281670cb5159e0e681df052a196c2af89370bb1153e0fd87388a97129c1d58083022208fc17883090ee60b8421382bd0cb21c3447a85bd0b6e158429585e7052a042c2ed84b303a2031421e883a8a230d74457835a872f112438643118b460ee41df805703be0cc42d083891056109c1cb845f0b3e0c4445543ad895612b41d6443187ca0fd421885108a6f00bc171450b908a0bda219c7f1071216841f0c7330acd0d3e26d88ce82af0a0c107403786ca11240a18333021a0cd40e985eb0bce00dc2d68187030a216441b85c90a6e055c0b5433383a6129c11f82950aba179c25983a7069d0456086844903a6129c08a84f90eae142c2e583e1031220c42a5854f086616b442c8332869f074c253823f052a15742a685e711be12ca0b5c5970a7e05ac1a740ed85e203b23c8c1cd0f22074c23f88ab089e19ba17fc0e90e860ebc17f48cd876a12ec1a885950baa1284201872b127120ae213872a8b47168c1c483d68fdf0ddc1b8870485ff12f422f82f7076220aa11fc7c905fe08fc39245db8222020c06d45238a461282147c27111cd08fe14785da8383034c11e823f01fa084410a8907029a070420c82d301d2050c3f745db919a246c272836505fe09ac38e870f1276126c26084bf076a11842ed879c92770bfc387871d09360d94135808b04220854483814d083212842ea85b5097e115c23088230e2d24e632d893788321c3a49ac41905a5176e38b8595080a176a497c337068504f609e814f07cd24a632083b10e0d233648d84e705fe1bec13588cc92370bfc39048cd84e21c1a459c32903da24a20b3c16707e921b618b85fc90c7152443688a283431b440d0483b8d6a181436c88ab05f21d5a3cac1db08fd1e460e681d308fe114433746ad81d20ec43a142ff89b60bfa2fec31510f61b422b3c4c1097e0efc45942ff8f921c8c13584e109be1c1438d8271098212fc1df846108ca10dc10a82ff042110de04d8098832309a40c840ff8e36130425f8795077e03fa1cbc1df125d064632c8911107503fe232845f01d2015c45580ed8762010407640cd872e03fa065c23d032208fc06580cd115610dc286c4dd0e3510de2288790807f00fc07480cd0a190ad6120823f056a0d2c07e8436856b090415a823c886f08f44668437097d0ad633582b50cd11436044891a85ff088c0b042b5877a13120d0c6ad0bfa1d5a01bc365066a17bc2f585010aa216340d0819f028604f401b83a705fe0d0201bc365006e14342b384f100fe02343b482b5015510de21b88629267085c49a8091126524d612f863e926724441024519894a0e7428c4047808e1c123f7c7ef0ce10ab615683ec926307ec0c3879a925f00bc03948ef84462462449c841055a0fb444983e88f2301140a588ee8cbf197c128879090830e74420492d884e1202495c2250f7121de43b85d490cb05243d245b989c21c12121c0210486074c43285b8808f19bc31f8091008d24a622884828d87102c20286c28033006400b83f68a7714ec2e54927875e22aa492c44707d123d620188f507e501de37d80950c45005607980770029248e11185aa90fb088c43e48af86fe))) (q (q (ReplayFast.packedGroup 6 0x2721a6c46301390cce1fc809c8623119c04e430188ba02720aec15d01390bfe211809c85f7109404e42f187e210a216ac42101390b36200809c85970ff404e42c387fe027215ac3fb01390aa6230809c854f0fc4166428f87e211aa140c3f1059509fe13984be84e30e744974243839611aa0c9c26d047905ae14f82a503ea046a0b0c32f00a6109c24087e10af9033e20c816a819b0a9414f8277063d02961d5890e813b1c54052824304e2023c38b81610392131c25f871880cf084448e8819063e0a6c0998631047a202c06780cd03260bc4033809d035d0296052871684e31c5c38a824304f2131c38c41c192620702052c24304421c5426384d909ae1c6438080a50e25091e04a878284871a8438a84db0e2d08fe1b688b084730d441a6808d058508563b785e70f55082626c86a683db09e449541b3836621620e8c2a5053a04b408d41c1895208e43cd80c1018617020d9c4490a490656131880283231a6c32486a50c261a8434f836b031b087c190417f865e12020b9c083021505ae1bd84a082cf0df44064135898e1a9a08ac2f105ea1152088c69f0cc2050c324410d8f820fba07fc4db0ce103b632f86a70cc2092c33a40e981d2192410f861281d3087410d860c8197240434f40a583e22084421817e814704bc46e84d48143126c15f840b07ed023e110820e80d70aa41558352808f00fc01b804189b61bba01fc6ed006f1f2401b872509b61f243918037806e026c01f8219043a01041298904808324cc3458247120900fe01b803f0082011c34682450c81011e12982470c55010601b803f0082090404d80470c82093c338808f09ca1c7403588e6811f0a0c3c9809b04461e3c14780fc80d70a0c13884bf08c21f7a01fc041006e090401f865f008e239c47283e100a204a40f6833101da1fec41683b90e91011e26d8040807f01ac01b8241008e09fc01f4047811e0f240208377006e090404d8283056a011c12883bd0cb61c3c37d81d309360702047c0370482023c1118843007f0a0c1408811007e015a04ec7a508a5023e01b82410136088c3c78283050202641de804680d7239c0204047898a08f2020c03704821c841298251048e18fc337868b0506032c023403780821f2401b87ac80831f243918037806e0874390834f006e087439080410b71019e1c588968083085c10c821d0cb2210c38683e100a20104033871502ba01aa033c365066a085c24f80670d8e0afc20382b10f7a1454052856f05a9019e0288864808319641f081f310861c3439080410df20ef44628511108a1724045820b0c7e24443aa811101060eac0bc86c700360dd415885d1014d010613886f8806f00dc472803711ce03fc01b80a3066a0ddc11f84db00821c5c0338461097e0a0c14384bd07720c7424d868d07c20cc4466808b013a21f42b3865b08fe0f4c43386c9048619c2033c461097a0ed425f849b066a0f84466808b10fa196c49b84a10baa175c2ca873110f6152415e88c10d91010607f80a30142020c01b849b066a0ddc20283df094217540208283050e019c2ca88eb10da17842b085b50bae136c236823f0f92026c35b868d0c820f8402c80e9119a027404781b3052903a607488450b461ab446c408f8ede0f7c202849b066a023c39d84f90a1e12542e584ab095a15e415b82b307ea04d43bf40a1814603fc01b849b06ee101425085d70e62243c1cc854910520cd41ef85d500820a0c14380670b2a21b42f085470ac216d41f882cd09b6139c11f809b0d1a1b241f0805902ce19041d680e9092a168c46684bb0e7620ac0d9865b052a02840e840ff806e032626d870e814700dc033809f89b61bea020c4c1097e0ed422b85950b6a0d443f383f4806f1c841a785b900ce026c37c870d066a0d941f083310082118425e84bf07720a0c34584a7013e020c31f8129006e100c210818d05921b1c219879108020ac40108399029a05cc2a28340806f027c041804108c212fc141868b094e12f41da83e10662014402c80670df20d9419a870d0d6a1b6430287db07fa11ec240872b057a0b240a6843b039a076c32c82cf0cde00dc0a184b306660e741d3816b0a9a069204fc04108c212f41dc83e106621c3403386f9013e100c21184210cb20b24363879108021524010814d116e164a04fc04108c212fc141868b094e12f41da83e10662014402c80670df20d9419a870d0d6a1b64302846d047e1f243ed83fd08f6120439582bd029a10ec0e6806d03b6018c32c87970cde0e641ce83ab074e050c31f8091066603ac0b58115017e155445a404187c2014c06480830c7e0bfc06480830c7e1c5403386f507c20cc402c86f906ca0cd438686b50db2181411f809b076a0ee402084bb05061a2c25380ff031a1e4404f8295021a028c04e879d0b3a165c2a384950dc605ca04fc55b0abe16542a08351013e07420c6c12900a6064432c866f062220ac1cb83990a361b1a07fc40308121cac32c404187c2020c31f812900f6014425f845f115610dc02083b1042207fc07740c98e1a1c541ef80670dea0f8402980590df20d9419a86b50c0a032442284c10b920a0c31f868b02220eac2d084a70f2e16242c98449088e13bc295854e81931c3438a83df00ce1bd41f080510df211b40648457097610dc108821503fe088c0a687c50cb203fc204863f07ea) (ReplayFast.packedGroup 6 0x230c23f41e38db21b7436681e310da064c26d86170dc207b434a40fb81f60ee2233c4d90655118623086ba875b0b5436c82ed05d60ba4026804b0092125c24d86e103420b1c1d6443785aa1b6436682ed05d60ba4026804b00920d8c1b7843703411186200832b0db21b740c984db0dc21a54154835703c209f418384c285bf0b1c1bf82de886f0b1c1bf832b05bd10c609889150959100620086d888430e0447c440189b21b72032c40500c90f7613f83dc80cb0f7c03241e3862a0c4c10f81e287af0bb417582e9009a012c024849709360f5c37043f983261b821eec4c70dc10f6e26b86d687b30cac24143d784fe06821eac4e704fd0f463c68121026607843c4829c879f015c0f0834d090108ce1c28131076100060008430838309240e04017802e14d2058c23301610476114811c879b127c3c043cb893e119a1e4c0f91109033611380cc8147014c05143c5893a10021c3c3c9070d0efe1e483c480530f6c01443bd87b200a21ddc3d700510ee61ea802887630f74014412f825e00a2099c1330051047e08f80288243048401443af875e00a2098c13100510e061c0802886ff0dfc0144385870a00a21bec3d100510cc61988028865b0cb4014432b865600a2193c3cf00510c661e68028860f0efc01442d7877600a2160c3b9005109fe1de802884e30c9c0144259876200a2092c125005104a6094802884070f2c014412b825600a20f5c07b10e1078e20f837d00420b5c47d84a0832b0c6418a831307be101c15888788327131c36e418d86d21e02032c31506320fca01cc733098500a638385370e0a00a40c9828d00c900a638284210dce186c0148197007200dc34e885303d618dc41a803709f100e638380290072090412682530d061a740f582030e1209cc45d4065845e065201cc6e70072186c3828707098e1c2438280290e0e136c34e81eb04c608bc28840398e0a1c1c1d58029010600dc3f7869d098e07ac131870904b2100c37f80390276063416a82a90d8209fc1588683094e221c21d8065035d063601c813b0e0e0eac0418259080600a401b869d04c607ac3f7870503c6126416084a10066175c0d787310bce10ec21b40398dfe1c1c1d581e30e0a020c12c84030b161bcc3f784c70e1200dc34e818d0ca600a40cb86d30d5e13ec15982b10d820fe424c82c1094217842eb85010e6208540878271087a142401c406588061c1c38284c70e1200a40f5803305820b54154847f00ca0c1a160c1e30e0a00a413184990942178429580df02121e3212cc7050fde00dc34e81e30e0e131c384802903d6063432986d30d5e17fc37f85a50b161bcc12c82a907160f04182890884b312641ef84a10baa175c2da87310bce0d2421b82fd087610f4230847d029e1de20f1c217031a194c382821f0436186c0cac69d010e065401440b191ba05640588774831b1c14383852f005205140c6869d045a135402982c1031a1a7412c802903c6098c0f4812780c2049a26ac2c1031a1a7401487770637078c1318740860f0c1c18d44218e12131c3834259831a1a7401481e304b208b43838705098e1c24139829c87e3109c3d443d38f5e06aa160c2030e110636473870480531c14014819282730f7c224824b094e0eac0ab88b10f2e12cc1f885b70bde0b040c381410271055e2f3873104aa0eac21b402982ae186c37387ef0e0a19ac38386ff08921354014818d0ca500a626a82210e0e19ac37f84490dce14f438281f107a6108421786c10276109c01443d38e0a1bfc11087070cd6112437385ad0bd60f4c34085248a830bfc0ae81490cf51356383870509aa14f21e9c7070482099431b83ab07a514f638385378e0a14be26b87028a23205c14e812d0eed074612b81d087a71c1c38284b3094e136c34182570d390d9e0f083d28407242c38341578e0a055c0c9c8e70d39055e11287070a5e024c29b8203094e128c341870904da095c0ab89130325080e33587070a6e18dc12a87050a5e02543798093044a1b9c1b386ff07560cd426b844909661e5c38185eb00f607842c6834105621b04101820511de194c28884d587ca1492101c2250406135229bc705051a1c1c3cc826509ae1e34381452f8e0e1c14112883d0a4b131c384451d82ba089c3aa87890845146e15484be8a2b024c3c143478562106c1f785b10b5a13fc2f587a7068d1446383824104ca098c31b866b075606ca287c3ab1161104e0a18412823b135408e81e089f3088434e44ef855212f2275c39305ed1356255829d04ea2372262c789054512b61148820895708a414f82a503ea1e22106c093041911ae136881f00db0a7c0dd80f700da015a233c3690f61118e1bb84a088c31cc413885c50e5d1176213832f0a6d0b0e17f815d0585114e232827b098510de3e584b287e31234249879684870fc4121416187e20582033c3f100cd06461f8819081970fc4065409d8e5a0272219c923013902ce059809c8853235404e442587e21bd2211c5ab013910861f8877088030fc43da43ff91c602721fec80701390fee460809c87f3231c04e43e5919202721f0c78501390b16162809c87a70f4c04e43ad8fb602721cec67d01390e5e33c809c82fb05f404e431d863a02721c6c63501390e2e404809c86db1fb404e435b8b4e02721abc7ff0139057e0af809c82b7056c04e42c7858e)) (q (ReplayFast.packedGroup 6 0x90c3fa828e82fb025c31283770de1028e11681491121025e39186f1012e0d8c37e81d10d96021c1d4409783a21b2c1d9858f0e6e0f0439183dd0fb2028c018871104620f24157817d0876025c1ec417d884e00c41f783e902760f7c0be43b383a21b2c01883b3055e0f140ad83c907bb1c8c40a87248793109c19582e6878b074436583c182b60e120dac4d90e45056e3ec8722814708c401884030e221c8c20284110e3e056c04381b5017a028c02b415b82b61e1a1d9c7230766190c3a787ad0d510ece0e886cb010e1bc41d486fd066a0d041d58724875300c411883830f8d0ca6225843f06510e2e1b9841705620fa42b28847091e0f8c040834109ee0e7c1d483dc83a31c8c37883730e22105c118838b0d521c9440a84d903e204c40e882a510b61a3c12082650ce6129c287864287171eb4391436785fe05741cb43558e621dbc1a08349066e0ce419f83298282118218ec7310ede2152162c40b07960afc43b41c587320ef20cac22104ae1e3440f83c903c105c616084ee82cf0c74162836680831bb437780410a25025e0ef80870369010637786ed078a059c04b86ef00821bb40e28517055205c40f0827d09861364183417185521864374866709b206540b8827f0782211426186cf0f120ca41818133077906560ca838a82e31b941b5849b0552100c17f82d50942193c35e82c90bc2050c010854702e20c160a682cc832b0aa4182848108aa0cc43bb83fc82cf08bc37780410dda059c0e240978dde010437681c5042e025c30c8167871a07d409688210789025e10f85410c9d011e39383e08083059c04b86190dda010435e81c5008e0d7c1b588050dca065429a86f0832b0cac13f81e308a606540144047812e18643768047043e1ba428b86670642112437740478dda193c1aa84ad008e1a641168821108622b402b83b30ddd011e04b80470c3112b632780970c3207140f880470d3105860f98160812f025c37684d90ddd025e04b81678a7a1a62050c5e10bae151c3b7886102e9025e37786e9038a010435e8385065604c41d880290726025c32783990dda02840f083070789028611785170cce074415284ad0cfd025e21381f10ee5010637684990dd2145c3338041042e088411182250d32193c30c802102ce13f42c340418dda025c0208698812f028437286ed038a025c1aac5370de1025e41e809703c2208437784d904fe04cc22981ee81430b3c37686e907be0da429b86f10a7a1a64110883d04f2022c047814d014216ec2ba8355076a130229ec0410dd914de3768535898e1bba0e2c1c50dd914be3c48133019907160e286ea893b030c0628460823320e413c849d02310ece26c8132869b0c241d9428b869a0aa41454145828a088c0ae82ff03ce05ea0e2c4d70ddd06b60e281ac8a2f145c377452582ba18ea28bc6ed098e1bc4189851389b61a62093c1e7028a098c3c6831b0f1209d4093406584d208840324511824204cc02b450b86560b921ecc42707b113e613f84c089e7077c240424789b2070431287110832091c26d86a90262205408e824104c6095c13286730d1e190c25384f909e6135419583b100520e641c983c7036601441c644f389e61c42284c50f0de113e61c284f38de2143c365424789b20704312835f0de20d8c37e8095048e0894137c12f04dd135604a8229026202ec01687890f7112b6120847d894e06ca123c225048d070640a821f08fa131c0e086f1006e1aa4388841908c6121c24d84d90dfa088400486cb056212ac32183ab01060d0427d85930286140433987b70212216a255c26502561e32004c32b05aa0dfc163800905bd12760af808e879f04cc09083ce88fb0ddc1e2c4c70de1070620683c50941012602481c08003012400044678092224a230c0490e5d0ab602482ac802b012400a44378092145a200c0490ead069602481a485df012417743f9809215e21eec0490b010f6e0248512809f012402743d7809215ea18bc04909e50c56024873c85db09c41d842eb82661e22174c0550b7d047608e84aa84cf0cb417041a18e421c8c0c9c4c90e350196133804d853e0a9413b85ae8097138c38e40498dba1b6426c81a105da012402682e905d6012c36c8499062a0c5c36681930da20d8c43d85990a66019430041958242015a0c9c6d90dba0f740c986bb05da012402682e905d6012c36686d9034212641b981950c01064e1bf86cd0326193411188f70c2e00dc34a81e3075b07bc3c48159011d078e19681330051064e17682eb05d2013402580490c02068436c84990dba01942db876f10b2064c33286e103c61a54189c22104c606fa0f1c6d909b61b720d0c6d90dba0f6c36c86cd05da0bac174804d009601240f1835f06c60dbc1b981a10d760b1c16a832b001210da0f1c6d907f20c4c36c86d5075a1aec20b86cd05620c54168856f0b2a11840f1840104e20aa41eb44618db21b3418b86d1093617f21ebc27f0782142a1d6c1e30db2119c36e41e388c20eb41eb86d50db21b3436e83150626105c15882d10ade136c26385950d2a1b840f182a90eb619321d6c3d70daa1b6436683150626121424b83ad0dc21aec1548417056217a42f243d78daa1b6436683150626100c16a82ff0d76193415882d1080215bc2b885950e62078c2428487092e0f5c2f283410dc210ec1cc82a9077a) (ReplayFast.packedGroup 6 0x8741c1405d857e0da427383df082e16dc2dd85b50ede15cc2ea83e905a201741e584e50896087419285070025013e0a08143057e0da41ef8499082e17b41f981b9009e01742b8876f085a139426982b70a7603fa027c5ed082e0f7c0a08143057e12641f981b900320da407f83870a720aac035804f01ea0f32149c36909320a4c18d438789320afc1f981b9003203fc00b8539067a013c1a980f503190e0e07f80130a0a14e21aac44b087e1cc420b82b10e8e0d5217dc45f05f621121bcc337073e0d0206ec2b106e60d242c9858f0a561cdc47e87610282112c0ce849d01b90db62a3836c86e30e6c230436f86fe09fc27c81e30eed0cee1c2813101790c6e202845b0efd0bee25f8105077d098609681f500e502462478339124a119a012c091044200920d0c27904c1048620f821f09e900fe14f81210539009601f802483270cd41c28053005a099c35880bc807f199c048866f06be0ddc1b7803e804b0684012406d80da0a72090c12103c100963388193012219bc263802483270244338866f0326183c26384d709b219cc336826191c2028a0c9c0910ce219bc0c9883d098e19ca0c9c0910ce219bc0458193041e057c263867309ae19b413084d902f5098615481e10206130a0c9c667012218a40418671075619bc26b866d032607c40f086451032087c206858b0cd1064e04886710cde199c31484990106064c33988210212088c322821f081a148a111c4d90445096e0bd805300aa1dd41d680988447210c0bd41a1812209e433981938cde131c338415582ba0bec1114147863e05ea09cc14d1046057207fc3f307ee06e40aa40918cc203fc337406782c62432030c385070500fe1b183730c1e19a426a8662804b06fc33940058cb205241308659007e009439181470022188439080610df200143458067012e064a033c7210122089c03086f9075a1bb4132863f04c619bc02887230e42128c264871b11de1c343638375080e143a030c7230e42128c37680610482098c132866f0c7e05e43864061812e068201fc721004a132c39140058cb2098411383ad000a056401f8147002209b412b825b053624440308066804b19640028159029a0984113803f028e0044310833b1222009420181388123090412680910fad04e613c87210dda089c0bd83710c0a0c6c14e87f30cde095c31f868b010604e4386433b84c2196413c803f044e00140ac883d00ae03dc15142bb8a1a1c820bdc511054505860b08788800b2444002417986ca112444a400584c220bc3918659044e00fc008862102f605e4201872109461bb400286db040a1f4433782410e1a18fc04782bb0f1200bc36342bb86ea143a130c011047500fe0088621007e19641308723063e089c41e827702061302130c72103e2064a0a3c011028e08ee310803f807e1a92111c22704ee1e2418f83b6828f19640a3843304f21c8c0f2c4c90e41051e32c871b05fe05741118898802319640a3871b0022057417f82ba802319640a3871b00221b1c05886a5099a1c8c1158677122223ba008c6590022051c0f2871b012a0d2c38684250cde02c435284cd0e4608ac30286b5059e0de415f838f029a05642f685b70b761dbc2ba833b0cee077c02b802b0dda0e1c11d8261019a23cc194438f8cb208ac05886a5099a1c8c0a3871b11ae00ac488890283cb1c6c04a834b054e1c3421280b10d4a1334391822b00621b1c0f288d7042600ac0f983310116240c11a813b06be049c37642bb81621a9426687230456164446b4031884e00c20f2c14d0e1a02541a584250cde02c435284cd0e4608ac30286b5057e17b42db85bb0e621dbc2ba88d703e60cc411a835f0dda0cd413082b10a920334451844b087e0d044798141071e11820a3c1e50cb1009e013822b123d004632c822b028e004415d81e50e350aee0f383f083cb02c40e786a48023051c05886a5099a1c8c11588d7103a07942b6801104ba0aea1d4c225070202e2133c05711a204bc13380bb057a122a1c1c20b038e015c46883b284df089433b826f099a1c8a137c7c9044a19dc3d6423b91020d1409d84e8846b04bc40d403180620e1428540c1818a0304200409f846a123411d40958456027c1e08383012a0a04292409584de0ea404f87c9012a0d741ea800a84df09bc1d483c589c21c821e0c8f7013d0ece09780ba84df027c1c08095045609bc3c143a98766027a15dc3a905750ece11580b1010e1a9405c820907010ea6179830b00860f4a04fc6f90162027c34d40118056051c01e808700210836058869309b61b220bbc2770419049e15f87e5111e03361ef8407113502c60a480cd045602c409383a8819b0334058822b005605dc262432d80620e1405d4127819a056409340cd81620334115832d063e0a5c10641278126082c31780568163049c05843a9810e02d2196c22b02f202c401584c4848704bc08f805684631ccc26041dd825e0cb401441d186560ec20dac3cf077905f6195847a824f077446e40fd8eba184c116860c814704c41514097844e07c4297829c8017025c312800b006e1bc2005c6a901461aa43928127044609b42118257012e18c410781590f1603f40a4806700160812093c6a90e46190c3478687036a129c26b871f024e05f40e886cb0ce61c4420b850883a307c411184270a3a0cac1ec8481086a)))) (q (q (q (ReplayFast.packedGroup 6 0xeb611383ac83470bec3534189845e095c14f40d7866a0ac41b983ef0b6616c42a884ff0ed6245c1a0808101ae068c0c3818908c103ee13880fb05d9091e1b987310ede091a1e7c07b07510f2e1d4869a87931f2434f43c182861ca21c8c0830fed0e2e09887f886df020c1c8423785da0bda060c2370d0a061406043578c9200dc327405d88ca017423f4355880a12642fb435387be101c15885e48373034c0dc42fd899a1a9207ec0fd0c9d088e32d81a189b6192207ec0fd0cb503fe2b480fe81fb196426d865904821924068826504ae196c0488647094e03f40d081790ca9068626c82230ca209fc1108279105e130c0e481ef02f607d417e40fd8cb6196426c80fd0c1a192432d86590342088a10ec1e10145068632c81a104390bf626b826c85df136432d424786aa0e2a111c4c7001507063e4800a83270aa4095416b89b6196a0b2c32b06ad0496092809082570ec44548028802b090c05e80b70056234a005c7230e4a1f4c391800b0cba005437840a58256024200ac725048e175c40a84d9002a12ac312809102620eac05287108237046c01f415b86620092048c6410c7e135c0ad863f0c7a190404884c707ca190a0adc62d0f3e18fa048c0910c81043e2eb87310baa16540c9805681b70894137892b00c218ea048c0910c5a136c31f40af844a0972048c63f0c82131c320863f0c861364320863f09ae18f4048862904f2088401f40918c8218fc26b863d0122182c057863f0aee175c3b7864101b6189c42c863881b709e411081f1044502be320863f042e087c31381f104f2088a048c6410c7e135c218863c8003175c3b787310baa16d42ee8495104a15640fd814f027e0cdc3df82fd07ce000422682ef0b8500560ad8723002a1c94005865d09b61aa40e085d70e220424048839909560292054c1430892095410a40a58e4610641108195076e1a1c0a184490429024605286430de21c8c00a8725001619740e085d70e621c4408486b90c120eac2d0809110990296391872509b612ac354407d80fa02a200ac15b0029013e0c483f8802b1bc401b86a9002a12ac32140158016197439187250382175c3b787310bc214ac28085d50b6a0ddc10f8083075602943db810f015e02a41a183490dfa1b2c00d8487091e0abc1bf832b009e0b8420682bd0e220fdc0a88165002a10bc25880da8237046c099816a867b09540bc431384ae047217dc623006e1bba118c057060e08c2174c40f10e90a6e293847e85230bd417d426d8186195a134c33901020d0a131c2630dd1099e0a58204828f0cd41ef82b1028e23fa131c2910d3d00963ca8024835b06b40124145828a00920cbc19705d109762b68024809b01340124115832e0452076c19701d904460cb811083fb1fac01241f990ce00920edc1db004900f601e802483b3076401241a7834e00920fbc19708a90116022802483db065c0fb41e9832e07e20d5c1ab0049010e0218024835f06bc01241e7889e00920eac451004906fe12e80248297052c012415783ce009208cc2690049034613180248157018c38d408984da227c3c5825700d9018e37580630c3e0224055835f06e60d8c36286f7044a24ac26a863b0d4609bc03040ab8c3e022438e881511ca1a8c11780c3026207a41e0802503da09e441788390dee028c0dd824104ca095c31e86890756129c24d80c30cae1c2c20e8445028622c444382150d8a0abc2cb838504cd022626c871c80cb1cc43b78343091e178a031c0630e39007600e81d480c71bac01b86a30186195c11081fd00c600941318065037e0702032c0c30cae1bac01b86a30e161acc30185d70e62019431e83ab0b42024437b86c5102613641b740658dd600dc0fe80630d4601940124063806e1a8c03180830c7a099426c84c7025620e438f4063832e00dc35182210186195c10f837702ae070413c883d105e022c0af83130232147c05580a90042042436280630c7a0eac089836f0dee10742c540638442030c1328089053607e403182e901a10c4e4178221107a095c23541578bae04661bb81190c7a11140ab4119806e1a8c1328119102907f637580c30cae087c206849908c6175c3b781fd10b21c2a0fec0250dd600dc3518313102904de42884b281871c6c06181fd0e3a136409b41fd87921c6a09bc22704f2210c09b84c081871a8c472871a80f307f4061807d067a01e42ce8352831f063c01242a185421a321e4c8150e390f0602a827d05d205ea0f4c22f03d10efe098822f076f216c01243b3839217320aec15d05fe21fa0b0c32b05aa0f3a0aac16102a90e7e173837f054d0e6e4008024871f0cbc01682e6870f12642a141538656054a08bc3db0a5a045a0dcc3af03710e0e1958385079e08cc1c9802884670cac11942df8aaa17cc25c42d78946112425942ab879e120c1de82d703c10a4e18682f6852300dc30e421d8cae135c32d41b9925220b20a9c2430051024620d837505621cc43b780910681051e24f82bf0b2a16d442e88a2826f0c1c0a340ff8e66083a07ac8b3004901ae232848100bb06f425f404f86560b5416f4013857e0da41ef8499082e013c14983ed063616a42d985b1043608742da85510ae60e0c00985ed07e6139409b850302a6134c148819f0ac62292027c2bf06d20f7c24c84170286050402e804f0b32165429885d50796) (ReplayFast.packedGroup 6 0x77c213812b08b9013e26c84d70d46131c097809d0be209c402080ef0d360cd41b18267076a1a4c02783cd057e165c2cc828d0ede14cc32481df0122115c1c3869e81230a3c23f404f89b2131c07782c90d2604bc04e85f105f2010434d833506c6126c13384d70d461a442fc81c1059a0ad413c81c708060bfc13580570d3e01641cd82b1022211241f784690b5216c410b80e901e2082c2a9857309fe090c33a80ed010e0d0442080b501ae0e6400d805f05b2024419280bf0b06013c04f409d8082136426380ef0d360cd41b1849b04ce135c35186910bf210ac0ee8279013a061434982c901d60f8415a81c708060bfc02b869f00b20cc41588287022211241f784690b62085c078820b0ae613fc33a80ed0682210406b83a707ae0fe42b58583064a03a4043812911d206a2075c1dd01de1a6c19a836304ce0ed41e685970ede0a3432481df051e11fc1be80ea851f10ec3b0869e851b0afc1b1849b10e61a7a0c2c09d098e135c35181dd04f21364077869b04ce0cac1448287030a0e141d882390485061632484d70d46136419584c703ba01041b1849b01d2061420684a10bae1dbc0e1c8590d3d061632482d509020b2c34f8111039a053449a409d89ae1a8c26381dd05e6010426c80ef0d360cd41b1849b04ce04bc1da839904060c9c18c87fd0d3e061434982870892070c144864901d2064420c84a105aa175404e85950fb90a260ef892c8387135c35184d9098e099c0ee8319050e01041da80ef0d360e64101832705e604bc3fe869f030a1a4c13c833506c6070c1538284850f079c0124285880a0f7c224886b055e08e443441c385aa01841654185866a0d8c24d82cf082e0ac416483410b121cc42ca85d7030a1e7425082b50116085c17f80e9010a02da0cfc45703820f7c0cf40eb83ba10e413c81c300ae0cc414d83b0812303ac048411982320242094c1290121096612c809085070ebc04840e781ce0242022c04501210386070809081cb0394048412382460242132c26501210216042809081c7038c048427f896a0a3a13ec4b5078d002e25e800a84f713040054279897e002a139c4c30015099e183800a84c30c44005425f850a002a12bc27d001508fe13d800a84730a1c00542318512002a103c3c3001507f6139800a83e709e400541ed88ca002a0eec45f00150706154800a837f12ec00540dd84920372060c2490181043e121810e832723b411c4019803210da046c473032501e60468078833f127c162418d86ca225206fc3a301bd061e24f82e8802b08ac00a4153870a054a0aac27902a9049e24f812680c3081c030418589360632067c21f019d0226110808882f307c41ec4177870a13520b8c38503b9059e0f9857c82cb08a40bb416191960f6a0adc21b02d5052e23f847b03be0bc20a3c6a70d361a9434f8693066a1b0c1b182b1057e0d4c1688571095e222a093c361024d04be160800a80db0884047806d042104ae13887e2822f1c3436383db05620436086816c81bf020c08980de81ff097c04840f18506002a077c27f001501ae0f8838a80bb002c1178279105e19dc387877d0392237415181e109ba1c2a01dc3a1094e092c36383db047d00e6204803907b500d615883610b9d004604380350e1a1c8400882250dda017417e86a5001609bc21480ef048204640df80910d160eac253803b00d600b41ed86c705620d84443843b08820aa40ad402d870a00b2077c22504cd034e077809080bb089402e4035844a00d402ec0d104cd00d6376870d00221024390822505fa1a94005814b03fa08140488241037e0eac34584a7007600d42f584b309c210ec22080f10d8e034c195802d00ba08c2078c361028d00ee37c84e1075100d62c687210dda08940a581fd01220eac3868335006a1b1c1588361068100d6390822505fa002c352826f0e1a0f7c01a803b005a03fc02b402d805a04bc05e403b844a00ea01ac58d06be1bb41c283350f9a01ec11280350077052c10280d100d500d638685ad089200440a188590bc60fac01a871b007202441128429005a0cbc01d82610d4a034e2708384807300d407883fb00720e1401a80f108060b741548481022e07d4035c4e10d4900e6078840302c600d4069838f055201ac01c4117844a10a2035c06b071a1a92035c28d09c20594195830703b601ac0f640d382ce0ae406986a509c205c2069c2a901a60d34455839d06b60b6c148851b0902149c1d840f18e361054386403583820f4c35281790c4208bc12b809102c61c3420a88b908121bb430286b507b6002c201872107560c4c345824d05c60b1c265816106560edc1c28233070600a40a1844905ae04ac3b985ef01e2040c0e6852b0aa202dc0cf803500f606140c3811706290b8e1e981c10d4a058c3868415117205e4310840907b6100c1c6832f025a00b40fa859b001a0b8a12bc3d303821a9413283d302f218840e086a502c61c3420a811d117105e61e98163001607043868415117205e4352825707c60f420bcc3d3001605e41f1c4cb0e4105e600583d30d1612a40b1870d082a22e420486ed03821a941ed816100121c8437c82210f1a12ac1db824102f2024214bc789052e0cc424143d184420f421eec24b0d150f6e363841b0e190f4e20c83d287ab12ac04843d38016131c38741b98372024208dc2570235)) (q (ReplayFast.packedGroup 6 0x22ac21a811d00861c8408388db01ca1a94128811d0e1a0c34455843507321a2c253802f000a06cc16a800b04f20b2c1338061047500be21d83990e42041c38688db01ca1a9412884a7096617bc2a3811d061a22ac00a800504a206cc0b0814303a605b40a6802e820f041c08ec0e505f9041e1c980b3001504060d9800481f3188c38786fb06d60c82072c30d01f20bd407240f9861a03e2073c0e7117a188207cc1f701c5039e41f83730c2903963fe83d4814708bc05140e184860382059c0b3061a10d40fb40b381c602cc008823a81c703441e840b381fa02cc2388435002a0c3421d80410f9207b40e082430932038426d870f03f210141c984a102a6175c34b86c881c30d7c2758028816710d400a830d08760e6417b83930506010413180b30c261a9c26381c104f6126420280f108c619d42eb824d094e2272059c4db05f5029605282650549019e12b823f00ad00c617f800b04f20c6408284f2802b03940b18005002a00c4033809789b6003a033c9050d4d00c600a80e5042e025c018878905320cc40f8830d0afe039c07181a6806307c412d402b83e60a8c0bd832703da09ca00ac0e50292019c07080e5061a0e640208015028a0d9c0fb4015812a058c002836309360d2c0588217054e00c410682bf01d608e40158015076a07aa033c0e101ca058c00280950162085c186839906be080c1c28041066a02cc106806701d600ae11c823100ae077c015818108de002a033c0410276019c36f81f7079210d400540e181ca03840b18005016209ec075c7c90269038610b80e501c2077c18c8203046a1d2a070c0e502c6001404a849b042e0e6402a811f01260ffc196820d057e0da4075804101c2041c1da820310e201ec00a40e1842e038447840eb8126047c18680eb040603e408340eb842e024c08f878281cb03ac01f8217020102e608e813103e61e2413b833100520e4c13e80b90ffa0392085c093114d040618683bf01c6001a01fc03f02b603f600786a681f70c34071c1150ff900fe0758217061a0e643908659007e1a9417e826f0022094408a88ab01c610d43868125010a09e400580f10472080c3458057016e129c016820b036600ba071c30d0ff900fe32c80e301d5001e0988265007e0a9400381e081c704c4390821708760e6408e824101c607cc3c4827509460cc407d815300521b1c1af86ed096617ac2c685ad10ae1c3207dc0e303e609dc1c9820311f209f2071c11d02620c3410e809301c6080c3c140e3820e038c07cc3950ff903ae07580f9018a196410c86a507a2045406840c5818a03a207cc0eb0726188c31080e9098e03d60f9827a81d70c343fe80eb0c420f5407440eb81d60d5c062865881d7086410f83d50d49032e19582d505cd031610f80fd07a1001e0428007040902fe39086f90c42128c0c640b58a7e05b204ec3dd0e410246158814309f5017e16a817e809f0b540be404381e209e2017c26100160b3407782c8803308c413d400f89ae131c26c86a30082013c005827b03da0704007828100320c8c198805702020d740a340198082003c3498373098e135c351804f001607040f6845709b20064309824300520ef41c083990d360cd415f869f070e0ac44464019898e135c351804f00160704007828103ba07b413d84d900321a6c1ae810100ae00bc0948091077a09642f8402f80b2026c26384d70d46013c00581c1001e1a4c205804106e6126413d826b08ae136434883ab01061a7c15883df069216242c787310aa616d429887370bae0fd406583e90f66053409d843b09621124223843d042e03a4481876701e2006c02f867505b206ac19281830b06027c06283f88033026c0078693098e135c351804f001607040f6845704f6010426c834b057e0e2401480f900ae1a7c094818b070d003e26384d70d46013c00581c103ba07b422b827b00821364167832b02a6184c1bb823100ae016402185f101220eac00c8167005e10ec007869b054e0cd422e82af0d3e10141ef886a801f109c195837f05ce003c47740198c26020c1d5837709321924074840d094217542f085d701e216d429587310cea1684126810b0686123c00c409182520a0c1de4043898e1364027827b09ae1a8c00581c103da08c40218649084e0cac02b81df012200bc095839e8087010426b86a3098e013c00581ed09b2054c3098377038212640ee827b081a087c25080f1046217542f085d700ae16d429580590cea129c3b7845700821a442fc869f07be216442483f503b607540218151029e06b4278824102320c5c1d58172809f010426b86a309b2131c097826701de1a6c24d8363013a17c4138804f016a0b540e0847b09020b2c13c828903aa0c340e681bd029a1a7c324814301f61064169838501d102d602784d909ae1a8c263812f013a01040778267016a09e411c85f104e20a2434f82a70d360cd41b18057073611240c8838504860a141cc8236816b136426380ef054e013c097809d0be2010434d83630936099c1da84d70d4607b40df80570122192420680b50b521dbc2ca85d70f3a128404587d4816b136426b86a3098e099c097809d0be2013c07782a703da015c0488649037e02d423784750d3e216402185cd041e07fc10081ae816b136426b86a3098e099c097809d0be2013c07782a7012219240e180f48123) (ReplayFast.packedGroup 6 0x2141e540f189ae1a8a057c119015d039e02e80110d4a196407880e7008103c61a78251024a0e1419583b107320a0c12c800d1156077402781b3094e010c15040e780ba00443528659069e074c0a18449010a1b1c08b814d044a09bc42f83a9041e022c37c82c901e2049c14582cc81af03c4107405f80be019a064c1f3044e1fd428840c784ce054a04cc1fd04f1013602682eb01ad0176387870d00ba032203ac0750761017638684c70132187407380c700ba1a7a076c22f04ca048c14f82a504ae0782073c0e7018e1a7c117810b0439039e06381f30d3d0386139826704390266063869f04421c3426380e1018e1a7c38681f3011e026432a81590a2202cc0f880c88133031c34f81f30422038404d816301ce03b40778267013103b6063869f03e6023c1d9827281cf031c34f81f3011e1c340af85110166039c13981c10191039e38680c70d3e099c0f080c881c31364386406d83e601b206bc29d053e076428840c989ae1c2a063c0c90e19030611c820e8177077414340b582320972051c25f0145011602280d280cf019c05a4091883e024205cc229071a04b40f980b70e3a138c39040b783ea0a8a05ac1c104f102ce0f982a2814302c432d80b30142175c3b780b68143058c050846d0d6e181c27284a10d4e085c10f84cf09c6188c09881f30112023c036821105461a340dd824101a20994045807703d201c405a86c901721c3c221814305620de406b40b98b1e1cdc05bc4130e1d02d619a8385005a05c41d8807b076a0e6443788268167125c24d81f312561bea051c18f04790286208870e811b0f7c15380a080eb0034014847f072609f40df402b8e420e6432d8419028602d40988075042e0234195838502ee00a437d802b020a040c0b280a3016e02ec0a681cd0dde01ec00d816f0a8a243a015c39303c209f4015408d816a1c8432d807506261a3410b800707a2050c20c86b70c0e0e64364808d06be0e0437786fb05620cd436f8341071a16242c7805900a207d42a98737043a00ac1f6884b07de09ac254849108960302046c131001a14540f0821d01720a5c18182f1066618ec04640758cb61c840178075016502d63908623018a01d43908623018a00bc32d80b38d920f0437740758dde018603082f305ea1ff403a838507aa068a03ac06105e60bd43fe832b005e003403a80b30f4501d6195807501670a9c1ea86a703461f2409280ef005101d6213865b07be1c8420284990166050c19587210f92074c03a80a1094102ce1ea86a680c30cac01783df0e42101424c800d073206e40308075094217542eb85b50e6202cc22b8387057a02d43d1842708ea196c0a180a103a61a9c110802a816b0e141bf862307221bea059c399001a018403a8721037200bc24c84050942175c39882690ede17542da832b07be1adc303846d08f611fc21381cd0cb6050c190884b05a6112c0a7815108c213b449785c701060adc3118387070a0af4050407586561c841bb83630c461bec077815303da11fc0de827280c306e4195802f0e4200341cc87c90d4e05e4030837706c6188c0bb86fa80c3196c0a187c90d4e1c8420284990d6e181c19084a1087e112c2ea85d70e6209a4030847f039a0784169814d029e05940ca84610c460dbc34640618f921a9c13f81c90396023a017c7210d6e181c00683990dde00bc0e08301092e1f2435381b900c21b2419582d5001205e424186fb0cb607341b18419028612842c585e100f6020c2a38623045e05d400d833a80c3105c1b982470ec900be37787210d6e181c0068399005e125c02786c9023e105c1b982b10942175c398876f06820d2419b833906520cfa017c6ef0e4200341cc804f0d92105c1b982b1002b047408386fa801b000c01784c700061f2407286a6800702cc08380e7005e000c37d80e500c1000e001832b05260034240801503ea0784033826704e50056001832b03ce00bc00a843b018e02d4153807501f20e14005803105ca099c4684075805e10340b1843b09b6064407d8074816b000c1958481039a00bc165800b029a06ec101826700ae01a406582af016a106438784db0d3d02d60f38015087602d43878143021902d60f3802f002a10ec1cc80b5008603b205ac16309b61a7c08882150169031e001802f0656088c14482670015003614981e7005e000c00a843b05aa109c072800d032205ac26d80f8801b000c16a82a708f20cac1c2800b00620c9c133800d00ad01d60018385054e00bc195801507320494020802906c6099c08e82af10d200c611c8278801b166c00688688007000c1cc843b002a00bc08f802f09b6039434f4003805e000c361841711960704018864a80070c3409582f50ffa079c215802f002a04a407080b3020e1afc24d84a10bae179c2ef85d507321af408e858b0876047c001821501ca1d4a001c5950566041c35f83350bf61aac0a0800b076a0d4403a84610006129428c8529096603cc12580c682570c3405982f701cf0e4c00540e1861a1af4017836301ce1afc083843508e207b40704129805e04a41b98040825300bc00a843b073204a425085d702560ac4020412b88760e6418e8040825312142438041056221aa08fc6c90e1e1bbc20b837305620c742eb84a1090a121c435411d89360cd43b184a0820f03bc005406189b61a6a017c30d020e))) (q (q (ReplayFast.packedGroup 6 0x8840478211029a022c3e18120804701b40054019843e070420c82d500be07340f0804704ae033c139849b040e1bea008c00d001602e4001400f8e3601743908005001a002c00186ed03820264345803b00be07d40334005800a000c177800b001a07cc219400d8016000c02e8011005a003426c804b001e181c31186b7003206543464019843e044c1bd8499019e178428085d70e62151c190843f089617540a1831b027a00a40f9822104220064045807d00450036016805d0022002c001800d09c609b2006c00f0062136432d81f1045a101426c81f3011e084400682a301ee015c037802502ce10ec0194025804a1b22019c499080a2464144813b08ae10bc39f813880631364311402d800600b415d402f89ba1c82016c00b000601743908005001e00b40ca868a80530e8c041826906e1004602e800b000600a40b1802f09c6136438e81f3002209e2017c72109ba1c6c0768313005a1a2a014c003005e00a4177402f80521962016c249074a11f2008c1ed045207cc46e80b70022015a014c0b10015009602083df0f760ac42c9858f0a561cdc06683e9033a066c06f4019804202b4090400b8016000c273800b078a000a005c00304121a92001c0030016089c06480b3063e099c07a401581060eac1ba82b1026d002e00180f50016026c001826701de07cc11087588017002c001805d002a0064311813103e608a415180290e3a00ac012402983e608a409882a30cb611b42218197011e24ac45381bb0df6022c02b807100d200bc01483b5005900be1af83850dde0284364402d88320ec405e839900f61bbc1b1882700ca165a00cc0150016000c02e80190c1a07cc26b861f044201b404482410c22129c016851103da00c2016c2a303c2099c13981c108ee07140d94025843a0384133847707790066001800b0032135c11488a701260874031401983e6000a008c5cd02c9002e008800300ba196439086ed0756002c04180150286112412a83470d8e08840f98089011e1a2c253833d03661be40af80ef06fe078c0f740158006004e068806c80170eac001805d001618840a1844904aa04c4117803900261a2c25384b3036617ac2d683ef05621b1c1c680870059004e0fe81888023000c007c26500d9002e00886208007003c0018041006e002a001c0150082000c00c805d001e000c012802f0df608ac006824300261b241c2802680270b3c15882c900260b0c472402f812e009600181630009007e42784b2802b000c00a800e80330d2c04a4015808200dc005822b0032030c0ab800d0486005402b8331007a1fa200cc4e5002100561338018801b056406040038006196c00181a10cb1000e0078041006e000c005c62109b6188a001c041001e002c02e800304360044137824f001a1c6c390803908421c841d580110df2007c3638385065600bc097801503ba07b40e088ab0486234415382ed06120b8200ac32b0e420044021868b094e06cc16a804f09020b2c01f81bb048600ca006c00f0006086c0e740038082003c005806100ea13940318003020e0e0407781ed03820d640a982808007017420c86fb09360d8c25085e10a8e005436483850656003403980030286074c1698175029a006c046805a8007000c012407386c6126c0f68225021d000e00181f9025e0ee200ac419002a0d8c19a849b0942175c39889170bbe15cc3b785e10ac21adc30382b10a92067c08e837901020354156813f09e21614039829503ae05a419282d880e709ac13c40158482093c122868d0146090c04286c90656003446881530066015c0ed812f002a01cc187882c810b0d8c24d84a10bae1cc4158854901b2047203ac72100c30104007800b09b6094c02e801103a6137c38d803900c21be403a80db0d8d01d61d580110892050c12983cf068d00e601c805c80c301740088143075602a429f816d02ea053400d801f0d8e0e1402d81b3094e1a2c11280d680b7070416a80cb072e013c18581f6803f0cd41b0801e801f003c353402f82a607b4017401f88920ac4458848910d5003e00786a4802b07741338319050d003602a80c680170034005864902b61962005c00d0016056c353800d0016056c007400b8e421a9400682190c4201843528251001a074c10b8125010a09bc1d486f9002a002c019801f008100ce1c281d0803f0cd435a805d0892050c0b086c705620d841f7875f0b6616c401985510ae613fc0698341108203fc1d3868b034a007c02d82d88017049414182591156077413c800b0062080c18c8057017a01a403a4061801a085c03080b501d1018635280110e89011e1b685e0802b0d3c352400d801a005402384db0345011e07e8014808b126c20c83550ab2064a017c23904e5005611d800d801a196c00a80af001a049402e80e70d4e074c020802f070a0cac03083b0805f050c20c86c907820dcc01781c1008a0e0437d82c909360c14169404587760bb4077812f0df60b24416849b008d0056006865b015e0034092804101ce00541c2832b076200a40dc82670175005608c808500ba24843648373056204640428419024a1ca40e0804507320052073c00d015e239435340af8e42003607384db01ce1924057811100820174224812501e203cc349838506560ec4014828304b2003407785f10d3607741b18321009d03ce22484690936) (ReplayFast.packedGroup 4 0x22c21d822107a20a5c1084001800a003432d872100ba1064005809b018a000c24b84630bae1dbc42583770e6217540a186b70c0e1f2435383df06aa112c0ca83d50d1a12a4000836f10921182006c04100061f24353822d03e2057400280030f921a9c11681f1014a002c041872106ee046c34684a90eda058c35b8607092e017400686c9001e0eb43c486fb02f60afc01a8345036201e40fd8016801f0174158840507be0164029805102660cc40bd826b00220fa4007843f076a071406e4011800601742d485b10aa613fc02484931141003e02e840507be000c254849707d21dfc21d844b087e05040cc814b093a115c16f809e801b08b40f880a501060ddc0bc842702aa10ec0bd82a300aa1dd422c810911de022c00d813b014e1484217400b8082000c00287c90d4e188c189868d095208bc0988721092e0174058802b0cb608cc0a1800d071a002c0298051066207d41a5817b077a09ac1da827d022a0aac23f8457066612e410985f5011615d4413400d8d92017432d800307be03342d485950b6a002c45184b7030d002e31186fb00ee0e043c14005800613441f180038006004c0054003800600142718005005e000a002c003001e1364007871d000a003400580110c46087c001837b00ba050c00c86c90042008c132811303e6)) (q (ReplayFast.packedGroup 3 0x50c189809d0006128c22483ab05ae06cc2f585ad07de0abc15886c7070a0b541c7838c80171bb4002800f0d8e01ac13280010626027409880030946017422482b10756004437c8361001500461c08026801f08cc0728178801b000400184c705f9002e19a801e80031c8403186ef0e420174002800d0cb610640a1800b0136031435b86070006125c1bb84630bc2175c2ef85470ede15cc00e80010d920084158809108d20b641f6807f089606dc19240018002002c390837700ba0014006865b0832026c0628003092e118c2eb876f0baa16540a187c90d4e00ac35b82cf0656002416a81b50df60ed419a8827008a) (q (ReplayFast.packedGroup 2 0x3ac001400180060004267800103ca000a000c0ab0002000c26386ed00121b1c00380030002128c02e84490016095400a40098002000c26386ed000a001c04d80030002128c02e8449001609541d580bf02020022005c00507aa0032003c0030002131c00686210dda0014117800b000e000432c803900ba) (ReplayFast.packedGroup 1 0x2800700061f24352800101a208840264007800e000400480e300c500262678002800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2272159 : (runProg 6 (evenMask 217) (s2272159,get4 s2272159 0) p2272159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h66 h90 h91 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2272159 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u90 Z1329 90) 122),(R (R Z2646 u113 113) u123 123),(R Z3927 u114 114)⟩,⟨Z447,(R u91 Z1591 91),(R Z2910 u128 128),Z4057⟩,⟨(R u71 Z748 71),(R u37 Z1915 37),Z3339,Z4148⟩,⟨Z1022,Z2256,Z3670,Z1022⟩⟩,⟨⟨Z161,(R u91 (R u90 Z1421 90) 91),Z2679,(R Z3957 u124 124)⟩,⟨Z551,(R Z1656 u128 128),(R Z3076 u58 58),Z4074⟩,⟨Z794,(R u101 (R u71 Z2000 71) 101),Z3436,(R (R Z4165 u124 124) u126 126)⟩,⟨Z1100,Z2341,Z3739,Z1100⟩⟩,⟨⟨Z288,Z1500,Z2764,(R Z3978 u126 126)⟩,⟨Z602,Z1787,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4107⟩,⟨Z871,(R Z2138 u58 58),Z3510,Z871⟩,⟨(R u71 Z1167 71),Z2420,Z3803,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1534,Z2837,Z4002⟩,⟨Z685,Z1866,(R u64 Z3280 64),Z4130⟩,⟨(R (R Z966 u67 67) u81 81),Z2225,Z3619,(R (R Z966 u67 67) u81 81)⟩,⟨Z1217,(R u57 Z2493 57),Z3864,Z1217⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u91 Z1373 91),Z2651,Z3937⟩,⟨(R u90 (R u66 Z483 66) 90),(R u91 Z1598 91),(R u57 Z2923 57),Z4061⟩,⟨Z758,(R u101 Z1936 101),Z3372,Z4152⟩,⟨Z1032,(R (R Z2273 u106 106) u124 124),Z3707,Z1032⟩⟩,⟨⟨(R u66 Z183 66),(R u91 Z1426 91),(R (R Z2697 u114 114) u124 124),Z3961⟩,⟨Z569,(R u37 (R u1 Z1672 1) 37),(R u57 Z3118 57),Z4078⟩,⟨Z799,Z2053,Z3446,Z799⟩,⟨Z1123,Z2347,Z3775,Z1123⟩⟩,⟨⟨(R u7 Z306 7),Z1508,Z2771,Z3984⟩,⟨(R Z621 u5 5),(R (R Z1813 u67 67) u97 97),(R u64 Z3266 64),(R Z4112 u126 126)⟩,⟨(R u90 (R u66 Z904 66) 90),(R Z2143 u58 58),Z3521,(R u90 (R u66 Z904 66) 90)⟩,⟨(R u71 Z1174 71),Z2435,Z3823,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u90 Z1543 90),Z2850,Z4009⟩,⟨Z699,(R u37 Z1873 37),Z3317,(R (R Z4134 u106 106) u114 114)⟩,⟨Z982,Z2231,Z3644,Z982⟩,⟨Z1222,(R Z2562 u58 58),Z3875,Z1222⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2658,Z3944⟩,⟨(R Z519 u27 27),(R u64 Z1619 64),(R u57 Z2927 57),Z4065⟩,⟨Z770,(R u101 Z1941 101),Z3385,(R Z4157 u114 114)⟩,⟨Z1058,Z2299,Z3713,Z1058⟩⟩,⟨⟨Z187,(R u90 Z1434 90),(R u37 Z2716 37),Z3970⟩,⟨Z577,Z1726,(R u64 Z3173 64),(R Z4091 u114 114)⟩,⟨Z803,Z2057,Z3483,Z803⟩,⟨Z1129,Z2370,Z3782,Z1129⟩⟩,⟨⟨(R u71 Z320 71),Z1515,Z2795,Z3991⟩,⟨(R (R Z651 u69 69) u73 73),Z1839,(R u64 Z3270 64),Z4116⟩,⟨Z924,Z2193,Z3534,Z924⟩,⟨Z1187,Z2466,Z3835,Z1187⟩⟩,⟨⟨(R u71 Z370 71),Z1582,Z2888,(R Z4015 u126 126)⟩,⟨Z705,(R u101 Z1891 101),Z3322,(R Z4139 u106 106)⟩,⟨Z994,Z2236,Z3653,Z994⟩,⟨Z1226,Z2594,Z3881,Z1226⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1411,Z2662,(R Z3951 u106 106)⟩,⟨(R (R Z541 u67 67) u73 73),Z1635,(R u57 Z3001 57),(R Z4070 u106 106)⟩,⟨Z787,(R u37 (R u7 Z1974 7) 37),Z3410,Z4161⟩,⟨Z1083,Z2329,Z3721,Z1083⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1470,(R (R Z2748 u113 113) u125 125),(R Z3974 u114 114)⟩,⟨Z596,(R u66 Z1751 66),Z3237,Z4101⟩,⟨Z833,(R u57 Z2074 57),Z3505,Z833⟩,⟨(R u7 Z1148 7),Z2411,Z3789,(R u7 Z1148 7)⟩⟩,⟨⟨Z334,Z1528,Z2830,(R Z3996 u124 124)⟩,⟨Z671,Z1844,(R u64 Z3276 64),(R Z4126 u124 124)⟩,⟨(R u91 Z948 91),(R Z2218 u105 105),Z3613,(R u91 Z948 91)⟩,⟨Z1210,(R Z2485 u128 128),Z3860,Z1210⟩⟩,⟨⟨Z410,(R u91 Z1586 91),Z2898,Z4053⟩,⟨(R u71 Z739 71),Z1905,Z3328,(R Z4144 u124 124)⟩,⟨Z1017,Z2240,Z3663,Z1017⟩,⟨Z1231,Z2627,Z3909,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u122 (R u90 Z1332 90) 122),Z2647,Z3931⟩,⟨Z453,(R u91 Z1592 91),(R Z2911 u128 128),Z4058⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),Z3351,Z4149⟩,⟨Z1023,Z2258,Z3690,Z1023⟩⟩,⟨⟨(R Z162 u2 2),(R u91 (R u90 Z1422 90) 91),Z2680,(R Z3958 u126 126)⟩,⟨Z557,(R Z1657 u128 128),(R u57 Z3106 57),Z4075⟩,⟨Z796,Z2011,Z3437,(R Z4166 u124 124)⟩,⟨Z1101,Z2342,Z3746,Z1101⟩⟩,⟨⟨Z289,Z1502,Z2766,Z3979⟩,⟨Z605,Z1788,(R (R Z3262 u123 123) u128 128),(R Z4108 u114 114)⟩,⟨Z877,(R Z2140 u58 58),Z3512,Z877⟩,⟨(R u71 Z1169 71),Z2427,Z3816,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z363 71),(R u90 Z1537 90),Z2839,Z4005⟩,⟨Z688,Z1867,(R u64 Z3281 64),Z4131⟩,⟨Z970,Z2226,Z3620,Z970⟩,⟨Z1219,(R u57 Z2497 57),Z3866,Z1219⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u91 Z1384 91),Z2655,Z3939⟩,⟨Z493,Z1603,(R u57 Z2924 57),(R Z4062 u124 124)⟩,⟨Z759,(R u101 Z1937 101),Z3373,(R Z4154 u114 114)⟩,⟨Z1038,(R (R Z2275 u106 106) u124 124),Z3708,Z1038⟩⟩,⟨⟨Z184,(R u91 Z1428 91),Z2700,Z3964⟩,⟨Z570,(R u37 (R u1 Z1677 1) 37),(R u57 Z3123 57),Z4079⟩,⟨Z800,Z2054,Z3458,Z800⟩,⟨Z1125,Z2348,Z3776,Z1125⟩⟩,⟨⟨(R u7 Z315 7),Z1509,Z2772,Z3987⟩,⟨Z628,(R (R Z1814 u67 67) u97 97),(R u64 Z3267 64),Z4113⟩,⟨(R u90 (R u66 Z907 66) 90),Z2170,Z3527,(R u90 (R u66 Z907 66) 90)⟩,⟨(R u71 Z1175 71),Z2462,Z3825,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1553,Z2858,Z4010⟩,⟨Z700,(R u37 Z1879 37),Z3318,(R Z4136 u106 106)⟩,⟨Z991,Z2233,Z3645,Z991⟩,⟨Z1223,(R Z2563 u58 58),Z3876,Z1223⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2659,Z3945⟩,⟨(R u91 Z525 91),(R u64 Z1624 64),(R u57 Z2928 57),Z4067⟩,⟨Z771,(R u37 (R u7 Z1962 7) 37),Z3386,Z4158⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z2304 101),Z3715,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z247,Z1437,Z2722,(R Z3971 u106 106)⟩,⟨Z581,Z1729,(R Z3183 u58 58),Z4095⟩,⟨Z804,Z2059,Z3486,Z804⟩,⟨(R u7 Z1135 7),(R (R Z2380 u106 106) u126 126),Z3783,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1516,(R (R Z2800 u114 114) u126 126),Z3992⟩,⟨Z652,Z1841,(R u64 Z3271 64),Z4118⟩,⟨Z930,Z2194,Z3589,Z930⟩,⟨Z1193,Z2470,Z3854,Z1193⟩⟩,⟨⟨Z386,Z1583,Z2891,Z4016⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),Z3323,Z4140⟩,⟨Z995,Z2237,Z3656,Z995⟩,⟨Z1227,Z2615,Z3882,Z1227⟩⟩⟩,⟨⟨⟨Z141,Z1412,Z2663,Z3953⟩,⟨Z546,Z1653,(R u57 Z3002 57),Z4071⟩,⟨Z788,(R u101 (R u71 Z1988 71) 101),Z3427,(R Z4162 u124 124)⟩,⟨Z1094,Z2330,Z3722,Z1094⟩⟩,⟨⟨(R u66 Z284 66),Z1471,Z2753,Z3975⟩,⟨Z597,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3257,Z4103⟩,⟨Z864,(R u57 Z2076 57),Z3506,Z864⟩,⟨(R u71 Z1161 71),Z2412,Z3791,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z338 7),Z1529,Z2831,(R Z3997 u126 126)⟩,⟨Z675,Z1845,(R u64 Z3277 64),(R Z4127 u124 124)⟩,⟨Z950,(R (R Z2219 u105 105) u123 123),Z3614,Z950⟩,⟨Z1212,(R Z2486 u128 128),Z3861,Z1212⟩⟩,⟨⟨Z440,Z1588,(R Z2906 u128 128),Z4054⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),Z3331,(R Z4145 u126 126)⟩,⟨Z1018,Z2242,Z3665,Z1018⟩,⟨(R u57 Z1253 57),(R (R Z2641 u113 113) u123 123),Z3915,(R u57 Z1253 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u90 (R Z1335 u89 89) 90),Z2649,(R Z3933 u124 124)⟩,⟨(R u90 Z478 90),Z1594,(R u57 Z2920 57),(R Z4059 u114 114)⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),Z3357,(R Z4150 u124 124)⟩,⟨Z1025,Z2267,Z3691,Z1025⟩⟩,⟨⟨(R u66 Z179 66),(R u91 (R u90 Z1423 90) 91),Z2683,Z3959⟩,⟨Z560,(R Z1658 u128 128),(R u57 Z3111 57),(R Z4076 u124 124)⟩,⟨Z797,Z2035,Z3439,(R Z4167 u126 126)⟩,⟨Z1102,Z2345,Z3756,Z1102⟩⟩,⟨⟨(R u66 Z290 66),Z1503,Z2768,Z3980⟩,⟨Z609,Z1791,(R (R Z3263 u123 123) u125 125),Z4110⟩,⟨(R u90 Z901 90),(R Z2141 u58 58),Z3514,(R u90 Z901 90)⟩,⟨(R u71 Z1171 71),Z2430,Z3818,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z364 71),(R u90 Z1538 90),Z2841,Z4006⟩,⟨Z697,Z1869,(R u64 Z3282 64),(R Z4132 u106 106)⟩,⟨Z973,Z2227,Z3632,Z973⟩,⟨Z1220,(R u57 Z2499 57),Z3868,Z1220⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u91 (R Z1388 u89 89) 91),Z2656,Z3940⟩,⟨Z497,Z1606,(R u57 Z2925 57),(R Z4063 u126 126)⟩,⟨Z764,(R u101 Z1939 101),Z3375,(R (R Z4155 u114 114) u124 124)⟩,⟨(R Z1046 u5 5),Z2276,Z3710,(R Z1046 u5 5)⟩⟩,⟨⟨Z185,(R u90 Z1431 90),(R u37 Z2703 37),Z3965⟩,⟨Z571,(R u37 (R u1 Z1678 1) 37),(R u57 Z3124 57),Z4087⟩,⟨Z801,Z2055,Z3472,Z801⟩,⟨Z1126,Z2353,Z3778,Z1126⟩⟩,⟨⟨(R u7 Z316 7),Z1510,Z2777,Z3988⟩,⟨Z635,(R (R Z1817 u67 67) u97 97),(R u64 Z3268 64),(R Z4114 u106 106)⟩,⟨Z917,Z2191,Z3528,Z917⟩,⟨Z1182,Z2463,Z3830,Z1182⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1580 91),Z2859,Z4013⟩,⟨Z702,(R u37 Z1880 37),Z3319,(R (R Z4137 u106 106) u124 124)⟩,⟨Z992,Z2234,Z3651,Z992⟩,⟨Z1224,(R Z2565 u58 58),Z3877,Z1224⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2660,Z3948⟩,⟨(R u91 Z529 91),Z1627,(R (R u57 Z2929 57) u58 58),Z4068⟩,⟨Z775,(R u37 (R u7 Z1971 7) 37),Z3388,(R Z4159 u124 124)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u101 Z2311 101),Z3716,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨Z261,Z1468,(R u101 Z2729 101),Z3972⟩,⟨Z593,(R Z1734 u2 2),Z3211,(R Z4097 u124 124)⟩,⟨(R u1 Z814 1),(R u57 Z2067 57),Z3500,(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),Z2382,Z3784,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1520,(R (R Z2804 u114 114) u126 126),(R Z3993 u114 114)⟩,⟨Z665,Z1842,(R u64 Z3274 64),(R Z4120 u114 114)⟩,⟨(R Z938 u27 27),Z2195,Z3591,(R Z938 u27 27)⟩,⟨Z1194,(R Z2482 u128 128),Z3858,Z1194⟩⟩,⟨⟨(R u1 Z389 1),(R u91 Z1584 91),Z2892,Z4050⟩,⟨(R u7 Z723 7),(R u101 Z1901 101),Z3324,Z4142⟩,⟨Z996,Z2238,Z3658,Z996⟩,⟨Z1228,Z2616,Z3885,Z1228⟩⟩⟩,⟨⟨⟨Z158,Z1413,Z2665,(R Z3954 u114 114)⟩,⟨Z547,(R Z1654 u128 128),(R u57 Z3010 57),Z4072⟩,⟨Z790,(R u101 (R u71 Z1997 71) 101),Z3432,(R Z4163 u126 126)⟩,⟨Z1095,Z2335,Z3724,Z1095⟩⟩,⟨⟨(R u66 Z285 66),(R (R Z1495 u89 89) u125 125),Z2758,Z3976⟩,⟨Z598,Z1765,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4105 u106 106)⟩,⟨Z865,(R u57 Z2080 57),Z3508,Z865⟩,⟨(R u71 Z1163 71),Z2414,Z3792,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1531 90),Z2833,Z3998⟩,⟨Z677,Z1849,(R u64 Z3278 64),(R Z4128 u126 126)⟩,⟨(R u91 Z952 91),(R (R Z2222 u105 105) u123 123),Z3615,(R u91 Z952 91)⟩,⟨Z1213,(R Z2487 u128 128),Z3862,Z1213⟩⟩,⟨⟨Z441,Z1589,(R Z2907 u128 128),Z4055⟩,⟨(R u71 Z742 71),(R u37 Z1911 37),Z3335,Z4146⟩,⟨Z1020,Z2243,Z3666,Z1020⟩,⟨(R u57 Z1254 57),(R (R Z2642 u113 113) u123 123),Z3923,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u91 Z1372 91),Z2650,(R Z3935 u126 126)⟩,⟨(R u90 (R u66 Z480 66) 90),(R u91 Z1597 91),(R u57 Z2921 57),Z4060⟩,⟨Z754,(R u101 Z1935 101),Z3359,(R Z4151 u126 126)⟩,⟨Z1028,(R (R Z2270 u106 106) u124 124),Z3696,Z1028⟩⟩,⟨⟨(R u66 Z181 66),(R u91 Z1425 91),Z2692,Z3960⟩,⟨Z568,(R u37 (R u1 Z1666 1) 37),(R u57 Z3112 57),(R Z4077 u126 126)⟩,⟨Z798,Z2051,Z3445,Z798⟩,⟨Z1122,Z2346,Z3763,Z1122⟩⟩,⟨⟨Z293,Z1504,Z2770,Z3983⟩,⟨(R Z620 u5 5),Z1799,(R u64 Z3265 64),(R Z4111 u124 124)⟩,⟨(R u66 Z902 66),(R Z2142 u58 58),Z3515,(R u66 Z902 66)⟩,⟨(R u71 Z1172 71),Z2434,Z3820,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1540,Z2843,(R Z4008 u106 106)⟩,⟨Z698,Z1870,(R u64 Z3283 64),(R Z4133 u106 106)⟩,⟨Z976,Z2229,Z3635,Z976⟩,⟨Z1221,(R u57 Z2503 57),Z3874,Z1221⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2657,Z3941⟩,⟨Z500,(R u64 Z1613 64),(R u57 Z2926 57),Z4064⟩,⟨Z769,(R u101 Z1940 101),Z3384,(R (R Z4156 u114 114) u126 126)⟩,⟨Z1051,(R u37 Z2278 37),Z3712,Z1051⟩⟩,⟨⟨Z186,(R u90 Z1432 90),(R u37 Z2712 37),Z3968⟩,⟨Z572,Z1712,(R u64 Z3172 64),Z4089⟩,⟨Z802,Z2056,Z3477,Z802⟩,⟨Z1128,Z2359,Z3780,Z1128⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1514,Z2783,(R Z3990 u106 106)⟩,⟨(R (R Z647 u69 69) u73 73),Z1818,(R u64 Z3269 64),(R Z4115 u106 106)⟩,⟨Z921,Z2192,Z3530,Z921⟩,⟨Z1184,Z2465,Z3833,Z1184⟩⟩,⟨⟨(R u71 Z369 71),Z1581,Z2886,(R Z4014 u124 124)⟩,⟨Z704,(R u37 (R Z1888 u5 5) 37),Z3321,(R (R Z4138 u106 106) u126 126)⟩,⟨Z993,Z2235,Z3652,Z993⟩,⟨Z1225,(R Z2567 u58 58),Z3879,Z1225⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1394,Z2661,Z3949⟩,⟨(R u91 Z538 91),Z1634,(R u57 Z3000 57),Z4069⟩,⟨Z783,(R u37 (R u7 Z1973 7) 37),Z3390,(R Z4160 u126 126)⟩,⟨Z1076,(R u101 Z2317 101),Z3718,Z1076⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1469,(R u101 Z2742 101),Z3973⟩,⟨Z595,(R Z1735 u2 2),(R u64 Z3219 64),(R Z4099 u126 126)⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),Z3501,(R u1 Z823 1)⟩,⟨(R u7 Z1145 7),Z2383,Z3786,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u90 Z1527 90),Z2806,Z3995⟩,⟨Z670,Z1843,(R u64 Z3275 64),Z4124⟩,⟨(R Z943 u27 27),(R (R Z2217 u105 105) u123 123),Z3596,(R Z943 u27 27)⟩,⟨Z1199,(R Z2484 u128 128),Z3859,Z1199⟩⟩,⟨⟨(R u1 Z398 1),(R u91 Z1585 91),Z2895,Z4051⟩,⟨(R u71 Z736 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3327,Z4143⟩,⟨Z1002,Z2239,Z3661,Z1002⟩,⟨Z1229,Z2618,Z3907,Z1229⟩⟩⟩,⟨⟨⟨Z160,Z1414,Z2667,Z3956⟩,⟨Z548,(R Z1655 u128 128),(R u57 Z3013 57),(R Z4073 u114 114)⟩,⟨Z791,(R u101 (R u71 Z1999 71) 101),Z3433,Z4164⟩,⟨Z1098,Z2336,Z3733,Z1098⟩⟩,⟨⟨Z287,(R (R Z1496 u89 89) u125 125),Z2760,(R Z3977 u124 124)⟩,⟨Z599,Z1773,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4106⟩,⟨Z868,Z2126,Z3509,Z868⟩,⟨(R u71 Z1165 71),Z2418,Z3801,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z361 71),(R u90 Z1532 90),Z2834,Z4001⟩,⟨Z678,Z1865,(R u64 Z3279 64),(R Z4129 u126 126)⟩,⟨(R u91 Z961 91),Z2223,Z3616,(R u91 Z961 91)⟩,⟨Z1215,(R u57 Z2490 57),Z3863,Z1215⟩⟩,⟨⟨Z444,(R u91 Z1590 91),(R Z2909 u128 128),(R Z4056 u106 106)⟩,⟨(R u71 Z746 71),(R u37 Z1912 37),Z3337,(R Z4147 u114 114)⟩,⟨Z1021,Z2254,Z3668,Z1021⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z2644 u113 113) u123 123),Z3925,(R u122 (R u90 Z1327 90) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2272159 ok2272159)
