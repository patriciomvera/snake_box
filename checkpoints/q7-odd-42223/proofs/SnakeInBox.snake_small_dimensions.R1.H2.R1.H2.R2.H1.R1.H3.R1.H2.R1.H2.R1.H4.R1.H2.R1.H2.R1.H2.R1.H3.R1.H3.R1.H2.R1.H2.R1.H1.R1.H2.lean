import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s1668723 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100067101294636) (lf 155653) (lf 155653)) (lf 11342749829) (lf 1613893) (lf 811059)) (node (lf 5435957257) (lf 59926403964965) (lf 712787) (lf 3195139)) (node (lf 84628054252200188107210772) (lf 12617810068) (lf 6241869853) (lf 3309873)) (node (lf 10671579287) (lf 106115557073053) (lf 1603340847951675428) (lf 3359083))) (node (node (node (lf 10000343173) (lf 105565599039546) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 15436792007) (lf 1693418338057388088)) (node (lf 10134659219) (lf 8707709974640019669132) (lf 47834326425623) (lf 3326217)) (node (lf 1269787) (lf 105015642742935) (lf 53332690034775) (lf 3506497)) (node (lf 35736342700049) (lf 69823216705567) (lf 7047274569) (lf 3506553))) (node (node (node (lf 92919001325701) (lf 139651399532616) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128485) (lf 876635) (lf 1711434935858593852)) (node (lf 10537345173) (lf 11745452199) (lf 53332287348809) (lf 3227927)) (node (lf 33537319477275) (lf 1531963) (lf 1843297) (lf 3178833)) (node (lf 106113677893777) (lf 140200551866551) (lf 109412288176133265261609002) (lf 85772107743256))) (node (node (lf 95118293049477) (lf 58827831877675) (lf 15906513101) (lf 1056895)) (node (lf 118207768879251) (lf 97318524526761) (lf 123709622395033) (lf 3424547)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 9445746396616225063072) (lf 3211615)) (node (lf 11476983971) (lf 96716463925156082222497824) (lf 69826438324271) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 117659287601196) (lf 1204357) (lf 1204357)) (lf 25841275035683) (lf 630853) (lf 974951)) (node (lf 82209907429036952849055752) (lf 90671650296583557193433100) (lf 5839151123) (lf 3260675)) (node (lf 84122774184073) (lf 31339772796951) (lf 6510321693) (lf 3522871)) (node (lf 14966579351) (lf 35738356244527) (lf 61029808136231) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 1523770) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 44535120437257) (lf 1007707)) (node (lf 1220629) (lf 3288719399) (lf 103367511405016791359471638) (lf 3162383)) (node (lf 10404368998033204142098) (lf 12282282134) (lf 53332690001951) (lf 3227975)) (node (lf 87045020344130017658339344) (lf 96114251522628260181950494) (lf 860201) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582280) (lf 1925339) (lf 69826438225983)) (node (lf 1237015) (lf 16040452263) (lf 6510288969) (lf 3490073)) (node (lf 33537319477269) (lf 94905178124558541550665770) (lf 53332555800609) (lf 3391829)) (node (lf 123705863905425) (lf 140200551833759) (lf 1941613) (lf 102264782405656))) (node (node (lf 253969) (lf 10994736881380318609451) (lf 14832738445) (lf 8658083905)) (node (lf 100615985488019) (lf 97318390276241) (lf 6241869851) (lf 3260711)) (node (lf 2214846487) (lf 4362575917) (lf 6913024035) (lf 3342687)) (node (lf 2751766563) (lf 96718788228421268019740704) (lf 140203773485287) (lf 1277980)))) (node (node (node (node (lf 872488965) (lf 139649520484396) (lf 872488965) (lf 872488965)) (lf 56628540153895) (lf 1630279) (lf 8523800663)) (node (lf 11879456905) (lf 90673421238057828838834188) (lf 5570600981) (lf 3350935)) (node (lf 119307280507017) (lf 34638307581975) (lf 6241755165) (lf 3195197)) (node (lf 35736342749209) (lf 35738356211743) (lf 130857454854342) (lf 3391859))) (node (node (node (lf 40133315338245) (lf 123158187999296) (lf 40133315338245) (lf 40133315338245)) (lf 819750800968704162) (lf 99135754527527676485861384) (lf 8523833403)) (node (lf 1946361877) (lf 4228243499) (lf 122060287959190) (lf 3293455)) (node (lf 102814874558611) (lf 4362543159) (lf 69825364418591) (lf 3490121)) (node (lf 106113677910173) (lf 140200686117051) (lf 15638249672) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 1884262) (lf 24740957921293) (lf 24740957921293)) (lf 97318121808009) (lf 6241787981) (lf 115457138711704186097745982)) (node (lf 47832447000599) (lf 35737416622125) (lf 5973286937) (lf 3391773)) (node (lf 85837127537679366701088780) (lf 105015911211163) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 8265006124671624741008) (lf 1581121) (lf 893005) (lf 123155503644696))) (node (node (lf 1433745) (lf 129204227498147) (lf 53331750395921) (lf 8657838145)) (node (lf 819742003801809042) (lf 864788446912512144) (lf 14967087323) (lf 3522857)) (node (lf 4228112411) (lf 12953559227) (lf 6644342821) (lf 3490145)) (node (lf 2751766533) (lf 141300197744829) (lf 1007735) (lf 102265856147496)))) (node (node (node (node (lf 2483134469) (lf 117659958689846) (lf 2483134469) (lf 2483134469)) (lf 10847144907794660253730) (lf 179227241136199) (lf 7986667575)) (node (lf 1204243) (lf 97318390243469) (lf 1531272257321074708) (lf 3547567)) (node (lf 972865490711134356) (lf 93696104730989123407855638) (lf 123709890863261) (lf 3350935)) (node (lf 35736342732825) (lf 34638576148527) (lf 1908841) (lf 3408249))) (node (node (node (lf 9740205143287027277828) (lf 117661166649416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 57727112241189) (lf 7969930299079227113608) (lf 7315628093)) (node (lf 86321931657363) (lf 11879702699) (lf 6510288983) (lf 3178773)) (node (lf 981871590655615122) (lf 35737953443865) (lf 140202833862871) (lf 3260747)) (node (lf 123708011454623) (lf 140200686117039) (lf 7315742763) (lf 3383707))) (node (node (lf 9887797121270329483268) (lf 1044931881915957384) (lf 5167947789) (lf 140754602934462)) (node (lf 10256777031044749778962) (lf 35737416605713) (lf 5973286937) (lf 3178785)) (node (lf 121506572230805) (lf 103366643761306) (lf 8302034753247350751392) (lf 3359067)) (node (lf 3422904355) (lf 35738356228145) (lf 15906717868) (lf 94568469331996))) (node (node (lf 2214731789) (lf 1053937981860438178) (lf 1513262256791060496) (lf 17249059008)) (node (lf 18143619768341) (lf 3959840803) (lf 6510321755) (lf 3440941)) (node (lf 6375858207) (lf 12685107357) (lf 1603340847951921220) (lf 3424613)) (node (lf 11342749859) (lf 1153027620231151776) (lf 1007715) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (lf 11611185285) (lf 5167980613) (lf 679987)) (node (lf 3288604689) (lf 26941055082509) (lf 745555) (lf 3219847)) (node (lf 84628054252196339615170568) (lf 1499191) (lf 6241869853) (lf 3359031)) (node (lf 12819095707) (lf 12684992669) (lf 1892455) (lf 3391851))) (node (node (node (lf 11074084997) (lf 117660227125306) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 1646665) (lf 1693423835615526968)) (node (lf 10403094675) (lf 8707709976289488437388) (lf 52232641372183) (lf 3178765)) (node (lf 32437539397651) (lf 104465886920854) (lf 69825498701915) (lf 3522881)) (node (lf 53328528744465) (lf 69823216672815) (lf 7047274537) (lf 3539321))) (node (node (node (lf 110511187370117) (lf 123159664394326) (lf 110511187370117) (lf 110511187370117)) (lf 57727649128457) (lf 181426532859980) (lf 1711438234393477180)) (node (lf 10268876933) (lf 12819226795) (lf 6510288983) (lf 3277079)) (node (lf 51129505521691) (lf 34638710399003) (lf 53332690051153) (lf 3211601)) (node (lf 123705863938193) (lf 140200551866543) (lf 15906726059) (lf 92369177608216))) (node (node (lf 112711552966797) (lf 32438747488291) (lf 14832738501) (lf 8658083937)) (node (lf 100615985504407) (lf 106114751783085) (lf 123159866687688) (lf 3309861)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 843875) (lf 3244383)) (node (lf 93469629776035) (lf 96718788228421268288241712) (lf 69826438291503) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 5167947781) (lf 974935)) (node (lf 10805715085) (lf 90673421238059478307651620) (lf 5973368901) (lf 3285391)) (node (lf 119307280507029) (lf 34638441930775) (lf 6510321741) (lf 3359035)) (node (lf 14966841503) (lf 35738356244511) (lf 108203214782563847118798886) (lf 3342703))) (node (node (node (lf 1122313) (lf 139650460008506) (lf 1122313) (lf 1122313)) (lf 100617059360931) (lf 99135754527527676485877828) (lf 1007675)) (node (lf 1677893651) (lf 4228259887) (lf 103367511432038939215052822) (lf 3211535)) (node (lf 10404369013426501148690) (lf 104465886920854) (lf 69825498701855) (lf 3293511)) (node (lf 87046200935750735069642768) (lf 106115691405495) (lf 7047028777) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 126458870415456) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678565896) (lf 15705260236) (lf 115457138711704186634747998)) (node (lf 30238247673875) (lf 16040583343) (lf 794713) (lf 3522841)) (node (lf 51131384602653) (lf 94905178124558541550665754) (lf 106390194929471084095537232) (lf 3424597)) (node (lf 123708011454617) (lf 9371810785588751483038) (lf 893035) (lf 105563317338136))) (node (node (lf 385041) (lf 10994736881380318601250) (lf 15906480269) (lf 70927023611969)) (node (lf 118208171532435) (lf 106114751766673) (lf 6376087579) (lf 3326247)) (node (lf 4228128799) (lf 4362575901) (lf 7181459491) (lf 3375457)) (node (lf 3020202019) (lf 96718788228420168508112928) (lf 140203773452463) (lf 139648446742556)))) (node (node (node (node (lf 1409359877) (lf 102266795671606) (lf 1409359877) (lf 1409359877)) (lf 56628540137507) (lf 56630687899719) (lf 8523800631)) (node (lf 11879587985) (lf 90673421238059478307602444) (lf 6241689621) (lf 3416479)) (node (lf 88520954912905) (lf 65424633159703) (lf 761885) (lf 3211583)) (node (lf 53328528793625) (lf 69823350956087) (lf 130857454854310) (lf 3424627))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 1035923583082487970) (lf 119310502125765) (lf 8255135803)) (node (lf 1677893637) (lf 7449468971) (lf 118761685827734) (lf 3326223)) (node (lf 120407060603027) (lf 31339772715033) (lf 12913153249393756520478) (lf 3162443)) (node (lf 123705863954589) (lf 106115691372719) (lf 15638249640) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 139653412798566) (lf 42333143965709) (lf 42333143965709)) (lf 792726454291169416) (lf 7315529805) (lf 115457138711701987074490430)) (node (lf 47832446984211) (lf 35737416622121) (lf 729113) (lf 3440925)) (node (lf 85837127663781805736280084) (lf 104466222637226) (lf 106390194929469984315408416) (lf 3408215)) (node (lf 1335331) (lf 35738356260921) (lf 892973) (lf 126454038577176))) (node (node (lf 1433759) (lf 129205167038635) (lf 53331750363153) (lf 8657838145)) (node (lf 963857191877664914) (lf 3959873587) (lf 14832853147) (lf 3195179)) (node (lf 6375596059) (lf 106115557187757) (lf 7315726405) (lf 3514795)) (node (lf 3020201989) (lf 141300197744817) (lf 974947) (lf 105564391079976)))) (node (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 10847144912193109426215) (lf 127008023060679) (lf 1693423836555182168)) (node (lf 1543675923) (lf 130303739076749) (lf 1531274456344330260) (lf 3383707)) (node (lf 972861642219094152) (lf 93696104703966975552176150) (lf 123160135155916) (lf 3375425)) (node (lf 53328528777241) (lf 34638576148511) (lf 860263) (lf 3424633))) (node (node (node (lf 9740205152083120300036) (lf 123158724870216) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26940786663433) (lf 8560262138234951729288) (lf 1711438235333132380)) (node (lf 10268876947) (lf 11879702695) (lf 5973401673) (lf 3195157)) (node (lf 981886983952629915) (lf 4362543145) (lf 140202833862815) (lf 3293515)) (node (lf 88521223381137) (lf 140200686117023) (lf 7449960547) (lf 3408255))) (node (node (lf 86321394720901) (lf 1044931881915941000) (lf 7315628109) (lf 1153061708313116862)) (node (lf 10256777044239291965458) (lf 35737416572945) (lf 123709622509769) (lf 3326241)) (node (lf 6936696433977169445004) (lf 1548349) (lf 9445746397716005191840) (lf 3391835)) (node (lf 87650737709102135901454371) (lf 35738356228129) (lf 15906472108) (lf 100066027552796))) (node (node (lf 5435957261) (lf 1417261) (lf 123709085556881) (lf 17248813248)) (node (lf 18143619768329) (lf 3959840787) (lf 6510321755) (lf 3457325)) (node (lf 10805829787) (lf 103916399599773) (lf 1603340847951921188) (lf 3457381)) (node (lf 11611185315) (lf 9445602264933595480224) (lf 1007699) (lf 126455112319016))))) (node (node (node (node (node (lf 286739) (lf 105564659515436) (lf 286739) (lf 286739)) (lf 774711505958748292) (lf 598085) (lf 13651140118577370775602)) (node (lf 5436088337) (lf 59926672416805) (lf 679955) (lf 3227907)) (node (lf 84628054252200188107210760) (lf 34638441930803) (lf 6510321741) (lf 3408183)) (node (lf 14966579355) (lf 1564735) (lf 61029942616135) (lf 3211631))) (node (node (node (lf 10000375941) (lf 123157785346106) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 44535120453701) (lf 1040507)) (node (lf 10403111059) (lf 1433647) (lf 103367511432038939215151174) (lf 3195149)) (node (lf 50031738724379) (lf 12752183462) (lf 53332690034719) (lf 3547567)) (node (lf 53330676293657) (lf 69823216672799) (lf 57731273269289) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678582308) (lf 1794253) (lf 2089087)) (node (lf 10537312389) (lf 16040452267) (lf 5973401673) (lf 3408153)) (node (lf 51129237069837) (lf 33539064487979) (lf 53332690051105) (lf 3342673)) (node (lf 123708011454621) (lf 140200551866527) (lf 16040943787) (lf 94568200896536))) (node (node (lf 918820095555379332) (lf 10994520702001000833058) (lf 15906480325) (lf 8658083905)) (node (lf 118208171548823) (lf 106114751783081) (lf 123159866572952) (lf 3211559)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 876643) (lf 3277151)) (node (lf 1351717) (lf 96718788228421268288241696) (lf 1648378493627318318) (lf 123155772080156)))) (node (node (node (node (lf 10872832132) (lf 126455380754476) (lf 10872832132) (lf 10872832132)) (lf 56627600613411) (lf 565253) (lf 974903)) (node (lf 11879456909) (lf 90673421184014633310388236) (lf 6241804357) (lf 3293443)) (node (lf 88520954929289) (lf 31339772698647) (lf 6510321693) (lf 3391803)) (node (lf 1318945) (lf 69823350956091) (lf 108203214755541699262988326) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 109964048269376) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298467) (lf 99135754527523827993837576) (lf 8523833451)) (node (lf 1946329107) (lf 7449485359) (lf 122060287959238) (lf 3244303)) (node (lf 87421711769747) (lf 104465886920854) (lf 69825364451415) (lf 3342663)) (node (lf 87046201075363972919820304) (lf 106115691405487) (lf 7047028777) (lf 3416479))) (node (node (node (lf 900803498022609028) (lf 1835104) (lf 900803498022609028) (lf 900803498022609028)) (lf 97318121824421) (lf 1679437) (lf 115457138711704186634747966)) (node (lf 47830433718291) (lf 1450033) (lf 6510288921) (lf 3195163)) (node (lf 51131384569877) (lf 94905178115550791936065562) (lf 106390194929471084095537184) (lf 3473749)) (node (lf 123708011454609) (lf 9371810785588483047582) (lf 7315742765) (lf 109961363914776))) (node (node (lf 148437157003280) (lf 102816082665643) (lf 1712209) (lf 1056865)) (node (lf 118209782145171) (lf 106114751733905) (lf 6107586587) (lf 3408169)) (node (lf 6375612447) (lf 4094009373) (lf 7047241797) (lf 3408225)) (node (lf 24741763391493) (lf 106115691421873) (lf 131407344877742) (lf 94569274638376)))) (node (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 179226167279687) (lf 7986798679)) (node (lf 14027202705) (lf 130304007577771) (lf 1531274456747098180) (lf 3449251)) (node (lf 119307817394325) (lf 93694038668630720082395158) (lf 6241755165) (lf 3277119)) (node (lf 53330676293663) (lf 69823350956079) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 1572928) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981531652258) (lf 128107668906183) (lf 8255283293)) (node (lf 1946329093) (lf 7449468967) (lf 122060220711062) (lf 3490065)) (node (lf 120409073885339) (lf 3825655849) (lf 12913288357932669026334) (lf 3195211)) (node (lf 106113677910169) (lf 106115691372703) (lf 1925227) (lf 3539325))) (node (node (node (lf 24740957888517) (lf 2080894) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881915957412) (lf 6241755205) (lf 140754603065566)) (node (lf 47832447049751) (lf 35737416605737) (lf 6510288969) (lf 3473693)) (node (lf 85837127663781805736230924) (lf 104466222637210) (lf 141302345490653) (lf 3424599)) (node (lf 2617548835) (lf 35738356260913) (lf 7315497005) (lf 1245208))) (node (node (lf 11678236816) (lf 102816082649251) (lf 1513262256791060552) (lf 141304358772929)) (node (lf 963870386419851410) (lf 3691405347) (lf 14967070875) (lf 3309867)) (node (lf 4228112407) (lf 106115557187741) (lf 7046996005) (lf 3375461)) (node (lf 10773096719422698307588) (lf 869299194305052832) (lf 974931) (lf 109962437656616)))) (node (node (node (node (lf 4630683653) (lf 1490998) (lf 4630683653) (lf 4630683653)) (lf 10847144912193109418018) (lf 14362935495) (lf 1693423836555182136)) (node (lf 1812127763) (lf 6936768500368374268044) (lf 1531274456746983444) (lf 3178761)) (node (lf 972865490711134344) (lf 93696104730989123407757334) (lf 121510666272924) (lf 3408193)) (node (lf 53328528777233) (lf 69823216705591) (lf 7047274569) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 57727649128487) (lf 8560262142083443769480) (lf 1711438235333132348)) (node (lf 10537312403) (lf 12819243183) (lf 729175) (lf 3277077)) (node (lf 981886983952621714) (lf 4362543129) (lf 1144037465621479582) (lf 3342667)) (node (lf 106113677893785) (lf 105015911309487) (lf 7449960491) (lf 3441023))) (node (node (lf 95117487743109) (lf 1400875) (lf 100344827939109294114897932) (lf 140203706269886)) (node (lf 87421443301523) (lf 11215841098488869093392) (lf 123709622509721) (lf 3359011)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 9445746397716005126304) (lf 3440987)) (node (lf 11208532131) (lf 35738356162593) (lf 1957999) (lf 102265050841116))) (node (node (lf 2214731785) (lf 26941055131661) (lf 123709085524113) (lf 3162371)) (node (lf 48930482233367) (lf 12684927125) (lf 53332555816989) (lf 3522861)) (node (lf 10805829783) (lf 12953559213) (lf 1603338648525766692) (lf 3359079)) (node (lf 11611218085) (lf 1153027620231053472) (lf 1007667) (lf 1376296))))) (node (node (node (node (node (lf 141839281831940) (lf 109962706092076) (lf 141839281831940) (lf 141839281831940)) (lf 1368103) (lf 4899512325) (lf 1040503)) (node (lf 5436219409) (lf 59926672416781) (lf 6107619411) (lf 3252619)) (node (lf 84628054252200188107194376) (lf 31339772796967) (lf 794717) (lf 3473719)) (node (lf 12819095703) (lf 35738356244535) (lf 61029808365639) (lf 3285391))) (node (node (node (lf 11074183301) (lf 126456320278586) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 57729796874309) (lf 1007723)) (node (lf 84672462880915) (lf 3288719403) (lf 103367511432038939215151126) (lf 3326221)) (node (lf 10404224882845128286226) (lf 12752183446) (lf 69825498701911) (lf 3211591)) (node (lf 53330676293649) (lf 96114251527134608856825886) (lf 860233) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 1753174) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826474012186542088) (lf 1925325) (lf 69827243663423)) (node (lf 702645114753925252) (lf 12819226791) (lf 5973401625) (lf 3424537)) (node (lf 51131384569883) (lf 33539064487963) (lf 53332689952801) (lf 3375445)) (node (lf 106113677861009) (lf 140200551833775) (lf 130857723322538) (lf 100065759117336))) (node (node (lf 918828891648401540) (lf 10994736874783114616866) (lf 15906611405) (lf 8658083937)) (node (lf 118209782161559) (lf 106114751766697) (lf 6376104027) (lf 3227943)) (node (lf 2214846491) (lf 35738221912093) (lf 811043) (lf 3318163)) (node (lf 24741763391523) (lf 96718788228421268288176160) (lf 1648386740300070958) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 1409068) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 13691822212) (lf 8523800679)) (node (lf 10805715081) (lf 90673421238059478307651596) (lf 6241804309) (lf 3326211)) (node (lf 119307817394327) (lf 34638307680279) (lf 761933) (lf 3522875)) (node (lf 18144022470681) (lf 35738356211759) (lf 108203214782563297027211302) (lf 3359091))) (node (node (node (lf 22541129293829) (lf 117660629778496) (lf 22541129293829) (lf 22541129293829)) (lf 127005875364007) (lf 99135754527527676485877768) (lf 8523833435)) (node (lf 15944596496389) (lf 3154468903) (lf 999917878962077846) (lf 3260687)) (node (lf 102815008792731) (lf 35737953558569) (lf 69825364451359) (lf 3457353)) (node (lf 88521357631641) (lf 106115691405471) (lf 128108608430249) (lf 3441021))) (node (node (node (lf 900812294115631236) (lf 139653010145376) (lf 900812294115631236) (lf 900812294115631236)) (lf 97318121824393) (lf 5436448837) (lf 115457138711704186634616894)) (node (lf 30238650343447) (lf 26941189365801) (lf 729161) (lf 3326235)) (node (lf 85835946946058649289785356) (lf 94905178124557991190806554) (lf 106390194929471084095471648) (lf 3490133)) (node (lf 8265006124671624773776) (lf 9371806279240076607646) (lf 7315742765) (lf 117657945423896))) (node (node (lf 1302673) (lf 102815948431523) (lf 53331750395977) (lf 1056833)) (node (lf 118209782210711) (lf 797232803100295312) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 2080595991) (lf 11658630518499585654812) (lf 7315677253) (lf 3440993)) (node (lf 3020234789) (lf 106115691421857) (lf 139654017663150) (lf 100066832859176)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 10846928735012546469922) (lf 179227241021511) (lf 7986798647)) (node (lf 7674638256168252833928) (lf 130303739125925) (lf 1531274456747098132) (lf 3482023)) (node (lf 720660063086346376) (lf 93696104730989123407855654) (lf 123709890977949) (lf 3326271)) (node (lf 18143888220177) (lf 69823350956063) (lf 130857387475110) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 139650862661696) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 119310502125705) (lf 8255283261)) (node (lf 10182728842672787832836) (lf 7449600047) (lf 1777753) (lf 3358995)) (node (lf 120409073901723) (lf 3825655833) (lf 12913288357382577635358) (lf 3244363)) (node (lf 123705863954585) (lf 140200686117047) (lf 7449976939) (lf 3359103))) (node (node (lf 9887797112474236461060) (lf 1044928033423917192) (lf 7315497029) (lf 140754603065534)) (node (lf 10256632915856673923090) (lf 26941055115281) (lf 6510288921) (lf 3522845)) (node (lf 86322065875085) (lf 855787295844155546) (lf 141302345474265) (lf 3490135)) (node (lf 2886000675) (lf 35738356260897) (lf 15906717900) (lf 92369446043676))) (node (node (lf 1187857) (lf 129205167022243) (lf 1513254010118275088) (lf 17249059040)) (node (lf 1253401) (lf 3691405331) (lf 1810525) (lf 3391789)) (node (lf 6375596055) (lf 12685107373) (lf 7315431461) (lf 3391845)) (node (lf 95119098552483) (lf 1153027620231151792) (lf 974899) (lf 117659019165736)))) (node (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 96218610196643) (lf 15436677319) (lf 1693423836555051064)) (node (lf 82814444134824463330082835) (lf 8707709976289488486564) (lf 1761367) (lf 3227913)) (node (lf 972865490711117960) (lf 93696104730988573316399126) (lf 1826911) (lf 3440961)) (node (lf 53330676293661) (lf 69823216705583) (lf 7047274537) (lf 3473785))) (node (node (node (lf 92918464454789) (lf 1638472) (lf 92918464454789) (lf 92918464454789)) (lf 26940786647049) (lf 8560262142083443753096) (lf 1711438235333001276)) (node (lf 86321931657349) (lf 16040468655) (lf 5973401625) (lf 3211543)) (node (lf 1286173) (lf 3825541145) (lf 1144036915530088606) (lf 3457357)) (node (lf 123705863938201) (lf 105015911309471) (lf 7181459499) (lf 3506559))) (node (node (lf 95118293082253) (lf 32438613270563) (lf 14027432133) (lf 2105473)) (node (lf 100615582834835) (lf 11215908654132681342992) (lf 119311441666201) (lf 3391779)) (node (lf 8117414157133615939732) (lf 4362575931) (lf 9445746397715736690848) (lf 3490139)) (node (lf 11476967587) (lf 35738222010401) (lf 69826438324327) (lf 105563585773596))) (node (node (lf 3288473609) (lf 59926672416811) (lf 114912656949392) (lf 3187075)) (node (lf 84626873552489231146975240) (lf 1351829) (lf 761947) (lf 3211569)) (node (lf 12819112095) (lf 12953559197) (lf 1603340847549022244) (lf 3408231)) (node (lf 95119098552453) (lf 1153027620096835744) (lf 811091) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153242bc59b10a1 0xc6227ec4fd0a42 0x14a41c884a70c06 0x2ec00640d581aa) (w 0x7e4100800c90b3 0x20f411487f490b7 0x1d242ec59b0b52 0x1e620d9c1c30366)) (q (w 0x217e3d581c38f5a 0x18f2430c63d0c3a 0x112428e48638c56 0x1a143ca873690cb) (w 0x1024433c0070886 0x21ae3d6874890d3 0x1dea391c6990e45 0x1a1c342486d8f1a))) (q (q (w 0x1e9c3554685800e 0x1a1e003806d0d02 0x1e6c437c79d0e3d 0x21ce31083e510e3) (w 0x816004800b0409 0x21ce265867310e5 0x1c6c381c7b90e05 0x1df63dc877c90eb)) (q (w 0x1c0c3cb47758eea 0x21e63d687aa90ef 0xf9431f887b8e3a 0x21fe3d6871c90fb) (w 0x21f2440c87b07c9 0x100424c487d834a 0x6e40e680749107 0x221e0f08234910b)))) (q (q (q (w 0x1d2444c50d0a99 0x1aca445c1b5038e 0x1cb4348c06d0d22 0x223602f82a28d67) (w 0x1d2447c78f0c09 0x144c31f48918392 0x1e3c3dc87a89127 0x1b123c7c6050c7e)) (q (w 0x19b430f48958f5a 0x146428b844a912f 0x226e108858a9133 0x1ef43aac79d0ea9) (w 0x165244fc4a7113b 0x147c32548a18452 0x60405280f09147 0x229e3be8796914b))) (q (q (w 0xfa2454c79d0f35 0x1ee43db48ab8672 0x14240cf854c915b 0x1c22458c7e1115f) (w 0x1eb43b647098d32 0x22d62a687ab1167 0xfaa3b8c7730ee1 0x1e9c39a48b790f6)) (q (w 0x1b422186ab1173 0x22f60c281389177 0x1ba245fc8ad0ed5 0x35c10b86c30f0e) (w 0x110a374c0030002 0x1a4000812b04c2 0x9aa130c7350d9a 0x1fe2220c441024a))))) (q (q (q (q (w 0xa4a460c7f30396 0x1b5434b86fb0baa 0x4c008851502aa 0xd8403f807d002a) (w 0x1bcc220812b04c2 0x435f86830d9a 0x986034806b0006 0xd8627081cb0239)) (q (w 0x1a543a584810935 0x472220c1550da6 0x23063fc88c109c2 0x1be4461c79d0ef1) (w 0x1f428984408df3 0x36400880170026 0x1a4016800104c2 0x166c339861c84c3))) (q (q (w 0x9861b682608883 0x552462c59904ad 0x1c7434986d10a26 0x21fe43f86d0918f) (w 0x1bca464c86b0f31 0x1e6431048cb8f4e 0x4743bb84b70d26 0x1d42b181b50afa)) (q (w 0x16bc172880d119b 0x233e12b82530b32 0x234634a86d302a9 0x234e42d80bb014d) (w 0x20c2467c805119e 0x12dc265811d036e 0x1ddc34987990c42 0x20cc03a85630afa)))) (q (q (q (w 0x16642d782e705c2 0x233c0fe825704a6 0x99c46586e4919f 0xc2b185650432) (w 0xb9c0fe825291ab 0x233c416880711af 0x1a0c35f80d8919f 0x99424d86f30902)) (q (w 0x1d341f0835d028e 0x1dec34986970e3a 0x5c00180010eee 0xc4403f807d0026) (w 0xb401786e9061a 0x51e130806900d6 0x2314132c1fd101d 0xac46781470afa))) (q (q (w 0xc403b8015002e 0xc4c10381210192 0x1a401686e9061a 0x1ac017826111aa) (w 0x203c1738834828f 0xb40a387d484c3 0x231601787fc828f 0x7ec0f14147828e)) (q (w 0x1d40da811691ab 0x232431048d98176 0x154c459874891b7 0x1be637c828c9167) (w 0x1602466c8cd10a1 0xb9446646f98df2 0x95c2cc85af106a 0x236400648cd84a6)))))) (q (q (q (q (q (w 0x7e412c883505ca 0x16642e986f891b3 0x1f5441f88cd11b2 0x1bde3d686f68df3) (w 0xd9c1f082890e3a 0x235c3e543678df2 0x1b321f0c8cf0f8a 0x1f2e35f86f98f4e)) (q (w 0x233628484cb0939 0x16bc2be85630fa5 0xd9c1f048cf8b32 0xc44189830d028e) (w 0x81c034806b0dd2 0x1f403f80c90242 0x1dc0168031005e 0xac0088017002a))) (q (q (w 0x234c12b43e1801e 0x21340db811c91a7 0x1e643108441096e 0xb843bb80750d26) (w 0x7f42b182530afa 0x16642d7880f10a2 0x5c015883f11a6 0x81c064803100ee)) (q (w 0xbc374830d0626 0x54034806b005a 0x3c1b383e10faa 0x5400b80110056) (w 0x1fc03e803100ee 0xc4410381210192 0xbc374830d0626 0x51c034806b005a)))) (q (q (q (w 0x1bec3c686d4828f 0x120424c430d82aa 0x22ca1b3c4bd0627 0x233428484cb0ce6) (w 0x10ec22f840e87c3 0x51c462440f887a 0x1db43368552828f 0x234221ec7490d26)) (q (w 0xa4a220c74b0a12 0xdb42e98513061a 0x117e270884c861b 0xbfc05346e9823a) (w 0xec41aa48c590b6 0x132c46d88cc91a3 0x23663d6877691a7 0x5400980110619))) (q (q (w 0x10f246dc07f00fa 0x202c26588cd0a12 0xb9403a443d86c2 0x237e0e1877691bb) (w 0xac46d843d1009 0x20403e8013002e 0x236e018883f0192 0x23863d8878d0df5)) (q (w 0x233236bc6990dad 0xecc19144418882 0x23960bf807491c7 0x1dcc3d948e7857a) (w 0x23ae110832291d3 0x89447148ed801a 0xb9c0fe825a91c7 0x1dec3c6874c91df))))) (q (q (q (q (w 0x23ce1d7807491e3 0x1d23e5c7cb01b1 0x6d405d800d043e 0x23d646b811d0236) (w 0xa7414f846b00c9 0xfd41db867680cb 0x8d4180811507fe 0x7842d7836111ea)) (q (w 0x7f41be80650582 0x4fc47788d705ce 0x8d63b68552822b 0x2162235c3b70cad) (w 0xdf4032830103c2 0x19617388d703fa 0x23be2b1859b0af9 0x1dc015800f00c9))) (q (q (w 0x94a032c8db027e 0x88419448db843e 0x196032883491eb 0x23de14988e10c79) (w 0x19601680650fa9 0x163247cc62b0c7d 0x166c2b188ef0eea 0xf8440d884b0c1a)) (q (w 0x103c11082230822 0x6dc03a440f801a 0x3412b821f081e 0x47408d80bb10b6) (w 0x1bde37b8798881f 0x18943bac5d30c79 0x23f61f0884c91f7 0x103e20788ff89c2)))) (q (q (q (w 0x12ca480c87107d5 0x3c20749038836 0x5400980170056 0x324040807d00ee) (w 0x186a0a3c065028e 0x20fa207c6930f32 0x20720a3c031028e 0xae40f149058662)) (q (w 0x216c03a821f04a6 0x1dc0078907801a 0x23f40db811b0176 0x4c03e808100ca) (w 0x324015811d002e 0x242634b879e91fb 0x23f2485c77b0c3a 0x1f4009801711fe))) (q (q (w 0x241a47ec0650102 0x47408d81b70176 0x1e64337861a91ff 0x120424c87490d26) (w 0x12dc26e88390c16 0x23f41f0883b11fe 0x4c00b802b001e 0x20403e803100ee)) (q (w 0x51c2cc80650192 0x51e43f83ea80cb 0x138426f83131085 0x231c1f5487f896e) (w 0x23f61148256918f 0x196032802d0fa9 0x231a483c3c9064d 0x1943fe48c786d6))))))) (q (q (q (q (q (q (w 0xb0c03a4065805e 0x13840df811c921b 0x2446137829e921f 0xc9a489c22500e9) (w 0x141c2a949158756 0xee41dd8074922f 0x13b4274849a8773 0x1afc34186cd0252)) (q (w 0x5c000836701b2 0x19401680690026 0x12f43e581269233 0x41f4861f070e) (w 0x1a4c38e87990c1a 0xb403489190e92 0x1f2e032807f00fa 0x246e3ef83610fc9))) (q (q (w 0x13ae27584e90a9d 0x18342a7c4c30c3d 0x1a0c35f80d701b2 0x427581290d9a) (w 0x23164628300923b 0xc9a11ac5070469 0xfa43ed891f870a 0xac48e891b0f96)) (q (w 0x1fc03e802d00d2 0xc43f080c90102 0x1e643b6871d00ca 0x248648c87490d26) (w 0x248e337866d1235 0x23ac11082bd04a5 0x6dc42d800d00ea 0x138408d811d0176)))) (q (q (q (w 0x1b3409484eb0fca 0x35c3ed86bf0d06 0x2496064800f0002 0xcc448d84cb122d) (w 0x1db44918921124a 0x1f8448c87490d26 0x324032802d00d2 0x1dc018807d0102)) (q (w 0x182c42149178056 0x1db43cc891d0c3e 0x1a448c87490d26 0x194040807d005a) (w 0x137c25b8117037e 0xac48b80c10236 0x19bc418491d8192 0xe141f349218cda))) (q (q (w 0xd6c491c71d0646 0x206c4628693044a 0x246419880750e92 0x248448e81af1062) (w 0x30408b81bd037e 0x1dc03e807f122e 0x231606481210056 0x1db434987491231)) (q (w 0x1a0c366812909d6 0x1a4c11a44eb8d7e 0x231411ac9190e92 0x6fc490811b096e) (w 0x245c0608117037a 0x324015807d0102 0x231411a883a918b 0x6f40df84b71242))))) (q (q (q (q (w 0x245c06081170236 0x20403e80310056 0xd0c09342358192 0x1a0c1f583e90d9a) (w 0x35c34986bf0e3a 0x448c87cb0e92 0x1fc03e802d00d2 0x88c3e9412780ca)) (q (w 0x3446788ef04ae 0x2f4053434390b6 0x1d3434b877b0686 0x1943e080151232) (w 0x32409080310f9a 0x8d4007802b002e 0x16e41354235805a 0x1fe2135c2890526))) (q (q (w 0xcc448780d709d6 0x1f40348001024e 0x1f0c03287d70102 0x8d401887f5005a) (w 0x49e015802f0192 0x3043f981bd022d 0xa2433781268513 0x19411a87d70f86)) (q (w 0x324017802d0056 0x49e0a3814e80cb 0x51e34d87b70c9d 0x1d211ac3c1064d) (w 0x5fc486428985c2 0xd0e1aa83590527 0x3417081f711b5 0xd0c0bd80a300ea)))) (q (q (q (w 0xd0a170c11d0236 0x894191417b82f6 0x1a6e293864e89d7 0xd62366c3ad11e5) (w 0x22cc24e474d84de 0x187a3bdc4cb0a0e 0xf1403a47b78996 0x16fc1a747cb8786)) (q (w 0x207c29c84b08b7f 0x6dc03a84eb1032 0x241c42748b3823a 0xe3445981cf1036) (w 0x49c1f38331070a 0x1a4c38e811d07a2 0x204a459c14f0da2 0x22cc198838511da))) (q (q (w 0xd9c337812707ce 0x1a4c34a871d0e96 0x53c1f086d10da6 0x187a459c11b0176) (w 0x22cc3f448c59202 0x20041bb82e09167 0x46c05d800d11d6 0xcc41c286f304d6)) (q (w 0x1afc09383e70d06 0x1bec1b380d90cde 0x1a5434b871d0e96 0x1b4436986d50d26) (w 0x440018001029e 0x1a400a8013002e 0x1f4016807700d6 0xac064806500fe)))))) (q (q (q (q (q (w 0x2312001c341001e 0x1fa2093c60d0662 0x5c00888b30006 0x1fc03e80770026) (w 0xac06480650102 0xb843ee4003801e 0xdac1b4835f0fb2 0x1dc007800306b6)) (q (w 0x21fa001c02b0192 0x1b4c34a874b07c2 0x19cc3bd426b829e 0x9ac341c7e505c3) (w 0x1f400980170022 0xc27080650102 0x9ac1b5868284d7 0x4c00b800309c2))) (q (q (w 0x13aa001c08100fa 0xcc41f3881b070a 0x182c34988c50e3a 0x12dc43f88430e92) (w 0x1d2424c426b89be 0x231438e85f50d26 0x1dec13544eb87d6 0x243c0d7866f00ea)) (q (w 0x9ae060811b022e 0x1dec341c3691015 0xd6c060830103fa 0x9ac487866f0dab) (w 0x4c00b802b0006 0x20403f807d00ee 0x137447f40038192 0xf841b3883b1072)))) (q (q (q (w 0x53c36986950e96 0xb8441d426b8fc2 0x9ac0608117037e 0x3040df811684d7) (w 0xdac33787e10daa 0xac007800304d6 0x1dc00980170022 0x324040807d0062)) (q (w 0x16bc419400380ca 0x87c3bc825711de 0x1d442d800d0d2a 0x53c0db80bb0da6) (w 0xd8448d811d0236 0x10f20a7c54109c2 0x246c4188115061a 0x9ac22087e884d7))) (q (q (w 0xb86336877a84d7 0x20d20a7c14f04d5 0xdb421e426b86c2 0x9ac48d8831022a) (w 0x45641f814f05c2 0x6f40df82e11061 0xc08a80c1022e 0x5c008802b001e)) (q (w 0xc403b80150026 0x324040807f00fa 0xef41a9400380ca 0x53e1bb8354822b) (w 0xe01680030fa9 0x12d2135c7350885 0x9b408a430d8836 0x4bc1df8354822b))))) (q (q (q (q (w 0x4541b3c07506c3 0x10f62fe863e87c3 0x1b4411586931245 0x3403a81510fde) (w 0x6dc289836b0662 0x4743eb88c70176 0x1384487866f0236 0x1f0c17087f91182)) (q (w 0x32403280030fea 0x5c008802b001e 0xc401680770026 0x20403f807d005e) (w 0x184c1ce83188007 0xb63ce874a8023 0x16b4311402f8f5e 0x19602f83e08063))) (q (q (w 0x5462fb85fd0c9d 0x1942170c6310691 0x10aa220c6530be2 0x129a328c42d0102) (w 0x13d429e46538902 0x1f41f44185830a 0x1e743d7407d80fe 0x1b46312863c8d2b)) (q (w 0x1b5621085af0839 0x15ea379c7a70d01 0x1ccc22146fb8ac6 0xafc03a467f8cfe) (w 0xe4c1f147338126 0x1de607180748e97 0x1dee30386690c3d 0x18f2419c09300e9)))) (q (q (q (w 0x1e1c38a487f90be 0x1b41d488b38d5e 0x71c17683fc9183 0x28c2798138918f) (w 0x236e1d58354919f 0x91a3a8c7b90ea1 0xf8a475c2110b4a 0x17e431e487590ea)) (q (w 0x84418b48ed8af6 0x136431148f38c2e 0x2436073832891ff 0xa82448c1b71121) (w 0x17e42bd490f84e6 0x21bc36349178c82 0x24663b986c890df 0x188c080891b8f42))) (q (q (w 0x23fc48d8102923b 0x4f248dc03709b2 0x18c15149218302 0x110c34587389247) (w 0x1ce60f6824a8d17 0x94a492c2210649 0x1684310410d821a 0x24a60318164924f)) (q (w 0x592495c60910a5 0xdc083492d837a 0x39c193492f89a2 0x24ce202849c9263) (w 0x24ca189c4050625 0x17fc24c49338992 0x142449949358afa 0x24860528920926f)))))))) (q (q (q (q (q (q (q (w 0x24e626681a50201 0x1d2249dc5630af1 0x1ddc49a4895912a 0x1cdc22147778e92) (w 0x207e306881e8e6f 0x126249ec0ed0651 0x17cc2fa857d11e2 0x1ddc34987990c42)) (q (w 0x1dde46484968d27 0x23c630584810c42 0xc92480c9010c45 0x1e94354493f8452) (w 0x250623b806d0e82 0x1bba34bc6970ddd 0x1aac03646ef9212 0x1a6634c86ca8d57))) (q (q (w 0x1b22363c79d0d8d 0x66c2a946c991d2 0xbac17180748d97 0x34430c83189213) (w 0x251610382489287 0x19044a3c02f092d 0x24ee202893a9293 0x1a1a4a5c2070651)) (q (w 0x125a4a6c0cf0196 0x141c24b494f8bf6 0x254e025843a92a3 0x18fa4aac37f0601) (w 0x12d2017c951005e 0x187a21bc4b1086e 0x23920e1c7ab0386 0x23961948327058e)))) (q (q (q (w 0x18fa39ec73d0885 0x256631589578a1a 0x10fa464c8c90929 0x1e5434f443f8096) (w 0x256e06581028d3f 0x9624aec0c90951 0x1a4afc2290096 0x59233ec7a50cfa)) (q (w 0xf8403289618376 0x258602f896080cb 0x258e305866d0c35 0x259631286630c9d) (w 0x9624b3c7af0c75 0x4c40af42598092 0x25ae13781e292d3 0x25b60fb826f0539))) (q (q (w 0x12c24b7c5c504f1 0x25ce06489718a3e 0x18fa4bac85f112d 0x70c31f46958d2a) (w 0x1894330860712ef 0x25ee015824692f3 0x89e11385eb0b25 0x12a24bec4490a35)) (q (w 0x17ec24a497f8902 0x1d244c1c63f1303 0x1e643ce87ad0f5e 0x23a432147498f36) (w 0x15b424a474f8e9e 0x2196223886491d3 0x1e5a4c2c1c30c85 0x39c08e49878ea2))))) (q (q (q (q (w 0x262e23e855e9313 0xf261e383c900e9 0x20f246ec2ed11b9 0x1fea41ec7f50b46) (w 0x20f641e85ad0b42 0x26361da83b300e9 0x24aa451c5dd1145 0x13c4256492b8c0e)) (q (w 0xc94071891289e3 0x103c3d54913864e 0x1eae2408496881f 0x15f24c7c0e10961) (w 0x187a4c8c5ff0922 0x232624084bd1192 0x193a4c9c41b0959 0x17c0ad49958c4a))) (q (q (w 0x20ac2938822932f 0x183440c4999904a 0x12f4421499b8c16 0x119c28d499d8996) (w 0x132c26987d0933f 0x207e303881e8fa3 0x1aba251c4a30b19 0x22cc03646af8f0e)) (q (w 0x189431f48b3874e 0x268e2ff84969343 0x2696038806f079d 0x1b6635487a50db1) (w 0x12920d4c06d0352 0x1b2212c54b084a 0x264424a46d98db2 0x14c429688ba934f)))) (q (q (q (w 0x26ae09c83549353 0x18ea4d6c5a70c41 0x9cc1a949af90be 0x26ce025811e9363) (w 0x12ba490c9210231 0x198442a44af81ce 0x26de0778326936b 0x1a563cd86250d29)) (q (w 0x26543cdc8ad0f2d 0x1cd43d387849373 0xd4a39ac4430bca 0x1ee444749bb84de) (w 0x26f62d68620911f 0xc9a0a3c51f028d 0x70c31d49bf81da 0x239a4e0c6250c0e))) (q (q (w 0x1ee438540938126 0x1c3e392870e8e17 0x239e3cf886d0b01 0x141c26589750c75) (w 0x270e108824692eb 0x1a4e2c5c9053d 0x22e43b046818d02 0x1bcc35f48b98886)) (q (w 0x1abc03646f3800e 0x254e20d89528d5f 0x271e24080d1094d 0x156a2c8c41b0b21) (w 0x18fa4e4c6750a72 0x158c2c549cb929e 0x5660ac88ce939b 0x221a467c2c512dd)))))) (q (q (q (q (q (w 0xf0432e48878582 0x21762d3885c92df 0x1bea008c2f30021 0x130c4b146fb8b36) (w 0x271e25f89c692c7 0x23c248dc33f1235 0x186406a48f1897a 0x1961bd806481ab)) (q (w 0x1a212c4c10849 0x1a2400344c18d1e 0x1e34680068d13 0x1b2346c6ad00d9) (w 0x1ac4036468f8d52 0x22635a808880db 0x76a04fc6b7013d 0x1b840ed46a98dbe))) (q (q (w 0x76e36e81da8d5b 0x1172221c73b0885 0x1d6c277445d8e7e 0x1ad63af84ee8d63) (w 0x13ba35bc75909dd 0x1e0c2e044ef8eba 0x17063c085c08dbb 0x181236fc7910c09)) (q (w 0x1ee404f46058f26 0x76e3dc81da813f 0x170235bc7b90d6d 0x1e3439745c18f72) (w 0x11763c6845c8dc3 0x1d5a397c7730e61 0x1dcc04447318ee6 0x1ad63b986b48113)))) (q (q (q (w 0x1aa2386c7ad0e19 0x1eb435846a98f5a 0x1b763d686dc8d63 0x1ab236fc7ad0dbd) (w 0x1e7430246ad8f3a 0x1bf639286fc8c0b 0x1a3a378c7250de1 0x1e9c352468f8f4a)) (q (w 0x1aee3d386ba8d4b 0x1a02388c7a70e21 0x1e9c13546818f4e 0x1c963ca872884d7) (w 0x1b9a360c7950d81 0x1e1c34446e78f2a 0x1ca63b3872a8d13 0x1b2003c767000d))) (q (q (w 0x1d9c221406d8ece 0x1a8638c86a08887 0x1b3a353c7190d4d 0x1c6436d46cf8e32) (w 0x1bae38c86ea8db7 0x130238bc7190e2d 0x18644e344c18e32 0x1cae2d6891a8e33)) (q (w 0xf8239dc6611381 0x189c39b43e186f6 0x190c31e85030a2a 0x1d409783568a2b) (w 0x159c447473f8d9a 0xb8c175873e8eaf 0xf041a942e386e6 0x4bc1df83568e7f))))) (q (q (q (q (w 0x1d6e116800c8eb3 0x175c151475d9256 0x242407183268ebf 0x1d9e1d5837307ea) (w 0x14cc04186910ed1 0xf8c31f816d09ce 0x1c8c43c899507ca 0x1e5c3d18799115a)) (q (w 0xdec44647698c4a 0xdec02f829c8ee7 0x60405280f48f03 0x1e1e2d487f88f07) (w 0xbba3c6c613062d 0x1acc20c479180de 0x82c0f382468d67 0x1e56203849c8f27))) (q (q (w 0x19623cec20b1299 0x250c38c83850a3e 0x1e76107879c8f4b 0x1e9e03687890bc9) (w 0x1eb606280bd0019 0x27a3dcc485092d 0x41a04fc4850196 0x22ea48dc0350346)) (q (w 0x24d2495c5230a56 0x16324e0c5ab080a 0x8442cf89c78ac6 0x1c9420b49cf8c2e) (w 0x184434d49d18d1a 0x274e15f85ec8d37 0x8ca4eac6310d35 0x7bc2bd49d7858e)))) (q (q (q (w 0x18c41c6869a93b3 0x11dc33f874093b7 0x277e26889c093bb 0xffc1fc83b51211) (w 0x278e1d0864e93c3 0x279624184f9092d 0xc024f3c38507e9 0x15c424c49e98406)) (q (w 0x1a042428571911e 0x223a4f5c1e903e2 0x27b60f485671322 0x27be318852b13c5) (w 0x6b24f6c2f913d9 0x5b432749f18db2 0x5dc4f149f382d6 0x1bcc06d49e38c62))) (q (q (w 0x1ada379c481090a 0x1ade24184f90a46 0x27d624184e7092d 0x27de16d81a107d1) (w 0x18c44f989e30201 0x27e63b0853293c7 0x27ee169838907c5 0x27f60c8838b07c9)) (q (w 0x250c32789f50a65 0x125a4fac631073a 0x27d410e414b8296 0x12624fac6e50ec2) (w 0x127222ac49708aa 0xbe43ab49ff88ae 0x223a3abc73d0982 0x12722dfc70b0b7e))))))) (q (q (q (q (q (q (w 0x1532500c451089e 0x15a42c645258a4a 0x13e627c854c9407 0x922502c0c50019) (w 0xf9200ac245002a 0x41a503c35d033e 0x15ea504c0350342 0xe8c3554a0b83d2)) (q (w 0x3241934a0d874a 0x28463058652941f 0x41a4e4c4db1391 0x1a120cbc035032e) (w 0xedc1924a1385f6 0xe6e1cd8318942b 0x1e5c0f48a1313d5 0x24724f5c79910d6))) (q (q (w 0x181c4f14a138336 0x1e8c34c8797115a 0x92c0ea824893c7 0xcc0f8824a942f) (w 0x286e20a858c9433 0xc6250ec3b707f1 0x9123cec3170f3a 0x1ce250fc1e70416)) (q (w 0x1ce650f86850066 0x220a50fc88d1319 0x159c50548838152 0x206c4e488169417) (w 0x266e306899b103e 0xa664aa829907e9 0x1f624e4c7ad0fc9 0xc9a510c37f06fa)))) (q (q (q (w 0x26dc4844a23876e 0xdc2164a2587ea 0x17c4c68298944f 0x1f941c1880a8533) (w 0x1fa41c1880e9453 0x20441c187ea9457 0xb6c0d083ea945b 0x172c4fe88bb145f)) (q (w 0x18f431f845b09fe 0xcfc315835f13f6 0x1e6443c87a30e46 0x15944f5857a93fb) (w 0x41c019879911b2 0x1a644f886ab0d1a 0xcfc26986230f46 0x17862f0864c93d7))) (q (q (w 0x181c4f589f1873e 0x188c4f18797115a 0x8724f5c4d3067e 0x1a0436e86e50bbe) (w 0x223c17982fb068a 0x159450c8579091a 0x3343ab421d91b2 0x193c01985330902)) (q (w 0x6b41cf891d020e 0x1a643cb88ad1176 0x188c4f186070f46 0x1cf436d84d3067e) (w 0x27d2066c26b0ec2 0xbec242888f0ac6 0x22b43818a190d0a 0x152c0c98536835b))))) (q (q (q (q (w 0x1d0c3b084770aa6 0x23c448d893304d6 0x21ac3d1869913ca 0x188c3d087710f32) (w 0x12521a2c33f09a6 0x6b412445378906 0xd40838083142e 0x6b64f180cd00d6)) (q (w 0x1e8c34c86f10f2e 0x134c311879910d6 0x1cdc1358607067e 0x188c4fe88348db7) (w 0x92236ec33f09a6 0x20c50b821d843a 0x27ac4f88035020e 0x213433a88550c0e))) (q (q (w 0x1a643788797115a 0x134c31187990f46 0x16fa4fac3d1067e 0x48440e82f3073a) (w 0x5940af86070532 0x19d43f4880f10aa 0x27d4054848f109a 0xcfc26986230f2e)) (q (w 0x181c0d6448f86b6 0x19d442a826b0e6e 0x1a643788797109a 0x188c3cc886b0f46) (w 0x6b61e8833f09a6 0x2cc39b8a0b0d09 0x123c0d685bf8156 0xd9428384ff0a1e)))) (q (q (q (w 0x18ac31e863b06c6 0x188c3cc887911b2 0x172c247c33f09a6 0xe7c131834e93eb) (w 0x27bc26088bb0252 0x1cf43678345081a 0x121422b81ad1236 0x127430185f50906)) (q (w 0x1e5c456870b092e 0x1e6443587a30d32 0xd16269833f0c46 0x120c24a856f111d) (w 0xbcc4f686850e6e 0x59414c881d0c1a 0xd3e05487e9101e 0x1fac408829902c9))) (q (q (w 0xd3a4f7c607103e 0xd8c1ad862b0ba2 0xb7a4fec63906ca 0x1e5a50bc06d0e02) (w 0x1e6443588d913fa 0x2ac269833f0c46 0x18e44fa83450166 0xd16315848f06ca)) (q (w 0x27b24fac39d0c99 0x1cf433a84c113de 0x2ac05980a9109a 0x1e6446c8797035a) (w 0x6b619f84d30c46 0x48417c825f0699 0x2ac059815f0982 0x19d442a86db0152)))))) (q (q (q (q (q (w 0x1c2c3f4884d0e7a 0xcfc26986230f2e 0x1fa20d6c1ad07a2 0x13fc2e581ad06fe) (w 0x18fc289850708b6 0x21e436e848f068a 0x18ac26986230f32 0xbcc47941ad867e)) (q (w 0x3be077807484bf 0x21ac20681f11269 0x287c1fa434591b2 0x6b60d687d4869b) (w 0x24bc24c81690de5 0xcfc26984050e56 0x340308164891f 0x6b60d688288de7))) (q (q (w 0x1cae169839507c5 0x22ec0c8839707c9 0x1cdc2b38684925f 0x9141038324926b) (w 0x82413181da93fb 0x12142bb86850413 0x12741a286030bfe 0x822131c86b092e)) (q (w 0x1a1417c81e90ace 0x82613180ab0166 0x41c2bb80830495 0x2152131c035093a) (w 0x286640e82f9943a 0xbe44cd86df05e6 0x41c041821c943f 0x181c4f589f1006a)))) (q (q (q (w 0x15e42468405143e 0x1e5c4568a0b0aca 0xf443cc88d90de2 0x188c3d1869906b6) (w 0xe6a10ec4d3067e 0x28641cdc2f3019e 0xe643ce49eb867e 0x15942bc439985e6)) (q (w 0x236410e849313e3 0xcfc26986230f32 0x18342478a1e843b 0x21ac2f985f50c0e) (w 0x28641cc88ba891f 0x1c0c066833f13d6 0xd1424783d10f2e 0x188c3cc87a30d32))) (q (q (w 0x92a066c33f09a6 0x20c17d84850ae2 0xd439b81070d0a 0x282c1a2848f019a) (w 0x1a6446c86f10f2e 0x188c3cc886b0f46 0x1cd217dc4d3067e 0x16fc17d4399855a)) (q (w 0x141c27f850f043a 0x18f431d835b06ca 0x1e6443c88d90c56 0x87619f84d30c46) (w 0x266a0b3c1670695 0x27bc20c8a1d144e 0xbee510860b0c12 0x277c246899b0ead))))) (q (q (q (q (w 0xcfc00281e90d26 0xd44ad400589a6 0x140668a190d0a 0x1e5c36d873705f2) (w 0x1e8c34c83d111b2 0x188c3cc834510d6 0x13fc51084d3067e 0x17442e5862b0a0e)) (q (w 0x27aa002c21d0ba6 0x1cdc10488bb13c6 0x98c51087970e06 0x17d43d186f10d32) (w 0x1e6443584970906 0x14269833f0c46 0x8742e885cb0ba6 0x18ac1b28892800b))) (q (q (w 0xbec4f68684819b 0x134c13587370e4e 0x124c05480b30156 0x172c315850709fe) (w 0x912104c5d30ba2 0xd3a131c2b5055a 0x1405580b30412 0x174c2e585d11442)) (q (w 0x236443587970c56 0x33410e87a10e5e 0x134c311879910f2 0x160d686dd067e) (w 0xf920d6c0330205 0x15320b3c38b02ce 0x193a104c16902ee 0x143ea421d8f36)))) (q (q (q (w 0xffc17583b8800b 0x1441442f987f2 0xbee2b289d8800b 0x11da1a7c2eb1119) (w 0x141c2a98495089e 0x16a4002448d834a 0x123e2838976800b 0x15c63d7802d0929)) (q (w 0x1272247c4cb091d 0x25e22dfc7af005a 0x49435b46938a26 0x1b6e43c863e8d6f) (w 0x1eaa36ec50710f9 0xce440a4757897e 0x28143ed47ab8666 0x22361be82f890fb))) (q (q (w 0x120c27f85710c7d 0x4a4367873c9337 0x4a61a4834b0b72 0x1b3e2bc85ff0929) (w 0x3324ecc5d313b1 0x16fe05885130b7e 0x12744f284031175 0x149c32544038992)) (q (w 0x1ec431e49df8c22 0x21b64ec85d310da 0x190a4f1c37f0fb9 0xbdc34048b7916e) (w 0x173417d49eb85ea 0xc9c117877885f7 0x27b64c685cd864a 0x2be01980af020d))))))))) (q (q (q (q (q (q (q (q (w 0x1aaa4f7c7250e6d 0x5540b880590d4a 0x78413c405982a6 0x287e09883549433) (w 0x105250cc2c11431 0x332513c6810e4e 0x251e0588513128e 0x28c61c8819507c9)) (q (w 0x2162302c6050f5d 0x225408048598186 0x22ea44ac199092e 0xbb41ff4a3388a6) (w 0x6944554a358382 0x28de43584969157 0x28e630185f50f39 0x15fa51dc23f020d))) (q (q (w 0x18bc45d4a3d8bfe 0x29060a88316947f 0x28fa521c4810949 0x227c2204a3f8c5a) (w 0xc9419483850192 0x291648483f6913f 0x1872523c36907c5 0x14a44604a498662)) (q (w 0x26bc30d4a4b8a4e 0x293e2f985f9149b 0x1db206bc09b01ad 0x9c12b4a37946e) (w 0x22d431f40278042 0x1204283802e916b 0x15e42fc863a805f 0x6c44c68a4494a3)))) (q (q (q (w 0x5f41934a458382 0xb6c0d383ea94a7 0xe3c0d388ba94ab 0x295e1f183eb1462) (w 0x1cda273c4e70e69 0x18fc31e845b09f6 0x296e314863e94b3 0x1a0252ec9eb0635)) (q (w 0x40c52fc0ab0166 0x172c0f4886694c3 0x193c45f854c94c7 0x2996283854c917f) (w 0x29a60d28a67899a 0x3c251cc3331471 0x82c34341898312 0x174c4014687841e))) (q (q (w 0x1d2e332874a94d7 0x29b631385cf0c79 0x162a459c2ab1165 0x29be47982110c02) (w 0x29c630485a30c39 0xfe41fb8a530e65 0x6f41ff4733876e 0x56c234806694a7)) (q (w 0x6c403a406782be 0xaa42c541b18382 0x1b9c3464469855a 0x153e339854e94e7) (w 0x188253ac8df0af5 0x296a377c2450dde 0x135c30f45038a06 0xcae071832a94b7))))) (q (q (q (q (w 0xbb4172898d00ea 0x24d62b2893494ef 0x188253cc20704a5 0x29ee2fb860114ea) (w 0x29f624c85ff0af1 0x29fe31385cb0c79 0x78a540c94f0c75 0x872541c2c3058e)) (q (w 0x181c198877b0726 0x2a1642d88fc843b 0x22d2543c62512ad 0x144c3ab4a898a1a) (w 0x1fe425c87f68eaf 0x464010811c9517 0x2a3611683288043 0x2a3e2c984350b2d))) (q (q (w 0x1a6a079c18101e5 0xe7418f4a918cd6 0xe0c1804a9385e6 0x194c185869a952b) (w 0x18442938751115a 0x28de51b854c952f 0x230c2bf84910f1d 0x193a2bfc63b0f5e)) (q (w 0x184c50686ab0a56 0x2a6e1d583f69533 0x2a761ba81b107e9 0x22d254fc36911f5) (w 0x1d3c24b4aa187b6 0x19723a7c0b10a26 0x23841454aa3919e 0x67c2848a3691c3)))) (q (q (q (w 0x2a960748906946f 0x183c1ca85e30c99 0x163c0eb8216954f 0x172c2ef85c10dce) (w 0x1df431288bb0d1a 0x12b210bc5630c1e 0x163e20d85911146 0xca2079c0a501e5)) (q (w 0x28419345918452 0x8941e383248dcf 0x21ac43c89829147 0xb446186ce9307) (w 0x2522367c6410f5e 0x252624085130162 0x2aa631286630c95 0xc92555c1850969))) (q (q (w 0x1292556c329030e 0x2abe2938a910bf6 0x2ac61bd813102c5 0x154a559c4730aa1) (w 0x12d2239c473034e 0x16744e34ab581da 0xfe417281b0938f 0xfc12d4ab787ee)) (q (w 0xef41924ab985da 0x28d44c64abb844a 0x10d42584abd956e 0xeac1924435896a) (w 0xd361c0834c957f 0xd62560c71f07d1 0x9b41a94ac384e6 0x22562898894958b)))))) (q (q (q (q (q (w 0x32563c1e10465 0x5940af80610262 0x5ea565c37b1593 0x1d7440f417b80de) (w 0x284625e8a108ebb 0xd3a4edc66b13b5 0x184c549434f8702 0x16762ce893a9527)) (q (w 0x1ada04fc2f7013d 0xce450446338c66 0x24ee19c8a2e8d6f 0x153a4cdc6291335) (w 0x19c4534454f8c16 0x28be3068a489413 0x123a4acc36512b1 0x12e4017448f8cda))) (q (q (w 0x25d63368974805f 0x29ba36ec6710db9 0xe045224a498c2e 0x291625c8a968703) (w 0xa62534c611155d 0xccc3ce429986fa 0x1ce619987388f3b 0x123244fc611113d)) (q (w 0x111c2ed448d8ce2 0x113c4a045d98bb2 0x5d42a6854b010a 0x109434d82b70ca6) (w 0xb424a87b30ee2 0x120430885270f5e 0x22b44ef84b90ea2 0x198c312863f0f52)))) (q (q (q (w 0x2ac04f44258a0e 0x176e30588c8813f 0x1232308c0b11129 0x11408b448d899a) (w 0xb6c169894c912b 0x23ac12482f503e2 0x1c2437888f3063a 0x23261088617006e)) (q (w 0x23ca475c1f712d5 0x1b640d5496b82a2 0x78c16183ca8357 0x1872161caad064a) (w 0xe4c40e46d98cde 0xde40df896894df 0x16c0b24a978176 0x2b362e18352955f))) (q (q (w 0x2a02567c13506a9 0x1b3a540c86b10f2 0x1e22568c5d3080a 0x16a45264ad380da) (w 0x80440087ef0ba6 0xd40824ad58406 0xadc3254ad78346 0x1841514ad98c9e)) (q (w 0x2b76283849c95b7 0x29f620284cf14f9 0x293628384cb1499 0x23ea56fc59b0c35) (w 0xec41a94ae190be 0x1ee605587b895c7 0x1d32572c0b30689 0x25f23a6c37b026a))))) (q (q (q (q (w 0xe743c6497d888e 0x2b9e2f8863c8f1b 0x2142574c5ab107d 0x171a575c7fd0b3e) (w 0xf3454182cb0536 0x1f2c1ac818307c2 0x18c02f844b0d9a 0x18e137874d06f6)) (q (w 0xa2214dc6250d35 0x23aa144c96d05d2 0x18c4dd45c78446 0xafc2f7406386f6) (w 0x18042f98316857f 0x120406884a891d7 0x2bbe233816095db 0xa72576c4bf15d9))) (q (q (w 0xb8e1718af183f6 0x2bce031826f06f6 0x2356137822d11a9 0xbc257ac1fb0541) (w 0xbc614e81e30576 0x1e6457bc0a91501 0x132c4be862302ca 0xc5257cc5410a0e)) (q (w 0x92218ac31d0bee 0x3ee1f4831501f6 0x136c429859d1081 0x158428f853f132a) (w 0x304180431d8aba 0x1c8c37880fa8ac3 0x28bc3cb87a30e06 0x1f542d480fb8cde)))) (q (q (q (w 0xe1440e83010182 0x26ec14e82cd0ffa 0xa240f281e3040e 0x9bc0318359025e) (w 0x51c2ae4afb86f6 0x2be4538884d0f2e 0x1894332860702b2 0x19e457588510602)) (q (w 0x2bec39f822d10aa 0x78c3fe85c9070a 0xa241e882f1012a 0x24c2258359025e) (w 0x9bc03181e5053a 0xcec1bd874d1376 0xd6409782890ffa 0x2561bd806304de))) (q (q (w 0x1e7c2bd85f30db1 0x914376869711b2 0xa740f182cd040e 0x25419d85a903f6) (w 0xd6409782890ffa 0x17241bd806304de 0x9bc1718834812b 0x2bd404a837b00c6)) (q (w 0x2561bd826f00c6 0x1f5419d821101f5 0x2bac41a8851103a 0x51e1668385046e) (w 0x119c0acc0c102c9 0x24c0a381fb0542 0x2541bd826f00c6 0x9bc0318af0828f))))))) (q (q (q (q (q (q (w 0x51c4dd42f186f6 0x1ff20a3c37b05e2 0x18c1ab812f0512 0xbc60a3837b04de) (w 0x1ff21abc96d0ff9 0x4bc57746ed828e 0x1bb40fb82890542 0x51c17883570126)) (q (w 0x2541bd826f00c6 0xdec137806305c6 0xc740c683e8828f 0x2134456872311b2) (w 0x29343cb87a30f32 0x215430786250db2 0x20d44da833b10a2 0x172423384610cf2))) (q (q (w 0xa7415082cd0ffa 0x1d345758af303f6 0x1d64144873f012a 0xdec031826f028e) (w 0x51c1c289ba828f 0x5643ea414786f6 0x7de2d487fc82b3 0x562144c1470b8e)) (q (w 0x24c233820701f6 0xa7415081e3059a 0x1ff440e883503f6 0x2541a983850512) (w 0x171c1bd826f00c6 0x18e0a388d515e6 0x7ec18080c10fa9 0x2354579837b0f56)))) (q (q (q (w 0x1fba04ac063028e 0x25407dc7f30662 0x235457985c700c6 0x2aec03a4063828e) (w 0x1b3455b4095955a 0x29c20acc375146a 0xa2619d866f10fe 0x19843c688770c39)) (q (w 0x32c18d42a185e6 0xb6435542e385ee 0x1bea178c26b05a2 0x22ea18ec59b1216) (w 0x22a430f435785b2 0x1014473862088c3 0x12842c645c7899e 0x1bb6179878c8c1f))) (q (q (w 0x2b6a3a6c1fd0601 0x84418a475983fe 0x141c20287488f1b 0x21de2db89a88f57) (w 0xa7a43fc387140d 0xf4c45f48d583fa 0xda443648e787be 0x242e06484aa90db)) (q (w 0x76a118c1e10461 0x3044aa496d8ace 0x12042938a36940f 0x52e0a4814a95b7) (w 0x13a577c1bd07e9 0x1532578c15b003e 0xc6a0a4c14d0292 0x104c252414d8d0e))))) (q (q (q (q (w 0x1c37181f495e7 0x7d6260872c800f 0x1b8e198838707c5 0x154206dc6c101b5) (w 0x412228c54d08a2 0x106c4504af58476 0x13cc09e4af98b5e 0x12b257dc15b02ca)) (q (w 0x74c00641898312 0x81c1c2832295fb 0x2bfe0ba81048647 0x188a235c73308d5) (w 0x136c4c947338f32 0x2c0623b854a9327 0x58c0be808b03a1 0x169c41f41d182be))) (q (q (w 0x2c162f485969607 0x164e2cb86d50b25 0x1d236ac8791341 0xf242e64b07808e) (w 0x12e426488388b9b 0x2c2e28f865a9613 0x244a0e7c071039d 0xf244db4b0d8792)) (q (w 0x6ec03a4b0f80ea 0x146e231851a9623 0x241a53bc22914ed 0x1acc217490781c6) (w 0x1ace0978074885f 0xf1e2f583c70cb9 0xb0a589c131014d 0x32161c22903f2)))) (q (q (q (w 0x2c5e0fd8b158406 0x79412582d51022 0x29c0c28ab49633 0x6ec4724b1b81da) (w 0x8bc1de832c963b 0x37c589436786ce 0x2c860878b1c963f 0x192e56c87350c95)) (q (w 0xca256cc4250fed 0x2274329475b8eb6 0x3244ec52713aa 0x8c02749d58186) (w 0x8e037817f022e 0x23f647e85af09c5 0xf2c037818315e1 0x19f633e86b895e3))) (q (q (w 0x153235cc625091d 0x101c24a4b23832a 0x21ac4d38932964b 0x2bc2593c40511b2) (w 0xca41938117045e 0x20244ed880295e3 0x2ca616a86ee93b7 0x2b405a81e90d09)) (q (w 0x14244358937164e 0x105c22789ee9657 0x176c2a5862d0c5e 0x19cc2938a9114d2) (w 0x1dc43cb88ad0ea2 0x149c5214b2d8f42 0x2ace0ce8ab2965f 0x8a434d83850649)))))) (q (q (q (q (q (w 0x2cce312864c9663 0x138c59985dd151d 0x39c3378797115a 0x2cce19283850652) (w 0xa6c3df87311421 0x1dec19d87f70a4e 0x32433784b71666 0xc941c2832901ce)) (q (w 0x166401c8b189667 0xc0403a859500ee 0x30407b8379077a 0xca406f8aad064a) (w 0xd7c315848e877b 0xef459bc82b166b 0x105c00e872d0d42 0x108c4a884110bb6))) (q (q (w 0x138c240897f0a0e 0x1e643a886f110d6 0xcec30f87970f46 0x12dc59987ff1092) (w 0x39c064866f0b06 0x2a3c27143bd8652 0x1e5c456864d0bba 0x1fe419d86250c3e)) (q (w 0x39c1c283bd109e 0x19bc25b8329064a 0x2c7c01e800c877b 0x30408b837906ce) (w 0x217430d403d9642 0x7c0ae84f70d2a 0xd6c0378183009e 0x45c01e8af10796)))) (q (q (q (w 0x12dc07384df064e 0x8bc3378b210182 0x276a00fc3bd045a 0x1e644568879153e) (w 0x80c404415d8f2e 0x28421b3c00d06d2 0x276e3a8885d8a4e 0x1fdc1b3833b0d71)) (q (w 0x2c7c01e80c913b6 0x8b406083790602 0xd7c19d848e807b 0x259414d89990fee) (w 0x32450849db8c4a 0xe3419389991046 0x22b401e89db070a 0x153201ec66f0ea2))) (q (q (w 0x2b64283852707be 0x1e5c3bd833b0fee 0x12dc00f803d0ed6 0x204201ec3bd0cde) (w 0x3410185a91652 0xde41808b1f03ca 0x2cdc19d80c1096e 0x81c01e87ff0676)) (q (w 0x202a01ec3bd045a 0x2c7c0068203153e 0x2bc606083790602 0x193428782db10ed) (w 0x26841f186d1132a 0x20941af838d13f6 0x22b4391887915e2 0x1dec3cb87a30f32))))) (q (q (q (q (w 0x7c19d86251086 0x8b401e884f0ff2 0x20d425b866f077a 0xb540cf87d8803f) (w 0xd6c1bb83e307ca 0x2a1c3eb403d8676 0xf6334835b007a 0xdac3f08507164d)) (q (w 0xac08b818d07ca 0xef619d85a9048e 0x1fd43eb836b0f55 0xf418081e5077a) (w 0xe14194820710b2 0x1c8c33480e7064e 0x1e6443c87a30de2 0x1fc44ac87d6807b))) (q (q (w 0x1b461ad8300877b 0xcec42c86b90046 0x21e401e83cb077a 0x19a407383270f32) (w 0xf619d87fc8047 0x1b52011c023112e 0xef63cc836b0a26 0x1f9441d833b0062)) (q (w 0x12dc33480230ff2 0x8bc54684df003e 0x21ca011c0e70652 0xcec0cf85ad06d6) (w 0x213c3ff87eb1082 0x137c19383850046 0x2cb2011c01f01ce 0x108c1b587e30a0e)))) (q (q (q (w 0x1b5625b84e30d72 0x1b523fac36b0d71 0xc9c1c285830676 0x1b5414d87f68dab) (w 0x22b43398327070a 0x1b5600f80230f2e 0x1ae41b5885d0fc5 0x255a420c33b104b)) (q (w 0x21043eb862506d6 0x1d4443c86d50192 0x8c00f87970f32 0xcec44b46d58ce6) (w 0xdac5444841896e 0x1894293885d833e 0x21043fb87d710ef 0x8c00f84b70daa))) (q (q (w 0x189c51946d58ce6 0x154c29482db05a6 0x2224462863f0c86 0x1dc427e836b0a1a) (w 0x12dc3cc87a110f2 0x1fac0cf833b0ce6 0x1ffc424833b0a9e 0x8e011801f0daa)) (q (w 0xef2294c36b1125 0xcec3bd884f0cd2 0x8c42787f90fca 0x186a00fc01f096e) (w 0x7c41a40238b52 0x44407388fc803f 0x37c42d82290652 0x7e00f82290652)))))))) (q (q (q (q (q (q (q (w 0xcb41a982c10465 0xef616a83e28223 0xcb619681e106a5 0x1b56098899700e9) (w 0x11442a882db13b9 0x1b0c06b489387d2 0x69c51f86af08aa 0x104c39a40d7832a)) (q (w 0xfa4228889305a6 0x1e843b887a30e46 0x18b431785e301ae 0x1e5c4568a910882) (w 0x1204293879910d6 0x26541eb854c81af 0xf9416d81aa88a3 0x65451f489387c6))) (q (q (w 0x153424a8a91089e 0x21ac3b587bd0a96 0x1d4c3a8875509ee 0x42c2f1865312c2) (w 0xca444f83850192 0xf841198077064a 0x19ac25b8147022a 0x2b1a329c4810a4e)) (q (w 0x227e1a983250582 0x23f619489d7064d 0x255e212850708a1 0x6140c583590795) (w 0x107c1638ac7096a 0x39c26f8329064e 0x2c7c1b38300830b 0x1f8c40480c1028e)))) (q (q (q (w 0xdac1b484511332 0x12dc0c2850706be 0x1e5c456866b003e 0x1ae41ad87a10ee2) (w 0xa6a0a3c33b1082 0xd9e3cb88ad0cd6 0xd9c35c83d714c9 0xcec42087a10ee2)) (q (w 0x51c293866b096e 0xd6c34a861a828f 0x12dc26f8185107a 0x194c3f64367803e) (w 0xdac1b487f10fae 0x1fdc56c835b06be 0x1fec335850706ce 0x51e4268147003e))) (q (q (w 0x20d21b3c14b0a99 0xb545164147828e 0xe1443983e3033e 0x39c0c2832706b6) (w 0xcec31187a30e46 0x20dc4278673096e 0x51c42987ff0b46 0x2c7c58b4185803e)) (q (w 0xda4180882b1022 0xe2228c35b06be 0xc0458c838500fa 0xde458f889f0d3a) (w 0x18a422b882b0cfe 0x18fc321862b0c4e 0x1bc439180f708a2 0x188c3cc88790f46))))) (q (q (q (q (w 0x213c33984b70676 0x1f642987ff0b46 0xfac15582db1495 0xdac4ac888910e6) (w 0x7403e87eb033e 0x141c4a885db0152 0x212427184810846 0x1e8c3918303030a)) (q (w 0x1dc43cc887910d6 0x12dc19d86230f42 0x168c41b884f0ce6 0x7c0a388530ffe) (w 0x45c020800c80fb 0xca45908b1b0442 0x161430d414781ce 0x22b445484a50882))) (q (q (w 0x6163b5876f0ea2 0x187a228c527108d 0x1ffe5088653930e 0x1092408c1af1621) (w 0x6ec08b482b86d6 0x6bc03a4837808a 0x10405f8837022e 0x193c191858c817f)) (q (w 0x1df425285fb0bfe 0x3040a341af8ea2 0x186c2d088b0828f 0x1efc3de87711152) (w 0xc8e33584b712ca 0x67c2848625117d 0x19ac25b83230fce 0x147c25a4323870a)))) (q (q (q (w 0xc9c20f81470646 0x51e03e801f09be 0x2c7408b432389c6 0x22bc3f1483d8182) (w 0x213e33589569083 0x1e843b88797115a 0x12dc41e884110a7 0x20f63d087710cd6)) (q (w 0x21064b283d30849 0x189428388e70849 0x187c25b88470cd6 0x12c33584b7107a) (w 0xc8c03e814708a2 0xc8e3b887a0828f 0xde41c1815d15bd 0x19ac422885b0602))) (q (q (w 0x1ef4420861e82bb 0x28443a887550f2e 0x5743aac5270cd6 0x20f62cd840e82bb) (w 0xd6c31288418c7e 0x216c3f183010a12 0x5743aa88b1908a 0x37c085866b096e)) (q (w 0x7c0a380c901ce 0x6ba00fc83500fa 0x7c426407d915a 0x5fc0e783ca803f) (w 0x51e293884e8217 0x18fa0bfc2e900e9 0x7c42a41af881e 0x73e29184f8803f)))))) (q (q (q (q (q (w 0x1542207c38d1045 0x23c47244f9810e 0x39c047c11b0232 0x23f406f800c909f) (w 0xc04404820303f6 0x51c35c835b06d2 0x1e5c3d088ad0ee2 0x19ac2c1833b0c3e)) (q (w 0x32447e4957909e 0xc043f6875503f6 0x1fdc212835b06d2 0x2674427858312ae) (w 0x103c4ed4755909e 0x1e844568771028e 0x103e4ce866b0f2e 0x1fc43fb835f0849))) (q (q (w 0x19ac207861f0676 0x7c3aa440f933a 0x141c4b888be8eab 0x63433584cb0c4a) (w 0xe141df8b07023a 0xc9c47e841f0456 0x160c07384b30652 0x25c63fa87e292af)) (q (w 0x25c4429c52710a5 0x19ac2d1833b0c3a 0x1fdc41587d6932f 0x255c4ce80c1132e) (w 0x10da415c755003e 0x42c1e5811d0316 0xca4193800d0456 0x107c05d80c10186)))) (q (q (q (w 0x160c00f80e70966 0x42e3aa882b081e 0x10de2b1859f13b1 0x32408c818d14c9) (w 0x1e843a887711422 0x20bc261861b0f2e 0x213c4178527109e 0x199c3f985a3003e)) (q (w 0x268c2c647558216 0x1e5c3cc877d10d6 0x1f7c26585090c36 0x1d4583811d0376) (w 0xc9c103822b077e 0x168c2c1832911fa 0x8ae07380a90fe6 0xb1c1e5818b0961))) (q (q (w 0x107c1158329064e 0x7c07384b30822 0x1d5408586670b06 0x12043bb861a8457) (w 0x2a406087df0a12 0x1d54115882f0986 0x42c3f985a30cce 0x132c3bd410b909a)) (q (w 0x211c26188528457 0x267444b43bf909e 0x7c42783bf0797 0x214c44b43bf8676) (w 0x239a3aac7f70986 0x149c3358ad90a0e 0x130c3aa86250fee 0x7c1df884f0fee))))) (q (q (q (q (w 0x1d56073875a877f 0x21623adc7f50fcd 0x20940648777951a 0x1d541e587970ea2) (w 0x2ec06080c30eb6 0xf2e1df810b0676 0x1f5c3fb8a8b15b5 0x2ec06080c30eaa)) (q (w 0xefc05483cb0ff6 0x213a1dfc66b0216 0x20d21e5c0e70eee 0x2c7408c43bf877e) (w 0x80c0fd800d01be 0x2a7c4058a290602 0x1a4a3aac13f0182 0x1d543f2875b86d6))) (q (q (w 0x26743bd879910f2 0x20c41e586690676 0x42c1df884b0ff2 0x39c259410b803e) (w 0x1d44485807c877f 0x12e625c88ae80fb 0x1f630d807d0f2d 0x22b425385fb1661)) (q (w 0x186a3aac5270ea2 0x1f2191c54d0646 0x46a03ec5a10826 0x275208dc0bb01be) (w 0x28dc3f0477791ea 0x213a3fdc0a90182 0x186a3bbc0e70eee 0x130c335885710a6)))) (q (q (q (w 0x46c3bb884d108e 0x1f8a405c01f0216 0x21ac05480c1126e 0x186c0498799023e) (w 0x2c2441c885b04a6 0x1d543cb861a904b 0x46c3358b09104a 0x166419480c9064a)) (q (w 0x8a41e5841d1142 0x16bc54243cb909a 0x7c08d880b0796 0x57445843cb8216) (w 0x3447a80c90212 0x12c584866b0082 0x23d4064815c8213 0x12e400687fb0fc2))) (q (q (w 0x2c24335818500fa 0x209a03ec4810a4e 0x23d404a80c9113a 0xe1403e800d0442) (w 0x424584866b1226 0x1f602580450082 0x186c21686e10f3d 0x26742cd8413080a)) (q (w 0x212c41d88430cd2 0x107c1df802b00fa 0x7c08583cb0096 0x37c472811880fb) (w 0x11400f807d0176 0x3200fc10b0796 0xca404a80df0586 0x104022801f0452))))))) (q (q (q (q (q (q (w 0x215441a810b0796 0x1f61b48800803f 0x5204acaab014d 0x27ac084c6af05b6) (w 0x14ac06c86bf0d86 0x292417b81510bc6 0x19ac10888f30f1a 0x1e5c456877d0e06)) (q (w 0x204a085c7a30de2 0x42a0aec393071a 0x20ba085c5a30726 0xd6c35c418589be) (w 0x23cc06b84a68587 0x1a6c53481510bf6 0x1e5c3818751115a 0x110206bc66b0a4e))) (q (q (w 0x22b418b8b2f0b12 0x1e5c2fe87030ea2 0x25aa1dfc22b043a 0xefa1e5c703115a) (w 0x19ac29387ef0726 0x1b7c323858a877f 0x98c16d86aa8973 0x1514326826b07d2)) (q (w 0x2c9c2fc85650a0a 0x101446c866b0afa 0x200a323c52b0a46 0x2022370c35f06d2) (w 0x1014403475586d2 0x15f42fc821c8f3f 0x22b4403879f0c8e 0x1e8c37887230f2e)))) (q (q (q (w 0x16a4311879911b2 0x26c24b46478cd6 0x1a044f584850632 0x1e6443587970e06) (w 0x19ac4dc86228f3f 0xa4279851a8ff7 0x13ce030816502b6 0x150c1f4823f164d)) (q (w 0x1014215842d0a8e 0xe400983448a37 0x69c107868d0d3e 0xfa4377824b032a) (w 0x10342be45478b52 0xc6430089eb1017 0x1aac04c86c101b2 0x7ec295800d0d1a))) (q (q (w 0xb5440487fb0406 0x7942a382db05a6 0x1e5c38185a90cd6 0x23643d186f10e46) (w 0x1e9a3fdc22b0f32 0x1e9e10e84410c5a 0x200a409c35f1051 0x1414135480386be)) (q (w 0x18b43178b2d0e4e 0x22b4597869b082e 0x19ac11587970ea2 0x13e604184f88a0b) (w 0x1afc36181090d01 0xbdc0bb85e301b2 0xf2c3c68a4905ea 0x1c0c1c9821111e6))))) (q (q (q (q (w 0xef451441098efa 0x7942be417786b6 0x1e3447584a2877b 0x1c0c10885a30796) (w 0x10244d444a38efa 0xb6c169864d0b6e 0x9142fe8a7b0afa 0x1c0c1c9831711d6)) (q (w 0x1e8c3788797115a 0x19a430f879911b2 0x1c0c1c9831702a2 0x19a430f8797115a) (w 0x209616a8a468bc7 0x1e7c360800101b1 0x11cc10486ab0d1a 0x1a2435e80b68003))) (q (q (w 0x12540f481f1090a 0x10144358b271266 0x1e843b880008413 0x7d60fa84168003) (w 0x8262d685070411 0x8ac3cc813f102e 0x104428d89948d13 0x22b43cc80e1012a)) (q (w 0x1cbc3d187230f2e 0x34060822b0f42 0x2094323820303f6 0x8ac2d487a30e46) (w 0x256060830103ca 0x172c2e8852304d5 0x259416d82d31532 0x2542a38625149a)))) (q (q (q (w 0x1e6407b830103ca 0x1bc43918797115a 0x3042d4822b0f46 0x26542a28694812b) (w 0x16a404a835b10e6 0x8ac3cb88ad0d12 0x25625b84e301ee 0x35e11580d70a09)) (q (w 0x103c1bc87fb0601 0x12dc07b80d71032 0x25426f84230182 0x149c312821c812b) (w 0x103e0708b1281af 0x256333801f0129 0x141c0ef8ad50019 0xc0450f83530c4a))) (q (q (w 0xe4c0ae80c106f2 0x12dc00f8095070a 0x8243cc40958cce 0x20ba104c13f0c3e) (w 0x82441684df0536 0x187c3cb88ad01ee 0x82633384b7012a 0x174c00682031009)) (q (w 0xd4c312897503be 0x3041618301143e 0x8241c2839d1042 0x25600f8095102a) (w 0x137c3fb83bf0a09 0x1fbc1c984b70846 0x103c0318b148413 0x3043f887ed0602)))))) (q (q (q (w 0x1ae41ad835f06d2 0x2543f9820909c6 0xcd440a4095803e 0x25407d82098676) (w 0x18e424a4095803e 0x270413189910ed2 0x127c2d684050b8e 0x1e8c37884e31076)) (q (w 0x19343cc88d910d6 0x187c3cb88ad0c4a 0x2a3a07dc669096e 0x128c2f1884b040e) (w 0x3ec3c384df1086 0x3040bb830103ca 0x1c8c312864d0bba 0x187c3cb87a3115a))) (w 0xe4c09f84b70cd2 0x7c40d87f9065e 0x4ac0951062 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18932523559950096819438442495454221951591891843310244864393239),(1,12645524643845),(2,8117405149934025441321),(3,1623493642814782324740),(8,11437553315291949621270),(10,89464347826477860678582277),(15,9371954901326381654134),(16,972865490711134341),(17,1693423836555051049),(19,1044928033423794309),(22,3449173),(23,4722915975356337324052),(24,13872528052565297266729),(30,11274821689),(44,3166831054731319291781066349023288816226664452),(49,102815948365981),(50,66497819985342022083092628),(51,465517444485211665817465389188),(54,222654191878160),(62,819749694543994934),(68,129660245848911147956273160),(71,972878135094853780),(73,12819243169),(74,5152286702056434158554753159651446),(79,1860016884418813971),(87,693273020434064477219677478917),(95,6420228132309881241733),(102,208915799695389),(106,6937351636592926365221033232228383),(107,38690312137560404022272055),(109,14647102133782165250066),(119,968374536876777616),(121,117658147291287),(132,4605506799089232125968845371788759454051541016),(133,62642445422428791989782485847169638424),(134,53198971810228306418278551),(136,569509848984524666801094934678),(138,846779546565206189),(141,972878135094829192),(147,38688873147392071290978336),(148,3501383072076922298810711849723603158101622802),(163,945892580172161090200781119553),(164,871548476862227118709805391893),(165,12544182331973774352413),(166,421969742230852648525610293257810217140228),(167,104466155413658),(168,14093889002891697963059),(172,1153027620029669533),(174,837769594772398143),(179,53175488824961706233567976411357397023),(189,103366643687583),(191,797232803167412382),(194,8006792257078431498304),(196,65289927250954462520598674),(203,693273020434064475570141560849),(212,19344510362924130330935312),(213,29015916919841163728584720),(214,693273020434064473370916978693),(215,38690127764704055530291260),(216,106114550341789),(217,123706736386205),(225,1715941834691903544),(231,106390195064580722116984864),(232,4543804502870635766708869174321300),(237,124825206662251983023669283),(250,3763460089244863840260),(251,1376361),(258,94569275629715),(260,105565330546729),(267,562167573737134468536343981598356747304976),(270,38690312250153693308526647),(275,1148545463831879849),(277,1693423285389762616),(280,819750801170038951),(282,140200283398294),(300,8560194570494699421841),(303,93695551328668561455898665),(304,97318120980524),(305,89464606297072073175277604),(306,11342749740),(309,216061149134924),(324,4501491999374098006057),(329,105014837387408),(332,58337423083947542378086541),(333,14093889002891899494462),(336,38387748672772672349200422),(351,139654017663153),(368,94905362591999278646181930),(369,93696104703966974746763283),(376,32039854976030249945767966),(380,9445881489759759868064),(381,1603340298195673129),(390,1040453574143320214),(393,1531272257656659988),(394,11437260579666835849238),(398,4722897967006215503908),(401,316948317206095650113492549664),(405,855784545655709849),(406,7010609527556194721942),(417,846779545088639120),(418,15385052980216275828741),(422,584366035965796955240942272669),(423,8707732492637753811089),(427,262470491963639807555798409246),(432,846779546565075101),(435,58492928150743509952296923256563671069),(448,9445602261084298027165),(460,4095654622005155168305),(461,93696104717478324525588505),(476,140200686117008),(478,1603372184033312836),(483,1148544913472151727),(484,140200551833744),(485,8376952117345392167856703013314601),(496,842273747243344016),(513,6896281737849742100112727674617872),(519,7932942211147357126803),(530,69825498636348),(535,446467747433240150984536774167649778270216),(538,1049460773398061206),(539,195719982325801),(542,1711438233319473203),(543,70125667467947571225632921),(544,14093889002892771967038),(545,222658218901580),(552,117656267792479),(554,1531272257321148436),(558,128452353245149422426816524),(559,119310501748832),(560,1896085819786723384),(564,108203214755541699262816303),(565,1153061705292939447),(569,871548476862218111511356252177),(582,7140250081265449933130270410743824),(583,549504032235290680),(593,68623991745297986443059652560536657961),(599,8191327264457341984921),(604,567650473553094936991126564805704426078246),(608,224852409729028),(627,33551602663468981058895918),(629,2596366327268465321618675811483668),(631,126941712488478997090025498),(632,995415928669397190),(633,4543725268964838428998696873033861),(636,106390194929471083826782225),(638,871548476862213607912668135453),(641,1711438233252364317),(642,21103888009987858091820003421753688120),(650,14611532744612358094877),(658,871548476862218113161630056479),(660,1711438235332780061),(667,1531274456948473924),(679,1693406792044257336),(688,103365100150937),(696,1715922041469288516),(703,21270122678716793354708176994547564565),(711,63475342889751368195805265466991001718),(712,127005875314838),(713,1071983719269867686),(718,195720318345289),(735,4722762837024208822297),(736,124826092376219787239112746),(739,4353918047334714245156),(742,1148544910854660240),(748,1941676),(749,576511335677329464),(752,945824880326280696911654010927),(770,14056968488198980911154),(775,7261394823392441142178132672167959),(776,26599393590314694261022742),(793,15237582615369187024925),(805,63473233261632646914864927428114595916),(808,99135754527523827993837585),(809,1544805048851824696),(830,152284642295812),(831,213862125879372),(832,216056316706820),(833,1008900880973963325),(834,218255339962372),(835,16624242828372074685399044),(837,220459195646028),(838,217706389553168),(839,213858098855952),(840,224853215133712),(841,572005535214665757),(843,3481897),(844,3547417),(845,115457138711704185225273406),(847,3252489),(848,3350793),(850,3219725),(851,3350797),(852,126034132481866612198375459),(853,215507366297616),(854,127243058301481241373081635),(855,220455168622608),(856,126035018123768025208995866),(857,842268798367260816),(858,129661795582611912733114394),(859,84628054292737532555853841),(860,572022030372143160),(861,3219733),(864,3252503),(867,3449113),(868,3121433),(869,871548476862218111511825719321),(870,106115691405456),(871,36876222463391055779233852),(872,11007066173),(874,3813556047655863219273580453986451),(875,3547421),(876,1693418338057199672),(877,1878071421545709628),(878,36875816459364554148085785),(879,15385134061506068627506),(880,102266124640317),(881,96718788228420168709496880),(883,104465886781587),(884,7416311777694325997664),(885,3350823),(886,11437553315291949621286),(887,292185284589538910177780351012),(888,3547433),(889,544750443182392329141432254610),(891,3088685),(892,3219739),(893,195720318345252),(894,3547437),(897,3383607),(900,3547447),(901,3383611),(902,3416379),(903,3547451),(904,3219773),(907,3350847),(908,1540282755446136857),(913,3547457),(914,3252551),(916,3318087),(917,792320315454636805756142608425),(919,3514697),(920,3514711),(921,1873567820710346808),(922,4095654622005155168302),(923,217710416576588),(924,8052849504587070771455789512204306),(925,572016532478689336),(926,224307486343244),(927,1148521271623344298),(932,13909421542912746356796),(933,96718751334932021089067056),(934,103365704229012),(935,38689611120749906065858585),(936,3383639),(938,963864884029169725),(939,1531271704008138772),(940,71333560125763489614766213),(941,572005535550210077),(942,1144006124372000887),(943,70729687565811378797445260),(947,7121285486199130292377),(948,513167079540865964087161666006090957389870),(952,3514721),(953,71333523232275341860118673),(954,1711438235332739117),(955,7969961814379067547794),(956,824254399589310608),(957,1693423284785782840),(958,3383655),(960,56523776100114064710279313),(961,117659959255191),(966,93695551328666912121233430),(967,316949526648428601305979125810),(968,797232803100295327),(969,732891937394538162075562434568),(970,12544200349671623917573),(973,3137913),(974,6287839149721668752245907385352196),(978,6937351684653888907418214047563801),(979,4259616578594776012151053542645018336222756880),(981,13909421545661525467196),(982,10872922261),(987,1693423836555124792),(988,1531274456746631187),(997,140200551866512),(1000,15033630809),(1018,4686004472808932311069),(1023,38689980082656278368157718),(1025,837764093053476908),(1029,1603338648525504517),(1032,95668317429913),(1033,12482781245),(1039,17047142519),(1049,97318457319582),(1051,6235706646178032681105),(1054,1715941834692026456),(1056,38690127764703505774477372),(1063,972895729294188692),(1067,1884265),(1068,10872889493),(1069,11342749842),(1070,38690127670122965528748061),(1071,3121529),(1072,38690127764706255358623800),(1073,1711438234393215035),(1074,15772393628),(1075,3911115109376611991556),(1076,3911115105528321294340),(1077,3416405),(1078,38690127701650360399929385),(1079,2629913),(1080,3088705),(1082,93998705134288352645152816),(1083,38690312137560404022272029),(1084,3416445),(1085,3121473),(1086,6715344507893325414428),(1087,792320314347832160783813763101),(1088,115154906977544363202510880),(1089,1531332185201246290),(1090,123708011561121),(1091,126456052408487),(1092,106390194929471083826642973),(1093,106114550341785),(1094,1153061705292816544),(1095,15237560108916392214578),(1096,123706736386201),(1097,3568293472288817682704936829769882106421542936),(1098,6235720156976914792593),(1099,1693418337587626040),(1100,128657961754781),(1101,886400735498763035597200613417),(1103,8486358061202238005416),(1105,140200014897321),(1106,100065961246871),(1107,3088743),(1108,3449209),(1109,792320314347832162432544219161),(1110,3383679),(1113,38083524784860919475978256),(1114,316949525873647335812071129120),(1115,316945294448680621889336770592),(1116,192971404951628),(1117,3911115109377417396240),(1118,1004422574141300882),(1119,21270224100671354205007912149505785888),(1120,38083487868852574695440400),(1121,3449189),(1122,316948316615655705872597123104),(1123,9445602264932320223377),(1124,71946574897495064781994934812620955673),(1125,3219755),(1126,1531277204183556116),(1127,131403183644834),(1128,1148524020469555354),(1129,35667149038285443249184788),(1130,8707709976289488486569),(1131,869289847181066376),(1132,3416421),(1133,869298094726373530),(1134,106114751733918),(1135,3088741),(1136,115154169085255719095451684),(1137,869295345141883030),(1138,100616119697552),(1140,12544258902515369312338),(1141,11437427216151650689062),(1142,114861087521690385708974116),(1143,195719982514212),(1144,468424944620339220),(1145,93695551328666912121307177),(1146,100616656674966),(1147,316949526279322558854208978956),(1148,1711438233319473211),(1149,1711438235668283437),(1151,13872528061361390288921),(1152,316944085375287054670485651488),(1153,1040450275608436886),(1154,12214345785),(1155,140200014766233),(1156,106114751766686),(1158,118209782268057),(1159,71335294173757310690951308),(1160,71333560175304735051776163),(1161,855784545856987280),(1162,106115422937238),(1163,114861087431616193333002276),(1164,3514649),(1165,693275741697817789794676277265),(1166,316944085375246506878595940372),(1167,12282150975),(1168,65894427000194634572046484),(1169,71334187369106840803901597),(1170,104465886945443),(1171,13872483024816367542328),(1172,66498484090646673965162644),(1173,38387305919409498479771664),(1174,66498041368780108373065868),(1175,3568293477440407814494713791123722182326427664),(1176,118210252169369),(1178,445905846233350148),(1180,84628386334139105665007636),(1181,96718788228420167501291537),(1182,118209782268051),(1183,127006345191593),(1184,2988714853098133372944),(1185,93694961032856553415655449),(1186,89466672332408328712167432),(1187,4722762844720790216729),(1188,36876222391330711082868761),(1189,12282150951),(1190,16624427273292065200537604),(1191,1531291499445813268),(1192,1531277205526167572),(1193,574474001664461016664517189785),(1194,106113879220372),(1196,1711438233655009309),(1197,693273020434127523765565939720),(1198,103368729025234195102449734),(1199,70126220838734688173760665),(1200,66497856833785376866992273),(1201,206715166138455),(1203,1891582220427952220),(1204,66497856896837421186056339),(1206,15237235807957752774691),(1207,1148548761762881719),(1208,529885489607112201004980379704),(1209,118761684983831),(1210,549504032973791288),(1211,38690127764697458191859768),(1212,572007736117002296),(1213,89465565527763905669283876),(1214,15772418269),(1215,12618104419557713690646),(1216,1531291499445813316),(1217,15385161068809510486076),(1218,38689980145708872241741880),(1219,3088727),(1220,7969961814378463568008),(1221,77379554490087314501664913),(1222,106115691372688),(1223,999917878961709203),(1224,1603338647518871573),(1225,1040455223880638665),(1226,14093889002893308837950),(1229,576510785988624444),(1231,130307162087642),(1232,1711438235668545596),(1234,1144019321196298385),(1235,881516070503195146088406614037),(1236,38387305910397901178519568),(1237,65893467778524844538429586),(1238,1693418336983523384),(1239,1697927436451020892),(1240,1058450378654703789),(1241,7969898756287098986644),(1242,2080897),(1243,118210252169375),(1245,855787295844180131),(1246,13872483016569023561769),(1247,118210252169363),(1249,732891939128536614101445804040),(1250,6936768500368374268013),(1251,13208400238161817026598),(1252,1008895386972848156),(1253,114860497225871229836558356),(1254,13208400242012188368934),(1255,1612345296145539113),(1256,3763460089245669244944),(1257,131407344877745),(1258,89070710726802),(1260,1603338648525578281),(1262,3911115112128210075664),(1263,115457138711704186097770583),(1264,9445602263833748283552),(1265,869298644414054428),(1266,1531277205727543316),(1267,869298093987987519),(1268,103365704056965),(1269,216057726263300),(1270,1040437629076840592),(1271,179777265418316),(1272,1603340848153296964),(1273,115457138711704186634117151),(1274,945824880326280696911855312951),(1275,792320313167227027617246027793),(1276,14462679751585358856222),(1278,732917933985353553754569646116),(1279,12544276913065319571476),(1280,1531272257254039572),(1281,108203214755541697383677987),(1282,89070979162258),(1283,106113879220377),(1284,1585320401457127449),(1285,1603340847951454243),(1286,1765480877145907216),(1287,12752183319),(1288,188022797295638),(1289,2596405950115283178191681279410196),(1290,140200686051494),(1291,2361403943108284235792),(1292,128654404575399),(1293,7261909810680061145035885890830374),(1294,9445881489759759949984),(1295,855787295844049043),(1296,106115556016156),(1297,140200686051478),(1298,64986884103286065603125408),(1299,3173164278886158188548),(1301,12683935772),(1303,1693423835615338551),(1304,792320314347832161333569576991),(1306,9445602263832808628369),(1308,767547911855336759653988171780),(1309,5679292583396151385825572422885396),(1310,1603340846542389284),(1312,63476924662657902754673299475803856934),(1313,12618104422856315822150),(1314,1022577162761974262409185402935),(1315,96718788228421268019740717),(1318,4722915986902619062369),(1319,4722852928810650402904),(1320,114861087521690385709236292),(1321,9445602263833278390425),(1322,792320314347832161333569462289),(1323,435582699456909397445419526332692031791152),(1324,119697676243872137182191676),(1325,13872528069059582296089),(1326,973114566983012863045458378756),(1327,216056316764181),(1328,973105498932561097358330478600),(1329,32946549340728026881736708),(1331,12987084341976450203673),(1333,102266125000762),(1334,1711438234326106157),(1335,100064081485887),(1336,1693423835548155945),(1337,162181052350480),(1338,1697916440126701604),(1339,8523265057399088947353),(1340,792726454156722215),(1341,3984965142664779816996),(1342,13135613063735114539028),(1343,208915800088636),(1344,15385161077605872107540),(1345,105015105847459),(1347,14020102026597061066781),(1349,1008923975550181416),(1353,11437553315291882373142),(1354,95118762942612),(1355,8302025727902194278547),(1357,9445602263834016800944),(1358,7121298999197237100701),(1359,1711438235668324397),(1360,21270122626719080242974613713300455481),(1361,9408839381174296338594),(1362,140200014766227),(1363,115457138711704185627746351),(1364,14093884494345342296158),(1366,12282282143),(1367,66497856775238581375606917),(1368,66497819940297229112336524),(1369,871548476862227118710610698257),(1370,999917328065290387),(1371,9445602264933595422877),(1372,8560158537849054044293),(1373,102816619552937),(1374,9445602263833748250781),(1375,106115422937254),(1376,126941933718786997387395104),(1377,1058449279075852442),(1378,855787295844196525),(1380,544750443698950703900913803412),(1381,66497819940299978696794260),(1382,1067482317055295675),(1383,986392784616775837),(1384,36876074835393070544420909),(1385,201763470950416),(1387,693275741697817789794676293649),(1390,1531277205526052884),(1392,1697927436786171949),(1393,1148524020469555370),(1394,15385052980216275869701),(1395,1711438235131805756),(1396,13422633001),(1397,15436415081),(1398,12618104419006816903193),(1399,7121298999746992775321),(1401,846786653983331405525146026057),(1402,5679292583396151385826671934513174),(1403,15385255664194236940376),(1404,1040449724912951465),(1405,465521675725584822268471689356),(1406,9798975523),(1407,693273020692386448246155976712),(1408,58492847021105095345615227467155963920),(1409,1638505),(1410,1148547113099509926),(1411,905319193217540233),(1413,1153061708312854623),(1414,1148518521636069520),(1415,1148536114761810064),(1417,842259452048605331),(1418,95118830092434),(1419,11611185298),(1425,871548476862227120910640881695),(1426,12544200349672228331525),(1427,126034354054492170345848868),(1429,1032561982488963566090311770141),(1431,103367843581523604913446982),(1434,531478086706225208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1668723,get4 s1668723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1668723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fda07dc5f914e9 0x193206bc7ef01ae 0x1fd43f441779302 0x22044d042c38412) (w 0x25400f82c2877f 0xefe1b583be8587 0x146e33588771031 0xe4c3358331077d)) (q (w 0x1f5c0cf85090fde 0xb0e04a801f0586 0x234a2a3c687062d 0x1cda2f1c0b5080e) (w 0x154c23786399656 0x151a323c5ad0a12 0x6740a58603090a 0x20b42d685e30c8e))) (q (q (w 0x148c29585b709be 0xa6c4ca864d105e 0x21ac3cb88ad0e06 0x187c3d087710f32) (w 0x18944ba86b9096e 0x5242db84028a8f 0x100e2848aa91566 0x16b420185230c71)) (q (w 0x100e2e885cb10d6 0x20bc293814911e1 0x100c2d4882d09be 0x25d42a383a50746) (w 0x22b43b886250d72 0x187c3cb87990f42 0x205425b86670412 0x1fcc3ef8509003e)))) (q (q (q (w 0x1d6a0a4c0950586 0xcbc04a87e5096e 0x20c43fc801f1036 0xad43d340958292) (w 0xb0e05c840e8293 0x29c2201c01f1039 0x180c592410b8216 0x4355831913d6)) (q (w 0x1dc43cc886b08e6 0x63cb87030f42 0xfa416d823b085d 0x82c00085450a86) (w 0x1cbc3d18723041e 0xe4c4ca40018f42 0x103e1158797115a 0x418a80c90961))) (q (q (w 0xe4c3cb8703093e 0xe2000c52b0a3e 0x83c34e8249002a 0x1cd433f839900d6) (w 0x25d42e8864d0b96 0xe4c2d480010c4a 0x22b424f810b0996 0x8ac3d186f10f2e)) (q (w 0x25407b840f0a46 0x7c10484030cce 0x1ae0f8880a8003 0x103a000c0010ff9) (w 0x199c00f820908a2 0x35a04ac0010806 0x7c00080951516 0x7ec48840018cce))))) (q (q (q (q (w 0x1b438082dc812b 0x15f2085c08701af 0x8444e64403926a 0x60008834881f) (w 0x22fc3dd83df0db5 0xf7e312866b132a 0x19ac1ef83d31541 0x2b0c22543df8c4a)) (q (w 0x30408c442f8262 0x11ce06189e888a3 0x362291c1830271 0x1a422a1c481090a) (w 0x179439a878b08e2 0x154415a858908e3 0xc5c06a84a50882 0x1c0c3a888ad0ee2))) (q (q (w 0x17f42fd862d0c5e 0x153c10e87970f42 0x149c19883930cd6 0xdac1f245458986) (w 0x25cc3c64547833e 0xd621e5c7030796 0x263a291c3530a46 0x121c358454f8a3e)) (q (w 0x1bc408445e39176 0x29c43cb87a30946 0x19a419783930b46 0x6000884c8213) (w 0x5da197cb150601 0x1abc05b82b5003a 0x36435f86c30d76 0xad4357409b8136)))) (q (q (q (w 0x17ec2a1864d0d86 0xc5a04dc09b092e 0x2cbc22081510b12 0x1c0c1c985270a0a) (w 0x8ac3cb88ad0ea2 0xfa4043855282a3 0x104c0a44177834e 0x3545978441034e)) (q (w 0x1d44293854502a2 0x1dec3cb88ad0e06 0x42a06ac3930996 0x42e1f48553055a) (w 0xc620a4c52b1645 0x290204dc3170136 0x1c0c1c9852701aa 0x132c3bd8797115a))) (q (q (w 0x132c2d38b2681ab 0x169c26f88168457 0x174c2128a4d1032 0xc040fe880106d2) (w 0x20543ed86250182 0xb0c00642b58cce 0x7e435c83691006 0x30418083310402)) (q (w 0xcc41b4848e83f3 0x7e60fc87d90c4a 0xc04161c0c10fd1 0x7f42b0444183fa) (w 0x7e622081f88a0b 0x2024220c3690d71 0x25c22a1c33102a2 0x150c19881510a0a)))))) (q (q (q (q (q (w 0x199c0fc84e30846 0x6120a8c2b5096e 0x169c3d4882d148a 0x174c52689750c76) (w 0x30418081fd100a 0x5443ef86250a0e 0xc020a8c667056a 0x169c30d41858152)) (q (w 0x2a1c40b87af1152 0x205428d836b09be 0x1d6a15ac4b70cce 0x20d425b85058662) (w 0xf7a0a8c151056a 0x109435c88190a9e 0x7f442d880106d2 0x132c28380c10602))) (q (q (w 0x109c21f8816856b 0x11b4054849d0802 0x186c2a983010b32 0xb4454877110b6) (w 0x147c3d787b3131e 0xdac42e851b150e 0x132c15a87db033e 0x199c40a86250a0e)) (q (w 0x20220fcc1f9056b 0x1ae4180836903fa 0xcc406a89710182 0x35615a866703f2) (w 0xad406a84cb0a09 0x60c1e640d582a2 0x9bc4dd83591506 0x7c06a883482a3)))) (q (q (q (w 0x28f424a40018002 0x125206ac8c3005a 0x180c4f58951003a 0x5dc156809b0d56) (w 0x1ed439187030e96 0x18943d488ad0c9a 0x5243d7802d0726 0x141c4d087b30ee2)) (q (w 0x3543d7409b8cd6 0x1094198809a83f3 0x3dc40e850506b6 0x400f88350996) (w 0x1c9c20b4001909a 0x442a401f92fe 0x26e1788a568003 0x26a15ac0c11529))) (q (q (w 0xf544fe409b9462 0x42c32642f1870a 0xf36242888e8217 0xefa213c033020d) (w 0x29b41ab43bf8a26 0xec350874486af 0x204500842908ee 0x133424e8553020e)) (q (w 0x24ac3a28b00887f 0x18b42f045058d22 0x1d0c3a0826b0d1e 0x114c06a451b88ee) (w 0x10a428d4543889e 0x146e4f5879c8853 0x41c24e8a010851 0x22b443586c7099a))))) (q (q (q (q (w 0x73c38d871d0e3e 0x253a214c4cd0aa6 0x52445f876d10d6 0x12722a2c66b0a56) (w 0x1eb22a7c107002e 0x1f5c3f6856180c6 0xb6c3638ac08bc3 0x10a22fec1a51236)) (q (w 0x694266866b0a8a 0x42a214c7210ee2 0x1412085c66b0292 0x16a411585d104c6) (w 0x19340bb81490b6e 0x22b439186f10ee2 0x1e5c3d187990f42 0x141c3e8889712ea))) (q (q (w 0x52633587c30c4a 0x1dc449584530aa5 0x225c4ba87a10b6e 0xb4c16d81a5099a) (w 0x19ac327864d1156 0x225a2a2c6250a0e 0x15143de862d9152 0x18b438f4545899a)) (q (w 0x42a2a2c4cd0a8a 0x1e8445687230ee2 0x42e44b87970f46 0x1514316c6250a0e) (w 0x1b722a2c1a5099a 0x1514317c62506d2 0x14120a4c0010292 0x8ac2e5824b0102)))) (q (q (q (w 0x1dc42a984530b52 0x1e841eb83d50de2 0x1ae44ba87a30f32 0x189428387d1112e) (w 0xe541cb866b0f86 0x17442a1896687ab 0x10140fc863a87af 0xf5c45d84770b96)) (q (w 0x141c31281cf0aa6 0x4120fcc6910e8a 0x172c040873701b6 0x73c2a981f90ba2) (w 0x21ac3b881470f72 0x1e643d088ad0d32 0x225c4ba87970f46 0xe5c1c986250a0e))) (q (q (w 0x19ac0d284cd072a 0x40a483d50103 0x13340d2862c81b7 0x51e22082370faa) (w 0x1f040a4c5610601 0x1f443ad81fd06ee 0xe3404087c50f92 0x406d81470882)) (q (w 0x1f4c57c87cc8103 0x1f5206dc59b0b4e 0x206040833d0002 0x109a0a3c0ed0961) (w 0x3b400641cf8166 0x19141e8808083f3 0xf561bc87e88103 0x21ac1ad81850939))))))) (q (q (q (q (q (q (w 0x186c2bb87990e92 0x149c3e780db149a 0xcec3e383df0f86 0x191400083310fa2) (w 0x2040f2866b07a2 0x36e19e85070c4a 0xd6c3e081490f91 0x1f444bc875b166a)) (q (w 0x191400084410f8a 0x141c04081e507a2 0x54440043d781b6 0xe3441443df90fa) (w 0x2a042bb849c884f 0x32449c86c510d6 0xd5405183df064e 0xdac18080a9084e))) (q (q (w 0xe4c4bc835b06d2 0x141c32283d1070a 0xf7e0f2866b099a 0x109e48c87a1112d) (w 0x17f411f84291155 0x41c08584cd0cd6 0xd6c18080a9084e 0x13341ef86dd0c5e)) (q (w 0x79406d83d7034a 0x213428386250102 0x36e0648b128103 0x32085c0df064d) (w 0x30c192835303c2 0x1fb21ebc10b0602 0xcec1efc85b162e 0xf5c41444278216)))) (q (q (q (w 0x21641804427884e 0x20043f781fd02a2 0x1f54213820902ba 0xe341c2864507a2) (w 0xddc40741518726 0x5460a8838d1052 0x4ae27684850255 0x1fdc0aec9250019)) (q (w 0x120425e84968413 0xc9c0738208884f 0x2a406180bb084e 0x18fc3d7802d070a) (w 0x47a104c6250a26 0x10a648980450392 0x39c25b84bd0fee 0x13845814441864e))) (q (q (w 0x166c2d389d0899b 0x23da276c7f712fe 0x174c02884950aea 0x10a43fb84ed0902) (w 0x39c220861b099a 0x22a410483270192 0x1ea43d78751005a 0xe5404085130c7e)) (q (w 0x5441e983d9072e 0x1461c287d50c4a 0x20a41bc833b0fd2 0x216c3f84209871a) (w 0xc0402882c2872b 0x1463ea82090676 0x97447d85d311c1 0xd4c1ca42c383ca))))) (q (q (q (q (w 0x42c19d80510586 0xf641c683850412 0x29bc3ea815107a6 0x54622489aa80a3) (w 0x612104c4ff0c7d 0x133c30d42c383ca 0xe5e0fe82b4872b 0xef21e9c4dd095d)) (q (w 0x1f5c3cc82b511b2 0x101419d83950fda 0x17443288216877b 0x1674209852d0a62) (w 0x202210bc7e3080a 0x23bc54f81e5056a 0x101421643d9880a 0x12a406481170056))) (q (q (w 0x3041ec84810826 0x147c1e98217037e 0x1cbc4ca8aa70a52 0x1d4445688d910f2) (w 0x133c3cb87990f42 0x14404085a1072a 0x8dc31287d50606 0x160c211841f007a)) (q (w 0xf4e29487e8842f 0x12bc41c43d990f2 0x1ddc4234429883e 0x12f4214804b0236) (w 0x215c30d4429896e 0x22a44ca851f0852 0x160c3d487af115a 0x2a7c1cb88068853)))) (q (q (q (w 0x28ac180442d8fc2 0x1fa442d8a9f0182 0x1384025811b0883 0x2042148529085a) (w 0x14401e82170c4a 0x23d442c42178faa 0x10a626e80e7109e 0x10b628985710a51)) (q (w 0x37c4b0804f022d 0x12541ef820309ee 0x3042ff82b50706 0x1f5c1de87ed037e) (w 0x2043128529153e 0x1014267833b0846 0xe543cc887910d6 0xe5c406404f8b4e))) (q (q (w 0x1e643f38879153e 0x169c2408395085a 0x18942678845080a 0x19343cd8394877b) (w 0x164c2ca85dd0b32 0x107431283bd0452 0x13c21180810852 0x47c0718b06809f)) (q (w 0xef627088910232 0x19e441f84e11315 0x1d42f784490a7e 0x2ab42c982cb1122) (w 0x10a44288229064a 0xf4410b804f007a 0x1f5402880810c8a 0x1df44a589c6807b)))))) (q (q (q (q (q (w 0x146022811e809f 0x47a10bc0ad0935 0x2412165c1bf0182 0x14a201ec665007a) (w 0x4b4053441d90f2 0xcf401e40e981d2 0x4b628c8164807b 0x158c436442d8896)) (q (w 0x6641df44cd95d6 0x13b63648100877f 0x1cac1f2816d1125 0x14fe05e887c8a0b) (w 0x10be28b8519085d 0x9221a1c05f0685 0x10bc0af4543806e 0x75c10c45458262))) (q (q (w 0x15d60b681aa8ae3 0x66405884ed0a51 0xc4e25d831289db 0x104c3a8895d009d) (w 0x340998920809f 0x7ec0af806509c2 0x6fc060883f0406 0x28ac27b804f056a)) (q (w 0x25e440787970fd2 0x1f5453884bd0eb6 0x211c24087fd099a 0x160c332803d0102) (w 0x3041ec41338c4a 0x29c426e884f0f32 0x20409987fd0faa 0x4ce3128665007a)))) (q (q (q (w 0x13c08a83bd107d 0x12f424080c10f2e 0x203c41487e914e2 0x2043fe88470faa) (w 0xd7c1b4835b007a 0x6fc228404f86d6 0x1f543f484dd01ce 0x204099836b009e)) (q (w 0x42440e404f8cca 0x24ba027c04f0ffa 0x24ec53f85d109fe 0x134c312828912f2) (w 0x444079814e8213 0x143c2e8863a8223 0x177c4fb89a88267 0x4441c2864d0c9e))) (q (q (w 0x1ff407b8583108e 0x6cc2164111954e 0xc0449e8b148513 0x45411981330222) (w 0xd7c41480630f5a 0x1c8c43c8aa70212 0x1e6451587e9115a 0x18743ad87970f46)) (q (w 0x1ff4266880f09a6 0x160c575803d0c4a 0x211c26d83ca8213 0x1e8c46484a3107e) (w 0x207430e83930f2e 0x2bac02781090ffa 0x160c332803d0102 0xf5c0f282f0809f))))) (q (q (q (q (w 0x192084c38506b6 0x207408489a109ee 0x3041c683931052 0x6fc54b86f280cb) (w 0x112a084c0630182 0x4461018061121e 0x10bc31d800d0b92 0xbc627b85170a32)) (q (w 0xd7c41480630212 0x28ac032864f0a0a 0x14a454f87e9101e 0x22b439186f110f2) (w 0x18743cb87a30f32 0xf404085410b52 0x1963fe87d50c4a 0x45400680610511))) (q (q (w 0x2b3c4d887ad143e 0xe4c414881d00c6 0x1cd2084c385071a 0x29fc4bc872b09fe) (w 0x2b22144c6250266 0x18c17843bd80c6 0x15ec2498a3a85e3 0x13fc1cc856513e2)) (q (w 0x2b4a1ccc1330c76 0x172c39a85e50a5e 0xfa416982db0732 0x1eb417883bd031a) (w 0xa241af882900c6 0x28ac084864d0c9e 0x16a454f8133101e 0x1d6c3f486250102)))) (q (q (q (w 0x1a643918797115a 0x1e6443c88d90f46 0x19401e84d30c3e 0x13e02786650ffa) (w 0x187a032c5191251 0xe5c3ee428989a6 0x25fa178c35f1006 0x287c22043998192)) (q (w 0x1fa43cc837910f2 0x211c25e875b0c3e 0x199401e80810852 0x20741c68829070a) (w 0x203a1dec04f0726 0xde443c8109153e 0x1d6c30f87e90f32 0x20a41de87d509a6))) (q (q (w 0x199401e8081071a 0xb341b583e28213 0x216c165825b0fd2 0x211c41f898f0096) (w 0x166425b84bd099e 0x265430e861f0a3e 0x1ebc45687231152 0xf404087a90f6a)) (q (w 0xe3602781090cca 0xab41ab808301ad 0x19341f183e50a62 0x1e8c4568723132a) (w 0xf425e861f0f2e 0x268427f850f0c4a 0x20fc267821c877b 0x156c40e804b0a3e)))))))) (q (q (q (q (q (q (q (w 0x211c26e84290596 0x19e44d084f7077a 0x42411b864507a2 0x14a43f481bf009e) (w 0x2043328625071a 0xda41328300843b 0x1fa4060821d06b6 0x13c332838d0a52)) (q (w 0xab43b4421d8c4a 0x2042a083bd07c6 0x21e43d18723007a 0x1e5c456864d0f32) (w 0x1eb418040818c4a 0x20a40fe814884cb 0xd6c1b4835f101e 0xefc30f87e90102))) (q (q (w 0x42410e87d509a6 0x13c11b8665007a 0x13e4f58318807b 0x2c0a040c5ff0935) (w 0x4262cc885712be 0x1d320a4c2c10461 0x71c44a421d86fa 0xa6e331829a8463)) (q (w 0x10ba04ac3770129 0x182418e42cb86f6 0xe3626f8952863b 0x103a1dec663150d) (w 0x19c42a343bf8b3e 0xf661bd85448797 0x1eaa207c0631595 0xdec36a44298992)))) (q (q (q (w 0xbc61b582f0885b 0xa82217c66d1499 0xce42fe42a18c26 0x11061b483568673) (w 0xefa1c6c5af0719 0xda417843bf8c2e 0x128e2d385c685e3 0x110225dc4c9164d)) (q (w 0x20c2ba444185a2 0x1ad2264c3e507c6 0x3b458944cd8906 0x13862e8857881db) (w 0x4a201ec6070079 0x121c253450588b6 0x14be28388b4890f 0x15162ea85cf0e79))) (q (q (w 0x151e0af813110b5 0x15d61bc83770fb1 0x164e00681fb101d 0xc6410a82131299) (w 0x27e43254215862e 0x13fc29b459584d6 0x169c262861a8a6f 0x2ac41a183d88b3b)) (q (w 0x298c2bc4343817a 0xf6629b89350afa 0x124c36f856f0c75 0x78e10f81e28a6f) (w 0x1fa210fc50f1175 0xd4c407826d0d66 0x15d41c2807706aa 0x82631482088afb))))) (q (q (q (q (w 0x1d34400893f1019 0x287c1ef83008b3f 0x76a2e3c5750fae 0x297c4f586870ad6) (w 0x1aac05980ab1176 0x9740f2850f03b7 0x76a2b5c57506a6 0x15ac4c1864308ae)) (q (w 0xc040f2835304ba 0x21e4460820901ae 0x231430f87970f32 0x15d41a08385007a) (w 0x76e2be84d30152 0x15f40ed860d1181 0x9aa0edc341007a 0x8dc16e86ff14fe))) (q (q (w 0x10244c1456b8412 0x21e42b5857d8a1e 0x8fc12184028ad7 0x100e05484930b8e) (w 0xb742bb823b12d9 0xd4c380868504ba 0x190c31384430e6e 0x100c4c1863f087a)) (q (w 0x21e410488d90aea 0x4142be84038ad6 0x1e5c3d187990d32 0x2cc05588c50c3e) (w 0x15d42cf443d89a6 0x100c082456b8c12 0x1e5c3d187990d32 0x143c2e385a90c46)))) (q (q (q (w 0x134c05980ab0152 0x188c12185c68807 0x1ebc34c88a9020a 0x17c4201863f0f6a) (w 0x2a4269843d0ad6 0x100e2d485c68487 0x10f42b582431202 0x76c034839102ea)) (q (w 0x76e054838509a6 0x1a2a121c1e50601 0x190c4c1862708ae 0x10f643c82090c7e) (w 0x190a2beca7f1175 0x35a2cfc50f0ba2 0x1e8c34c810700fe 0x134c30681270c3e))) (q (q (w 0x143c53f868a8b8f 0x1b1443c843d0412 0x177e269807f020e 0x1c7443c857315cd) (w 0x23141f584eb1202 0x1c5435784d30bbe 0xd0401e85c70752 0x9a44b645df83b6)) (q (w 0x8fc4a686f514fe 0x73c0368311061e 0x1a6443c8101020e 0xb6c3cb87a30f32) (w 0xd0430681270c3e 0x1b626985df03b6 0x8fe35b886f1275 0x177c11f806d1181)))))) (q (q (q (q (q (w 0x134c0ed8341007a 0x2b9c2b9849880db 0x21e43d0861f0bea 0x2474362891910d6) (w 0x134c03681750202 0x167c2be406d83b6 0x13fc26641db8412 0x15ac201423f8c52)) (q (w 0x2a42b984ea8807 0x23144808ae70806 0xfac38e887909a6 0xe1403682ab071e) (w 0x2bc02c406d867a 0x1a6436b8a8108ae 0xb6c3d187990e92 0xe4409385c70c3e))) (q (q (w 0x134c28980b10c1a 0x1fc3574059867a 0x1c5421e86c5020e 0x2be28980b10752) (w 0x100e27685fb0c21 0x1c541f5843d0e39 0xf402c83a9015e 0xcf420181750a26)) (q (w 0x17c420e405989a6 0xaac1f588c50e3a 0x166269833d00b2 0x1b2057c0170075) (w 0x87a02cc34100b2 0x115c220406d85b2 0x29b403687490c86 0x187c3cc88790412)))) (q (q (q (w 0x1b6269860d0722 0xd4c12e82430521 0x1a8c121c057043f 0x187c37b82918cfe) (w 0xf543ba85f10c6a 0x182c3ff441d94da 0x2a4059841c899b 0x1076287820909a6)) (q (w 0x1e8430f85d315cd 0x134c20e81011232 0xd041c288c102ea 0x13ac2e9864289d7) (w 0x1e14352824289d7 0x97414885c10bce 0x1bac10d424386a6 0xa142a288670d5a))) (q (q (w 0xd4c12e82430b9e 0x125422c821e8437 0x2ac10d850f0baa 0x41408080130152) (w 0x5c40ba8179047e 0x17c42f985f50c12 0x187c46083790bee 0x1bf401688a90fd2)) (q (w 0x1ed43d787b30d32 0xb5403684eb0f52 0xd041c2803d05b2 0x402036c4d300b2) (w 0xea40348175083a 0xd041c285450e2e 0x18f431f84d30412 0x1c7c2f888790d8e))))) (q (q (q (q (w 0xfac09388c50e3a 0x134c02c803d00da 0x17c443c877480d3 0xaac1f588c50e3a) (w 0x1a602c84d300d2 0xd5c036c5d50c85 0x143c21e41278412 0x14d43b0876504d6)) (q (w 0x87e45c85348437 0x8fe01e83910e32 0x3fc188896d1299 0x4ac3a784d10076) (w 0x230437c89eb0d3a 0xa0c02a86ab0d1e 0x5540b8827d050e 0x1ed434c86d702a6))) (q (q (w 0xaac28980b10f52 0x3fc057849a8077 0x1b4c26886c7005a 0x5d40aa86a10806) (w 0x49c2fd82870a8a 0xec10485290c86 0x144c0588341007a 0xb5415582d900d2)) (q (w 0x174c45b403b80b2 0x1a428980590076 0x6402b403b867a 0x1b200cc28f0516) (w 0x29b445d80558a1e 0x187c3cc88790412 0x6840c8838f0c1a 0x15e269803b07b6)))) (q (q (q (w 0x1cf435385d30031 0x1bf443c820914da 0x2c0c31187a30f32 0x146423d855909b6) (w 0x17142258075089a 0x134c29c865d058a 0x4bc567835304ba 0x25f4557401986aa)) (q (w 0x16613c89c9001a 0x661c280191099 0x31402d855502c9 0x3403a896f0cae) (w 0xcb41528069919e 0x206442180f31182 0x3dc50f812f0032 0xd4c1aa827b0682))) (q (q (w 0x63401e87e9070a 0x6940d081910332 0x15c01d83db07ba 0x6641ea803d10aa) (w 0xcb403440198076 0xd4c13d818d103a 0x287c07b849f01e6 0x16202bc355025e)) (q (w 0x15c40d8075065a 0x9ec0c68a1f025e 0x127c1aa80f306a6 0x6940cc87e901ee) (w 0xa941ea803d10aa 0x29b402a823f1182 0x1e643a888790412 0x64305861f0f2e))))))) (q (q (q (q (q (q (w 0x6641a08385007a 0xf6c0d281a10322 0x76a00cc4d30076 0x1e6443c81a10322) (w 0xe3c30684d30c3e 0x19202bc03b07b6 0x16640d844b10fa 0x3422580c50259)) (q (w 0x9cc02c83e100be 0x2b3c50f89bb06a6 0x2443b940658aea 0x594101899f09e6) (w 0x17c03289c9001a 0x26ec139805907c2 0xd4c5678a1f101e 0x6640d287e90aea))) (q (q (w 0xec00c8057031a 0xda44074019870a 0x15e30688968077 0x1a64435854f0d01) (w 0x1e5c3d18799013e 0x183430f405994be 0x1a601d801880cb 0x1b61a982c10649)) (q (w 0xf44467867b0cad 0xc02048c3530a82 0x287c057c561162e 0xe1400c835b00d2) (w 0x3fe33d865880d3 0x27a44dd8a1f0019 0x1fa2093ca1f140a 0x147c07f412b86d6)))) (q (q (q (w 0x64034812a81ff 0x1a627a88bc8033 0x290a00cc66f0031 0x2072096c60b0ca6) (w 0xf442a4153870e 0x8fe00c882882e3 0x3fc504415382a6 0x214449f81f681ff)) (q (w 0x134c30f86230c12 0x7e2121c66f067a 0x203c49283270eb2 0x1ff416d81da83f3) (w 0x110451581f904bb 0x19bc10482cd0fd2 0x143c2e4879910f2 0x21e4066863f0c7a))) (q (q (w 0xd7c33782430f32 0x182c42341f98c56 0x24940fe82648487 0x203c515825d04cb) (w 0x19bc10487e90882 0x21e4066863f0a1e 0x7e4121861f0f32 0xd7c337833d09a6)) (q (w 0x6cc00241f98c56 0x214449f83c70ffa 0x18fc3f484f70367 0x90c43c89470a72) (w 0x231438e85f50c12 0x134c07b81f907d6 0x18ac1af866f067a 0x6cc2f4889883f3))))) (q (q (q (q (w 0x1ff20d9c65d10a2 0x144078a2b04ca 0x18fc31e84f70a8a 0x187c3cc88790412) (w 0x1fa434881b30c12 0x134c07b85390367 0x18ac1af866f067a 0x7e40d08199031a)) (q (w 0x147c50784cc8487 0x134c07b88470366 0x6640d08243031a 0xd7c337833d03f2) (w 0x69429741998c56 0x147c426866f09a6 0xe2c0cc867b0cb2 0x8fc1af862b0712))) (q (q (w 0x641c283d102a6 0x125a00cc03d10aa 0xb142f641538906 0x237c53e41998b8a) (w 0x1c7a0d9c5a70c42 0xf942f881f988c2 0xc211fc1a50dba 0x17ac42842439152)) (q (w 0x134c00c823e84bb 0xb2c1a1423f8cde 0x21c414442658262 0x107a13ec01907ca) (w 0x1d5a141c4b5086a 0x229c31042858162 0xf8c23481da850f 0x1e643be872310f2)))) (q (q (q (w 0x6440d087970f46 0x158c2cd827d0512 0x10aa0edc0190c12 0x1c943a0841908f2) (w 0x29fc0d087370cfe 0x1c8c43c872f07ca 0x1e8c3cc87a10a1e 0x169c47f899b0e92)) (q (w 0x20fc11f8019080a 0x76c428899309a6 0x686337849f0a72 0x6860d0823f1099) (w 0x8fe0d2867304f9 0x4b20d0c1a1108d 0x1c943b084170a6a 0x1154189873704d6))) (q (q (w 0x187c3cc886b0902 0x86c266428b8c16 0x82453f828b01f2 0x9f43cc819110f2) (w 0xf433781db0c3e 0x684305823f09a6 0x64601e8855067a 0x68601f81ff0051)) (q (w 0x175a01dc03b0321 0xd440b181db88ce 0xba43c082a304e6 0x1d620ffc7cb00be) (w 0x34136812f02fe 0x18c50f835306aa 0x12c421984b482ff 0xd4c162865c8437)))))) (q (q (q (q (q (w 0xda41ef423f8786 0x21ac4a8427d846e 0x19bc26980650f32 0x57a145c1910d06) (w 0x9e2045c1630116 0x5c21f416392fa 0x21ac00bc49d020e 0x1bfc16e428f8a0e)) (q (w 0x183418a804f0552 0xa8e55183528523 0x2ba152ca05065d 0xec0c8835b04ca) (w 0xa8c28f8a088077 0x2be0c8835b0d06 0x1d0c003822b08ed 0xa3c2a980590166))) (q (q (w 0x1e640c883690a0e 0x1e8c3d087710d32 0x1943cb809f034a 0x1d4226807709a6) (w 0x74c13b82750896 0xd54090812f015e 0x1dc41ad8353159e 0x1a0c26980650f42)) (q (w 0x8dc01d866f0322 0x12c410d84e480b3 0x28242ed851f0eaa 0x1a0c33780f70a0e) (w 0xfc01484010322 0x3c400680c500b6 0x1e843b880f704fa 0x644269807d00ca)))) (q (q (q (w 0x58c0e8403f8cde 0x2f409880a706b2 0xd6c1e880f7007e 0x180c18b403f8322) (w 0x1d0c154822b091a 0x297c148894d000e 0x141c14787b90166 0x1c0c306819106d2)) (q (w 0x1e6443586990f2e 0x1c8c1f487a10ee2 0x6426980650f46 0x1dc01f81d3034a) (w 0x1641e183c50f96 0x644341807d046e 0xa3a003c03b0cde 0xa2c30183170476))) (q (q (w 0x77c18080a9020e 0x18341ad8353015e 0x1e6434c87970e06 0x1c8c1f487a10ee2) (w 0x6426980650f46 0x19bc0c88683034a 0x1254202848c807f 0x73c28d8a390e86)) (q (w 0x641b485070fda 0x18340d284d30322 0x1c01f87cb00ee 0x1c0c34c886b0ee2) (w 0x1e5c3d187990f42 0x644341807d00ca 0x1e01d866f09a6 0x5fa01fc3d101fd))))) (q (q (q (q (w 0x1d403081a108ca 0x272402cc00d0896 0x2b3c50f8063027e 0x9cc136814f025e) (w 0x1dc401f405b86a6 0xfe26980650f42 0x18c09f887d00b1 0x53c0978acf143e)) (q (w 0xfc1a9827304da 0x19bc0c8835b00b6 0x27240d2828e807f 0x1e8c34c87990152) (w 0x22a02cc7a10ee2 0x1640ff405b83b6 0x134c0c8835b00ca 0x8dc031866f027e))) (q (q (w 0x4fc29f405983fa 0x1e042e1835100b6 0x16403a82e90ee6 0x7f4031819106b6) (w 0xec01f83c50786 0xd6c093403f800e 0x28e202cc0630322 0x254419c81a5039e)) (q (w 0x6405489c90bc2 0x63457a83e880b7 0x3406d842d062a 0xa4203ec0630ff2) (w 0x24e408280b30476 0x4c405380c9062a 0x141c1f48177001a 0xc04101807d034a)))) (q (q (q (w 0x1a64435877100b6 0x1e643d087030e46 0x6403287970f46 0x4fc269819106b6) (w 0xf1440e806304f6 0x1c01f80590786 0xc02003c03b0cde 0x287c13e8925140a)) (q (w 0x660c8835b0782 0x154c3a1840508ed 0x1dc40558a5f07b2 0x113443588d915ca) (w 0x112c3cc87a1123a 0x9dc03b86230192 0x1d42d481d3065a 0x1b428380910fda))) (q (q (w 0x1cfc1e084d306d2 0x6940c8835b06c2 0x19bc0c886830032 0x641e080588033) (w 0x6441ad83c1159e 0x642003c03b000e 0x642003c0071026 0x5c419e80070256)) (q (w 0x1cdc3148a58800f 0xee49f88508033 0xe1c4ac887b0795 0xb44523403f8ce2) (w 0xde42a34059871e 0x1b60b58afe80b7 0x60e4888b0001 0xf8c153827f01ad))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c391834902ce 0x1b6443087970f46 0x29aa03ec66f0c56 0x21e431f86430c56) (w 0x2082045c61b0f32 0x246370880506c6 0x97a04fc0fb10c1 0x174c47640af870e)) (q (w 0x143433681ae81b7 0x129406981f481e3 0x3ee25e84811422 0x1c9406984170951) (w 0x3ec296873710ce 0x45a069c4bd0902 0x193207fc0dd0176 0x4861cf83490566))) (q (q (w 0x193a093c4d91359 0x4ae1d0834b02e6 0x272a098c3ad1589 0x18ea0a7c86b10f2) (w 0x190a0b1c6270b96 0x1814320416b86da 0x5de1bc87de82e7 0x150a051c0a306a9)) (q (w 0x2cc3ca417f8b4a 0xbcc1cd814c8323 0xd45308726829b 0x83c0bc89d1082e) (w 0xc6c4a1820b0422 0x1c643d186990e06 0x12043cb87510952 0x18c44fa41a581a2)))) (q (q (q (w 0x76e46f857883a3 0xc6c18b817501b1 0xfdc0e386cc82eb 0xedc08541df87fe) (w 0x7fe1db893083eb 0x95a070c0e10965 0x15ea10dc04b0b5e 0x21c125422b949e)) (q (w 0x21e0d180350aa6 0x190a085c3c90215 0x21e448b41a390be 0x7bc06d423b91b2) (w 0x15c206dc87911b2 0xaa4041823d14e6 0xf9418b834902ce 0x1c8c384870f0dc6))) (q (q (w 0xe1c17983310c1a 0x6ac281844084af 0x3f40b4854901ae 0xf94154823d0106) (w 0x18f431f845b0dc6 0xc64315835f0cde 0xbcc198860d062e 0x11d404440d7870e)) (q (w 0xc10c85ad047a 0x50c0a286e50e86 0x219c13588bb007e 0xabc0eb85b90252) (w 0xd240b7809d09d2 0x1c6c390870b0696 0xbcc18c831701ae 0x18fc22d861f070e))))) (q (q (q (q (w 0x1b6412b87b50c7a 0xd7c33783310c1a 0x50c28240038c56 0x218431f809d09d2) (w 0xc641a5816707ca 0x1c2c391825710f2 0x1e5c3d187990e06 0xbcc198866f0c1a)) (q (w 0xfe315835f070e 0x22606f88371619 0x2762d480db0e65 0x218206bc5410cf5) (w 0x4a62e980fd8cc2 0x50e3dc816310cd 0x4e413c84450ebd 0x26fc46d835302a2))) (q (q (w 0x5164db88dd124a 0x23720a8c513084d 0x59e1ff83f9076a 0x1a644358771002d) (w 0xa243d187990f42 0x25e200bc60d066e 0x4020b4c51306ca 0x23420b7c0cf031e)) (q (w 0x13ec31d4135826a 0x53c3cc418f8c52 0xdd41d58aee8357 0xfe417586cc83af) (w 0x137c4c4423d87fe 0x222c08788e284af 0x97e28388f8821f 0x129c14d80c9123d)))) (q (q (q (w 0x9962938751115a 0xd52139c3ab06a5 0x6ba13bc00b00d2 0xdc4e142798a26) (w 0x1bbc03f824684fb 0xa2627f815280ff 0x107a145c37111a1 0x160c2d8428f8b06)) (q (w 0xa8e2c185b28523 0x215a153c5830841 0x165c42842a98b06 0xace2c185ec855f) (w 0x221a119c5830465 0x16bc42842cb8b06 0x8a6114885085a3 0x214216ac41b10a1))) (q (q (w 0x88c428422d845a 0x8be11788508447 0x214216cc90310a1 0x27b44284227844e) (w 0xb762c7885085b7 0x2142175c30d10a1 0x2c14428430d871a 0xc4e2e688508623)) (q (w 0x227a18cca7710a1 0x1644428432d8b06 0xa0e2c18282865f 0x66210dc21b10a1) (w 0x160c4e941998b06 0xd0e4a786408673 0xd4630386610c39 0x187a0c4c1890965)))))) (q (q (q (q (q (w 0x27cc2a643578cde 0x1ee443343618a56 0xe264358ae50512 0x18821c5c4151405) (w 0x7bc251438d89a6 0xa5c1eb438f866a 0x2b3411a8a1901e6 0xdc41458ae3064a)) (q (w 0x2b3450c83248723 0x111409c439b8e7e 0x2a744db89bf0bae 0x45446d8acd0722) (w 0x20d439f839b052a 0x249a08ac83506e2 0xdc441a4139898a 0x132c4c243919052))) (q (q (w 0x1f521cdc66d0a0e 0xe7e19b83f51116 0x187c3cc81851501 0xa5c14a826d073e) (w 0x19b428384cb0bb2 0x18341d885c9109a 0x22141fc418595c6 0xae41fb426d8cea)) (q (w 0x20740c2867504da 0xec408a83b115c6 0x4564148391106a 0x2c13780630a45) (w 0x6162ae884c8017 0x24220f1c27503c5 0x6d611e81df036a 0x104416a8aed108d)))) (q (q (q (w 0xaec0be8832847b 0xeac54d817d87f2 0x9d6114821a84db 0xfd41aa812f11b9) (w 0xfcc19588dc852b 0x81c4f38316852f 0xe464c683fc8573 0x3821cfc6cd06a9)) (q (w 0x144c56843a185aa 0x1984570859c8753 0x8c44c68326878f 0xb7616882dc8463) (w 0x1420efc37103bd 0x66432e4051838e 0xdc41d8827715c6 0x71e111821a8333))) (q (q (w 0x186a13bc33f0139 0xf2e2f885f914ea 0x3f2116c22d1429 0xd434640fd8c4a) (w 0xd0a1eac7390492 0x21e4435836d0a26 0x18242cd812887af 0x37c11a41298c4a)) (q (w 0xb9c1be83f687b7 0x89408688e287bb 0x1c9c50d410d9116 0x168c10882a087bf) (w 0xf861af86e28543 0x2bca0dac3730369 0x261c09c43e3898a 0x714426413987c6))))) (q (q (q (q (w 0xf8e33a884c838b 0x21321f4c5571099 0x146442641bf837e 0x100e2aa884c87d7) (w 0x213220cc5391099 0x11f4426441b8a76 0x107e26d884c883b 0x2132210c4dd1099)) (q (w 0x145c42641cb8396 0x6e60dc884c8857 0x21320dbc1b71099 0x72442641cd839a) (w 0x10ce2ad884c8393 0x213221ec5591099 0x150429e443f8abe 0x11362a084e28883))) (q (q (w 0x222ac5410ced 0x184c0e8400180e2 0xe8626f83a083a3 0x4e213ec5a504f9) (w 0x18c409541398c2a 0x48631881208257 0x3ea10ac6170429 0xccc0a640fb8c32)) (q (w 0x69619981a4829b 0x196a03ec35f00f9 0x73421f43338836 0x39446e443f883a) (w 0x12c0e5811d07fa 0x141c04540e5883e 0xdc4045c4cb0cda 0xf761ee83f706b6)))) (q (q (q (w 0x116632181e50da1 0x2a405889550fd1 0x127422b826a88b7 0x1c9c22d82891502) (w 0x2ae41488423082a 0x16343ea800d10b6 0x58c4988b0f137e 0x21e428388470ac6)) (q (w 0x1e5c3cc877d10d6 0x132c1ee865f0c36 0x81c11088a30c12 0x186a1eec59b064a) (w 0x132c33685070356 0x208c1b1808a8357 0x3bc0c088090516 0xf7417688dd05ce))) (q (q (w 0x182451188a30b36 0x18ac42040ef903a 0xd6c1b886091052 0x60628384cb0cda) (w 0x15a404c844f10cd 0x162c2da800d0aa6 0xfd42ee82b3031a 0xc04100824d0cba)) (q (w 0x147c29080a9003a 0x1dc45088951092a 0x1e843a8877d10d6 0xaa430d87970f32) (w 0xc9411080c9040e 0x19b43048a231146 0x207424085070996 0x20741db818101de))))))) (q (q (q (q (q (q (w 0x4f609e816081df 0x32404189450651 0x1a6401a8103020e 0xe044f040358de2) (w 0x1114233813c820f 0x17c14e82710bae 0xd341fa83b5131a 0x4cc1c4405f80c6)) (q (w 0x141c336894f02c6 0x21e443585a909a6 0x58620e8438827b 0x23c20c0c0730f21) (w 0x7741194201866e 0x936394878883bb 0x215430386610c3d 0xc92138c33f09a6))) (q (q (w 0x2ec3ae429d845e 0x2434073884f0042 0x13d422042b3903e 0x11c4c6893085cf) (w 0xd3607381cb023a 0xe06337833b0c45 0x182c42484210565 0x72407388e48567)) (q (w 0xace30582b31092 0x1f21c4c4190cb1 0x23cc1f083e50106 0x1e8c01f87030e46) (w 0x19bc36c83870f2e 0xfea03ec2f30c1a 0x25321bac375038a 0x1e4c0f682cf05ae)))) (q (q (q (w 0x84401b827d02fe 0xc762e9831c87bb 0x1834198809f145d 0x6e40e68074813f) (w 0xf9616a84f087c3 0x41a03ec35f00f9 0xdf423541078706 0x111422485d68707)) (q (w 0x1106060892c8873 0x111630683350c39 0x1932224c4190959 0x118c28e444f8cc2) (w 0xedc14e81b088af 0x6e446e429d943a 0xffa0dcc3f707f2 0xeec1dc88dd039a))) (q (q (w 0xbf453c831e839b 0xfb408e811f0192 0x6e218fc38507de 0x23721f7c3710762) (w 0x5ee1fb83f902f6 0x19cc26a819f0645 0x852191c51f0832 0xd8c431421580ee)) (q (w 0xabe10382ae88c7 0x113c4ca820f09cd 0x19843128607062e 0x11960df811e841f) (w 0xc8a150c3350541 0xccc46e43238b42 0xde44b443338672 0x20dc07480748673))))) (q (q (q (q (w 0x8c2233c0df0172 0x1272118c0bb01be 0x144439e44698a26 0x2b424a84c10a02) (w 0x27c42ff85670036 0x10142bc8a7d0b02 0x8aa00dc4cf0b4e 0x4472422b88b2)) (q (w 0x1192000c25701ce 0x14240b542578182 0x116619b806482d7 0x94c0ab81e106b1) (w 0x126024841d012e 0x2374176812f073d 0x55e0e18462812f 0x19b426a85a7035d))) (q (q (w 0x15e403588688387 0x58c505863b0bf2 0xbd410586a883c3 0x1196342893503d2) (w 0x2d4206808100d5 0x9a415883168103 0x1bd423281d90416 0x1744221873710ce)) (q (w 0x21e40b188d903c2 0x32c105868083b3 0x13e4f5804f062e 0x1a344a687250715) (w 0x2afa065c0d1019e 0x135430d42698452 0xe2e26984588563 0x110e333852709f1)))) (q (q (q (w 0x154222cc0850a95 0xa6a03cc07900f6 0x1e5c44b407b915a 0x1ee261860d00f6) (w 0x1b7c283848111d1 0x1cc430d8a110612 0x1eec3df87470f2e 0x130c333869b148a)) (q (w 0x1204306807b0a4e 0x161c4ef407b8c4a 0x183c25c429b8bf2 0x17fc14d84a48613) (w 0x119645687510a4e 0x129a184c3090635 0x1532187c603061e 0xb94445445988b2))) (q (q (w 0x16dc23785e288d7 0x2acc39d854b0282 0x199c2868889077a 0x21e431285270986) (w 0x34424388ba8283 0x152c2db81a908de 0x183439d854d08b2 0xe4c29384c30cce)) (q (w 0x6a603d83a3074a 0x5da1dec9e31041 0x6a20bbc3bd06e2 0x1e843a887710a0e) (w 0x1ff419a80310f2e 0xe14261866702f6 0xe4c41a839d02ee 0x20a4322845500f6)))))) (q (q (q (q (q (w 0x90a018c07b073a 0x2aa43fe87bd066a 0x183441a882902f6 0xc432284550cce) (w 0x5dc1c285270986 0xc603d839d0726 0x22b43b881411551 0x187c3cb87990f42)) (q (w 0x50626185270cce 0x29143a3876b06cd 0x18942938481084a 0x183401881410a1a) (w 0xe8c1d284c30cce 0x114c4a0403180f6 0x50631287a90c76 0x11dc30d8453135d))) (q (q (w 0x1a3c4e887410b0a 0x1d4445684ab1552 0x199c22c854b0282 0x143431285270986) (w 0x105c12685e48283 0x18ec30d85b70b0a 0x21e445484ab1552 0x1db43b78751115a)) (q (w 0x189428681410ed6 0x183429384c30cce 0xc2c01883a3074a 0x1624184414180f6) (w 0xe944e884650b0a 0xc3c3be87030746 0x1cea0bbc5270ea2 0x152c018847708a6)))) (q (q (q (w 0x1dc422c868f0e82 0x50430f83a30f42 0x130c293860d0cce 0x506286807b074a) (w 0x75410c81ed0d01 0x16dc31e836f051a 0x1c4413586eb0b7a 0x162420b87270e5a)) (q (w 0x6a6253831b0912 0xa6c2dd89ef082d 0x13ec0d484a10dbe 0x116403c84430a16) (w 0xe8c1ce839302ee 0x1c0c31281410062 0x1e6443c87a30dfa 0x1d4418787a10ee2))) (q (q (w 0x1e5c4568aa900f6 0x149c33384c30c3e 0x130c293812d0c1a 0x23a436f40318cce) (w 0x186c43586250a0e 0x28443a987510f2e 0x120401883050616 0x149c26186670c1a)) (q (w 0x14dc1ec403180f6 0x21ac31286610266 0x1e62d4887911b2 0x10b203dc45f1365) (w 0x1f2c1e183c50376 0x2e61bd80b9143e 0x614219845f08fd 0x7240db8074825b))))) (q (q (q (q (w 0x8a448688468283 0xe420bbc6090c16 0x6a6129810d008a 0xb6a0dbc23110b5) (w 0xc640db8253008a 0x144c0a741bb8452 0x104c507897e829f 0x211c3a881bb0c12)) (q (w 0x182458183950f2e 0x197c41f89310376 0x11520eac3f1096e 0xc0c0ea845f01de) (w 0xedc22a41d58376 0x8660ea810f07ea 0x8641768b0d08a9 0xbb41f989128433))) (q (q (w 0x114148825a8487 0x117c12183f5131a 0x43c0dd81d50432 0x1144c68912821f) (w 0x4620ddc29704a6 0x14644580510ef2 0x8411082310019 0x6ec112888b021e)) (q (w 0x37c11089d48043 0x894010810f00a2 0x11ac08640218376 0xc84463807480a3) (w 0xfb419540e381c6 0x1440b381a911ba 0x84071410d8042 0x1ba2071c10d044a)))) (q (q (q (w 0x93c1c8410f8096 0x4340288021008a 0x88411889d48043 0x4340718021022e) (w 0x682010c1b700a2 0xbc2028c0c300ba 0x39c01e8855046a 0xdb407687de80bb)) (q (w 0xc04402809110b6 0xd6c02e88590e9a 0x17607388f50042 0x13d417382350275) (w 0x119c0538ab50306 0x246427842101ce 0x211a053c0211069 0x72408e40e39262))) (q (q (w 0x12ba086c04501db 0x43c08bc18b051e 0x8a408688e500ea 0x39c210890d044a) (w 0x1d2086c0e3108e 0x24341128229022e 0x39c08e804b008a 0x213a08bc0e3108e)) (q (w 0x3209dc8470186 0x213c08988f50236 0x4ec423811701ce 0x215430483228227) (w 0xf407384b5065e 0x43428480a7108e 0x211c08984df107e 0x141c31581c2822f)))))))) (q (q (q (q (q (q (w 0x1f84086832f0c12 0x1fac11a87dd09be 0x29c02e8113007a 0x17608b884701ce) (w 0x211c07382250651 0x29c05f805c814f 0x23d4006884701ce 0x24202ec84701ce)) (q (w 0x17449e82250176 0xcba02ec84701c6 0x44c26f805d051e 0x215202ec84701ce) (w 0x3b2048c03d120e 0xc841638075160e 0x4742088398814f 0x1d458381c902c2))) (q (q (w 0x38e210884e817f 0x21fa076c66f0639 0x18343f4882903f2 0x237412c410d8662) (w 0x2522089c3b5131a 0xff208bc4bf0ba6 0x2a7208dc3e307c2 0x117c053413b859a)) (q (w 0x59e46e811a814f 0x44e11482d10225 0x9cc0d882c1157d 0x5f60be83f68307) (w 0x47a0d0c6e70601 0x1c402380bf1106 0x27fa0d4c48108be 0xbdc1e641b78a1e)))) (q (q (q (w 0x18342d1889a8377 0x70e30685a3050e 0x3fa0e4c2cd0491 0x1e6207fc8dd04a2) (w 0x7562d382b10976 0x223c05b82f50cf9 0x742b786370376 0x2bc01f401d8922)) (q (w 0x2be3cb8703066a 0x1ac31a81bb07b1 0x2de28785630af2 0x17fc24284e107b1) (w 0xd6c3498a2083f3 0x64e0c985248433 0xcd430680af0db1 0x1f2110c5a9015f))) (q (q (w 0x13ec4bb407d8662 0xcdc52d42258c52 0x1fc06542318c1a 0x27ac15b81e90636) (w 0x1054393804f0d02 0x8441df89cf05c6 0x13e2d483370c1a 0x47a11ac50d0d95)) (q (w 0xee2121c45f0396 0x107c20c8389087e 0x60c1d58294849b 0x6540d386aa8307) (w 0xffc1dd88dc832b 0xaf403a41a787f2 0xfe41ff89a5030e 0x54c04389dc849f))))) (q (q (q (q (w 0x8d611a85070162 0x21e43dc818f03c1 0x63e283886b11b2 0x78606483850f19) (w 0x203a098c3730261 0xf241924251886e 0x9661d8865684a7 0x59a0c2c46d0309)) (q (w 0x7e424a41678836 0x21ac46c8ae504b7 0x9ce2d584d1080a 0xe94506868714b9) (w 0x11843de42878c26 0x181c26385310c9e 0xbcc1ce82e0851b 0x4023898c8523))) (q (q (w 0x607383271446 0x1e8c11287230135 0x1edc26585d50b9e 0xda4337860d0736) (w 0x72c1f183fc8137 0x181c41e88fa81cf 0x10444e742258cc2 0x95615c8254852f)) (q (w 0x40a06ac56d01a9 0x7a14dc0d1097e 0x19a00fc0d114be 0xac60ad8909011a) (w 0xae620f8419087d 0x1d206dc36d01b5 0x4ca09bc13703c6 0x21e443584091302)))) (q (q (q (w 0xf8c0e681b883c7 0x70e19a81c28373 0x7360bf8015144d 0xaf63cb877d077d) (w 0x168c19a860d0c3a 0x158c26981c28583 0xcd402b41c38faa 0xaac50b4057857a)) (q (w 0x15a155c24500fe 0x223412840578996 0x1dfc32f89b511b2 0x15c0e583bf0582) (w 0x19bc16040578386 0x46a02bc057106a 0x1ce03983bb0302 0x28608e80a1023d))) (q (q (w 0x1904140827f0489 0x1c3443c86970692 0x84447987050e0e 0x46e1b1862b05e6) (w 0x13dc08d83850711 0x72c4468433101e 0xe7a08dc4190842 0x1be3c180f500de)) (q (w 0x197432a83b901ad 0x70e05d821c81eb 0xc02128c28f0965 0xcc404d427f90b6) (w 0x228c140c81d0137 0xf442a8397101e 0xa3e0de8811106a 0x174c30d8a4f03b5)))))) (q (q (q (q (q (w 0xe5c407866d0a0e 0x101430681db8996 0x20740bb81da857b 0x2c0c41f8405057a) (w 0x76e147811f0096 0x1f442a8b0d1039 0xde441a8829007a 0x29442d428f86fe)) (q (w 0xe5c147830100ce 0x10403d8b030232 0x76c0df811f008a 0x13240bc821e8083) (w 0x1f2c50f827e808b 0x324414883706f2 0x11409c84a7007e 0x164104805514da))) (q (q (w 0x21543a8872310f2 0xf43cb87a30f32 0x4fc337836906ae 0xe5c40784b701ee) (w 0x182c0df807b107e 0x10421088470902 0x118c414403f8662 0xc0443c83790ba6)) (q (w 0x2241ca885b0f32 0xf440e88551606 0x211c41f860b007e 0x1040df842100f6) (w 0xfe3378397101e 0xde413a859b0115 0xda40208301089a 0x5dc01f8397101e)))) (q (q (q (w 0xcba022c05d093e 0x22406f8855044a 0x10425b804510b6 0xa041cb880f06d2) (w 0xfe1cb880f007e 0xbc3d780d50afd 0xbcc2318847085e 0x20a426f862b06c6)) (q (w 0x11540ea83b1107e 0x197c30684b70a0e 0xf1c1b18828805f 0x211c41f88550672) (w 0x108403d81b907d2 0x3fc5778a53005e 0x203c0f2885b0ba6 0x1041cb837f140e))) (q (q (w 0x8440e860d037a 0xbe060803f106a 0xbc01fc0070fa9 0x172446a880e8083) (w 0x18ac12f842f06c6 0x20a412e82c50552 0x299c28f823f01ea 0x1e643d088790ee2)) (q (w 0x19b440e860d0462 0x7041bf82e51146 0x10441a81b1038a 0x1060c6802f0faa) (w 0xea022c3b10529 0x22a4118881d01de 0x9841b1825f0f5e 0x69c32f81b907ea))))) (q (q (w 0x20d41bf80451052 0x10401787d5000e 0x203c0fe834e80ab 0xcdc4ba85c90ba6) (w 0xedc1dc881d0c1a 0x114414862b00aa 0x20d4020837f0372 0x10601787d5000e)) (q (w 0x186c01d81131605 0x1ebc19b88a9103a 0x174c11288fb02ae 0x134c42a860706c6) (w 0x1044da802f0faa 0x8b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7933005281335362920566),(1,13873347715393523245111),(2,8117405149934025441321),(3,532505),(5,981888085410554019),(8,11437553315291949621270),(10,89464347826477860678582277),(11,2596388617443575903851994379657236),(12,119697676243863340485017660),(13,1603468391568973853),(14,8376927353103185744765723621916693),(15,56826890396704752056054633761385685013),(16,106115154387097),(17,1693423836555051049),(19,1044928033423794309),(22,3449173),(23,11342684313),(24,69825498636343),(26,8782736475870869931911225108758545),(29,104465886945382),(30,1040449),(31,1245249),(32,17114144925),(34,869287647351627821),(36,2241480815866526695484820618649016774748676192),(39,487335863019468830098155889982825920929796),(40,7231902892548680720517),(43,60480052191273),(45,66497819922287229454753940),(46,100616656592982),(47,32071438944455835445668401172601610386),(49,102815948365981),(50,1693423834541522999),(52,122606016749714),(53,1603338648525545477),(54,84628054283738580041015304),(55,64684652639374659231604882),(57,9408708766889229410400),(60,69288585438488852302127281647195930628),(61,7416352313939464454240),(62,57178967203895),(63,6003885427965483984394715668971537),(64,107606942200097060577058821),(67,3925334070533581607396636953800405213100843025),(71,972878135094853780),(72,100615985504321),(73,12819243169),(74,1062952328209211555),(75,7121289991998049427613),(77,53330676473901),(78,4722762832625961115689),(79,38689611192798154255163428),(80,972865490711109768),(81,855787295843983507),(83,60755569916121824711876704),(87,468410099334307881),(91,562205627695514220924550122921096322146345),(92,9408681745840482754707),(95,465542171180979666169953503517726382686295),(101,3991994021096221436962720837807988903877148676),(102,208915799695389),(105,465527381835863710907422897502822336839684),(107,17248551009),(109,15385161075403694350365),(112,972895730300821651),(113,968374535467466848),(114,633890287293379403890761605216),(115,9408708776785370882144),(116,824246153520513171),(118,463906499505528868),(120,36876591398275278749270045),(121,117658147291287),(125,846781817947980019686042779652),(126,4686004478858863542328),(127,58337201705007008334422163),(131,1153027619761266845),(132,824255500174696553),(133,1148518520562278544),(134,56220806572745338527424567),(135,7416352313939464470624),(136,584373592526986848661799149701),(137,7416460417374965014630),(138,140203637866554),(139,4501397400141080797209),(141,2854842509153096389963511330778208906294779945),(144,7748657933629921552881087796363311),(147,1693418335976751129),(148,572013781551874093),(149,7748657933629921552881087796363295),(150,633892403614589527394933145696),(152,106115422871725),(153,208915800211533),(154,9408825872025755541661),(155,66195588467383022606573712),(157,7121298999197102743601),(158,15385021429179891261460),(160,95668317397088),(161,63145226135989204202593756092599312388),(162,292674907031528736346559009304136255766668),(163,999917878961954963),(164,100067035119783),(165,12544182331973774352413),(166,51509978307092269850572739081467461636),(167,15385161066608607862804),(168,186922815430676),(169,1531274456948473876),(172,1153027620029669533),(174,855784545856929924),(176,65289410742128094764662880),(177,208915800088668),(179,77077249117588677713010784),(180,572005535147556893),(181,14020102016151700480029),(183,693273020434127527064704851988),(184,2080833),(185,302093036882249541903823896626),(186,51513223638715148482154902050486550546),(187,100616656593015),(189,9445602264933595570345),(190,9445602264933595406487),(191,732891635790277062173288349721),(192,97318323159199),(193,7121289991998452080797),(194,9445732885813583937617),(196,7969961822626277163154),(199,1032480682375199965014189744153),(200,12544200349671623958533),(201,871548476862218113161630048281),(202,1765464384605634593),(203,693273020434064475570141560849),(204,9408708775135231049831),(208,855787295575670931),(209,1697927435511365692),(210,7646760601025529188853070329880601),(212,465562774214825195847267183219317177778263),(213,531481937144414228),(214,693273020434064473370916978693),(215,38690127764704055530291260),(216,106114550341789),(217,102763048585282018471247892),(218,1153027620029702297),(219,1531283802595893268),(220,1148524020469407840),(221,15237560108916391993363),(223,88521223381088),(225,869289847180959891),(226,106113677893728),(227,7416352316139158839398),(228,89467041267289802433413128),(229,106113677860960),(230,3300651863962726244109205286552327881144606738),(231,84628054252205136379322373),(232,14093889002892771680311),(235,7121285486199331594393),(236,312064763598328706157176436665112713540743948948094980),(238,783718705347731559),(239,1153027620029726873),(240,93698798356470090428768297),(241,1878071419532410957),(250,1148524020133732499),(251,1376361),(252,881516070503177128941118103556),(255,1148536115432972441),(256,3837337146329751822356),(258,94569275629715),(260,208915799957564),(263,4259864304157975604799421677709897309310304297),(266,6287906010875538095277028935933956),(267,12544200346372753563667),(268,7121294462606354350124),(269,7416352317238737576038),(270,106114483298452),(272,35738087776297),(273,92919941062758),(275,1148545460073734246),(276,100616656707686),(277,940942029715647476870821937240),(278,1148524020133814374),(279,100617059360870),(281,783718705347706983),(282,2158008166783405758759968964367286660495928890351746785305),(285,15385071003414301212708),(286,103370574064449629555449881),(289,7416460396481895006304),(294,9445881501855260352608),(295,633902074024950221149574529175),(296,972895730435014759),(297,140200014823568),(298,3456931319880188144954689287325511966012137522),(299,972863841443577952),(300,1153061708312879291),(301,881516070503195146088406654980),(302,140203772993638),(303,1711438233655017531),(304,97318120980524),(305,89464606297072073175277604),(306,1022593785491975949161895485522),(308,869297544702009446),(309,216061149134924),(310,77378373745328265633259671),(312,206725232009241),(313,1878051627047657497),(315,4722762832625222885401),(316,38690127764704055261626397),(318,732891635790277066021579030553),(321,1049460773397643367),(322,186922815430681),(323,51510160858682525777925392121121079300),(324,186923084349460),(325,140200686084250),(326,316951037953227516091803361305),(328,11585127268431583174698),(329,105014837387408),(331,1612398074918264873),(332,58337423083947542378086541),(333,84628017358724685071810568),(334,77380661164111953510244454),(336,572013781484757033),(337,15637741671),(338,846771848574378130),(339,14362927207),(340,860263),(341,3300670919941467863626436388334587217440964638),(343,130855172096039),(344,3914970572460414882511172729471108),(345,9371770232297357238368),(346,95118762942617),(348,77380661263198292808966240),(351,139654017663153),(353,12616769557),(357,100067035111527),(360,128106594902118),(362,118210990497894),(364,972895730502123622),(365,869295343665283174),(366,63475018331579093342693540550625116262),(369,93696104703966974746763283),(373,999917328266346598),(380,9445881489759759868064),(381,1603340298195673129),(390,7933005282983690838118),(392,1148547110884655206),(393,1148518520562253926),(394,11437260579666835849238),(399,421986028052827891150912988506511146147890),(406,7010609527556194762855),(409,5192928278684144918920200811503712),(417,114860497135799237289148436),(418,15385052980216275828741),(422,65289927264471310797054048),(424,206716709699640),(432,63477776523861256272513163484960849951),(442,77378373754335464418156640),(448,1693410640402063401),(449,1153061705292898477),(452,1153061706769350752),(453,206716776407065),(454,1693418338057125913),(455,4353918030291075964969),(458,1693423836555182153),(461,531484136167669816),(464,968384431072108646),(468,36876074817370424825192477),(476,140200686117008),(485,4722920485004419727396),(489,1711453628898689089),(490,3300651856152882957226847099102325376385490962),(491,15385070994615053819924),(492,7221379649562027008760442112851972),(493,1148520721598849171),(494,49183545469678380126444314332902924311),(495,7951590965366732203787685978505254),(496,106114550341728),(497,141304358510688),(498,8154447287659701805158),(500,141302077005920),(501,121509793472608),(503,9445881489759692726368),(513,141302211256416),(519,8117409660681015500948),(524,140202699579488),(525,140202699120736),(526,114912455172192),(527,119311441666144),(528,119311441272928),(531,186923151450132),(532,1697927434773012540),(533,121510732996704),(538,1049460773398061206),(539,195719982325801),(540,1941723),(542,8191345279406278180960),(544,8117436690524915572876),(546,1693423835615256617),(548,1148536666665304160),(551,14093884496544902529086),(552,972865490979594390),(554,17249058913),(555,121510666215580),(557,106113878138901),(558,128452353245149422426816524),(559,119310501748832),(561,1711438234393206829),(564,1531272256381231124),(568,274854729019146898384798203934),(569,103365704097925),(583,549504032235290680),(593,531484134557024292),(631,126941712488478997090025498),(638,871548476862213607912668135453),(650,14611532744612358094877),(688,102815948316821),(713,90719508267052),(714,4259616578595181719769689993152219393668251678),(718,1693423836555042889),(735,4722762837024208822297),(749,576511335677329464),(793,15237582615369187024925),(832,216056316706820),(834,218255339962372),(835,16624242828372074685399044),(837,220459195646028),(838,217706389553168),(840,224853215133712),(844,3547417),(847,3252489),(855,220455168622608),(864,3252503),(870,106115691405456),(871,36876222463391055779233852),(875,3547421),(876,1693418338057199672),(886,11437553315291949621286),(887,292185284589538910177780351012),(888,3547433),(893,195720318345252),(897,3383607),(901,3383611),(908,1540282755446136857),(913,3547457),(919,3514697),(923,217710416576588),(925,572016532478689336),(932,13909421542912746356796),(936,3383639),(947,7121285486199130292377),(952,3514721),(958,3383655),(966,93695551328666912121233430),(967,316949526648428601305979125810),(969,732891937394538162075562434568),(974,6287839149721668752245907385352196),(978,6937351684653888907418214047563801),(982,10872922261),(988,1531274456746631187),(1056,38690127764703505774477372),(1069,11342749842),(1071,3121529),(1074,15772393628),(1075,3911115109376611991556),(1077,3416405),(1082,93998705134288352645152816),(1084,3416445),(1093,106114550341785),(1094,1153061705292816544),(1095,15237560108916392214578),(1105,140200014897321),(1106,100065961246871),(1107,3088743),(1108,3449209),(1110,3383679),(1113,38083524784860919475978256),(1114,316949525873647335812071129120),(1121,3449189),(1123,9445602264932320223377),(1125,3219755),(1126,1531277204183556116),(1131,869289847181066376),(1132,3416421),(1133,869298094726373530),(1134,106114751733918),(1140,12544258902515369312338),(1141,11437427216151650689062),(1144,468424944620339220),(1145,93695551328666912121307177),(1149,1711438235668283437),(1155,140200014766233),(1156,106114751766686),(1158,118209782268057),(1162,106115422937238),(1169,71334187369106840803901597),(1176,118210252169369),(1182,118209782268051),(1185,93694961032856553415655449),(1190,16624427273292065200537604),(1191,1531291499445813268),(1194,106113879220372),(1196,1711438233655009309),(1197,693273020434127523765565939720),(1200,66497856833785376866992273),(1201,206715166138455),(1210,549504032973791288),(1213,89465565527763905669283876),(1215,12618104419557713690646),(1224,1603338647518871573),(1226,14093889002893308837950),(1234,1144019321196298385),(1235,881516070503195146088406614037),(1242,2080897),(1245,855787295844180131),(1246,13872483016569023561769),(1247,118210252169363),(1250,6936768500368374268013),(1255,1612345296145539113),(1260,1603338648525578281),(1262,3911115112128210075664),(1264,9445602263833748283552),(1266,1531277205727543316),(1269,216057726263300),(1283,106113879220377),(1285,1603340847951454243),(1289,2596405950115283178191681279410196),(1290,140200686051494),(1291,2361403943108284235792),(1294,9445881489759759949984),(1295,855787295844049043),(1297,140200686051478),(1298,64986884103286065603125408),(1301,12683935772),(1306,9445602263832808628369),(1308,767547911855336759653988171780),(1320,114861087521690385709236292),(1322,792320314347832161333569462289),(1327,216056316764181),(1331,12987084341976450203673),(1341,3984965142664779816996),(1344,15385161077605872107540),(1345,105015105847459),(1353,11437553315291882373142),(1362,140200014766227),(1371,9445602264933595422877),(1373,102816619552937),(1374,9445602263833748250781),(1375,106115422937254),(1384,36876074835393070544420909),(1387,693275741697817789794676293649),(1390,1531277205526052884),(1393,1148524020469555370),(1394,15385052980216275869701),(1396,13422633001),(1399,7121298999746992775321),(1403,15385255664194236940376),(1405,465521675725584822268471689356),(1406,9798975523),(1409,1638505),(1411,905319193217540233),(1413,1153061708312854623),(1414,1148518521636069520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1668723 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x81c21a804d11ad 0x250c3768255108e 0xbcc1c587970e06 0x26940c3818b066e) (w 0x2a0c02f83cf103a 0x1eb405e80c5070a 0x98410e81fd07ea 0x1f544148045101e)) (q (w 0xf4442a8607005e 0x13602089b506fe 0x20fa02ac5610439 0x1eb417f81b30092) (w 0x134c42a86070152 0x25c1fa86cd066e 0x20741c5879910d6 0xdfc02089b50306))) (q (q (w 0x203c2e9802f0faa 0x1260e2804d00aa 0x13dc024805b12a9 0x15440785d30c76) (w 0x20741c5879910f2 0x1f540e2804d0306 0x18944da837f005e 0x2712024c04110aa)) (q (w 0xcdc407897503fa 0x24c149881d008a 0x28d455e8829009a 0x12422a8159156e) (w 0xbc3ea837f0c4a 0x10602088550c0e 0x104022c0071069 0xa017c02f0faa)))) (q (q (q (w 0x20fa001c07d0552 0x12f42ce81410352 0x5dc48388a3161a 0x22a4001881d00ba) (w 0x1ebc3818751005a 0x1c06687d50f52 0x5c401787e90cde 0xf9a001c8351052)) (q (w 0x186c1c28109059a 0x1c8c454865902ee 0x1ed43d7851f103a 0x256445a87d5021a) (w 0x1c28484cb0c56 0x67c01e80d710aa 0x20d41ae80030ce6 0xe414802f0fd2))) (q (q (w 0x2c0c15481130075 0xbc1b287e88083 0x1364da82788093 0xedc45181670cb1) (w 0x1fa44da85be80ab 0x20fc20284d3005e 0x8a401d8a150226 0xc40e80210faa)) (q (w 0x1343f440599052 0x2154318804d805e 0xc01087d509a6 0xf8c02a405b9052) (w 0x124058805b0356 0x207401087d50082 0xbc3f488290006 0x5ca020c0590c12))))) (q (q (q (q (w 0x183424085d30ac6 0x15601787e90a26 0xae441f84cf0751 0x1fa41dc8055108e) (w 0xdf440783e3005e 0xf8c1c440558372 0x2c410040598006 0x111c432812c80b7)) (q (w 0x231c46e83330836 0x16c3ea81cb01ce 0xbcc02a8059108e 0xd9400183e30082) (w 0x1fa428988290c56 0x3c202ac2a9005e 0x132c024862b0552 0x20a401787e900aa))) (q (q (w 0x13202ac0410c1a 0x183425e80490552 0x10402a88550c62 0xc7c07240599052) (w 0x1ea441f87030096 0x26d402680cd099e 0xbcc306802f0fd2 0x20a442a86310082)) (q (w 0x94202fc4210006 0xc0e5824f021e 0xaa402f40678842 0x104181806706b6) (w 0x17e02c884700aa 0x1f54269833702d1 0x215401787e900be 0x17e414804100aa)))) (q (q (q (w 0x17540aa808508b9 0x1a1413380b50816 0x3640298a930426 0x1b04465826b0d5e) (w 0x14cc3b187610eca 0xe2c2de8123024a 0x4ac09081d10c9e 0x1b5c45482910696)) (q (w 0x1ec4381870b115a 0x3343d487b50f5e 0x1fa432f83650a26 0x18c4179860d005e) (w 0x10402a8855073a 0x14e02f80591052 0x132c33383651081 0x215431880530a12))) (q (q (w 0x183401787e900aa 0x1a42029c8290082 0x11c43c58553033a 0x4ac0e885bd0bca) (w 0x18cc3b882910242 0x1ea43d9870b115a 0x18344ac850905e6 0x132c01787e900a6)) (q (w 0x15602088290cce 0x2c0a024c0491051 0x23344238401061a 0x16601787e902a2) (w 0x211c24088e90f1d 0x222c025811f09be 0x16405482271606 0xcdc2cc802d0faa)))))) (q (q (q (q (q (w 0x33424781af0f5e 0x15442a862b0cda 0xbc3f485090996 0x20a402082f30c1a) (w 0x156024800300a6 0xbc3f48b030751 0x203c02fc83f099e 0x19e0e5821d00f6)) (q (w 0x133c1be81b90099 0x2c0c02f883f101e 0x216c00682230436 0x18ac03380bb0186) (w 0x14c020860d1052 0x13602a80490006 0x10143cc886b08d1 0x1fa405884d3024e))) (q (q (w 0x107c224405f805e 0x45c423806785aa 0x21540dc837d101e 0x17c41f862b02d2) (w 0xc029860d1052 0x1fa426980550092 0x1343ea8337005e 0x85436640038082)) (q (w 0xfbc41a4041870a 0x126337866d136a 0x236c012814501e5 0x68406389151576) (w 0x961d583710602 0x174c26983cb022d 0x26fc407884706da 0x940f2885b03fa)))) (q (q (q (w 0xdc41d5817b0cbe 0xcf419b8835103a 0x3dc001802f0fd2 0xf5c3cc404d8552) (w 0x174c26980b1071a 0xbc3f481fd101e 0x31c141802680a7 0x28c16588a500d2)) (q (w 0x1034020835306aa 0x21ac24b849d0c06 0x1e5c3cc88470e06 0x134c289838d11e2) (w 0xc0401280a9103a 0xbc3f4837100a6 0x13415480f70c12 0x32012c0450006))) (q (q (w 0x9840e18473012a 0xf441b885d3101e 0x4da013c0030b92 0x2c04a835905d2) (w 0xc0405d800d04de 0xc1bb81fd08e6 0x1162e9880e8083 0x943ea85c90082)) (q (w 0x19bc0d186d8809b 0x1fa42898199106a 0x13407e8855005e 0x68a029c0030c12) (w 0x20d433786d90a26 0xaa4029405586e2 0x21e4342851480a7 0x3b43cc81f303d6))))) (q (q (q (q (w 0x134304866f0db2 0x17e01787e906da 0x20d41b8839b0371 0xaa4094885500be) (w 0xc02686090132 0x17e01787e906da 0x30c18082a900a9 0x943ea804d0c12)) (q (w 0xbc3f4836d0006 0x32026c05f10b6 0xdb402f804d00a6 0x32026c02f0fd2) (w 0xc0421c80bb0016 0xddc0fe84730082 0x1f54001804d101e 0xf040ae404d804a))) (q (q (w 0x943ea800307b6 0x144022822a80a7 0x236443c84010186 0x1e643a48b0d00a6) (w 0xdac01e861b10aa 0x17441a84bd0cde 0x144c15486090042 0x943ea802f0fd2)) (q (w 0x186c42f816a808b 0x10433684cb101e 0xbc3f481150372 0xdc415486090682) (w 0xcc441a80270006 0x1f540268045103a 0x27ac1ef4051804a 0x103425e888f060e)))) (q (q (q (w 0x15e400d861b0916 0x1df401688c31152 0x189431d87a90f5e 0x9c0288855136a) (w 0x11440e8331106a 0x1fa415485630a26 0x943ea8609005e 0x3fc42d4025809a)) (q (w 0x2a4445830107ea 0x186c2cc8059044e 0x5ac3d7802d1152 0x4541d88041101e) (w 0x941a0802f0fd2 0x2074306802707a2 0xc1b884cb0042 0x5ec17686cc808b))) (q (q (w 0x1152026c37103be 0x116001804d008a 0x43c16e80a100dd 0x6c41f804b08be) (w 0x1ebc456802d1186 0x2154312863b0f52 0x144c02281b90396 0x84013881d0c1a)) (q (w 0x9401787e906e2 0x71c006401b8006 0x50403d80a105fa 0x94168804b044e) (w 0x1ec11381408043 0x128c04f883f0b32 0x7940fe880f0ba6 0x9401787e906d6))))))) (q (q (q (q (q (q (w 0x2074198860d0176 0xc01e885507b6 0xe52013c01b106a 0x133c016c4050e92) (w 0xc04010883f1606 0xf6c40e860d004e 0x144c1b580090176 0x6c41a803d10aa)) (q (w 0x8601787e90006 0x9e26785a70059 0x50400680c300f5 0xb4410d82270446) (w 0x2072016c85b004a 0x9a022c60d02ee 0x20d41b580450a26 0x9e01787e90036))) (q (q (w 0xb201dc3c10075 0x9c41f845f0042 0x6c41a803d10aa 0x203c2e480408043) (w 0xcc4010809b0736 0xf442a803b103a 0x1fa400d883506d6 0x1140018025005e)) (q (w 0x19bc02688348037 0x6e001801b0cbe 0x8632f80490005 0x20d413480171039) (w 0xc11b80070162 0x66c26b8021004a 0x1fa400d87d50a1a 0x6c01f4017805e)))) (q (q (q (w 0x21540b18594804f 0x6dc144894f0372 0x2a041b8816f02a2 0x22b434c886b10f2) (w 0xe2c3cb87a30f32 0xcdc26980b10a26 0x20d4134881d0c1a 0x1f540108017004e)) (q (w 0x1fa400180250036 0x10340ec4003805e 0x183400187fd0b52 0x1274066836d002f) (w 0x21e40a782890f72 0x1e5c3cc870310d6 0x1ff419f84d30c3e 0x144c058860d0006))) (q (q (w 0x20a41d886588037 0xaaa012c3650043 0x1a1c1a185770ba6 0x125c3dc849d1472) (w 0xd14012816f032e 0x1a64378886b10f2 0x211c3d187990832 0x1c0c2d4805b071a)) (q (w 0xc3fe833f09a6 0x2c43068007106a 0x26d4336865f0a26 0x19c41f40258036) (w 0x1e5c0a889bd108e 0x19b44da80250e8e 0xcfc26980b10036 0x6e30680030ffa))))) (q (q (q (q (w 0x1ff419f85a90719 0x1a02012c60d0006 0x7c393829b0066 0x25fc17a82f7082e) (w 0x1e5c3a880d1034a 0x248a00fc7a30d32 0x18c484800d0406 0x16a422589d9101e)) (q (w 0x287c09781490622 0xec41458ae3026a 0x18041798829022a 0xdfc18180030ffa) (w 0xf8c1264027906a 0x219c0c98686805b 0x2b9456b81e302c6 0x1ff418d85a90416))) (q (q (w 0x141c3dc88790006 0xaac3ce402f90d6 0x174c2bb80870d0e 0x2b940f1818f07b2) (w 0x1ff419f80070b52 0x1e5c381860d0006 0x1dc446c87a30de2 0x141c3dc866d0f42)) (q (w 0xee3cc886b09a6 0xb4336802f019e 0x8f400f8847004e 0x1ff419f84d30846) (w 0x1c41a860d0006 0x1a643cb87510e06 0x1dc43cc88d90f46 0x141c13940278f42)))) (q (q (q (w 0x94013883f0f32 0xc3fe801b0fd2 0x861798020805f 0x1b41fd86870391) (w 0xe2201fc79d070a 0x134c01f80770772 0x1ff401b860d067e 0xf8c20c80210006)) (q (w 0x256a01fc007106a 0x13dc0c240418156 0xfc20381910862 0xbc0e283e30832) (w 0x1c0c003883506fe 0x1e6443586f10f2e 0x10457487a10e5e 0x1fa4013883f006e))) (q (q (w 0x6c01287a30d32 0x134c00187fd067e 0xf8c01087a4805f 0x1c6428f8007106a) (w 0x92445983148043 0x8456b8687029a 0xa6c08280b302da 0xbc42380d10e32)) (q (w 0x20fc57480370082 0x1d4434c86f1004e 0x943cb87a30e06 0x1ff419f84d30c8a) (w 0x6c3f4860d0006 0xa1c18a4021800e 0xbaa012cad70d0e 0x32407c8a670a3e)))))) (q (q (q (q (q (w 0x1a6438180b3004a 0x1e5c45683610f46 0xcfc30687a10ee2 0x1ee431280030ffa) (w 0x1e6443584d30a0e 0xea012c031108e 0x21ac01284970c06 0x22b44da83610f32)) (q (w 0x1dc426986250f2e 0xc3fe82710f42 0x9642a860d0a0e 0x141c0128273107d) (w 0x1ff401082710f32 0x9cc3cc40258006 0xc3fe802104e2 0x100c1c28374804f))) (q (q (w 0x57c48489951052 0x2294075851f0022 0x2f416c84ad0192 0x107c0e2837f0606) (w 0x107c2e9880f0312 0x20fc00f823d108e 0x134c07b873b004e 0x1fa43068303067e)) (q (w 0x215400388350036 0x22b43a88703136a 0x1ff401082710f2e 0x103a013c0250006) (w 0xe942ca402f8ac2 0xbec300820f0063 0x108c00f85a913b2 0x26d4306833f09a6)))) (q (q (q (w 0x22b438188550c4a 0x9c43cc88d90f2e 0x143c27f80030ffa 0x1ff42e9838e803f) (w 0x20fc01dc60d0006 0x14017880f003e 0x940e2802709ee 0x6c3f48021136a)) (q (w 0x20d400187fd01ee 0x1b4346401b800e 0x1e3416b82cf0d0a 0xf740bf879303da) (w 0x7e108803704fa 0x1c643248179074d 0x1804179858d082a 0xadc3898727000e))) (q (q (w 0x253416b83d48043 0xadc010831b019e 0x84417181ed0d02 0x34420a402583ce) (w 0x9447583150b1a 0x7b40f386810e4e 0x82012c21105c6 0x32c3c6831b13d6)) (q (w 0x91c03f82630066 0x15c269801f004a 0x1bc434c877d0ea2 0x1e5c38182e30f46) (w 0x183410885a3071a 0x6b4340401f867e 0xc6c17a802114be 0x285a010c21105c6))))) (q (q (q (q (w 0x1c0e780150106 0x344067804f002b 0x15c26982b70042 0x1bc434c877d0ea2) (w 0xe343cb87030f46 0xcfc30682110b46 0x8600187fd003e 0x1c9c15680150d01)) (q (w 0x3440678415039a 0x23ac18a82f50b1a 0x15c269802111e6 0x1e8c37886990efa) (w 0xe343cb870305c6 0xcfc30682110b46 0x5600187fd003e 0x21ac1398405016d))) (q (q (w 0x1e5c3cc801511b2 0x183400d85a3071a 0xc3fe833f09a6 0x6e0fc8498802b) (w 0x714031865f0009 0x144c3f487ad020e 0x3dc00187fd09ee 0x5440e8007106a)) (q (w 0x197c1c189b4800b 0x6c2bb80051502 0x7a422d8301027a 0xdf446c886b03ca) (w 0x20d400a881d15ca 0xe343cc84d3000e 0x1ff42d1833f0c12 0x143dc401f8006)))) (q (q (q (w 0xc3fe813d10ce 0x116c144837d0602 0x21ac2698007106a 0x91413182de8043) (w 0x84106858b004b 0xa2401a826b0dfe 0x1bc43cb877d08b6 0x2b942b1886b0f46)) (q (w 0x1bec2e885cb09a6 0xe343cc88d9003e 0x1ff419f86090b46 0x5440e880f0006) (w 0x92010c007106a 0x1bfc106858b00fe 0x18242d1826b10ce 0x9e1d5832c804b))) (q (q (w 0xb240e2865d08a9 0xce19283f503ba 0x8cc296893d108d 0xcc1db83b310aa) (w 0x20a41a384ef0a3e 0x197c484863f004e 0x2c43f4810701d2 0x120c0a9888f0152)) (q (w 0x264012862909fe 0x840fd8203001a 0x7c37d85cb0ba2 0x203c1be856315ca) (w 0x2074003883509a6 0x1e5c3be88a9002a 0x236443587a30de2 0x168c1c6879910f2)))))))) (q (q (q (q (q (q (q (w 0xc3fe833f0c12 0xe343cc88d9086e 0x1ff419f85a30c12 0xa744da401f8006) (w 0x1ff41bf82770cbe 0x1c41a84d30006 0x1fa42e983d68043 0x912010c4d30042)) (q (w 0x7bc103822f0276 0x20a42d483ab157e 0x841b683630fd2 0xcfc3d187990de2) (w 0x1c41a80030ffa 0x197c2d48622804b 0xc3fe837104da 0x2bea013ca151446))) (q (q (w 0xbbc0468181040a 0xdfc3d683f512aa 0x16a447840338006 0x144c0cd802d108e) (w 0x63441f80330fd2 0x1b140818101006e 0x9c41483630042 0x285411680c9045e)) (q (w 0x9413883b71446 0xc3fe833f09a6 0x8613d8007106a 0x9c4311865f0539) (w 0x2872012c37f067e 0x18ec0e288550cbe 0x17e4249897500f2 0x27644c885810be6)))) (q (q (q (w 0x943cc88d910f2 0xdfc2d485d314f6 0x2cc22d87e903ca 0x134c01080b10156) (w 0x20d400187fd067e 0xac41fa4021800e 0x6c40048aa5014a 0x8b411782a50f5a)) (q (w 0xdf41db8a23142a 0x113c1568a168013 0xe14146807f0dde 0xca41938847040e) (w 0xfa420180a5028e 0x7ec0ad8165054a 0xcfc4aa829903ca 0xc3fe85a906fa))) (q (q (w 0x1e8c3788797115a 0x181c40781070cbe 0x9641a81c50c4a 0x1414481d30285) (w 0x4cc01280a90f5a 0x2442a84550c4a 0x21e443581070cbe 0x16a4269879915ca)) (q (w 0x207400f8021101e 0x1ff40038835002a 0x8bc1f040058006 0xeac55f8235144a) (w 0x1cec0b188290aee 0x134c42a89b502d2 0x20d400187fd067e 0xa144238513000e))))) (q (q (q (q (w 0x19b450940098812 0x24511802d0192 0x6c1398847107e 0x1fa40588513050a) (w 0x21e45728771000a 0x1e84378886b11b2 0xcfc26987a30f32 0x8440785a906fa)) (q (w 0x20d400a881d003e 0x1600187fd000e 0x288c50a865f02f9 0x141388623076e) (w 0x84407837d0b52 0x134c00a881d003e 0x20d400187fd067e 0xc0fb4005800e))) (q (q (w 0x3044a783d2800f 0xda404e40098152 0xb4c12540158676 0x1a7c2a981950072) (w 0x27742bb840d04d6 0x1d2452a82090032 0x1bc439184290c86 0x78c3d087710f46)) (q (w 0x141c3cc887902c6 0xa4021883e8033 0x96c00fc401080a 0x34007820300c2) (w 0x1fa441480630172 0x203c00c836b06be 0x236443c8009002a 0x1c1c0879910d6)))) (q (q (q (w 0x1ff401e833b10aa 0x132c33687d50006 0x269c56e40078a0e 0x3e283886b11b2) (w 0x207430381ff10a9 0x258c2228023108e 0xc3fe85a90cda 0xd6c1618adc8033)) (q (w 0x21ac2838749001e 0x2bdc115400f8f32 0xe84423402191b2 0x2152012c6090c16) (w 0x13f2013c1f504ca 0x7417980170296 0x1ff4013881d066a 0x141c265866d0006))) (q (q (w 0x2642e9886b0e06 0x101441f8025111e 0x18dc248856f0faa 0x38414b881c802f) (w 0x1ff400083a109be 0xcd40ec40018006 0x5c40e825f0412 0x940008847004e)) (q (w 0x124418085930132 0x1e5c3be87030152 0x20fc20687a10ee2 0xdf4239800f080a) (w 0x1e6401085d3101e 0xc3fe85a90032 0x1f5433684cb0a0e 0x1a140008afc802f)))))) (q (q (q (q (q (w 0x211c39b85f5090a 0x5c21389e5092e 0x174c407837d08e6 0x1e5c3be81630042) (w 0x141c3cc81e310d6 0x3c202883f081a 0xc3fe85a90032 0x21e433684cb0faa)) (q (w 0x132c3ea80190f32 0x3e19a80648003 0x600380011069 0x182c15981ff108d) (w 0x3c40e80230c0e 0xe02003c0030ffa 0x3e00187fd0b52 0x1e00780071069))) (q (q (w 0x10043a9845f017d 0x2b44367823b107e 0x1ff42d485d303de 0x144c315860b0006) (w 0xdfc1b887e91052 0x211c07382bb06b6 0x7fc1db8a15143a 0x72c4468073101e)) (q (w 0x16a4310400f8006 0x3c40e83350c1a 0x197c4da866f106a 0x1e00187fd000e) (w 0x3ec1dc825d1615 0x103442381a9017e 0x1604016845f0802 0x7bc21b883f1416)))) (q (q (q (w 0x203c306803b0ba6 0x3c4468073103a 0x1ff42d481cb07c6 0x34c018400f8006) (w 0x29ec2068565041e 0x160437d857b0946 0x13fc3f48a0703ca 0x181c505873b0a26)) (q (w 0xc3fe83350c4a 0x3740988074802f 0x4644148593008e 0x2a417983010486) (w 0x13fc2418153111e 0x117c40784730396 0x223c24081748033 0x219c36182f50416))) (q (q (w 0x20fc0dd80190d16 0x1ff420684050ade 0x172c38187d50006 0x2a42c983008033) (w 0x1ff41ec801b0132 0xe14577401b8006 0x1fa4125820f059a 0x4c3008563092a)) (q (w 0x1ac0f88991016a 0x11cc00c801b068a 0x174c2e5880f0432 0x22b43818335002e) (w 0x181c00187fd0b52 0x3c42a86250266 0x1f543a8886b11b2 0xfa4047401390f2))))) (q (q (q (q (w 0xa642c9844101be 0x3343f480c1140e 0x11cc3b389e11052 0x5e0e5880f06fa) (w 0x13dc0eb808d0881 0xb6c1ad87e91052 0x23ec06d84630042 0x207400b85d3086e)) (q (w 0x3c42a89b50026 0x1d4400187fd0b52 0x21ac3d186f10f2e 0x1c3cc887911b2) (w 0x164a007c7d50002 0xad423989610216 0x144c3f48a2b0182 0x10ea009c80f09ee))) (q (q (w 0xa8c153820712f6 0x2fc038831304a6 0x10142bb883f08be 0x211c30585db0802) (w 0x4c004802101c6 0xcec43c886b120e 0xc3fe80150b52 0x1fa40df802e8027)) (q (w 0x44200bc4f70a26 0xbc006842b07d6 0xddc0df80630172 0x2b410481d88033) (w 0x21ac1b58081029e 0x294200dc87911b2 0x17241018061003e 0x18c05c8019001a)))) (q (q (q (w 0x5c004801b0fd2 0x207430682211052 0x16a400a880f0026 0xcec43c88d910d6) (w 0xf442a80030ffa 0x1bc400788350cde 0x1e8c3cc87030ea2 0x43ea80070f2e)) (q (w 0xd7c1208874800f 0xe1c1798239062e 0x263068335015e 0xb5436c88a7139d) (w 0x106425685a90822 0x20d4007c03d10aa 0x1ff419a81e5140e 0x762009c60d0006))) (q (q (w 0x174c0f88577042e 0x21ac28980030ffa 0x82431f86430bf6 0x1e5c3cc870310f2) (w 0xc3fe83350db2 0x16a41b585130c1a 0x1fa400187fd0cde 0xfcc14f40158026)) (q (w 0x2c4dd826f0872 0x30c407800d036a 0xdc418081ef0176 0x1ff44148015106a) (w 0x1112005c1e50006 0x26d2006c0cd10be 0xdf4006865f05f2 0x1ff42d481ef101e))))))) (q (q (q (q (w 0x2200ac1cb0006 0x2c00a88350cde 0xc3fe80130fd2 0x211c267883f096e) (w 0x2440534009897a 0x24c41a6890d106a 0xf9422b81608017 0xcd4007401385aa)) (q (w 0x207430680030ffa 0x20fc25e88470016 0x400384b7099e 0x20a2007c0050faa) (w 0x1ff41f182590236 0x78408e40158006 0x91c166802b07ea 0x1c0c3788371048a))) (q (q (w 0xa843cb87a31052 0x177400a885506a2 0xcd42d1821100ae 0x560e580030ffa) (w 0x147c12b80130879 0xebc3278b07083a 0x72c1c283ad0d9a 0xb3415782448027)) (q (w 0x72c1b8801307ea 0x1bc43cb88ad05aa 0x32422840178f46 0x1c0c00680110fd2) (w 0x1ff419a83510f2e 0x17141a9400d8006 0x4c00b83f5057e 0x22b4006882906e2)))) (q (w 0x16a431283510f2e 0x540168855136a 0x2400788350396 0x2c40e83350c1a) (w 0x133c25e883f108e 0x1f540008007096e 0x187fd000a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h56 h90 h92 h120 h122 h126
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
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
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u50 := (R (R (R Z4154 u56 56) u114 114) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s1668723 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z904 90),Z1712,(R u57 Z2927 57)⟩,⟨(R u7 Z341 7),Z1083,(R u57 (R u42 Z2067 42) 57),Z3319⟩,⟨Z569,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u42 Z2336 42),Z3550⟩,⟨(R u71 Z742 71),Z1540,(R (R u50 Z2567 50) u58 58),Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 (R Z3076 u58 58) 60)⟩,⟨(R u65 Z415 65),Z1127,Z2185,Z3359⟩,⟨Z599,Z1384,Z2383,Z3618⟩,⟨Z775,Z1569,(R u60 Z2655 60),Z3863⟩⟩,⟨⟨⟨Z181,Z4113,Z181,Z181⟩,Z983,(R u37 Z1885 37),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u90 Z478 90),(R u71 Z1167 71),Z2228,Z3425⟩,⟨Z655,Z1447,Z2435,Z3689⟩,⟨Z798,Z1592,Z2722,Z3939⟩⟩,⟨⟨Z290,Z1032,(R u101 Z1934 101),(R u62 (R u60 Z3265 60) 62)⟩,⟨Z523,Z1209,Z2267,Z3481⟩,⟨Z702,Z1508,Z2487,Z3752⟩,⟨(R u65 Z849 65),Z1627,Z2821,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4009,(R u65 Z21 65),(R u65 Z21 65)⟩,Z918,(R u50 (R u42 Z1729 42) 50),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z360,Z1097,(R u57 Z2080 57),Z3323⟩,⟨Z574,Z1344,(R u42 Z2342 42),Z3579⟩,⟨(R u71 Z749 71),Z1555,Z2613,Z3824⟩⟩,⟨⟨⟨Z87,(R (R Z4061 u56 56) u120 120),Z87,Z87⟩,Z952,Z1831,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z440,(R u7 Z1135 7),Z2194,Z3382⟩,⟨(R Z621 u5 5),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2389,Z3645⟩,⟨Z779,Z1579,(R u60 (R u50 Z2662 50) 60),Z3873⟩⟩,⟨⟨⟨Z186,Z4146,Z186,Z186⟩,Z995,(R u101 Z1901 101),Z3231⟩,⟨Z493,(R u71 Z1174 71),(R u42 Z2234 42),Z3437⟩,⟨Z664,Z1469,Z2448,Z3708⟩,⟨Z802,Z1598,Z2753,Z3944⟩⟩,⟨⟨(R u7 Z304 7),(R Z1047 u5 5),(R u101 Z1940 101),(R u60 Z3271 60)⟩,⟨Z531,Z1220,(R u37 Z2285 37),Z3503⟩,⟨(R u7 Z710 7),(R u62 Z1515 62),(R u57 Z2503 57),Z3757⟩,⟨(R u50 Z868 50),Z1631,Z2843,(R (R Z3976 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4016,(R u1 Z36 1),(R u1 Z36 1)⟩,Z926,Z1765,(R u57 Z3011 57)⟩,⟨(R u71 Z366 71),Z1101,(R u42 Z2126 42),Z3328⟩,⟨Z581,Z1358,(R u42 Z2347 42),Z3599⟩,⟨Z764,Z1559,(R (R Z2641 u113 113) u123 123),Z3835⟩⟩,⟨⟨⟨Z154,Z4072,Z154,Z154⟩,(R Z964 u67 67),Z1844,(R u57 Z3118 57)⟩,⟨(R u42 Z453 42),(R u7 Z1143 7),(R (R Z2219 u105 105) u123 123),Z3388⟩,⟨Z631,(R u60 Z1401 60),Z2401,Z3658⟩,⟨Z787,Z1583,(R (R (R Z2694 u114 114) u120 120) u124 124),Z3877⟩⟩,⟨⟨⟨Z261,(R (R Z4158 u56 56) u120 120),Z261,Z261⟩,Z1008,(R u37 Z1907 37),Z3235⟩,⟨Z503,Z1184,(R u42 Z2238 42),Z3452⟩,⟨Z674,Z1487,Z2460,Z3716⟩,⟨Z809,Z1606,(R u62 (R u50 Z2770 50) 62),Z3953⟩⟩,⟨⟨(R u71 Z321 71),Z1056,Z2026,(R u62 Z3280 62)⟩,⟨(R Z540 u67 67),(R Z1233 u120 120),(R u101 Z2304 101),Z3515⟩,⟨(R u7 Z719 7),(R u90 Z1527 90),(R u50 Z2551 50),Z3762⟩,⟨(R u50 Z880 50),Z1636,(R u57 Z2919 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z940 u3 3),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z3015 57)⟩,⟨Z387,Z1114,(R (R u42 Z2141 42) u58 58),Z3339⟩,⟨(R Z595 u92 92),Z1364,Z2370,Z3613⟩,⟨Z770,Z1564,Z2647,Z3859⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4106,(R Z163 u3 3),(R Z163 u3 3)⟩,Z974,Z1866,(R u62 Z3178 62)⟩,⟨Z467,(R u71 Z1158 71),(R u42 Z2224 42),Z3412⟩,⟨(R Z647 u69 69),Z1411,Z2414,Z3666⟩,⟨Z794,Z1588,(R u37 Z2710 37),Z3881⟩⟩,⟨⟨(R Z270 u5 5),(R Z1021 u92 92),(R u37 Z1912 37),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z515 u3 3),Z1196,(R u60 Z2243 60),Z3469⟩,⟨Z685,(R (R Z1498 u89 89) u125 125),Z2483,Z3733⟩,⟨(R u1 Z828 1),Z1611,(R (R (R Z2801 u114 114) u120 120) u126 126),Z3961⟩⟩,⟨⟨(R u7 Z336 7),(R Z1072 u69 69),(R (R Z2035 u39 39) u56 56),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z547,(R u57 Z1253 57),(R u42 Z2330 42),Z3530⟩,⟨(R u7 Z725 7),(R u90 Z1532 90),(R (R u50 Z2562 50) u58 58),Z3778⟩,⟨(R u90 Z892 90),(R Z1655 u92 92),(R u57 Z2923 57),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z907 90),(R u42 Z1723 42),(R u57 Z2928 57)⟩,⟨(R u7 Z342 7),Z1088,(R u57 (R u42 Z2070 42) 57),Z3320⟩,⟨Z570,Z1341,(R u62 Z2339 62),Z3572⟩,⟨(R u71 Z745 71),(R u90 Z1543 90),Z2594,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,Z1818,(R u60 (R Z3078 u58 58) 60)⟩,⟨(R u65 Z418 65),Z1128,Z2188,Z3372⟩,⟨Z605,(R (R Z1388 u89 89) u92 92),Z2385,Z3619⟩,⟨Z776,Z1571,(R u60 Z2656 60),Z3864⟩⟩,⟨⟨⟨Z182,Z4140,Z182,Z182⟩,Z989,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u62 (R Z3184 u58 58) 62)⟩,⟨(R u90 Z480 90),(R u71 Z1169 71),(R u60 Z2229 60),Z3427⟩,⟨Z656,Z1450,Z2437,Z3690⟩,⟨Z799,Z1594,(R u101 Z2736 101),Z3940⟩⟩,⟨⟨Z293,Z1034,(R u101 Z1936 101),(R u62 Z3267 62)⟩,⟨Z525,Z1210,(R (R Z2270 u106 106) u124 124),Z3495⟩,⟨Z703,(R u62 Z1509 62),(R u57 (R u50 Z2490 50) 57),Z3753⟩,⟨(R (R Z859 u89 89) u113 113),Z1628,Z2824,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,(R u42 Z1730 42),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z362 71),Z1098,(R u42 Z2119 42),Z3324⟩,⟨Z576,Z1347,(R u62 Z2343 62),Z3589⟩,⟨(R u71 Z751 71),Z1556,Z2616,Z3825⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z954,Z1839,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u42 Z444 42),(R u7 Z1137 7),Z2195,Z3384⟩,⟨(R Z625 u5 5),(R (R Z1392 u92 92) u123 123),Z2392,Z3649⟩,⟨Z780,Z1580,(R u50 Z2663 50),Z3874⟩⟩,⟨⟨⟨Z187,Z4148,Z187,Z187⟩,Z996,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3232⟩,⟨Z496,(R u71 Z1175 71),(R u60 (R u42 Z2235 42) 60),Z3439⟩,⟨Z668,Z1470,Z2456,Z3710⟩,⟨Z803,Z1603,(R u62 (R u50 Z2758 50) 62),Z3945⟩⟩,⟨⟨(R u7 Z305 7),(R Z1049 u5 5),(R u101 Z1941 101),Z3274⟩,⟨Z532,Z1222,(R u37 Z2291 37),Z3506⟩,⟨(R u7 Z713 7),(R u62 Z1516 62),(R u57 Z2506 57),Z3758⟩,⟨(R u50 Z871 50),Z1632,Z2850,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4034,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,Z1773,(R u57 Z3012 57)⟩,⟨(R u71 Z368 71),Z1102,(R u42 Z2135 42),Z3331⟩,⟨Z583,Z1361,(R u62 (R u42 Z2348 42) 62),Z3608⟩,⟨Z765,Z1560,(R (R Z2642 u113 113) u123 123),Z3837⟩⟩,⟨⟨⟨Z155,Z4074,Z155,Z155⟩,(R Z966 u67 67),Z1846,(R u57 Z3124 57)⟩,⟨(R u42 Z455 42),(R u7 Z1145 7),(R (R Z2220 u105 105) u123 123),Z3390⟩,⟨Z632,Z1402,(R Z2404 u39 39),Z3661⟩,⟨Z788,Z1584,(R (R (R Z2695 u114 114) u120 120) u124 124),Z3878⟩⟩,⟨⟨⟨Z262,Z4161,Z262,Z262⟩,(R Z1017 u92 92),(R u37 Z1908 37),Z3236⟩,⟨Z509,Z1187,(R u60 (R u42 Z2239 42) 60),Z3454⟩,⟨Z675,(R (R Z1495 u89 89) u125 125),Z2461,Z3718⟩,⟨Z811,Z1607,(R u62 (R u50 Z2771 50) 62),Z3955⟩⟩,⟨⟨(R u71 Z330 71),Z1058,Z2029,(R u60 Z3283 60)⟩,⟨(R Z541 u67 67),(R u57 Z1248 57),(R u101 Z2311 101),Z3519⟩,⟨(R u7 Z720 7),Z1528,(R u50 Z2553 50),Z3763⟩,⟨(R u50 Z883 50),Z1641,(R u57 Z2920 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z942 u3 3),Z1799,(R u60 (R Z3073 u58 58) 60)⟩,⟨(R u1 Z389 1),Z1121,(R (R u42 Z2142 42) u58 58),Z3341⟩,⟨(R Z596 u92 92),Z1365,(R (R Z2376 u106 106) u126 126),Z3614⟩,⟨Z771,Z1565,(R u60 (R u50 Z2649 50) 60),Z3860⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4107,(R Z164 u3 3),(R Z164 u3 3)⟩,Z976,Z1868,(R u62 (R Z3179 u58 58) 62)⟩,⟨(R u90 Z469 90),(R u71 Z1161 71),(R u42 Z2225 42),Z3413⟩,⟨(R Z649 u69 69),(R u60 Z1412 60),Z2418,Z3668⟩,⟨Z795,Z1589,(R u37 Z2712 37),Z3882⟩⟩,⟨⟨Z284,(R Z1022 u92 92),(R u37 Z1913 37),(R Z3262 u123 123)⟩,⟨(R Z519 u3 3),Z1199,Z2254,Z3475⟩,⟨Z699,Z1500,Z2484,Z3735⟩,⟨Z833,Z1612,(R (R (R Z2805 u114 114) u120 120) u126 126),Z3963⟩⟩,⟨⟨(R u7 Z338 7),Z1076,Z2052,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z551,(R u57 Z1254 57),(R u62 Z2332 62),Z3531⟩,⟨(R u71 Z733 71),Z1534,(R (R u50 Z2563 50) u58 58),Z3780⟩,⟨(R u90 Z895 90),Z1656,(R u57 Z2924 57),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4002,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z913 u114 114),(R u50 (R u42 Z1726 42) 50),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u7 Z343 7),Z1089,(R u57 (R u42 Z2074 42) 57),Z3321⟩,⟨Z571,Z1342,(R u42 Z2340 42),Z3574⟩,⟨(R u71 Z746 71),Z1553,Z2600,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,Z948,Z1819,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z424 65),Z1129,Z2191,Z3373⟩,⟨Z609,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2386,Z3620⟩,⟨Z777,Z1572,Z2657,Z3866⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,Z992,(R u101 Z1891 101),Z3211⟩,⟨(R u90 Z483 90),(R u71 Z1171 71),(R u60 Z2231 60),Z3433⟩,⟨Z661,Z1452,Z2439,Z3696⟩,⟨Z800,Z1595,(R u101 Z2742 101),Z3941⟩⟩,⟨⟨(R Z295 u69 69),(R Z1044 u5 5),(R u101 Z1937 101),(R u62 Z3268 62)⟩,⟨Z526,Z1213,(R (R Z2275 u106 106) u124 124),Z3500⟩,⟨Z704,(R u62 Z1510 62),(R u57 (R u50 Z2493 50) 57),Z3754⟩,⟨Z864,Z1629,(R (R Z2829 u39 39) u56 56),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4012,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z921,(R u50 (R u42 Z1732 42) 50),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z363 71),Z1099,(R u42 Z2122 42),Z3325⟩,⟨Z577,Z1349,(R u62 Z2345 62),Z3591⟩,⟨Z758,Z1557,Z2618,Z3830⟩⟩,⟨⟨⟨Z152,Z4067,Z152,Z152⟩,Z958,Z1842,(R u57 Z3116 57)⟩,⟨(R u42 Z447 42),(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3385⟩,⟨Z626,(R (R Z1393 u89 89) u123 123),Z2394,Z3651⟩,⟨Z782,Z1581,(R u60 Z2667 60),Z3875⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4149 u56 56) u120 120),(R Z189 u67 67),(R Z189 u67 67)⟩,Z997,Z1905,Z3233⟩,⟨Z497,Z1182,(R u42 Z2236 42),Z3443⟩,⟨Z671,Z1472,Z2458,Z3712⟩,⟨Z804,Z1604,(R u50 Z2760 50),Z3948⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1051,Z2011,(R u62 (R u60 Z3276 60) 62)⟩,⟨Z535,Z1225,(R u37 Z2294 37),Z3509⟩,⟨(R u7 Z714 7),(R u62 Z1520 62),(R u50 Z2544 50),Z3759⟩,⟨Z876,Z1634,(R (R Z2855 u103 103) u120 120),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4035,(R u1 Z38 1),(R u1 Z38 1)⟩,Z935,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3013 57)⟩,⟨(R u71 Z370 71),Z1106,(R (R u42 Z2138 42) u58 58),Z3333⟩,⟨Z585,Z1362,(R u62 Z2349 62),Z3610⟩,⟨Z768,Z1562,(R (R Z2644 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨Z158,(R (R Z4075 u56 56) u120 120),Z158,Z158⟩,(R Z969 u67 67),Z1852,(R u62 Z3166 62)⟩,⟨(R u42 Z458 42),(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3397⟩,⟨Z635,(R u60 Z1403 60),(R Z2406 u39 39),Z3663⟩,⟨Z790,Z1585,Z2700,Z3879⟩⟩,⟨⟨⟨Z264,(R (R Z4164 u56 56) u120 120),Z264,Z264⟩,(R Z1018 u92 92),(R u37 Z1910 37),(R (R Z3258 u123 123) u125 125)⟩,⟨Z512,Z1193,(R u60 Z2240 60),Z3455⟩,⟨Z678,(R (R Z1496 u89 89) u125 125),Z2464,Z3719⟩,⟨(R u1 Z814 1),Z1608,(R u62 Z2773 62),(R (R Z3956 u56 56) u120 120)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1060,(R (R Z2032 u39 39) u56 56),Z3300⟩,⟨(R Z545 u67 67),(R u57 Z1250 57),(R u101 Z2317 101),Z3524⟩,⟨(R u7 Z722 7),Z1529,(R u50 Z2557 50),Z3775⟩,⟨(R Z885 u26 26),(R Z1653 u92 92),(R u57 Z2921 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4046 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z943 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 (R Z3074 u58 58) 60)⟩,⟨(R u1 Z398 1),Z1123,(R (R u42 Z2143 42) u58 58),Z3351⟩,⟨(R Z597 u92 92),Z1366,(R (R Z2380 u106 106) u126 126),Z3615⟩,⟨Z773,Z1566,(R u50 Z2650 50),Z3861⟩⟩,⟨⟨⟨Z178,Z4109,Z178,Z178⟩,Z977,Z1869,(R u62 (R Z3180 u58 58) 62)⟩,⟨(R u90 Z472 90),(R u71 Z1163 71),(R u60 (R u42 Z2226 42) 60),Z3417⟩,⟨(R Z651 u69 69),(R u60 Z1413 60),(R Z2432 u103 103),Z3670⟩,⟨Z796,Z1590,(R u37 Z2716 37),Z3883⟩⟩,⟨⟨Z285,Z1023,Z1931,(R (R Z3263 u123 123) u125 125)⟩,⟨Z520,(R Z1205 u56 56),Z2256,Z3477⟩,⟨Z700,Z1503,Z2485,Z3737⟩,⟨(R u65 Z840 65),Z1614,Z2806,Z3964⟩⟩,⟨⟨(R u7 Z339 7),Z1079,Z2055,Z3317⟩,⟨Z553,(R u90 Z1331 90),Z2333,Z3534⟩,⟨(R u71 Z736 71),(R u90 Z1537 90),(R (R u50 Z2565 50) u58 58),Z3784⟩,⟨(R u90 Z901 90),(R Z1657 u92 92),(R u57 Z2925 57),(R (R Z3995 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4005,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z917,(R u42 Z1727 42),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z344 7),Z1092,(R u57 Z2076 57),Z3322⟩,⟨Z572,Z1343,(R u62 (R u42 Z2341 42) 62),Z3577⟩,⟨(R u71 Z748 71),Z1554,Z2606,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,Z1830,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1132 7),Z2193,Z3380⟩,⟨(R Z620 u5 5),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2388,Z3644⟩,⟨Z778,Z1577,(R u60 (R u50 Z2661 50) 60),Z3868⟩⟩,⟨⟨⟨Z185,(R (R Z4143 u56 56) u120 120),Z185,Z185⟩,Z994,(R u101 Z1892 101),Z3226⟩,⟨(R Z488 u106 106),(R u71 Z1172 71),(R u60 Z2233 60),Z3434⟩,⟨Z662,Z1453,Z2444,Z3707⟩,⟨Z801,Z1597,(R (R Z2748 u113 113) u125 125),Z3943⟩⟩,⟨⟨(R Z296 u69 69),(R Z1046 u5 5),(R u101 Z1939 101),(R u60 Z3270 60)⟩,⟨Z529,Z1219,(R u37 Z2278 37),Z3501⟩,⟨(R u7 Z707 7),Z1514,(R u57 (R u50 Z2497 50) 57),Z3756⟩,⟨Z865,Z1630,(R (R Z2831 u39 39) u56 56),Z3975⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4013 u56 56) u120 120),Z35,Z35⟩,Z922,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z3010 57)⟩,⟨(R u71 Z365 71),Z1100,(R u42 Z2124 42),Z3327⟩,⟨Z579,Z1353,(R u62 (R u42 Z2346 42) 62),Z3596⟩,⟨Z759,Z1558,Z2620,Z3833⟩⟩,⟨⟨⟨Z153,Z4071,Z153,Z153⟩,Z961,Z1843,(R u57 Z3117 57)⟩,⟨Z451,(R u7 Z1141 7),(R Z2218 u105 105),Z3386⟩,⟨Z628,Z1399,Z2398,Z3656⟩,⟨Z785,Z1582,Z2683,Z3876⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4152,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1002,(R u37 Z1906 37),Z3234⟩,⟨Z499,Z1183,(R u60 (R u42 Z2237 42) 60),Z3449⟩,⟨Z673,Z1473,Z2459,Z3713⟩,⟨Z808,Z1605,(R u62 Z2762 62),Z3952⟩⟩,⟨⟨(R u71 Z320 71),Z1054,Z2022,(R u62 (R u60 Z3277 60) 62)⟩,⟨Z538,(R Z1231 u120 120),Z2299,Z3512⟩,⟨(R u7 Z716 7),(R Z1521 u26 26),(R u50 Z2547 50),Z3760⟩,⟨(R u50 Z877 50),Z1635,(R (R Z2856 u103 103) u120 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z938 u3 3),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z3014 57)⟩,⟨Z386,Z1109,(R (R u42 Z2140 42) u58 58),Z3335⟩,⟨(R Z593 u92 92),Z1363,Z2359,Z3612⟩,⟨Z769,Z1563,(R (R Z2646 u113 113) u123 123),Z3858⟩⟩,⟨⟨⟨Z161,Z4078,Z161,Z161⟩,Z970,Z1853,(R u62 Z3167 62)⟩,⟨(R Z461 u26 26),(R u7 Z1149 7),Z2223,Z3401⟩,⟨Z641,(R u60 Z1404 60),(R Z2408 u39 39),Z3665⟩,⟨Z791,Z1586,(R u37 Z2703 37),Z3880⟩⟩,⟨⟨(R Z269 u5 5),(R Z1020 u92 92),(R u37 Z1911 37),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z514 u3 3),Z1194,(R u60 Z2242 60),Z3458⟩,⟨Z683,(R Z1497 u125 125),Z2473,Z3722⟩,⟨(R u1 Z823 1),Z1609,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3960⟩⟩,⟨⟨Z334,Z1067,(R (R Z2034 u39 39) u56 56),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z546,(R u57 Z1251 57),Z2329,Z3528⟩,⟨(R u7 Z723 7),(R u90 Z1531 90),(R u50 Z2560 50),Z3776⟩,⟨Z891,(R Z1654 u92 92),(R u57 Z2922 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u60 (R Z3075 u58 58) 60)⟩,⟨Z410,Z1124,Z2170,Z3353⟩,⟨(R Z598 u92 92),Z1367,Z2382,Z3616⟩,⟨Z774,Z1568,(R u50 Z2651 50),Z3862⟩⟩,⟨⟨⟨Z179,(R (R Z4110 u56 56) u120 120),Z179,Z179⟩,Z982,Z1870,(R u62 (R Z3181 u58 58) 62)⟩,⟨Z477,(R u71 Z1165 71),(R u42 Z2227 42),Z3424⟩,⟨Z652,(R u60 Z1414 60),(R Z2434 u103 103),Z3675⟩,⟨Z797,Z1591,(R u37 Z2719 37),Z3885⟩⟩,⟨⟨Z287,Z1028,(R u101 Z1932 101),Z3264⟩,⟨Z522,(R Z1206 u56 56),Z2258,Z3479⟩,⟨Z701,(R u62 Z1504 62),Z2486,Z3739⟩,⟨(R u65 Z843 65),Z1618,Z2817,Z3965⟩⟩,⟨⟨(R u7 Z340 7),Z1080,(R (R Z2060 u103 103) u120 120),Z3318⟩,⟨Z567,(R u122 (R u90 Z1334 90) 122),(R u62 (R u42 Z2335 42) 62),Z3546⟩,⟨(R u71 Z739 71),(R u90 Z1538 90),(R (R u50 Z2566 50) u58 58),Z3786⟩,⟨Z902,(R Z1658 u92 92),(R u57 Z2926 57),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
