import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2158014 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 12953575585) (lf 16175145189)) (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 1925327) (lf 1007735)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 122609976533143) (lf 2089185)) (node (node (lf 990879889489084556) (lf 17047404630) (lf 990879889489084556) (lf 990879889489084556)) (lf 12416622745) (lf 140202833862871) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 97926090784102505085681668) (lf 130857723322538)) (node (node (lf 2214731785) (lf 11274936360) (lf 2214731785) (lf 2214731785)) (lf 130304007577765) (lf 15906611405) (lf 2007221)) (node (node (lf 100615985488019) (lf 12885549120) (lf 100615985488019) (lf 100615985488019)) (lf 134152768102564) (lf 14564384981) (lf 3350935)) (node (lf 14966841503) (lf 4362559533) (lf 7181475939) (lf 3211591))) (node (node (node (lf 1237127) (lf 12080021511) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 1630279) (lf 139104396091621)) (node (node (lf 10134659219) (lf 126455380754476) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 62128917192721) (lf 17114783927)) (node (node (lf 84628054252200188107194376) (lf 16913031292) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855785096552431766) (lf 8255168603) (lf 3358995)) (node (lf 106113677910169) (lf 8388976669) (lf 1099008066820014244) (lf 3391829))) (node (node (node (lf 92919001325701) (lf 92369177608216) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 128106595147913) (lf 9372026984762366017742)) (node (node (lf 99516071190675) (lf 126455917625396) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 51132995510293) (lf 1108019664322756792)) (node (node (lf 1269787) (lf 16107044943) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 139103322218709) (lf 3375401)) (node (lf 2886000675) (lf 140200686117047) (lf 57731273498697) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 565315) (lf 15638241449)) (node (node (lf 647185) (lf 13892812828) (lf 647185) (lf 647185)) (lf 10994736881380318609451) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 47832447000599) (lf 12482895930) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 1108007568553853078) (lf 2072769)) (node (node (lf 4228128799) (lf 17047486560) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 1843297) (lf 3244349))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 8412526037914533249156) (lf 112713432342661) (lf 68726792478821)) (node (node (lf 82209907429036952849055752) (lf 125355600674856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1062946280693907596) (lf 647239) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 123158187999296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 14564384969) (lf 3547567)) (node (lf 53330676293663) (lf 3959857181) (lf 1876069) (lf 3408201))) (node (node (node (lf 22541666164741) (lf 12483354682) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 98531217821735768159698950) (lf 139104127590573)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 132505178579089) (lf 2023657)) (node (node (lf 101715094462601) (lf 116561655005256) (lf 101715094462601) (lf 101715094462601)) (lf 9076653869361651826838) (lf 1810525) (lf 3375385)) (node (lf 106113677893777) (lf 35738356211759) (lf 108203214782563847118798886) (lf 3539285))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826474012186542088) (lf 8560262138234951729288) (lf 1974385)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 91880723694654925561987088) (lf 12544200349672429617172) (lf 13946297033705294348346)) (node (node (lf 102814874558611) (lf 2080847) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 139103322218653) (lf 3506473)) (node (lf 11476967587) (lf 140200551866543) (lf 57731273269289) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 1614019) (lf 15638012073)) (node (node (lf 1302673) (lf 17046929436) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 6241755205) (lf 811059)) (node (node (lf 84022336846697872777953286) (lf 125356808634426) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 48934106603545) (lf 1144052859925168320)) (node (node (lf 6375858207) (lf 17047519332) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 12986944728738600517664) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 117111747289221) (lf 68727060930637)) (node (node (lf 11879456905) (lf 17047027752) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 1695943) (lf 7986798647)) (node (node (lf 13745439023113) (lf 138551351017536) (lf 13745439023113) (lf 13745439023113)) (lf 65425170161703) (lf 14564368585) (lf 3178765)) (node (lf 35736342700049) (lf 4362510381) (lf 13134568226422340206628) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 14362402902) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 46731190542357) (lf 13087703092) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 5839167571) (lf 16577798329)) (node (node (lf 101715631349897) (lf 131954818023496) (lf 101715631349897) (lf 101715631349897)) (lf 31339772813353) (lf 53332555767885) (lf 3490073)) (node (lf 123705863905425) (lf 11732417495893935505438) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 7379382255801213173892) (lf 117657945423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447402149) (lf 745551) (lf 62129722499121)) (node (node (lf 99516071190661) (lf 12214460470) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 1098997070629994644) (lf 1711436586065690716)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 139103053652125) (lf 3178801)) (node (lf 29139809902627) (lf 9371810785588751483038) (lf 62129453998121) (lf 3391845)))) (node (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 55531042054213) (lf 109412288176133265261609002)) (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 97318390292621) (lf 15906513101) (lf 2015476)) (node (node (lf 118207768879251) (lf 17047175226) (lf 118207768879251) (lf 118207768879251)) (lf 3825639445) (lf 53332287332425) (lf 3227907)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 15101305049) (lf 3547567))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 7822338331541218279556) (lf 132507057873125)) (node (node (lf 14027202705) (lf 13087637548) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 53331750395977) (lf 2023639)) (node (node (lf 31337759285257) (lf 15033983072) (lf 31337759285257) (lf 31337759285257)) (lf 93696104730989123407855638) (lf 14564270233) (lf 3260687)) (node (lf 87045020344130017658339344) (lf 8389140525) (lf 1099008067021611204) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322024707362447494) (lf 99135754527523827993837576) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 5839151123) (lf 2007225)) (node (node (lf 7969822190145161576596) (lf 14362001487) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 123709890977949) (lf 3359011)) (node (lf 8265006124671624741008) (lf 106115691405471) (lf 1108013067185733798) (lf 3244383))) (node (node (node (lf 9887797121271134789636) (lf 17046896664) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 6789194545579406164104) (lf 1679555) (lf 13577312605488510795824)) (node (node (lf 117110136348821) (lf 125356540198966) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 103367511432038939215151174) (lf 17114587327)) (node (node (lf 121506572230805) (lf 17047388244) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703129) (lf 53332690001951) (lf 3473717)) (node (lf 55528357437477) (lf 4362592289) (lf 132506789404841) (lf 3539301))))) (node (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 12953526449) (lf 132506789388489)) (node (node (lf 95118293049477) (lf 102265050841116) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 1794243) (lf 974947)) (node (node (lf 30238247673875) (lf 12482797626) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 1108007568621101254) (lf 2089153)) (node (node (lf 990878240020267148) (lf 125359358771296) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115288604825) (lf 123710025162911) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 97926681079912863791333380) (lf 1941613)) (node (node (lf 3288473609) (lf 13892911144) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 14832738445) (lf 16980549861)) (node (node (lf 118209782145171) (lf 13893107776) (lf 118209782145171) (lf 118209782145171)) (lf 134152768102548) (lf 119311441764505) (lf 3449251)) (node (lf 1318945) (lf 4362559517) (lf 6778806307) (lf 3227975))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (lf 96218610196643) (lf 56630687899719) (lf 132507057823917)) (node (node (lf 10403094675) (lf 131952938975276) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 101553901283135817486237712) (lf 16577781975)) (node (node (lf 84122774184073) (lf 2080835) (lf 84122774184073) (lf 84122774184073)) (lf 1107989974287311014) (lf 14967087323) (lf 3178773)) (node (lf 88521223381137) (lf 11658900732827557789724) (lf 1892455) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 94568200896536) (lf 110511187370117) (lf 110511187370117)) (lf 89462576903014139050622984) (lf 8560262142083443769540) (lf 8855513644349823500462)) (node (node (lf 117108257235091) (lf 131953475846196) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 12544200349672429731908) (lf 8389615723)) (node (node (lf 10404369013426501156891) (lf 16107823216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288719541) (lf 123709890928797) (lf 3408169)) (node (lf 6644097059) (lf 105015911309487) (lf 57731273498665) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 581699) (lf 16175145161)) (node (node (lf 647199) (lf 117658213859356) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 1679437) (lf 1007699)) (node (node (lf 47830836371475) (lf 116560715481146) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 1777753) (lf 1974497)) (node (node (lf 6375612447) (lf 126459138850916) (lf 6375612447) (lf 6375612447)) (lf 7084382990303170461848) (lf 53332690051153) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 125908377215173) (lf 68727060930661)) (node (node (lf 10805715085) (lf 126455112319016) (lf 10805715085) (lf 10805715085)) (lf 1062944631225090188) (lf 778319) (lf 16443416757)) (node (node (lf 7896026205551422750854) (lf 125357211287616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772698647) (lf 119311441666201) (lf 3383707)) (node (lf 35736342732825) (lf 8389091381) (lf 57731139018789) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 12885426183) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 127008023060679) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 102266661453876) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 123709085524113) (lf 2023641)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220062870) (lf 53332555817045) (lf 3408153)) (node (lf 123705863938193) (lf 35738356211743) (lf 108203214755541699262988326) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 105563317338136) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582280) (lf 8560262142083443769480) (lf 62129856946257)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 1098999269854716100) (lf 2072701)) (node (node (lf 120409073885339) (lf 2080975) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 139103053717709) (lf 3522857)) (node (lf 11476983971) (lf 140200551866527) (lf 62129454227529) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 1630403) (lf 8855486620552901755048)) (node (node (lf 1433745) (lf 94569274638376) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 7315497029) (lf 679987)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 53332287348809) (lf 3162371)) (node (node (lf 10805829787) (lf 131956831289446) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 12986944728738332016672) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 125907840311429) (lf 68727060930605)) (node (node (lf 14026940553) (lf 98967589650476) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 1827023) (lf 7986667575)) (node (node (lf 31337759301653) (lf 17047224384) (lf 31337759301653) (lf 31337759301653)) (lf 65425170161687) (lf 14564368537) (lf 3162383)) (node (lf 53328528744465) (lf 4362510365) (lf 13134550210374361710628) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 1646665) (lf 62129856929895)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 6107603027) (lf 16577667257)) (node (node (lf 119309428072601) (lf 138551887888456) (lf 119309428072601) (lf 119309428072601)) (lf 31339772813337) (lf 68725987057749) (lf 3522841)) (node (lf 123708011454617) (lf 11732412989545260630046) (lf 1108016365787996358) (lf 3490135))) (node (node (node (lf 7379454313395251101828) (lf 123155503644696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168335497) (lf 876623) (lf 13577312605488510992464)) (node (node (lf 117108257235077) (lf 13893025846) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849705) (lf 1098999269653250196) (lf 139104597410012)) (node (node (lf 88521223397525) (lf 126458065109076) (lf 88521223397525) (lf 88521223397525)) (lf 12416639145) (lf 9298167940976811344076) (lf 3375413)) (node (lf 55528088969251) (lf 9371810785588483047582) (lf 15638257893) (lf 3424613)))) (node (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 46734143692805) (lf 16040960235)) (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 130304007577771) (lf 14832738501) (lf 2072821)) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (lf 3557072917) (lf 53332287332377) (lf 3252619)) (node (node (lf 12819095707) (lf 17047617648) (lf 12819095707) (lf 12819095707)) (lf 12550750362) (lf 15101206689) (lf 3178821))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 8412634141899923931268) (lf 132507057873069)) (node (node (lf 7674638256168252833928) (lf 13892943916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 62128917192781) (lf 2023607)) (node (node (lf 84628054252200188107210772) (lf 15301640259) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104703966975552176150) (lf 1794139) (lf 3293455)) (node (lf 88521357631641) (lf 8389140509) (lf 1099008067021611172) (lf 3342667))) (node (node (node (lf 84122371432581) (lf 16912539772) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707295297670) (lf 99135754527527676485877768) (lf 132507192058031)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 1744981) (lf 16443449529)) (node (node (lf 7969822186296669536392) (lf 15301640271) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 139103053766869) (lf 3309861)) (node (lf 8265006124671490523280) (lf 140200686117051) (lf 1108016365720617126) (lf 3277151))) (node (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123428) (lf 1794253) (lf 13577312605488242360368)) (node (node (lf 117110136283269) (lf 131953610063926) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 103367511432038939215151126) (lf 1148553160883421374)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 12953526453) (lf 12913153249393756454942) (lf 3506485)) (node (lf 29139809902597) (lf 4362543153) (lf 15638257865) (lf 3359079))))) (node (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 12953526433) (lf 132506789388457)) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 1925315) (lf 974931)) (node (node (lf 30238650343447) (lf 13087752250) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 1108007568621101206) (lf 2072817)) (node (node (lf 990879889489035404) (lf 131956428636256) (lf 990879889489035404) (lf 990879889489035404)) (lf 12953526441) (lf 140202699612375) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 117111747322053) (lf 62129722712165)) (node (node (lf 5435957257) (lf 116559507521576) (lf 5435957257) (lf 5435957257)) (lf 792728653582860428) (lf 8707854109071898083468) (lf 16980549813)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (lf 1098979476296204436) (lf 123709622509769) (lf 3482023)) (node (lf 35736342749209) (lf 8389140539) (lf 7181492323) (lf 3342663))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 98530627489893313900199942) (lf 139104396091565)) (node (node (lf 10403111059) (lf 138550008840236) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 114912724066449) (lf 16577781943)) (node (node (lf 119307280507029) (lf 2080963) (lf 119307280507029) (lf 119307280507029)) (lf 1107989974287310998) (lf 14832853147) (lf 3211543)) (node (lf 106113677893785) (lf 1564735) (lf 61029942616103) (lf 3473749))) (node (node (node (lf 110512261111941) (lf 98966247473176) (lf 110512261111941) (lf 110512261111941)) (lf 89464347826477860678582308) (lf 7969930299079227113608) (lf 9372026984762365821102)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 62125695639569) (lf 12544200349672429731860) (lf 8389615707)) (node (node (lf 87421711769747) (lf 16912449615) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 139103322218701) (lf 3424553)) (node (lf 87650737709102135901454371) (lf 105015911309471) (lf 62129454243913) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 680003) (lf 16175145129)) (node (node (lf 647215) (lf 123155772080156) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 5436448837) (lf 1007667)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 53332287348821) (lf 1974465)) (node (node (lf 4228112407) (lf 131956697071716) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855876) (lf 117111478853765) (lf 62129722662989)) (node (node (lf 14026940557) (lf 131952670539816) (lf 14026940557) (lf 14026940557)) (lf 1062946280693858444) (lf 909391) (lf 2023543)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 14564384921) (lf 3178761)) (node (lf 53328528777241) (lf 8389091373) (lf 59930162274341) (lf 3457353))) (node (node (node (lf 40134925950981) (lf 12886007872) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 7896134315035445444742) (lf 139104127393965)) (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 8855446076609906966728) (lf 2023609)) (node (node (lf 88520954912905) (lf 125357748158536) (lf 88520954912905) (lf 88520954912905)) (lf 1515577) (lf 68725987057755) (lf 3424537)) (node (lf 123708011454621) (lf 34638576148527) (lf 108203214782563847118569510) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 10201194520) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678565896) (lf 8560262142083443753096) (lf 62129856716849)) (node (node (lf 99516339658901) (lf 13087719478) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 990910679573102740) (lf 8389615725)) (node (node (lf 120409073868947) (lf 117661971955796) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 121510330736797) (lf 3195179)) (node (lf 93469629776035) (lf 140200551833775) (lf 62129454227497) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 1613893) (lf 1925227)) (node (node (lf 1695889) (lf 98967321215016) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 14027432133) (lf 13651140118577370775602)) (node (node (lf 87421443301523) (lf 131953878499386) (lf 87421443301523) (lf 87421443301523)) (lf 3557187621) (lf 53332287348761) (lf 3187075)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 12752216234) (lf 12986944727638820388896) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 125908377182341) (lf 68726792429645)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 1958095) (lf 2089207)) (node (node (lf 31338296188951) (lf 1695939) (lf 31338296188951) (lf 31338296188951)) (lf 93694038668630720082395158) (lf 15101272265) (lf 3211535)) (node (lf 53330676293657) (lf 8389140533) (lf 13134568224772871192612) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 99135754527527676485877828) (lf 62129856897071)) (node (node (lf 46730922074117) (lf 12080242740) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 5704933395) (lf 2007273)) (node (node (lf 6789122479188201341064) (lf 17047289928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 53332555767837) (lf 3195163)) (node (lf 8265006124671624773784) (lf 106115691405495) (lf 1108016365787996326) (lf 3539287))) (node (node (node (lf 7379454317793297612932) (lf 131951596797976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128104447402121) (lf 12175328519692063703106) (lf 13577312605488510992432)) (node (node (lf 99516339626117) (lf 116560447045686) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 1761367) (lf 17114718431)) (node (node (lf 88521223397517) (lf 131955623329876) (lf 88521223397517) (lf 88521223397517)) (lf 12416639129) (lf 1826911) (lf 3391797)) (node (lf 55528894275619) (lf 1581121) (lf 128108608659657) (lf 3457381)))) (node (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 55531042086981) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 13087604776) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 15906480325) (lf 2007269)) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (lf 11363446580124630417428) (lf 48933972287513) (lf 3293443)) (node (node (lf 12819095703) (lf 17047715964) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 8302034753247350751392) (lf 3195205))) (node (node (node (lf 581639) (lf 11275395112) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 8412670170696942895236) (lf 130307900350637)) (node (node (lf 1543675923) (lf 117659287601196) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 62128917192777) (lf 17114783975)) (node (node (lf 84628054252196339615170568) (lf 16107724912) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407757334) (lf 6241869851) (lf 3326223)) (node (lf 106113677910173) (lf 8389042221) (lf 1062977070777794724) (lf 3342673))) (node (node (node (lf 92918464454789) (lf 2080775) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 99135754527527676485861384) (lf 140203773485287)) (node (node (lf 83418980732527781374738436) (lf 123157382692916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695672361) (lf 46734814781461) (lf 1908953)) (node (node (lf 7969822190145161576584) (lf 15302516836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 121510733455517) (lf 3309863)) (node (lf 1335331) (lf 106115691372719) (lf 1908841) (lf 3318163))) (node (node (node (lf 95117487743109) (lf 94568469331996) (lf 95117487743109) (lf 95117487743109)) (lf 8560081976655523119240) (lf 1925325) (lf 13577312604388730732592)) (node (node (lf 7822230218758660702340) (lf 138550679928886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607917) (lf 103367511405016791359471638) (lf 2089213)) (node (node (lf 720662262378037388) (lf 131955757547606) (lf 720662262378037388) (lf 720662262378037388)) (lf 101716973658265) (lf 12913148743045081579550) (lf 3522869)) (node (lf 55528894308389) (lf 11806208975238511067168) (lf 15638257833) (lf 3408231))))) (node (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 869299194036617376) (lf 15638241481)) (node (node (lf 918828892453707908) (lf 13087506460) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994520702001000833058) (lf 1925339) (lf 974899)) (node (node (lf 47830836387863) (lf 109963645616186) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497287824) (lf 1108004270018969750) (lf 2072801)) (node (node (lf 2214846487) (lf 138553498501216) (lf 2214846487) (lf 2214846487)) (lf 12953526425) (lf 9371954918371161129118) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3195259) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855906) (lf 125907840344261) (lf 68727060930667)) (node (node (lf 3288604689) (lf 123156577386536) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907620) (lf 663631) (lf 16443547861)) (node (node (lf 6715326495144419672198) (lf 117660629778496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 134152566636692) (lf 15101272279) (lf 3514795)) (node (lf 53328528793625) (lf 3959857197) (lf 6913024035) (lf 3375433))) (node (node (node (lf 1122313) (lf 12482723847) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 98531217785703672605851654) (lf 132507057627309)) (node (node (lf 84672462880915) (lf 17047060524) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 123709085556881) (lf 16577650871)) (node (node (lf 119307817394327) (lf 13422420040) (lf 119307817394327) (lf 119307817394327)) (lf 1107986675685179542) (lf 122060556427418) (lf 3326231)) (node (lf 123705863938201) (lf 35738356244535) (lf 108203214782563847118798918) (lf 3490133))) (node (node (node (lf 92919001391241) (lf 100065759117336) (lf 92919001391241) (lf 92919001391241)) (lf 89464347790445215167578120) (lf 8560226109437932765320) (lf 9372026984762097385646)) (node (node (lf 117108525670547) (lf 17047126068) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446929) (lf 12544182333624451366932) (lf 8389615675)) (node (node (lf 102815008792731) (lf 16913129596) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 123709890863261) (lf 3457321)) (node (lf 11208532131) (lf 140200551866551) (lf 62129454243881) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 811075) (lf 132506789159081)) (node (node (lf 9961593105864873607174) (lf 138548935098396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 7315529805) (lf 811091)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 48934106603593) (lf 1843393)) (node (node (lf 6375596055) (lf 138553766936676) (lf 6375596055) (lf 6375596055)) (lf 8254906427) (lf 12986944728738600517712) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 125907571875973) (lf 62129722662957)) (node (node (lf 10805715081) (lf 138549740404776) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 1712335) (lf 7986798679)) (node (node (lf 18143619768341) (lf 131954281152576) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 15101272277) (lf 3227913)) (node (lf 53330676293661) (lf 8389091357) (lf 13134568226422340206660) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 1695879) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427555) (lf 8486430125394151096454) (lf 9298240007368016167116)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 8855446076609906966672) (lf 16577798361)) (node (node (lf 101715094446217) (lf 126457259802696) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558581) (lf 68725718605909) (lf 3473689)) (node (lf 106113677861009) (lf 34638576148511) (lf 108203214782563297027211302) (lf 3424599))) (node (node (node (lf 6198790635083801870468) (lf 116558433779736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 647245) (lf 62129722695761)) (node (node (lf 117108525703317) (lf 109963377180726) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 1098999269854716052) (lf 8389615709)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526455) (lf 139103053717661) (lf 3309867)) (node (lf 1351717) (lf 140200551833759) (lf 57731139051561) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 46734412161093) (lf 7449976939)) (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 97318390292645) (lf 14832771277) (lf 2023669)) (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 3825639461) (lf 48934106505241) (lf 3195139)) (node (node (lf 12819112095) (lf 17047535718) (lf 12819112095) (lf 12819112095)) (lf 12752216218) (lf 15101321425) (lf 3522881))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 8412670172896167502018) (lf 68726792429613)) (node (node (lf 14027071633) (lf 105564659515436) (lf 14027071633) (lf 14027071633)) (lf 4228243499) (lf 1712209) (lf 2023655)) (node (node (lf 31338296188949) (lf 14362894422) (lf 31338296188949) (lf 31338296188949)) (lf 93696104730989123407855654) (lf 15101272217) (lf 3244303)) (node (lf 53330676293649) (lf 4362444829) (lf 13134568226422339960868) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 16107233392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 99135164195684672269221896) (lf 13503516619794991923246)) (node (node (lf 46732801155093) (lf 13893009460) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 6107619411) (lf 2007257)) (node (node (lf 7969714099905612644488) (lf 14227767375) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 68725718556701) (lf 3178785)) (node (lf 8265006124671624773776) (lf 106115691405487) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 7379454317793767399558) (lf 138548666662936) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128105521160329) (lf 1695949) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 123157516910646) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 52232641372183) (lf 17114718399)) (node (node (lf 121506840682651) (lf 138552693194836) (lf 121506840682651) (lf 121506840682651)) (lf 106115288703145) (lf 53332690034775) (lf 3424565)) (node (lf 29140078370853) (lf 4362592305) (lf 16175145191) (lf 3506533)))) (node (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 55531042021381) (lf 16040943787)) (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 13758931085) (lf 2007253)) (node (node (lf 118209782161559) (lf 109964048269376) (lf 118209782161559) (lf 118209782161559)) (lf 101167217803412) (lf 53332287234073) (lf 3326211)) (node (lf 14966579351) (lf 4362559541) (lf 6913040483) (lf 3342661))) (node (node (node (lf 1122439) (lf 11543830572) (lf 1122439) (lf 1122439)) (lf 88858040197222780681601030) (lf 8412670172895966150788) (lf 139104127639725)) (node (node (lf 82814444134824463330082835) (lf 125355869110316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 53331750363153) (lf 17114783959)) (node (node (lf 84628054252200188107210760) (lf 16912449603) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015642742935) (lf 6376087635) (lf 3522833)) (node (lf 123705863954589) (lf 8389042205) (lf 1099005867796758692) (lf 3375445))) (node (node (node (lf 110510650499205) (lf 2080903) (lf 110510650499205) (lf 110510650499205)) (lf 22542605918217) (lf 119310502125705) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 125356405981236) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 48933972254741) (lf 1908921)) (node (node (lf 7969822190145161560200) (lf 15436734566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 139103053766813) (lf 3326247)) (node (lf 2617548835) (lf 106115691372703) (lf 62129454243941) (lf 3342687))) (node (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 1794255) (lf 16175194349)) (node (node (lf 7822230220957683957892) (lf 17047142454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833297) (lf 103367511432038939215052822) (lf 2089201)) (node (node (lf 990879889489084564) (lf 138552827412566) (lf 990879889489084564) (lf 990879889489084564)) (lf 12416622761) (lf 123710025195735) (lf 3359031)) (node (lf 55528088969221) (lf 12953575601) (lf 128108608430249) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267e1a7835710c9 0xf2c27d86930671 0x17224d0c10f0af2 0x12224d1c23d0caa) (w 0x13f24d2c55f0ae2 0x269e35981090a2a 0x52242c4850029 0x2724d4c2090432)) (q (w 0xaa20dfc1cb037e 0x20bc3ba49ab8722 0x26b63bf83388eeb 0x1eda3bbc7230eed) (w 0x26be23a87191042 0x20bc3e049b18002 0x1e5e39487969367 0x1de44dac8150fe9))) (q (q (w 0x1c624dcc5b1136f 0x1cd238dc0010e36 0x404787171052 0x26f641187929377) (w 0x1e3c4dfc8390efd 0x270e41c87fa9383 0x1a6c4e2c6b50d31 0x2726417882c938f)) (q (w 0x1f1a4e5c0470175 0x1ddc41847278e4e 0x273e11085ba939b 0x7ac12d49d18c86) (w 0x23c390873c93a7 0xab24eac7a50e7b 0x3e419349d780fe 0x276e0b3839693b3)))) (q (q (q (w 0x16439988250e59 0x206c34a49dd811e 0x277e393877a9037 0x1df24f0c82f0e95) (w 0x9342ec477d8e52 0x27961b083fc93c7 0xc8a3c3c7290f0d 0x1c0c4aa49e781d2)) (q (w 0x27ae4e4880e93d3 0x20b44f6c82f0fc5 0x27c629986e093df 0x1e543f4c7eb0fd1) (w 0x27d62b184ee93e7 0x4a24fbc41509e1 0x27e61a18347033a 0x11d439a88290f69))) (q (q (w 0x195432989fb811e 0x1dfc41c874893fb 0x20324ffc13b0eff 0x26fc3b0480d9072) (w 0x241442480149403 0x280e41187f2920b 0x1b823b6c8290ed9 0x27b43e04a058c0e)) (q (w 0xc8a503c59513db 0x20a43aa4a0981c2 0x282e22585d88eab 0x1412506c21704f9) (w 0x13442734a0f8d7e 0x1c8e39187e49423 0x11ac2348495087d 0x285610483209427))))) (q (q (q (q (w 0x27250bc82f0fe1 0x12c42354a1985e2 0x1c943bc4a1b895e 0x287e1ee8340943b) (w 0xb04510c1970139 0x287e1248a1e9447 0x28963fa88150f89 0x16ca513c3d90139)) (q (w 0x11a2514c31d136e 0x133a515c4110826 0x10962358469084a 0x16fa516c245068d) (w 0x20544194a2f8856 0x28ce2cd81d69463 0x1142212c4251425 0x141a51ac6b70d72))) (q (q (w 0x133a51bc44b0d86 0x286c234846b084e 0x28e634e86e09437 0xd1251dc6a50641) (w 0xa0a51ec6c107de 0x19042dd4a3f85f2 0x1a9410683209483 0x2916105827e9487)) (q (w 0xe5a523c2c70139 0x85c1414a49878a 0xed44624a4b85f2 0x1aec3704a4d8762) (w 0x2946077815a949f 0x139a529c3b510ed 0x14cc5284a5593be 0x295e124809c94a3)))) (q (q (q (w 0x1fea52cc3d50689 0x154c2ca47fb901a 0xa040f38282901b 0xec41cf88b494b7) (w 0xc8407289a894bb 0x26a61bf86a10646 0xd1252fc2070549 0x1aec1a24a6187ce)) (q (w 0x2996175809c94c7 0xe5c1cd8197148d 0x289a533c193148f 0x1c843dd4a2787ae) (w 0xe5a390c74708ea 0x523a3c16707ca 0xa341cd4a5f94be 0x5a40ba8a5e94d3))) (q (q (w 0xfa41f5809c94bf 0xbac1458a5e94d7 0x297e0dd8a47013a 0xe52536c3a1122d) (w 0x1ed423a4a6f87c6 0x29ce0b480c694e3 0xa3400a80e5018d 0x1b1c1a24a758736)) (q (w 0x29be1458a6e94ef 0x29bc53cc7470139 0x29f62b784ee94f7 0x1f0a519c1951465) (w 0x29fe41887c39046 0x71445b8a5f1201 0x1164052845494bf 0x2a0e26884fa9503)))))) (q (q (q (q (q (w 0x8fe12f81df047d 0x2a1605180a107f9 0x7560ea809103b5 0x199416782c90729) (w 0x20a438b41db8c36 0x2a1e2cf85b08593 0x11d2544c44b0a0d 0x27238ac7150f66)) (q (w 0x2723d9c0b50586 0x46c04e42f385e6 0x15fe2bf85029517 0x1a9c10e84350b7d) (w 0x1c4c4128742951b 0x9fa06ec00101ba 0x1e2a3a1c609043a 0xf4c3c5c739100e))) (q (q (w 0x1c11643d3811e 0xf541cb4227844e 0x2a3e41c87ca845b 0x2a4611c85e904d1) (w 0x2a4e2f1823904c9 0x2a563588239066d 0x1b0c22585f50bb1 0x2a6608f8346952f)) (q (w 0x2a6e2f884bd08b5 0x16c254ec28f0555 0x1fac3a84a9f8d12 0x2a8604282ac8ea3) (w 0x1cd404e82af011d 0x2a9612283429547 0x1292553c11f146d 0x139a015c4290056)))) (q (q (q (w 0xdc41a24aa981ae 0x1540a04aab823e 0x2ab2557c51d155b 0xf141a14aad835a) (w 0x146420c84e89563 0x16cc34784e69567 0x146c0da813a956b 0x2ae6023826c956f)) (q (w 0x2aee20c85eb0b6d 0x1b822c6c58d0275 0x2afe3088abd8a72 0x16ba560c11f0a0d) (w 0x285c3b14ac38b3e 0x27864f087c0958b 0x20543a74ac78282 0x1edc23a4ac98ece))) (q (q (w 0x2b3609183469597 0x2b3e11784410bb1 0x1eaa568c4bd0b29 0x6d422e83fd137a) (w 0x1c1c4c449bd897a 0x27ce4f9859495a7 0xc82556c0d11559 0x1d9256ac21b06ee)) (q (w 0x9341a147659046 0x2b663268aa095af 0xaaa392c7250ecd 0x4244d64adb810a) (w 0x23a395c72b0d66 0xd7449947358e6a 0x1ca63948752935b 0x2b423a6c8230e99))))) (q (q (q (q (w 0x28c43fa47538a3e 0x16ba518c6f10feb 0xbb404e4add8fea 0x110c2e54adf85f6) (w 0x2b8e30485be95c3 0xf641c9c1670725 0x424359833895cb 0x2ba612289f895cf)) (q (w 0x1d9a575c1fd1321 0x1a4c2724767943a 0x10645614a1d863a 0x2bb6184831c9587) (w 0x40c4dd4aef83fa 0x1aa456a4af1820a 0x2bce34584e495ab 0x26c257ac55309c9))) (q (q (w 0x26c257bc5a50b4e 0x172c2e3823b0ca6 0x2be62f2841b15ee 0x14e4308806d08d1) (w 0x2bf651285ae95f7 0x26c257fc7e50b29 0x1422580c6e50dc6 0x2882284c50508be)) (q (w 0x28861a383450596 0xcea581c3b1118d 0x1c240ea4b058612 0xe7c533891883ab) (w 0x217c4b587091266 0x26a40ea4a67815e 0x94013832683ab 0x239c0ea89a980de)))) (q (q (q (w 0x2bc42f894514ce 0x265a0eac7070d36 0xc8c4734a678d6e 0x70444889330766) (w 0x7540a681bb02a2 0x14a451b41d58d36 0x2a4c56285b0960f 0x9b2562c59f0bc6)) (q (w 0x1c42584c1fd0bda 0x26a2585c6e10c16 0x239c44886a10376 0x2bc42f83b50776) (w 0x24624d4c1d5133a 0x239c44888c714ea 0xed41dd83b9074a 0x1b8253ac85f128a))) (q (q (w 0x19453a4b0d86fe 0x6540c981d5133a 0xf0446349a99352 0x1a84190821314eb) (w 0x1bc1c281bd1122 0x2c3e05781c110be 0x267458783bf11cd 0x24cc0de889103aa)) (q (w 0xdec18f4b0f9352 0x9401383bf11ce 0x22440ea899d161e 0x7564d48933037a) (w 0x11d24d4c36f14c5 0x6f449947bb8f76 0x2c3e1d4839f1122 0x24ca588c3b51265))))))) (q (q (q (q (q (q (w 0x1ca589c8910766 0xedc01388c70426 0x6ec0a88891063e 0x754057885f029a) (w 0xdde1bb831e82a3 0x1b8258ac4191321 0xc9258bc7110d36 0x9c18f4b1986fe)) (q (w 0x217c0a8837f00e2 0x60a58dc1d5015e 0xa3c03889a50046 0x22444ce83990376) (w 0xecc1da8919118e 0x2c6c4738b0f0762 0x2bc42f894512d6 0x8e0ea8193032e))) (q (q (w 0x2bc012814d00e1 0x26961d988e6829b 0x1dc0dd81511122 0x7540a680af0046) (w 0x1c244ce402390be 0xddc47383bf02a3 0x70403b8071004e 0x24cc0de8891015e)) (q (w 0x1de42f81d5029a 0x5364c086b311fd 0x13c20eac37f063d 0x1ac447f43778a42) (w 0x8c03b4b0f932e 0x260435c85048047 0x287a03bc50b0a26 0x1c8c3e74a1f86d6)))) (q (q (q (w 0x1a623e7c5910e47 0x19642e94b1b8d7a 0xfac4ed46598d7a 0xbac17b809d13b7) (w 0x24cc2f6889b163b 0x1a2444288b70b5e 0x1bc448083bf077a 0x1fac41a87f70756)) (q (w 0x14342a984e30f8e 0x18ac426892309a2 0x2c8634f8924963f 0x1a844664b1f963e) (w 0xc6c54f4b1f963e 0x1fc44168af50de2 0x11b23f8c5530f82 0x20b629c861100da))) (q (q (w 0x1edc54fc8210e5d 0x1b8c584847500ae 0x18ac37883190dca 0x8bc02382669647) (w 0x24b42fd85d508da 0x208c3f985b10b3e 0x226c0fe8b231062 0x35c4358539105a)) (q (w 0x1a5c490891b1096 0x4f2133c91f0c56 0x402c88eb0206 0x1c643978a7b10d6) (w 0x226c41082f7105a 0x7d40fe83170f6e 0x221445b85b108ea 0xef434486e50dc6))))) (q (q (q (q (w 0xeac3788901077e 0x1f1c3f588350fee 0x1304328826715ea 0x203c33e8675096e) (w 0x1fc4417874b0ec6 0x248c490891b1096 0x154c31582d3109a 0x29ec4754267923e)) (q (w 0x22dc18e82f706a6 0xefc1de868d110a 0x1dec1d586f11202 0x2bd43e387eb106a) (w 0x154c426892301ae 0x57408084fc8e33 0x165437881a30d02 0x1fac3e587e3106a))) (q (q (w 0x1f043e38839105e 0xafc2ea472f8f7e 0x22140dd809d0f66 0x2bd406480d902be) (w 0x12dc05c84410e5e 0x20b41c48afb00da 0x226c38c886b0a72 0x177c2f685ab125a)) (q (w 0x107448f82670bba 0x1064268850d0aa6 0x1a5c4268923083e 0x233458f84150c56) (w 0x24a449786a11642 0x10543e084e284cf 0x1a744954719905e 0x1762133c2670e5f)))) (q (q (q (w 0x117e126828108be 0x11c47581090279 0x7bc13d8283049a 0x1dec378868d063a) (w 0x20bc3f5874b106a 0x35c57a87c10f8e 0x297a3d9c55309a2 0x5406f815f0386)) (q (w 0xeac44288b7042a 0xa0c52d83bf077a 0x24743d9886b00da 0x4aa3dbc84d1246) (w 0x70c0ae815f0182 0x24023e0c9db013a 0xefc44287c10756 0x1b4140824d0496))) (q (q (w 0xd0a3e0c84d1246 0x276e12685d50dee 0x1f04435835311d6 0x24b448f889b0f6e) (w 0x1a5c2ef85eb0bda 0x1b5436c862b09ea 0x3640dc47c18dae 0x7f42d841b981ae)) (q (w 0x1bc41de868905d2 0x1f1c3f588350fee 0x1d5c3b881b915ea 0x29c0478733104a) (w 0x19cc33e8579056a 0x1f8c407858f0b2a 0x1c443e087f1105e 0x99c37589211096)))))) (q (q (q (q (q (w 0x1344497872f0c56 0x249446689290aa6 0x2c82053c69f0d42 0x42447541b98a1a) (w 0x20b4035886b14f6 0x1fdc2da841508da 0x22dc57a87c70fd6 0xef418b8319110a)) (q (w 0x6e44268923077e 0x249426886a1119a 0x20b443542e98d3e 0x2bd427180d7082a) (w 0x1a0427e47578aa6 0x105423184410f96 0xc5c34485b505d2 0x1fdc1d586f11202))) (q (q (w 0x1f1c41c87eb106a 0x226c3db87570f7e 0x6e42ef85ed125a 0x134435088cd0c56) (w 0xba634f89250aa6 0x20b422887b310d5 0xc5c20a889b08c6 0x1a242d885af03fa)) (q (w 0x247441a87f70de2 0x154c27a884d1246 0x20a40dd8aa28b6b 0x15e408087b502b2) (w 0x1b8c27c84fd08ea 0x26ba3b8c6810dca 0x168c27c80010aee 0x1fcc2d886830b42)))) (q (q (q (w 0x1dc437888311046 0x11b40fe844100d2 0x226c435888508c6 0x33c06d80d9082a) (w 0x138c3ab80c901ae 0x16d43f587c715ea 0xba43f8882f0f9a 0x154c36c86d50dae)) (q (w 0x1a8449288cd09a2 0x248448d884b0d3e 0x18ac0dc884d1246 0x247c26084bb096e) (w 0x1c4c00042e9897a 0xba405345b5904a 0x6e449782670e5e 0x70c0c240a79252))) (q (q (w 0x20c437841b980fe 0x135c2bb84f884cf 0x1c4e34b89e285d3 0x1cbe181806b0501) (w 0x1a5c125865b0ba9 0x91c14681ec8cb7 0xa341524247840e 0x15d42824757840e)) (q (w 0x12f433e47718202 0x1ed626884fc8f67 0x5723dbc0670175 0xfbc04e47c1823e) (w 0x46c1a243ed87da 0x1f1e1808a1887df 0x2722c0c5810a05 0xd0c1eec3df07ba))))) (q (q (q (q (w 0xd0c08d8a5687bf 0x134427247cb868a 0x1a3c26e85b28fe3 0xc743b382648fe7) (w 0x10fe208843e8ecf 0xe5a4d7c07f02f9 0xc2454a45458a8a 0x1ce6403873893c7)) (q (w 0xf461e8878b011d 0x55a3c5c2d705ca 0x1fcc2714807808e 0xefc1d588829433) (w 0x187630e839494af 0xe5252fc1fd1319 0x10c1a04aa3851e 0x2c8604e8b1f8082))) (q (q (w 0x32418d8ab902bd 0x217c360834a9573 0xaa2591c0410086 0xd12251c4a10946) (w 0x140a092c6c7024a 0xa341ca4b258aea 0xbfc177809c964f 0xbfe41c881a85df)) (q (w 0x206e2d886910639 0x288a594c1230689 0x15d437d4a23816a 0x2cb602e82789657) (w 0x3f238bc7170001 0x1bea597c0c3005e 0xb243a24b318d82 0x1ce404742c98002)))) (q (q (q (w 0x134408484fa8e73 0x1b0c22585d29667 0x1d601f8074966b 0x1132227c413089d) (w 0x104c228444d8826 0x199e25a866688a3 0x1982332c4b50cc9 0x104421e4661896a)) (q (w 0x10ee208843a887b 0x161a21bc411086d 0x10c12d44b38966 0x956021825484b7) (w 0x95a2c3c4b50cc5 0x10c12c42578086 0x198e16289d284b3 0x4aa093c041024d))) (q (q (w 0x104094412b8082 0x133625784cc8253 0x1c2257c4af099d 0xfc0374071807e) (w 0x1ce01f807280df 0x279a21cc4110871 0x104c51a44cf8d56 0x279e1f38b3093a7)) (q (w 0x27422fcc5f90cb5 0xe4089465b8d52 0x111601e84448227 0x1122223c03d088d) (w 0xdc02b4449807a 0x16601b805880af 0x15ea210c4090841 0x12ac2be457b8956)))))))) (q (q (q (q (q (q (q (w 0x195e25686568afb 0x130a211c4090845 0xec12044c3894e 0x44601c81108483) (w 0x28ca4e8c6051495 0x18fc54e4a33816e 0x8fe01b823e946b 0x268a307c60f0e5d)) (q (w 0x1444599472f8d62 0x277601b89dc9347 0x76a509ca2b1425 0x146455641db896a) (w 0x103e2078af69497 0x2bc24d0c6b31341 0xdc43e540398072 0x1e2e171878a8f97))) (q (q (w 0x2ae2212ca2b0849 0x105c57c4a2b8632 0x186c33f8664953b 0x1c7c000467f8dee) (w 0x638e80008e3f 0x23a38ec737011d 0x1cec04747338e66 0x2a639f80a8811f)) (q (w 0x79205fc741017d 0x1ee423a41e58eb2 0x1866401861888eb 0x1a5239bc81d0d29) (w 0x209c3744695903e 0x2fe41c80be8dd3 0x18620f2c83903c9 0x20543d646199072)))) (q (q (q (w 0x1cfe40a87fe8e77 0x1eba3a0c8151025 0x1fac3e947598fd6 0x1cde41787368f5b) (w 0x1a523d5c8230f55 0x1e643b546959046 0x2a63cc80a88ed7 0x1e72399c8250e65)) (q (w 0x20a438b47999052 0x1e764148a708e2f 0x1e8a374c8290dd1 0x1f7400047a39042) (w 0x23e3ee808e8003 0x1d7a23ac7dd08e9 0x1e3438f475f8f1a 0x104620880148e3f))) (q (q (w 0x5223cc4790029 0x120c00a44138826 0x1e3649a80148907 0x523d7c8b90029) (w 0x251400a47b9913a 0x1f7644380148fa7 0x523f5c9370029 0x247400a47ff91a2)) (q (w 0x204e47680149007 0x5240ac9410029 0x24f400a481d9272 0x460088488802b) (w 0x1222004c0090911 0x102c22240138026 0x111e2058446888b 0x1112205c40b0891))))) (q (q (q (q (w 0x12a422344458952 0x102e254840a888f 0x113a224c84f0f19 0x12c4226444f8962) (w 0x11462588450889b 0x274a244c0430cc5 0xb3c33f46638962 0x104e02284128cff)) (q (w 0x1ee23c6c83f0f5d 0x217c3e947af907a 0x1f4e41d87dc8f73 0x1ffa3eec8510fd5) (w 0x213440147eb9086 0x200e42288128fff 0x2072409c85b1029 0x215c00a481590a6))) (q (q (w 0x207635989a2802b 0x2a72212ca1b0849 0x443ff481f8d62 0x24491828d051e) (w 0x8a2410c923051e 0x18ec32180130012 0x272411c2a9054a 0x2096145828d0892)) (q (w 0xcda0b6c16d0905 0xc2419c48278612 0x554291812a9053 0xe4c04e482f82be) (w 0xbec41cca270727 0x17405d483b85da 0x20fe1f38394907b 0x21160b383e50731)))) (q (q (q (w 0xd0a0b6c16d072d 0x8b213ac27504ee 0x1a9c34c427782d6 0x214e3ba878090a3) (w 0x95a42bc169072d 0xd143628395051a 0x193c15648878682 0x101a44ec4350066)) (q (w 0x221a45cc2f50706 0x101c1768adf0236 0xbb61ea836d1172 0x221e17b82eb1641) (w 0x18822cec6f90b39 0x1fc15248d18cba 0x1af432e85d291db 0x24d60fc826c923b))) (q (q (w 0x16ec49bc49d0871 0x24f62f989398b7e 0x19924a0c6fd1231 0x40451b49458c36) (w 0xd541ab88609347 0x29c6380899c93a7 0x1d3457f4a9d930e 0x1ad45334aad897a)) (q (w 0x1a6c35088e494cf 0x2bc611880389573 0x165420a84b708d9 0x2bde3df87e109d2) (w 0x1c2457cc6fd1265 0x24c4381899c95ff 0x8d45784b2195fe 0x15428f8a9a95e3)))))) (q (q (q (q (q (w 0x1dc63b885909663 0x2cce00980110fa5 0x292a59bc44b08c9 0x6b42aa851b155a) (w 0x117427085949497 0x1542f884bd155e 0x2ce60da8aad8a36 0x2cee3d587e91559)) (q (w 0xc8a59ec4bb13f5 0x1cec3a74b3f81ca 0xb8c2f889bc9683 0x1bfc4cc49bd80aa) (w 0x2d163b587b09687 0x4c00880090ffd 0x4400487ea968f 0x13542724b498026))) (q (q (w 0x135408180be9697 0x4ec0278038817f 0x9b25a6c3590282 0x5025a7c0550be2) (w 0xc725a8c04f0366 0x17ec2ea4b5390a6 0x17bc20c8ab496ab 0x20742c684e496af)) (q (w 0x2d662cf85ca8b1b 0x1c9c2c64b5b8472 0x1dcc3bd8a8f0ea2 0x163608484d10a36) (w 0x2d7638e87a3088d 0x1eea5afc69b0d31 0x16ca5b0c54b0aa2 0x36c4d84b638832)))) (q (q (q (w 0x79c2dd4b65819e 0xb3433282550c36 0x2d9e2258a970ba6 0x174c2ec82cd0cc9) (w 0x2dae1b4832096d3 0x2ce25b6c0f50645 0x1e4c3d5874d06c2 0x1b8259cc7950fd2)) (q (w 0x17cc2dd4b6f86d2 0x2dce30385ba96e3 0x2d7c5bac6bb11fd 0x3442aa84e496ef) (w 0x3943ff4b798a36 0x2df63f4881696f7 0x204440b87291675 0x205e25e867b1032))) (q (q (w 0xff259dc9b316f1 0xd8417181b51672 0x2dfe0fc85b09673 0x16c25a4c8d71691) (w 0x1ea25c0c1f9144a 0x178c2d84b83942e 0x1cfc3bc4b858b3e 0x2dd635a8b74970f)) (q (w 0x2ad2599c0091665 0x2e2620c8727136a 0x2aa25a3c923168d 0x1df4393831d0d26) (w 0x2e2e2d987f90fee 0xc1a5c6c0470281 0x13925c7c0970122 0x16c25c8c4d30a96))))) (q (q (q (q (w 0x28e25c9c6250b42 0x101a5cac6070a52 0x14a43704b97878a 0x3944094b998bf6) (w 0x2314447821f041a 0xe841d18b6b0646 0x1a625cdc3690d42 0x2e7e3508b9d8d76)) (q (w 0x1bca5d0c6ff1339 0x2e9634d8ba38c92 0x2e4c2db841d0f39 0x139c2488422974f) (w 0x1e6c38b84d509ca 0x4ea248c7330e6a 0x2642399c1a5031e 0x2d9a5d4c8c7174a))) (q (q (w 0x139a5b3c6c30bea 0x52204c40d0812 0x15442c7401581ca 0x841364bab8976) (w 0xd8c1914bad8092 0x2ebe2d385ca86c7 0x2ec602781b10281 0x2ece07280f51209)) (q (w 0x1c725dac1f30b61 0x444094bb785ca 0x2ee64b380130012 0x1c7c26a80cd09cd) (w 0x18b431285ad0f76 0x2e9c316879c9777 0x77c1354ba79726 0x20c01a4bbd84da)))) (q (q (q (w 0x1240ff826c977f 0x2f0e0d8871c9783 0x2f1619b8af10671 0x256c49d885513f5) (w 0x24ee2d18bb490ab 0x2ed625384ad0ce5 0x163a5e3cbad0845 0x20525e4c4a70956)) (q (w 0x205644680e501ea 0x22360d38105027d 0x23325e5c4d309c5 0x2ad25e6c3a50756) (w 0x285c4d9841f03fe 0x2f3e1108320956b 0x1c6a5e8c32f04d5 0x172a5e9cacb0b46))) (q (q (w 0x195c33d4bd58d1e 0x61c0c7859097af 0x2f6617d89d6830f 0x8c45edc1310675) (w 0x138c24684c297bb 0x12360da85530b2a 0x2f7e41887c309d1 0xf361e783cd0e39)) (q (w 0x521e7c51b15e9 0x2dac191821f041a 0x238200ac6a106d2 0x2dea5f0c8d30bf6) (w 0x2dac191802f041a 0x20c25bdc6a106d2 0x12f4378845d0f56 0x12ec4fe4be38aa6))))))) (q (q (q (q (q (q (w 0x27f633e86750982 0x146c26081b31019 0x1fc628887f097cb 0x2f9e1ac836111d5) (w 0xc925f4c73b0f89 0x2f7c3784beb86d2 0xc9a5efc51b0aa6 0x14445084bed81ca)) (q (w 0x2dbe35d8b6e9423 0x200e44080f51005 0x2fbe43e8b3f0f19 0x2e525f8c69d0d31) (w 0x35c4734b958d72 0x1bc441887c309ca 0x2fce26885110aa6 0x79c5b889370b7d))) (q (q (w 0x174c32f8255000e 0x24de35b869d0bb2 0x17bc2d7868f09c5 0x278409e4bf58832) (w 0xb3412a4bf789ce 0x1adc2ec85d317f3 0x2ff6064832297f7 0x2eca5bfc63716fd)) (q (w 0x220c1908323041a 0xee41dd88cb116a 0x1c0448c4bb3876a 0x1c0c48c4bff921e) (w 0x1f3c40e4c019202 0x1b943dd47cf8a36 0x1c5a601c6f10dc6 0x2b12602c30f0622)))) (q (q (q (w 0x7e60fc82dd0c5e 0x15e438d810b1505 0x2b02085c9fb1596 0xd9c1a342dd8d8e) (w 0xd141298a8a980f 0x2a2e1b683dd0686 0x13ba604c73f0f05 0x1112605c56301de)) (q (w 0x1dc409d49d593aa 0x27523b8c7510fd2 0x27562e485c7046e 0xc725c5c1fd1715) (w 0x1a443478a5594aa 0x2e2e1af81fd1716 0x1602606c2130641 0xbca293c6b90a4e))) (q (q (w 0x7ac14942f38606 0x160634f86988527 0x303e42b8b271025 0x295600d801d14a9) (w 0x2aa2608c2030639 0x1dd44d9831d0042 0x34c52a81410e96 0xa4e16282929827)) (q (w 0x17bc5598a250b6d 0x1e842224c158832 0x30361bf8c0c982f 0x22da60cc21b0b7d) (w 0x2f341d6888516f6 0x23925bdc901075e 0x2c325cdcb9b073e 0x70c07f4b0d8c22))))) (q (q (q (q (w 0x2ece1d28bb29837 0x30761da83a51195 0x244a302c6051481 0x290611782390bb2) (w 0x307e10782230909 0x30861b082e3169d 0xc8a4dec51f1379 0xdfc1914c2386d2)) (q (w 0x2df65be867c984b 0x2b261368ac9027d 0xff2613c5ef00aa 0x4ea4e0ca951382) (w 0x1cbc01c41ad835a 0x30ae10883209853 0x1394616c9e10275 0x35c5c54c2f8356))) (q (q (w 0x30c651284e29717 0x30ce06b858d15dd 0x4f261ac9b30f99 0x172a3bfc33b0efe) (w 0x1cfc2d9845904be 0x1f343e88a170e76 0x30e63fd85c6986f 0x2ada4f2c1b513c9)) (q (w 0x7bc1924c3b93c2 0x12f42f8867a987b 0x17842cf8c36987f 0x31060198438986f) (w 0x310e2ec81e717f5 0x31162a5855116c9 0x311e34986851789 0x2cf25c2c1fd1709)))) (q (q (q (w 0xa40ad4b3d8982 0xc8a624c0f309e2 0x85c5b84c4b81da 0x171c4e187a6989b) (w 0x134427c4c4f88aa 0x314e4f684e298a3 0x2eae2a884171756 0x313634d86491899)) (q (w 0x31065b88c410b71 0x9b262ac2131475 0x1d943a681410636 0x20a262cc7e518af) (w 0x12f42c949ff93fe 0x30741b48bb298b7 0x244262ecc1d0d42 0x1bc448b4c5f96e2))) (q (q (w 0x171c4fd89410c2e 0x15e42c584b9097e 0x13fc22d868b0d1e 0x272439d82e909fa) (w 0x1d2c3a78a8f1386 0xd840da813f0e92 0x1abc42389031212 0x1542f484430a26)) (q (w 0x162e1ac8c328973 0x2af230bc6a11845 0x242a55ec6a10702 0x1be45074c338b02) (w 0x318e08f834518c3 0x13e2632c6ff1231 0x27bc2c747238e46 0x110c22d49ef8de2)))))) (q (q (q (q (q (w 0x2f40884c678bca 0x20343f487f698d3 0x31ae31584bd1586 0x31b629486110dc1) (w 0x17ac5ef813917c5 0x117209cc62b0832 0x319448a4be397d2 0x1bdc16783f097d3)) (q (w 0x182410b827a87e3 0x134406b8af498df 0x31ce29886e098e3 0x31ca62fc1ef18bd) (w 0x7f41324c738c22 0x317448b4c758bda 0x2e2a63bcc011282 0xaec0854b8b8832))) (q (q (w 0x18d4314820303ea 0xba454085c70b96 0x1abc2218ac30b66 0x42e20c85e10b3e) (w 0x18d62d786890de1 0x2a1a540c6bb0b01 0x1a62543c62b03fa 0x1cfc3e24c798d42)) (q (w 0x15e42bb89fa98f7 0x1c8e391858e98fb 0x31fe35b85f31471 0x30044a08bb3122d) (w 0x1a8460e8c009903 0x32064a089171902 0x2fa2641c9b309c5 0x30744804c8585c6)))) (q (q (q (w 0x245c64083870702 0x2eca434c8691282 0x182451c4bb38d42 0x321e38189009903) (w 0x270c39d89b50215 0x2e0c22a410b951e 0x2ecc60e4b838b5e 0x322634f89f09767)) (q (w 0x2452645c6b918d9 0x1c044874c8d8dfe 0x245c36f8bb2991f 0x6d46474c919282) (w 0x32561dd88829927 0x1ca43b58bd1027d 0x12f433e881917a3 0x1541ac851f036a))) (q (q (w 0xd645e84c9785c6 0x33406a871697a3 0xcbc39a813d1933 0x2f441358bbd0362) (w 0xf241ac87290ed6 0x155c0b14bbd8796 0x135405f84e50a7a 0x1164220893682c7)) (q (w 0x1c5c0ff8bad1222 0x1d3c3928c2102c6 0x244c64c813d0e92 0x8e4118832f065a) (w 0xd6412e8941122e 0x24641e584db08a6 0x1545de87c90f62 0x211c63b88e910d2))))) (q (q (q (q (w 0x58e3aa89091206 0x23a41ac8c93155d 0x323a196c86918ee 0x23a41ac812f155a) (w 0x4fa097c86918ee 0x1d44196812f1926 0xd640b1826b0ed2 0x1fb43d889191922)) (q (w 0x23a44348055177a 0x2424481884718ee 0x1cd45f28c8e825f 0x24645de87ed025e) (w 0x240c48483c90796 0x23a44a08917108e 0x4be434805518ee 0x58e1358a010679))) (q (q (w 0x2ffa196c1091482 0x4be434812f1672 0x2124486844d0659 0x15448c86b508a6) (w 0x21a447483591922 0x3240a0432d98ee 0x10543c984f10e9a 0x243c0da89bd13ca)) (q (w 0xcb429ec5210e02 0x31dc47483591232 0x242c34f886900aa 0x14f448c432d825e) (w 0xd6419686b3121a 0x21a402a8c7711d2 0xcb6097890b0d3e 0x18cc48889cf1169)))) (q (q (q (w 0x243c64b86230c56 0x245c37087010716 0xfd412e812d1282 0x242c34f88691922) (w 0xcb448c86b5025e 0x244a29ecc7711d2 0x188c3158ac918be 0x6d464b81090972)) (q (w 0x14bc290890f121a 0x1a7c19683c90a7a 0x250448b812f1216 0x15463b88e906b2) (w 0x147c5ff412f90d2 0x4be5f48869025e 0x1ac408484430f69 0x4bc2f88be8865b))) (q (q (w 0x301439a412f990a 0xd64520833c8973 0x21a408486b31922 0x246435a8c7711d2) (w 0x27941718c8c8a7b 0x26fc3c78701121e 0x14f643489190a7a 0x1d5628d85530b21)) (q (w 0x1d523d8c6b90b01 0x1fa43d8890b164a 0x6d417183fd0f2a 0x1c0437f890f122a) (w 0x23a41ac8941122e 0x21a409789070a52 0x31dc29e890d0d72 0x1ec60da87548a7b))))))))) (q (q (q (q (q (q (q (q (w 0x18d229ec53d1231 0x10ac488862b0bda 0x13bc2788549082a 0x18d407c8c948c6b) (w 0xff43c88a171392 0x243c48a81b505c6 0xe2c48c87010dfe 0x245c34f85310dc2)) (q (w 0xd6412e812d1282 0xfd44348c7711d2 0x198c09789071922 0x24321c5c8490a7a) (w 0x1e544d987710fe2 0x146c2a989e50f22 0xd644a08917036a 0x198c4348c7711d2))) (q (q (w 0xe2c48588490a7a 0x21261ac8c468c6b 0x11c11c85e704d5 0x1054225846d1226) (w 0x21244d384e3121a 0x203425b863501aa 0x26cc3b287e917ca 0x1e4c3ca89bf151e)) (q (w 0x154c4f2878f0f22 0x245c4818909036a 0x31dc47483591282 0x4bc4838c9110d2) (w 0xe2c485853d0882 0x242c434851b05c6 0x13444d346358716 0x1e3c2948a8f121a)))) (q (q (q (w 0x1c0448789e50c6a 0x31dc47482e31232 0x1104097890710d2 0x32341c5890b0a7a) (w 0x12456383ce8717 0x1a4c1878c051932 0x2462187c51b06b2 0x123c378438b8716)) (q (w 0x26cc24684c30d16 0x1fa42ca87811392 0x6d428d85530f0a 0x2f1c29f84e2891b) (w 0x18ac313866f0f3a 0x123417184bb1806 0x1cd439e87990f7a 0x1c943c089c91366))) (q (q (w 0x1fa42ca87b10f06 0x6d428d85530f0a 0x12345f28c8c891b 0x240c48487850fd2) (w 0xd644a08917108e 0x1c0448783cb0792 0x4bc474838b1232 0x2a22246c86918ee)) (q (w 0x424489890d0a52 0x2f4409f85e70202 0x24545f287ed0e52 0x245c170804f18ca) (w 0x6d435a83591282 0x2464380890f0a36 0x4bc48388e90716 0x172a170c86918ee))))) (q (q (q (q (w 0x179c2d38bd11002 0xcbc64c8a891226 0x240c09f81410202 0x31dc4748359108e) (w 0x123e29486b510d2 0x138c06a862b0845 0x12ec29f8b911806 0x1f943d885950afa)) (q (w 0x1d2c3a689b31392 0x1f7c2a9851b036a 0xd645ee8c988987 0x244c2f38bae8a7b) (w 0x40419789c31512 0x14f455b8b4d15ee 0x130c24780470092 0xd6448684450a52))) (q (q (w 0x12342a9851b0d6a 0x6d439a830f0f32 0x241c48c8701121e 0x245c4348c91025e) (w 0x1cf43d289031282 0xe2c1e583c905c2 0x211c4848c7711d2 0x30d43f8448f85c6)) (q (w 0x8c42238c990f6a 0xd64084833b0472 0x14f42478c8c8a7b 0xc3c24685530a36) (w 0x1c0448781b50e6a 0x245c434812f1232 0x1cf43d289031282 0xe2c1e583c905c2)))) (q (q (q (w 0x211c4848c7711d2 0x1054629880c861f 0x11c2358469096e 0x196448a84c3027e) (w 0x243448985290896 0x1a1435986b10666 0x1cd439e8799061e 0x242428d855305c2)) (q (w 0x250448b88471206 0x6d41e583c906b2 0xe2c48c8701121e 0x3244097890711d2) (w 0x1ad4619886918ee 0x17dc32c412f9232 0xcec34885ca85c3 0x1f543e887870e7e))) (q (q (w 0x30242e5430f8d62 0x13f4349868f0676 0x42428b8443061e 0x4bc60043338d62) (w 0xe2e35b8b98825f 0x26ea246c25f0279 0x3072247c2350462 0x209a261cbb306fe)) (q (w 0x14f618480d716a6 0x14fe34f852109dd 0x245c48c84c3190d 0x4be09788991282) (w 0x164a261c5210dc1 0x19f231ac0a50142 0x2cd2052c0a3014a 0x27232cca9717f2)))))) (q (q (q (q (q (w 0xbe4550466f837a 0x19be0e4866e85f3 0x1c6a349c1fd0b6d 0xac42e4479983ea) (w 0x6540ad47bd856a 0x46c0ae419582be 0x1e6c210480186e2 0x2a2a210c4930b6a)) (q (w 0x148c28344938d8a 0xd22291c11f0d8e 0xbc41ee809d0236 0x2f4a178c3830602) (w 0xf1441443498b42 0x2eec26984e68f37 0x1a3c2d744d38b5a 0x32c18e45ad89ce))) (q (q (w 0x2762185c1fd0616 0x2bcc378480d8d56 0x1236246833a908f 0x30aa1bcc3791411) (w 0x1afc34c48698d52 0xb1c16581ec8d7f 0x15428f814091d3 0x17f438986e09207)) (q (w 0x314c2c747138d6e 0x242634d86f2920f 0x24c2444c8891665 0x9fa485c3bf0766) (w 0x24c2487c27b0162 0x2e2a053c927014e 0x10fa488c51d0bde 0x274235846300be)))) (q (q (q (w 0xb342c1859708fa 0x17645b48041096a 0x112c51b8b350a06 0xd6c1a888ea859b) (w 0x226c1a788968b07 0xd7c43545978b06 0xd74430491386b6 0x572430c9131136)) (q (w 0x22c2489c159004a 0x9441a349158e06 0x47424384b2926f 0x112c51b8b690a06) (w 0x34c0258140823b 0x273e0cc81289283 0x240e0da83611205 0x186659e866d0c31))) (q (q (w 0x18444ecc06b0505 0x2a2e3eb857c9483 0x1b41414a978e2e 0x1a8446c4aad8c22) (w 0x267c4644aaf8d3e 0x2b260908344958f 0x2bde466835310d5 0x21bc439850d10e1)) (q (w 0x146c288897a90df 0x25bc28a896c90e3 0x249a437c86f10e2 0x1c3c492886b0a22) (w 0x177c2e4487190de 0x1c3c4c448738b3e 0x25ee386899a92db 0xc844734b259266))))) (q (q (q (q (w 0x1a5c35a8b7506a6 0x2b2404e4b33869a 0x9241f687eb1593 0xd341ae8ac7048a) (w 0x4843ff4b4d8086 0x9141a68b4d147a 0x1fac1ae87fe947b 0x2b1e1ae8ac6969b)) (q (w 0x2b1e5638af711d5 0x9240218a3d0139 0xd744914a3d958e 0x28f651e8af791ae) (w 0x28f45c5c6a10641 0x19413d8a410e06 0x1844169834d0506 0x1a845b54a3d9666))) (q (q (w 0xd5c47388ff1733 0x1ee25d6c93306ba 0x91412483dd1592 0x2e2c473835311fe) (w 0x290451e896b175a 0xa0c032827b0086 0x2ccc30882d3069a 0x290634f8c72947b)) (q (w 0x2ae4564c35d1261 0x1c0c4bd4b338d36 0x26b64d688e692f7 0x238a5d6cbcd025d) (w 0x1c0c43c4baf86ba 0x28f41fd886a9767 0x219a51eca3d1766 0x177c2d84867933e)))) (q (q (q (w 0x2eee315899f8b3e 0x1fdc393831915e9 0xfec381886a8633 0xd4c4734bbd90f2) (w 0x2f4e2ba87b0978f 0xa025eec35d1249 0x289a5f4c03f0086 0x23fa5fcc3db12d6)) (q (w 0x300635a8bff86ae 0x1ee2601cbc711fd 0x30ae1918c0981ca 0x1ee41e080e51121) (w 0xd343818323118e 0x1c0c4c44c338d42 0x317e3818980988f 0x31e25ffcbff1265))) (q (q (w 0x8246194c658d96 0x2c845ff82130432 0x319437086b51802 0x1a845de8611069a) (w 0x3a42084c01947a 0x19ba074c4ef09d6 0x2dd2619c40705a2 0x112c2344bc7978e)) (q (w 0x2b1c3818c0298cb 0x30065de8c0118e7 0x239c38183fb1199 0x321e37f88e6990b) (w 0x24ba646cc351505 0x323e4bd89330dfe 0x1b82648cc8506ba 0x117e30886bb08be))))))) (q (q (q (q (q (q (w 0x231a649c35d1641 0x264410b8c95877a 0x7bc3e289b51776 0x2eec3fa8846992f) (w 0x26045ca89910c56 0x35c0f78c9718e2 0xf7a64cc5530a36 0x265c126828100d6)) (q (w 0x25e44b589891932 0x1aec520861117d2 0x101a1efc70f0e06 0xd341ef4be98cde) (w 0x32141698c911926 0x1c9c418884687bf 0x18ac5dd87f71406 0x326e1de88b69933))) (q (q (w 0x24b464c892b042e 0x4bc1f38343049a 0x24a428d85530756 0x249406b89330e02) (w 0xd746488c9307be 0x2ef451e81ef190a 0xd3460086bb1482 0x24ac16f88be87bf)) (q (w 0x32160648616917f 0x249c49484d1079e 0x1fdc39383fb124a 0xb7c4604c919776) (w 0x22fe45f8c91125a 0x3262460c703132d 0x20541b14c85990a 0x1a8464285530aae)))) (q (q (q (w 0x1aec52088c112f2 0x18445b785350a16 0x1c0c16986a108be 0x7bc45f87031322) (w 0x86c1048a41177a 0x1aec6368a3d0426 0x117c3088b6f0a6a 0xb4c60083df0d42)) (q (w 0x1c0c0a84363869a 0x231437e88c688bf 0x22fe57f8930902b 0xd8c22f881505be) (w 0xb7e1ef8a3d0426 0x10fa1b1c6510bad 0x4cc3f843df893a 0x1f8c54789b31506))) (q (q (w 0x266a099c5910fc2 0x2e8222fc9990dfa 0x323a51ec45f0e0a 0x4ca16fc2df07f6) (w 0x231a099c5150aa6 0x2ffc5cc82130772 0x28f41fa86ff10f2 0x84c1dc88c287f7)) (q (w 0x21d41ab88fb1732 0x2bd21fdca3d07f6 0x4cc09b8135191a 0xfec647413389a2) (w 0xc8c1048802826b 0x4de4408b3f0642 0x4da0eac21903a9 0xedc44841378d42))))) (q (q (q (q (w 0x84c3dc88c701ca 0xc8c1fdc2090432 0x1a841a68bff16d6 0x1054508480387ea) (w 0xbc1048bee9103 0x2712461c3230642 0x200e4018a3d8d42 0x1ee20eac0f503a9)) (q (w 0x133c541c2090432 0x290435a8b6b8642 0x26425d0c34d0d42 0x265c0f780c91932) (w 0x1adc190832315aa 0x26242a98c790d42 0x2ef6381870f12f2 0x21c45de8a3d1265))) (q (q (w 0xd343508c8b1742 0x267209ac803026a 0x4d4590487195fe 0xee443141359006) (w 0x1bf443b83210426 0x1a8409a870310d6 0x1a841914803869a 0x4d440188789643)) (q (w 0x2e8610e82829007 0x1bf4529ca5310d5 0x200c5dec8650e06 0x27ae4f586f09803) (w 0x31b631585530cea 0x24aa600cc0110f1 0x8b2642c8df06ba 0x2fa4180809d0332)))) (q (q (q (w 0xf541a283430492 0xd1c0ce83f097d3 0xfc612685d50686 0x3236470835d1259) (w 0x273a5eecbdd11b1 0x188c2dc40c5818a 0x30044018c728b73 0x31ce1f38c1c939f)) (q (w 0x3142c3861f0739 0xd0c1a2824d0492 0x200c37d8c1d073b 0x273c35d857509ea) (w 0x20d43f487b1069a 0x200c4e78c0118e6 0x1bec1ce812e8c3f 0x275a1cec6bb0dce))) (q (q (w 0x21fc53d821705ee 0x31741dd88b311be 0x1bc431186330c56 0x4ca648c8d71086) (w 0x3244340839d0aea 0x1c0c4668c730c3e 0x146c2a988e709ea 0x273c35d8a4111b2)) (q (w 0x200c4718c01069a 0x11a438c87e28267 0x154c2ba85010f62 0x1fec33a439d8a36) (w 0x1bec22086510b9e 0x1a04345839d0a06 0x1fa45e986fa873b 0x1bc463688350ca2)))))) (q (q (q (q (q (w 0x92404e806b073a 0x4941a18345045e 0x32342cf85df18e6 0x1c0c31589db119a) (w 0x236c2948b9511be 0xb7c30885530266 0x239c46b88431802 0x273c35d8a4111b2)) (q (w 0x1bfc40188e3069a 0x2394473870111ba 0xf9c5bd41339006 0xe5a16fc35d07c2) (w 0x4bc1cec345018a 0x1c0c49882df0756 0xd741a689cf0d76 0xb7e2948c010266))) (q (q (w 0x2fa42e7c3bf1121 0x25ac35d83ab025e 0x187e4d6899d10be 0x4cc600880305be) (w 0x326216fc34d139e 0xd3430f4317862e 0x146c2a983168c3f 0x2ccc6428c8d01ae)) (q (w 0x187c38189db17ba 0xb7c51c86e1191e 0x30041ae88030c22 0x273c35d8a410266) (w 0x1c0c49442df869a 0x25b44d643178e02 0x4cc1ae82df062e 0x26b2099cc011006)))) (q (q (q (w 0x300409987090dfa 0xd7449441339006 0x85414142df91ba 0x187e17b805d062f) (w 0x234a38cc217116d 0x23323d8c91f06ba 0x2b0c34581b50632 0x18ac2ef813918d6)) (q (w 0x2ebc64741398a36 0x32343d881390633 0x2ccc4ed8bdd190a 0xb7c4e2869f0d3a) (w 0x1ad4099834d158e 0x200e38086ff0e06 0x273e2d980c91879 0x140a401ca3d1005))) (q (q (w 0x10c1a349db8df2 0x345a640418082 0x2392599c00b0006 0x276c4fc4ac99592) (w 0xd345a68245154a 0x113c56386dd0d6a 0x200c2fe81331666 0x10ea4edc703147a)) (q (w 0x10ee27884ef0936 0x2a961ae83bf1109 0x3041a283e71759 0x1ad41a689db0876) (w 0x2f7456386dd0daa 0x323437f83190272 0x1bf45648c850bfa 0x4cc3d888030c12))))) (q (q (q (q (w 0x28f4381870105be 0x23341dd887e93b7 0x10c401a4aa5954a 0x85403f8b49169b) (w 0x2a8c13a816b14f6 0xee41f383971166 0x2bdc35a88cd18ba 0x2a9407b8b33158e)) (q (w 0xc6409c8bdd13b6 0x32142fe8c8d0dfe 0x200c30486fd1592 0x1c0416f81330f62) (w 0x20825d6ca3d0e06 0x29ec10a807f169a 0xe5c45b827502d6 0x2dec1de83e7107e))) (q (q (w 0x2eb41ae80f70d6a 0x4e45ee89db154a 0x32345998ac90632 0x2b1c16f87b1190a) (w 0x18242fe8a3d15ee 0x1c0c37e81331006 0x2209cc7010dfe 0x219213ac56d0aba)) (q (w 0x2ef216fc877076a 0x303443143198272 0x21ac18c86a10772 0x1bf4381813910ee) (w 0xc6661c86728273 0x2aca3d8c7ad0fed 0x200e20c84bd17c6 0x21aa410c13910f1)))) (q (q (q (w 0xd0a431cac710ce 0x16ca433c347033a 0x178420c832d0f62 0x167c57049db8b3e) (w 0x5a40c14a3d8bc2 0x130e34f84c2954b 0x2d62563c00f15d1 0x2e7c4d64ac98bc2)) (q (w 0x2b86410870d0272 0x2ffa261c6b90985 0x4e4386882115c2 0x2b8609c8bfe9043) (w 0x22a446f835111f1 0x804317899e91f3 0x2bde5f184e295d3 0x2cce12483e30685))) (q (q (w 0x1c6487807104fd 0x3102226c0450899 0x174c5b4847d0c36 0x27e602089f8969b) (w 0x312269c1f509a5 0x8545964b598d8e 0x2da61ea8342965b 0x16ea180c30113b1)) (q (w 0x5dc0b749d98d2e 0xa7c1cb80bb094a 0x140198027052e 0x7543dc429f80fa) (w 0xdfc3508b3f142a 0x2ebe3c983fc975b 0x2adc140874d05a6 0x24cc1e2806b036a)))))))) (q (q (q (q (q (q (q (w 0x2da41a1809d0202 0x217c4b58867068e 0x2cbc0c24bbd9666 0x2e405b81810506) (w 0x119c24c84af015a 0x2b40358a78815b 0x152434d86f30e0a 0x13944488415133a)) (q (w 0xc4c5bc8aa918e2 0x144406b84db0c22 0x217c4b5858909a2 0x2b61b98b33025a) (w 0x264434885df0b65 0x85c0f78c13003a 0xb64463828313ba 0x9741fe83b105a6))) (q (q (w 0x11c0da89690a36 0x1c141da899c94f3 0x27c53c899b165f 0xd141e283e5013a) (w 0x4ec0a08101020e 0x1f143cb8729136a 0x134422880ad0f92 0x25ac28d845309ea)) (q (w 0x9344cb8b3310be 0x35c1b986bb177a 0x6d4308812d0266 0x14a45978b16815b) (w 0x184449980ad1302 0x2b635d83730b12 0x1c245f485cf1339 0xdcc42f896b015a)))) (q (q (q (w 0xeac4ce40ad8d76 0x41e0568c770e12 0x31dc083839f1265 0xa6c1c940ad815a) (w 0x9ec48786f305d6 0xcec3f8822f0a92 0x1d2c0f789bf1366 0x2adc18e83c50e92)) (q (w 0x1acc084858d13fe 0x231c34d8c8b1302 0xec44ce8891025e 0x6d41da83b3073e) (w 0x4b409986111266 0x217c4b5851b01ae 0x41e05688ff0612 0x35c63881091859))) (q (q (w 0x2e3414143938a36 0xc743e481ef0e52 0x18ac41a877b108e 0x14a44c88c8f0ee2) (w 0xe4c4c086b9172a 0x154c1de88c705ea 0x4cc3088709133a 0xc2428d80d7025a)) (q (w 0x41c1fa80ad11fe 0x18ac34082668727 0xc744c8853d0eee 0xa040f78217045e) (w 0xf14513806b0602 0x231c17a8407191e 0x154c1d583bd025e 0x35c09681330c22))))) (q (q (q (q (w 0x23fc184885f12d6 0x68c08383f5015a 0x2b608381510726 0xe52083c6710c31) (w 0x4bc448807f144e 0x25ac1d583bf054a 0x12240a8c6b510be 0xbd45e78c6f11ce)) (q (w 0x85c35a86b70d76 0x1a5c60543938d2e 0x4c00887b88a7b 0xe14588461992d6) (w 0xe4c58846718d6a 0xc82338c6b50ce2 0x85c33888e706fe 0x1c2338c6b50d2e))) (q (q (w 0x179453cc333045e 0x2dd434b8a2f12aa 0x1ae44c086b7132e 0x4b43048a8d0d6a) (w 0x1a5c07389f4951b 0x2ef62f48332971b 0x56c057842b00e5 0x21e4071815909e2)) (q (w 0x2dd434b81010212 0x38e35a86b91302 0x244033812b02b9 0x2ef611c8bbc979f) (w 0x231c1e083b710e1 0x1ad434b8321041a 0xefc4384bd38d9a 0x133a5eec6b50766)))) (q (q (q (w 0x239c5e987b90d9a 0x21e2267c6b517ba 0x14c42998955177a 0x13f439f8bd497a7) (w 0xc3e19d830f0f06 0x11525eac6011321 0x6b25eec4bd0bca 0x300c0d6c1090a2a)) (q (w 0x109405b846a97c7 0xe24308806d02be 0x8e01181d697ff 0x75e35a84cf1121) (w 0x86c10b8c9511cd 0x267430c86390b76 0x13bc24d856f0aba 0x18240eb869709e2))) (q (q (w 0x133e36586b51336 0x190c31ccc951339 0x1ee410585bb0c0a 0x133c07c80e711ce) (w 0x75c35a86971336 0x1b3454644cf8c12 0x21e43dc8c030416 0x1aec07c80ef01ce)) (q (w 0x181626781d70d6a 0x1ad432486711339 0x300634b86090b76 0x1aec35a8c031519) (w 0x302e1de88e6951b 0x304e34b86b5064a 0x1ad4609837f1815 0xc9454688789827)))))) (q (q (q (q (q (w 0x15bc27786d30a66 0x30044638c13133a 0x133c0eb86b50d2e 0x1b2c27744cf8c0a) (w 0x302a546c6970ade 0x231c546899d0d6a 0x1ad4267821b042e 0x2a8a267c60503ae)) (q (w 0x20a409788c7078a 0x1bc447386e7077a 0x26fc4188109175a 0x1fbc50188790266) (w 0x19a43158bbb17fe 0x26044b58b750d5a 0x265c42f86630d72 0x18644fa85490d6e))) (q (q (w 0x2674278849b0aba 0x14c434b84ef0ade 0x1ad4267899103ae 0xed45d688e68c0b) (w 0x7bc302897b1266 0x1a5c277856f133a 0x1ad40eb89550a62 0x27d634b8b188dcf)) (q (w 0x2c664ce897b1621 0x5425ddc6b50ade 0x4bc499828f05ea 0x8041d583b5118e) (w 0x27d44738bbb0c0a 0x15744ce86190dce 0x13c4277849b0ade 0x133c4c881d70d2e)))) (q (q (q (w 0x54635a89550a62 0x8bc13d82f51929 0x19a421280470efe 0x1c24180897b133a) (w 0x1844298896b070a 0xa34463427b8612 0xc74117820103da 0x4bc4df87750676)) (q (w 0x4ec1e387490e96 0x9ec49981b513fe 0x198c35689890a2a 0x255409980c910be) (w 0x239c18480e70f72 0x424267899101f2 0x75c0a880ef10f2 0x2dd435a86b91302))) (q (q (w 0x59c12183f284f7 0xa341cd81ed072a 0x4bc58186bb0d6a 0x9ec3878933073e) (w 0x3e447380e70f72 0x90e35a81d702a2 0xe5448c83c71649 0x26d44148ae9078a)) (q (w 0x231c3b98779137e 0x7bc0f48207063a 0x1ee418481090486 0x39c47388790266) (w 0x54406480f901de 0x265c5ba86ad12aa 0x75c35c89810d6e 0x54635a84cf1322))))) (q (q (q (q (w 0x10ea121c6cb0875 0x9ee34b853301de 0x81c47383a7118d 0x90a302c6b50412) (w 0x1a5c30287b901ce 0x75c267815108a6 0x300c53c46058d6a 0x10ec4fa86cf0da6)) (q (w 0x26045ba86bb0d2e 0x265c4c885e10d72 0x114c13d88790d6e 0x1ad40eb84cf02a2) (w 0xe1436480708dcf 0xe7c1998933045e 0x1b9c07c88e71806 0x178435d89190c0a))) (q (q (w 0x21e435b89971322 0x133c0a8845304f6 0x1ad435c898103ae 0xec4438407196ea) (w 0xa3446383bd0c0b 0x1ee4199822f03da 0x3e407388e71806 0x26045ba86bb0dce)) (q (w 0x265c4c885e10d72 0x114c13d88790d6e 0x1ad40eb84cf02a2 0x26fc3cd46e780e2) (w 0xc740f48773072a 0x239c60187b90612 0x1ab406480f901ce 0x9ec43c81090d76)))) (q (q (q (w 0x75c267815108a6 0x2dd435a86b91302 0x90c37381ef00e2 0x1a5c267815108a6) (w 0x2b1416d8c8e80e3 0x15bc4ce863703f2 0x1a5c1ac8bd309de 0x260435b899716ea)) (q (w 0x1ad403888b10d72 0xc8a0a8c1d701f2 0x54443c81e98702 0x1a5c4c8822701f2) (w 0x231c0f7807103ae 0x1a5c0f440f98d6a 0x302c0eb80ef02a3 0x75c0778a8d133a))) (q (q (w 0x1ba113c6b5118e 0x10ac23184690166 0x2ef45e989550c0e 0x3e4113887906b2) (w 0x260435b899716ea 0x22c442f86630d72 0x2c4207cc6b500e2 0x21e418780e3070e)) (q (w 0x110c5de85e90a26 0x13c44c4842b12aa 0x2a345e9899d171a 0x239c073830906a2) (w 0x1a5c10782210f72 0x75c35c89810d5a 0x2dd403888b10472 0x3e435a86b7132e))))))) (q (q (q (q (q (w 0x2f400c80dc81c7 0xc2457781dd0676 0x21744a188e70452 0x30aa06ec9911162) (w 0x9a2113c20d0702 0x89c473835101ba 0x1fe44df877d0ed6 0x13c420a85b30fde)) (q (w 0x1a5c096853301de 0x75c0b884db0d5a 0x3e40f78b750472 0x38c4c885e30b3e) (w 0x1adc4cb80711162 0x34c21040dd8d6a 0x2bbc18585b30b62 0xcec3c08775142e))) (q (q (w 0x239c114830903ba 0x26440f7885d1286 0xe6a069c8b106b2 0x4bc0b48227851e) (w 0x267430c8933074a 0x15bc2ae856d06f6 0x83407487b9167e 0xd645de8bd301a6)) (q (w 0x178c06e88790212 0x3e407189910b3e 0x260442f86ad0d2e 0x8e40eb84db0d72) (w 0x265c5ba80711162 0x75a069c6b50d6e 0x27da06ec0d3101a 0x285c57785b30192)))) (q (q (q (w 0x7f419d87810eea 0x2f4c06e88e70612 0x1ab434b810906b2 0x2dd411c86b91302) (w 0x1c445885e30b3e 0x38e35a86b7132e 0xfdc1d580a307a1 0x994134810f057a)) (q (w 0x1dac19d88270b92 0x1fbc3fc89bf1386 0xc241a881fd0b66 0x3a62f1859f0472) (w 0x3a447383810649 0x13bc20a856f133a 0x21e429980ef09e2 0x2dd4356869701c6))) (q (q (w 0x1adc4cb896910ba 0x22c40eb86b91302 0x38e06986b500e2 0x28ba074cbbd12a9) (w 0x325207cc6970c0e 0x2bc03942298c7a 0x16ec3688a5102b2 0x186418781010452)) (q (w 0x15bc2ae8513133a 0x13c427789890936 0x17a443c80ef0a7a 0x3e44aa8443177a) (w 0x239c184835117a6 0x34c071899101ba 0x75c03888b10472 0x265c5ba86ad0d2e))))) (q (q (q (q (w 0x1ad435c89810d6e 0x21e41a88bbc80e3 0x13c407d80f311ce 0x255430486cf1162) (w 0x2dd434b80f90b7e 0x1ae44c086b7132e 0x1ce03884350d6a 0x239c278835117a5)) (q (w 0x874112802f1162 0x2dd434b843500e6 0x1ae44c086b7132e 0x13c2039c0710d6a) (w 0xcc34b802f0d96 0x10b407440d380e2 0xe0445884f110f2 0xc944fa834d0da6))) (q (q (w 0x265c5ba869701f6 0x1ad435c89810d6e 0x2bba06ec0d300e2 0x10b43ba84f10192) (w 0x2ef419d89550f02 0x1c435686970212 0x8e403989910612 0x374473835117a6)) (q (w 0x1adc4cb86b91302 0x2b22071c6b516ea 0x25543f784431386 0x13c420a842d0b66) (w 0x2f4c071887901e6 0x8e42f1835103fa 0x26045ba86ad0d2e 0x265c2cf80710d72)))) (q (q (q (w 0x264406e88e70d6e 0x4aa071c6b500e6 0x1841c48c49032a 0x1ae435d869701e6) (w 0x1b2413f40e9800a 0x8bc07188b101a6 0x1cc4c885e10666 0x265c5ba86b91302)) (q (w 0x26ea079c6b50d6e 0x1b3407940f989b2 0x13c4216802912aa 0x22c407488790d2e) (w 0x3ce35a807101c6 0x26241df85611339 0x3ee473874917c6 0x1445f18b4108b5))) (q (w 0x1f5c39a857b097e 0x64426b84d90e2e 0x8f411d84ff09fa 0x110c2f085170666) (w 0x4244b4885d1286 0xa3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,8855261413629807009904),(17,76775054551653624084299913),(21,71334740861516989435388037),(28,1582191373794443236556237485244420),(32,135252279746695),(40,17175707499692490095281821961944108110712038992054772895481860),(43,9740205143287027277828),(44,9740205152083120300036),(55,756688309946753156),(56,16577634436),(57,16577765589),(58,900812294652502148),(59,9371945871031610843209),(71,14942214005766452543494),(82,13577312604388730216457),(83,76171366621304825920880704),(84,130869171668525777130979336),(86,628934295268571795558943334425),(95,1022564164152757960321387364371),(98,117658147291287),(105,16577634469),(110,16577634485),(113,16577634345),(116,9113664467041361535109),(121,1112507869511712824),(124,14457038087296658308270647330409070596),(125,560827548157512698743126796786736459620372),(131,309054435433553566129957964784445991314960490587996166),(133,318060482688154866959504383626598271054407297109762054),(136,10256632915856673923090),(137,10256777044239291965458),(142,42207978933214922353545032763459575961),(146,968378385838825631),(147,819742003801809042),(148,963857191877664914),(149,963870386419851410),(151,1523770),(153,110512261234745),(154,7416406362082727370777),(155,6789221573774440579100),(156,140199075184697),(166,139652339515511),(168,135801833988244),(177,19608222461947780761275046981909266440),(182,8080529691029193932932),(195,12986944727638819987479),(202,7969822189595405746312),(214,693275741660924309344107044884),(220,8117346601489669456017),(223,8301962670360853979270),(234,99517144998021),(237,1144046262788399291),(242,124825206662251983023669283),(244,134152566546580),(252,34155954888286810734436393),(275,129205167038618),(278,106115422937242),(287,10846928735012479344649),(288,10847144907794660253730),(291,1040434329870999715),(298,819750800968704162),(299,1035923583082487970),(300,1035927981531660455),(301,1035927981531652258),(307,1891580571160510556),(314,8634071639125533106309),(315,986394433817075869),(329,128654404575399),(335,296760788041313190439944448717391366594693),(356,10293580449398241935364),(358,345767763420896643920388522883797864841417),(366,972895730301067417),(367,1135006072344944664),(368,140203907670214),(372,103367511445551387431854150),(374,510089633756279616533794332806),(375,8892258482369632387206),(376,4989982852131919602931171549454470),(377,8892258482369363951750),(380,72846488418317241393905821),(383,15237560108916392214578),(384,70125113998062017867710609),(391,160630559239934251580816217814850313961494),(395,70124486732196270763475077),(396,2393604140929220610521119094079558),(406,846782119958074001606855548953),(409,257522661221276436268543426585),(420,2048768509300306193827614299308036),(433,1044962120431878255),(443,1098996520874180756),(444,1098984424098439315),(453,1099005317101461688),(457,74659618839285005276225661),(462,74356833968549987819643032),(486,119686534117683002794442758),(487,102763306790157805840179220),(488,193137991266184144307630505990),(489,193137688850243785514731831302),(494,7600927858112060326022),(495,1067478470241067140),(502,9408767324130752200838),(503,9076653869361651769497),(504,609136625549205299191700971689),(509,9371761233896813011009),(516,1531272257522393108),(517,179227241136199),(519,255045572327589054522597621764),(520,887298196832829572),(521,109412279795844),(529,11953940561512800755716),(530,39881545947237950569726011455703154820),(539,1026937276964864197),(540,954875284611965060),(541,73752887684684622135984260),(542,1026937276696404100),(543,1026937276964839556),(546,179226167279687),(547,179227241021511),(548,113810326306948),(550,14362935495),(551,126457260597382),(552,126458200121478),(559,16107143280),(570,14942340130748496445506),(572,923326993851793540),(577,986377388634980484),(578,1058434982672908420),(580,126456052408487),(582,3456996641631095966555654758990648349246537748),(583,12961311734122568021084135179107221508),(584,254427340393145395845670221830985944385755853394853892),(585,69823067010598546839830662),(593,995408229403304106),(599,1080987069898653840),(601,1144037465621479582),(604,1582191373794627758042918418432004),(609,127557778972856),(614,1080987069898653896),(617,254428528097405331522144441145297810003665383290093572),(644,9076798001593365741705),(657,968391031162069145),(659,140202833797318),(671,120960709206164),(674,121510733267131),(702,1576312102422495262),(703,9076811514592278274246),(704,2015445),(705,864791187838902313),(707,1080995317913796782),(709,250093207596888775321025060889),(710,765076263939606970228950638612),(715,864791195288018997),(718,77077323026176458423263392),(726,7221379650771543236786418746949652),(730,14351864145614343290884),(732,1099005867796758637),(743,139648446734389),(764,1103514415360499881),(770,139646298660909),(775,8892235968219517862033),(779,12282405012),(780,1144042962843959428),(782,130307900031163),(783,8560118007651766509701),(794,12986944728738331500553),(796,139654889570357),(811,1648378493627318318),(812,574474002144076362580025999522),(813,1085495068914524333),(816,1144046262788374758),(817,16577519750),(818,1144046262788374702),(819,1144046262788341934),(823,7600927848764735201414),(824,1112515013653110909),(831,16040960191),(841,107598382910851808959569961),(842,15532708014095745040434),(863,17114759383),(884,14499699355916580896826),(905,8523368648437325553833),(906,14352044320389790793794),(907,14499438098204019703812),(908,8449473569807235809324),(909,14647012050793696116740),(910,14610172612439680614406),(911,15089733908562725355524),(912,10293760624173689438274),(913,2393564522011669832017055712936006),(914,3481897),(915,3514709),(916,3547417),(917,124824800887933254664339481),(919,108203030288100962167349295),(921,693275137234948523123475161108),(922,14462598659850004201478),(923,15385134061506068627506),(924,14794640053176776130566),(925,3481929),(926,15089787958356128956422),(927,3481959),(928,3481969),(929,8449437541010284544133),(931,102816619421853),(934,3449113),(936,3514649),(937,106389641527147772021833753),(938,106390084249006641368006681),(939,6899875012220888047756),(940,3514697),(943,3350823),(946,3449129),(947,2109509264084285687177835008262164),(949,3547433),(950,3219755),(952,583965419778733607391741866422706498641940),(954,3416373),(955,3449141),(958,3547445),(959,19607897928538539447156311339269521416),(963,3547447),(965,279798025256529416402686427142),(966,774708206148550700),(971,3547457),(972,982954919004746136508650536964),(974,14499618272979467206722),(977,3252551),(981,3449161),(982,3514711),(983,756693807639068712),(984,2924887),(985,111225344855152483302449200),(986,103367511405016791560798230),(987,62870636635070971071570060),(988,139648849559684),(989,15053020595190753755202),(990,108203214755541699262816303),(992,65289927187904618030112904),(993,3449173),(995,7600927850414539522182),(997,609128766018704248313306284166),(999,240188780772717486579109855257),(1001,729668911339962396),(1006,963859390498111574),(1012,3514721),(1013,810737003167514676),(1016,12544200349122673451028),(1017,107598235323379625314517013),(1018,3121509),(1021,3023207),(1023,864780198695960640),(1024,65288746528717261757423752),(1025,18777455061153924259860108591612723208),(1027,7969714099905612644361),(1033,1134996176338190460),(1034,11543740460),(1035,153825908842817012918459981443684370743321),(1037,7221300422609028972431230869209108),(1038,12617996332616766644249),(1039,32702359267593960485592129172589311568907497259014),(1040,132502493790265),(1041,40047415448407144779377222727096402060),(1042,463041867043928677747883294852),(1043,93696104730989123407880230),(1044,93696104730989123407880214),(1046,936859236566376601),(1047,4320608862524291282464005604655240),(1052,510089633756239082487679156358),(1053,510089633756252594936701231238),(1054,62870636635070970534658181),(1055,140200283398314),(1058,842273747042033821),(1059,940937193163728710173769506836),(1060,51509268469801188855854661134522122244),(1064,16510656725),(1065,2548021),(1066,564532698138107373520033136656),(1067,104466155282579),(1072,864783497632882741),(1073,864791196094103609),(1075,1107986675685179551),(1076,125906430894243),(1079,1008923978503487577),(1080,17046667328),(1081,108203214796077944535818278),(1088,12544673227083547353108),(1091,510088726951234443319551795358),(1092,1053962173263609884),(1094,693275741697817797491660365832),(1102,41875550224950047609983005364206010501),(1116,7121298991500185829529),(1119,12885917760),(1120,15436619878),(1121,73751264213557606667878428),(1128,1148547663124029610),(1140,105015105847459),(1142,6494033130150792765585),(1148,8412535051711058575417),(1153,84628386370172851560062996),(1154,837758600931737658),(1155,240188780772721990180549558340),(1156,16980476124),(1157,138551350435869),(1159,8560118005452542083217),(1160,3726625148993387438105),(1161,7969822190145161576581),(1162,12953387048),(1166,1148547113166889158),(1178,732891939054749633958585376776),(1179,9076838516946373992598),(1180,73753035317183457212530820),(1181,13134568226422339739683),(1182,73752998423695309793427588),(1184,693273021061321341265286209541),(1186,1144046262788399278),(1206,17047232608),(1213,1581168),(1231,13134590746619634556964),(1232,6937351636592926365221033232228383),(1233,1040450275608436759),(1234,139650056855581),(1235,103366736637259346346434585),(1236,106115624263830),(1237,71333670855769177309012108),(1238,1144019870548434969),(1239,6383294111765882896529),(1240,2150158270771006118228631549427716),(1241,3416405),(1242,3481957),(1243,2924853),(1244,11400574283493642354724),(1245,1582191371073917402547305542893572),(1246,2292152467645665379608441160802329),(1247,3383607),(1248,2089249140121645640190781963968544),(1249,3383655),(1250,2089204),(1251,2089213),(1252,3416445),(1253,7674638256168252833801),(1254,3121461),(1255,7221141989256431828556890285572117),(1256,8892362069009352695944),(1257,756688304644497463),(1258,32702415028987189600061777988242621852080230498310),(1259,8707655931444088512657),(1260,1112518865903722660),(1261,2089338279663635848318868003258393),(1262,193140408490553001469529890820),(1263,2793781),(1264,2793753),(1265,93695551328666912121331753),(1266,96717644530288697490612249),(1267,1148548761762881719),(1268,13423353928),(1269,1661896990164615260),(1270,2892117),(1271,309521886043776935682948923472),(1272,9076897090131822313625),(1273,11843246595068828188704),(1276,74356833941526189823950994),(1277,2150158270771006118235229424582662),(1278,4103490942106170490968169530094585216715964422),(1279,19607897943394122334570776875350802452),(1280,2548009),(1281,3449189),(1282,9076897088482756337848),(1283,12581116358017210253344),(1284,1098979476296114323),(1285,9076843046386672410790),(1286,70126146939162904623366280),(1287,1148539965267435670),(1288,12544177830023884120084),(1289,574473094970082794893887996036),(1290,1098979476296245411),(1291,3416421),(1292,59157542089216054855065195877165727765),(1293,4868352778273897605365469352689800),(1294,6896781864114308599321605406228500),(1295,869295345141883030),(1296,609128765797343315030543827078),(1297,927846538478362758),(1298,2924885),(1299,7600927858112328761478),(1300,2109620692288900960889202582781972),(1301,49185817300126573193229050223165513749),(1302,9076626847213192241302),(1304,1607853794636169308),(1305,941357886042505367),(1306,9335110950025413558412),(1307,1040450275608436886),(1308,1108013067051663544),(1309,139100570427556),(1310,108203214751036999385817126),(1311,72846340749789059542712456),(1312,1108002619811889321),(1313,1139511872942612643),(1314,70126146975189502417723528),(1315,7600900820019675529350),(1316,12550619199),(1317,279803768465896882977187799065),(1318,138550008356917),(1319,1099005866924245175),(1321,1135012669414613016),(1322,1785062519713071088108513899126789),(1323,102265051390005),(1324,9076667381809868628118),(1325,8560118009301034098824),(1326,102266124640309),(1327,8855464037671833509925),(1328,9408947465916891193494),(1329,104465954168982),(1330,62266210636771150550663302),(1331,2023526),(1332,102815948365978),(1333,9408767324131020636294),(1334,1135009369000779821),(1335,102816619552941),(1336,16913277052),(1337,842259452048605331),(1338,139649520476189),(1339,968378385838825622),(1341,62266579616690819971547270),(1342,9335151498367662792852),(1343,3121493),(1344,1745079),(1345,1144013822497169554),(1346,11806208975238510813193),(1347,881451091072486304541118472233),(1348,9076838534540707831958),(1349,1765463286772056094),(1351,3383639),(1352,732891635790277066021579030536),(1353,732891636823294734149783724068),(1354,93695551328666912121307177),(1355,1927051767548320303795608844550148),(1356,9076766459352336089241),(1357,812122821504678280811744927752),(1358,16912449632),(1359,3252489),(1360,8707786537483153735837),(1361,129205368479917),(1362,8117409651884117090444),(1363,8523368657784315240601),(1364,102761941677051505598177305),(1365,9076766462650870997145),(1366,7416419876731041906841),(1367,16442359860),(1368,1107986675685179455),(1369,102762421346446116274118676),(1370,1032473428561955796012945801221),(1371,693275741587177865995402526740),(1372,16442687540),(1373,107598567396306945705582628),(1374,1108013065172328601),(1375,9076897073087445803161),(1376,9076770979995400462489),(1377,107598382910852910686052425),(1378,267426182051991750787713015844),(1379,609131183648982548687812231302),(1380,108203214751036998446268454),(1381,14610298737421724516418),(1382,9076766459352336089235),(1383,1108013067184693287),(1384,106389641527147773028802592),(1385,17047724128),(1386,125907034874025),(1387,9076838520244976148649),(1388,9334975835989278490781),(1389,8707786535833684967581),(1390,14056905430107817787460),(1391,7600927850414807957638),(1392,7084369472355582812185),(1393,1099004216314503332),(1394,869297543829512349),(1395,93694961032856553415655449),(1396,13134590743870720876589),(1397,1144039653234778149),(1398,11363446581224343371796),(1399,93091014604861155041419284),(1400,1582191373794258791633498526580740),(1401,12544339963460102823956),(1402,102763306790159455309414420),(1403,2109598406346506581414622848909320),(1404,16980115520),(1405,905332389907341465),(1406,12581165904211053658180),(1407,2072640),(1408,2535605757282980691381772666060804),(1409,139649519984693),(1410,93696104703966975753502742),(1411,127008023060630),(1412,732894659137843769623208861704),(1413,5152356035465265045673892768121016),(1414,9076897081334923960489),(1415,139653413257335),(1416,139650862653493),(1417,139650862907445),(1418,1144039655382523973),(1419,628947897750361592996933664952),(1420,139654889078837),(1421,17114759399),(1422,631411686615133609421566091398),(1423,104465954168967),(1424,12349513876),(1425,12752183431),(1427,104466155413667),(1428,9076766462650938220691),(1429,1148553160883159135),(1430,55617081735402543207555205),(1431,139654150496309),(1432,99136086609449551411879961),(1433,9076640358562769789097),(1434,1071984270166909129),(1435,69823436044572959950012552),(1436,279803768465896887926399508505),(1437,15385021453372368330777),(1438,18777495616067495222860172620810403846),(1439,1098979476296147091),(1440,2695449),(1441,140204644991088),(1442,2695465),(1443,1053962173263904832),(1444,1053962173263806516),(1445,12544200349672429223955),(1446,42207978943120860556392324712436924614),(1447,732894658104826098746225098777),(1448,693275741697817789794676277265),(1449,11474127044566887727124),(1450,1108016365720641702),(1451,7221379648655332684584615657373716),(1452,1112489723677573271),(1453,886400735277397602011667947561),(1454,252563344724350988826827685894),(1455,2072822),(1456,123314344747336099095494722),(1457,107598235323386772274618404),(1458,17614096571487847502513096721686503430),(1459,5152336226610768157339082552688808),(1460,9076667381809868628134),(1461,9372044984863868493993),(1462,1098979476296147077),(1463,1099005866924236981),(1464,1099008066954502308),(1465,1099008066820055204),(1466,2023478),(1467,17047724086),(1468,12544222866021097381913),(1469,864793395318464576),(1470,13023910282177444184112),(1471,107599010100150317097525289),(1472,103064911087296951567622185),(1473,2190757759251544668352068463411268),(1474,13134568225872584024105),(1475,2941237),(1476,8702206000435757133753784281104404),(1477,12349513892),(1479,1080969475564830879),(1480,12544222869320035377172),(1481,13134590746069945851940),(1482,125908511432888),(1483,869295894964731967),(1484,12282405028),(1485,1135007719733338171),(1486,1999031),(1487,1499317),(1488,70126146975193350909526149),(1489,1139544861513056429),(1490,139103590645933),(1491,65305546110558776927524043133746167844),(1492,1144053408337788972),(1493,279803768798005846244040745033),(1494,139650124816541),(1495,15495557789980421390368),(1496,693273020766173429488393814033),(1497,12953255960),(1498,1657386792527921231),(1499,980482666146338068166242189318),(1500,1135035763589218428),(1502,31133049917339089525612569),(1503,59243748473242993550229637),(1504,732891939054749633958316810245),(1505,980472087565787576298069237766),(1506,3456776132010745021351053678364112711363723268),(1507,1144050107118198809),(1508,1585320401323098191),(1509,12544200351321898524740),(1510,105565196886075),(1511,4381530368342878032642343640907921),(1512,71946574860353840919886549875855400968),(1514,139654151872612),(1515,7464832940408637196661156951228462),(1516,8707732492637753811089),(1517,6287839147908280022822314355892233),(1518,812122821726079750339444654148),(1519,309521886043776930733535469588),(1520,1049437676069519412),(1522,106390084321065884673318929),(1523,864791187838803993),(1524,4989982852132067208416655400214662),(1525,1098978926540390548),(1526,1098977825887854739),(1527,604170356437463909980875096092),(1528,2015461),(1529,5152177735525100379534804260659225),(1530,7221379650771432515789579843346473),(1531,1785062519713513823463338049437704),(1532,869299743993495686),(1533,8560329690579020873890),(1534,134152768102421),(1535,39881383668151058228766531428077961348),(1537,1144014372990296089),(1538,14499438109751106387972),(1539,9076622342513851834518),(1540,9371761230047985442948),(1541,139650057347117),(1542,134152566710441),(1543,76169337240737896247361660),(1544,93091014604860055328292869),(1546,2190750330402161762012256058769428),(1547,215510050996295),(1548,9003056068991047344297),(1549,524940984259424619270969106564),(1550,102266662002753),(1551,8671001134076987064454),(1552,89464679944441726964629529),(1553,134152700993684),(1554,134152566677652),(1555,16783288479585856710620094892066676758),(1556,32702359268957250212440356246034249900080356261892),(1559,15287907014046245941536782288240689172),(1560,13171389648178554486852),(1561,39548711528881885392778620303127584902),(1562,2810197),(1563,6957158679035360798895278043725865),(1565,844304426379994259533095682068),(1567,111225344864155832655675433),(1569,74357498235990273265303717),(1570,17614238568164229386743450646725435398),(1571,15033966688),(1572,73752444949300108151931013),(1573,1098979476296147097),(1574,1139537714687090857),(1575,19608344260406572436250161416688418884),(1576,103367511432038939215175750),(1577,13023815695588878073924),(1578,1139511872942612649),(1579,69952732866674351416559537389540941832),(1580,58654294902502566496877177377158012936),(1581,106389641527148872540430368),(1582,102266863329345),(1583,14362878038),(1584,1148536666665246870),(1585,77078097771412604348457113),(1586,70126220906306276448305288),(1587,812122821726039217393512292360),(1588,10256632915856673923093),(1589,20771479603947184890773265673943064608),(1590,2535603291982257592019865177858096),(1591,8449437544859045273766),(1592,841837009224986258994436153369),(1594,732894659137843769623208861734),(1596,2015413),(1597,2941269),(1598,17614238573116594006839822204813836294),(1599,127008962707640),(1600,1108011416911544489),(1601,15384998937023700680772),(1603,16174710836),(1604,1108013065977659545),(1605,1098996520068776105),(1607,917568),(1610,139649520476213),(1611,844351879817917536013202022453),(1612,2535581006038903810694674125193236),(1613,864785694844256309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2158014,get4 s2158014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2158014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1444aa861108d1 0x3ec4df8a8f1052 0xc4012889109d6 0x42407980c901ee) (w 0x1ab434b80e910f2 0x1adc4cb8b750d76 0x217c33186b91302 0x3744738071002e)) (q (w 0x38c45880731322 0x2d0409f40518d6a 0x3ce25f81b308b6 0x13fc27e819101f1) (w 0x3e64df8a8f1052 0x4f444680cb1375 0x11c07980f90e92 0x8bc11e823b04fe))) (q (q (w 0x110c2f083330212 0x14bc4aa88791312 0x1b3c36985310a66 0x2dd435680510a16) (w 0x265c4b4885d1286 0x5c35c89810d6e 0x34c039899100e2 0x38c45880dd11ce)) (q (w 0x14cc07440518d6a 0x22c40288bc710f2 0x1ad403880dd01c6 0x264410e8ae280a3) (w 0x25e434b84150832 0x1ea2038c6b500a2 0x2f742a980739906 0x1c3c3848989133a)))) (q (q (q (w 0x13f41958ac88197 0x34e2218a8f1386 0x110c28780710195 0x260426886b7132e) (w 0x24cc02889790d72 0x1ad45ba834f191e 0xcc18084ae80e3 0x2bec387846b0852)) (q (w 0x18403889550c22 0x19a4499885f0cc6 0xd345ba834f191e 0x325c27140718d6a) (w 0x262418085530a1a 0x1c3c2128415133a 0x184457d806d0e12 0x37633484d112d6))) (q (q (w 0x10644c883931929 0x134438480cb133a 0x1444bc850f0886 0x1adc4cb86b91302) (w 0x1c406e89550d6a 0x2dd41a78933191e 0x217c33186b7132e 0x1ae44c0805112f2)) (q (w 0x139a038c34d0d6a 0x34c3df87ef139e 0x18244c8859f0832 0x2dd435686970bba) (w 0xd3426886b7132e 0x260402889790a1e 0x16ca065c6b50d72 0x167c2f080d30fde))))) (q (q (q (q (w 0x3760f7821b1322 0x1efc06989391321 0xc9406480f109ce 0x2dd4356869701ba) (w 0xd3426886b7132e 0x1444bc850f08a6 0x32c35a86b91302 0x106460c899081a7)) (q (w 0x1a5c06580d3082a 0x1c4473805112f2 0x86c19040cb8d6a 0x86419240d38d2e) (w 0x1b40698a1301e2 0x239c06589550c22 0x217c331869700e2 0x1c61a680510d6a))) (q (q (w 0x3262065c6970641 0x154c06581ef17fa 0x1c3c4ce89890a1a 0x265c34b8709191e) (w 0x24cc35c89810d6e 0x34e35a805112f2 0x84411283790f71 0x1a5c06989910196)) (q (w 0x34e35a893310f2 0x239a06ec6011335 0x22c41a8835501a6 0x1ad443c8b7500e2) (w 0xafc12d4071869a 0x1c03087430506 0x1c6365807081a7 0x22c2071c6971271)))) (q (q (q (w 0x8bc11c804704fe 0x270c39d8ac908b2 0x106427387bf0f8a 0x3c407189910bc2) (w 0x1ab434b83250192 0x110c1c084d116ea 0x255428786b7132e 0x1ae44c0805112f2)) (q (w 0x3240ad40e98d6a 0x11642738101008e 0x2a3c3ac872709fa 0x10642d987ef0fee) (w 0x110c268859f0bc2 0x28243dc40f38a1e 0x264407cc211044a 0x255407481ef01e6))) (q (q (w 0x1adc4cb86ad0d2e 0x1ae44c0805112f2 0x1ad443c83810d96 0xe0434b80f881d3) (w 0x284a07cc6b510f2 0x21e207dc21900da 0x26720a8c6b502a2 0x7e45bf899b0e0a)) (q (w 0x285c3dc820d118e 0x284c02382690ec6 0x178c11c859f03de 0x544070802f1322) (w 0x2dd407c80fb1162 0x217c33186b7132e 0x21e4365807100a2 0x1a5c19080e90d6a)))))) (q (q (q (q (q (w 0x3a635a88790702 0x10642e58c7b09cd 0x167c26884430a1e 0x3a636480e881f3) (w 0x138c3df810b0f89 0x106428784d10aa6 0x26cc18d84e681f7 0x266c4c48bdd0f52)) (q (w 0x110c26887050e0e 0x2242085c4190a1e 0x32406c8159038e 0x26243878b1082a3) (w 0x3cc085899d01f6 0x21744a186ad0d96 0x239c35b899712d2 0x25e443c838901d2))) (q (q (w 0x1ad435c898100a2 0x1aec06980e281f7 0x302a069c3890d6e 0x34c10b88c701d2) (w 0x14443c86c908a6 0x42e35a80fb1322 0x1d64174881f17b9 0x1dcc3bd8a8f1386)) (q (w 0x231c08586048367 0x3ec4c880d3042e 0x14407488e708a6 0x34e36486b510f2) (w 0x2ffc05b80c102b9 0x1b429c8389095e 0x3ee0028afb092a 0x19a44e88b03191d)))) (q (q (q (w 0x25ac0028a1301f6 0x14e4036846b0712 0x266c5978c8e81f7 0x12bc05b8bce8217) (w 0xe2407d810b0cd2 0x14e4036846b092a 0x296a07dc58915f6 0x1ee404b8671060a)) (q (w 0xc4060812b1426 0x166c4ce815f02ba 0x1c3c383870b0996 0x1b423580fb1312) (w 0x34c4aa853915f6 0x1ae435d83890d92 0x21e4028885f0cc6 0x34e35a80e911ce))) (q (q (w 0x1c3c07dcb111339 0x1ad407488e70e0e 0x163c39e8b608217 0x194c27b82e50cda) (w 0x21cc2e5872f04ca 0x14342f3859f03fa 0x43c3f187630ffa 0xc2411c87810676)) (q (w 0x5740e78a1a83af 0x9a417180471266 0x2eda112c99b04ca 0x186429d89fd05ae) (w 0x109c21786230c7a 0x16fc2dd871b118e 0x7bc0f881f703f6 0x4340eb8991044a))))) (q (q (q (q (w 0x203c19d8101021e 0x1ab434b87810ec6 0x26044b4885d1286 0x25e442f86630d72) (w 0xc24038887900a2 0x2dd411c80e911ce 0x265c06988b10bce 0x1b2408589890d6e)) (q (w 0x26720ebc6b51336 0x105432484e30aa6 0x7dc2df85bb118e 0x239c268869703de) (w 0x143406988b101d2 0x1444bc86b91302 0x2dc0af41f78d6a 0x11c064846b1436))) (q (q (w 0x198c0fb8269063a 0xc24038887910be 0x2dd411c80e911ce 0x265c06988b10bce) (w 0x1b2408589890d6e 0x26cc3ba86b51336 0xb8c57f422583ae 0x7f45438265133a)) (q (w 0x239c03882251322 0x179c5ba823901d2 0x1adc4cb80d31162 0x75c50b86b51336) (w 0x138427b858e844b 0x21cc2d985cb0cd6 0x167c0fe8aef0b62 0x8a628685e70472)))) (q (q (q (w 0x2ea40978177148d 0x24cc388839f0762 0x56444881c3038a 0x7dc18e80c901b2) (w 0xcec08082291322 0x1da44df89c30fd2 0x26cc50b82250ec2 0x262436481d70eea)) (q (w 0x217c4b586ad0216 0x1c443c86b91302 0x25e407488e70612 0x34c458823900a2) (w 0x266c35b899716ea 0x2d1422d410b8d6a 0x6cc18e41d79522 0x75c023815b0192))) (q (q (w 0xc3c0868101097a 0x179c11c83090886 0x1c6c1e641b38a1e 0x1e2c2d382e5009a) (w 0x2a542e5826504d2 0x1de44df89c30e4a 0x1362f382390ee6 0x262402681510639)) (q (w 0x25a442e89430366 0xc3c086810f0202 0x179c11c83090886 0x71c58941518a1e) (w 0x1b2407141b383a6 0x6cc0ac815d004a 0x110c187810110f2 0x8e407488e70612))))))) (q (q (q (q (q (q (w 0x143c03880d31162 0x2604028897912aa 0x1ad435b89970d72 0x1732071c6ad16ea) (w 0x188c32a86770ff6 0x14c13085c10e3a 0x1a5c5ee8a9b082a 0x12f40f785e70d5a)) (q (w 0x194c5b084e28367 0x26cc17485cd103e 0x1e9c3d48a8f1386 0x8e426886ad0366) (w 0x6ce28784430bce 0x25a40d980e31311 0x1c6c38f81ef021e 0x110c187810d03e2))) (q (q (w 0x143c2f382390612 0x5440fd885d1286 0x25e443c807112aa 0x265c35c898100a2) (w 0x239c3568b750d6e 0x1ad406988b101d2 0x42c4aa815115d6 0x1adc4cb8b750d5a)) (q (w 0x1444bc86b91302 0x3a4473807110f2 0x1ad44cd80d31162 0x1c6c38f81b281c7) (w 0x7f40f881fb1322 0x25e44b4885d1286 0x43c29b898900a2 0x2554221830f021a)))) (q (q (q (w 0x239c18488790a72 0x179c038823901d2 0x265c28580d31162 0x1ae44c086ad0d6e) (w 0xe52085cb750d6a 0x231c1e281518516 0xe7c1d889c1025e 0x6ec499809d05c6)) (q (w 0x22440d181c50386 0x11c06480d902aa 0x42c02681d7063a 0xc3c080810f021a) (w 0x25544c48443097a 0x38c28585390a6e 0x25a442e89430d5a 0x1ae44c0885f12d6))) (q (q (w 0x239c184807110f2 0x8e4028897901d2 0x22c44cd85e716ea 0x1ad435b899701a6) (w 0x239c597804d8d9a 0x19a464786b501d2 0x26cc440404d809a 0xcec4c887810b7e)) (q (w 0x1ab434b823903fa 0x260408486b7132e 0xd4c18481ef0d72 0x1444bc80d716ea) (w 0x2772038c04d0d6a 0x8f4069c1910142 0xcec40e832d0276 0x26fc547872915ce))))) (q (q (q (q (w 0x2aa400d87bf0f92 0x144408484d117ee 0x36606b83530612 0x207409d80d30279) (w 0x1efc3e48a8f0e52 0x35c1a985110212 0x11a4369827e81a7 0x19340b6861881c7)) (q (w 0xe54379863f051a 0xe3c377812f133a 0xf1406987f10a92 0x217c4b48b750d2e) (w 0x25e406b86b91302 0x1cac02686b500a2 0x19409e874905fe 0x8bc11e80e3008e))) (q (q (w 0x134442f86630d5a 0x1ae44c085110212 0x35c5ba83530612 0x22c4026805112f2) (w 0x1a5c2df89910b3e 0x1ad44aa86b7132e 0x38e056898881a7 0x11c23486d30a6a)) (q (w 0x231c4aa80d30efe 0x16fc4c882010832 0x22c406c84150042 0x25a4356869700e2) (w 0x217c33186b7132e 0x1ae44c085110212 0x2dd41a9830903de 0x1ad4028897901ae)))) (q (q (q (w 0x2c544aa4021809a 0x22c406c86110c12 0x181c4c8407192d2 0x1c45de81fd12aa) (w 0x2dd435683530042 0x1ae44c086b7132e 0x13435a805112f2 0x239c0f780ca8043)) (q (w 0x30ba010c6b50042 0x1b3401040718aae 0x1d2c59d89888043 0x6ac4ce813b0e0e) (w 0x2eb444880d100e2 0x2604288810909a2 0x1ad402889790d72 0x1c65ba804d06ae))) (q (q (w 0x8f40508a5513b9 0xcb409d813d0e66 0x2a3c3a8833b103a 0xc743b9877b137e) (w 0x1c4473830901ae 0x265c4b486ad1162 0x144408484d10d6e 0x1444bc86b91302)) (q (w 0x1341ab80210d6a 0x2d4c19d407196ea 0x11a2065c30901ae 0x11c4c485350d92) (w 0x284409e8ab7082a 0x1e043c289b30ea2 0x1444084885f0cc6 0x2ef44aa805112f2)))))) (q (q (q (q (q (w 0x2604026835700e2 0x2dd435b89970d72 0x12425c40d18d6a 0xd5c09e8bb10093) (w 0x126027804881a7 0x266c4c8865b118d 0x17742f385e305b6 0x1c94024826904c6)) (q (w 0xf241e580d30e9e 0x250c068833b067a 0x239c288896910ba 0x265c03882390196) (w 0x42401083570d6e 0x25e402686b91302 0x1ad43568b7500a2 0x1a5c36683228093))) (q (q (w 0x1ab406480cb11ce 0x1444bc80210472 0x1ae44c083570212 0x1345ba86b7132e) (w 0x12602486b500e2 0x1a5c5fe4071991e 0x1ad4024893306f6 0xc340c8878a81a3)) (q (w 0xcec19e881d04ca 0x1f244df8a8f0ed6 0x34e1ac81090f7e 0x1244998b7912d9) (w 0x1c42f380d309a2 0x8435b89970472 0x26040288979009a 0x1ad442e89690d72)))) (q (q (q (w 0x231a069c6ad16ea 0x844106899103f2 0x34c4488b3f0f72 0x1c41908323005e) (w 0xd6406588e706f6 0x265c35686970472 0x1345ba81090d6e 0x1444bc86b91302)) (q (w 0x1ad402489330042 0x6b44f08b7880e3 0x2eb4448870f1312 0x16344b640d389a2) (w 0x239a06cc309063a 0x1345ba80d901a6 0x1444bc86b91302 0x24cc03888b10042))) (q (q (w 0x2642069c6b50092 0x4d44aa89db15aa 0x265c5ba80d3178e 0x134288812d0d6e) (w 0x1444bc86b91302 0x22c402489330042 0x239a010c6b500e2 0x13401080d701a2)) (q (w 0x8635a805112f2 0x2672024c1eb04ad 0x2430c404d9752 0x5a43dc405192d6) (w 0x1c60c2817f0106 0x1142068c045089d 0x1a745b840d3808a 0x3a63508bea81b3))))) (q (q (q (q (w 0x2dba085c6a11819 0x1b1c566410f8d42 0x5b61d28b9a826b 0x2c320c8cc5d16f5) (w 0xe2455641ab8d42 0x6ce0968ae0835b 0x2b0a0e3c3730e25 0xbdc59641d38bc2)) (q (w 0x7de1ac8bbc83af 0x2bba05fc311017d 0x146c63841f986a2 0x8962fa86588423) (w 0xcb2114c64705f1 0x3456342438a1e 0x8e057802284c3 0x2a22131c0411441))) (q (q (w 0x179c543427b8d7a 0xba61b58be885af 0x2eaa065c3530195 0x103442442f98a32) (w 0xee01d848e85ff 0x27fa180c4ab18f9 0x129c59e430586a6 0xc3636286988617)) (q (w 0x3ca187c5eb1005 0xb444e40f38d5e 0xcae2f28c6a864b 0x2d32196c35f18ad) (w 0xd645e243338d3a 0xe3e2f8881686f3 0x41a1acc3590919 0x14941664107894e)))) (q (q (q (w 0xe4e2048490859b 0x24f205fc0cd017d 0xd844de43cd8d3a 0xc3e28c830e881b) (w 0xcca192c4310649 0x1b0c16643338d6e 0x10860b58546859b 0x2ee2212c16b0305)) (q (w 0x172a213c6470c76 0x1ac411c81f9170e 0x1e1c3fc442b8b3e 0x10ae2f1842a885f) (w 0x10ea227c5ef1269 0x204a13ac4ef04ea 0x1a8459f8a1503aa 0xb6c392844e83ab))) (q (q (w 0x83448188c50e9e 0xc8c190898f0192 0xb6e02a836110d2 0x22bc16d8b6d1025) (w 0xda43508b3f03aa 0x316c2ba89e683ab 0x239419687e5133a 0x14740b681d5025e)) (q (w 0x1944525888f00aa 0xd840da82e3071e 0x2cac62d416d8be2 0x2f444ce80210fda) (w 0xf14328816d11fa 0x14740da8b39071e 0x17c4171805506c2 0x254c54e816d9332)))))))) (q (q (q (q (q (q (q (w 0x192c26384a483ab 0x1fc0b580090ace 0x259c53d8397181e 0x2216dcaa310b6) (w 0xe5c607816b0866 0x261c55182db12ce 0x79c409416d82da 0x2e6459f8343043e)) (q (w 0x24444728ab906d2 0x5b635d816d131e 0x1c6a16dc36d0689 0x612196c1fb03e2) (w 0xe5a1c7c1c900f6 0xa2c152444f82d6 0x116e010869888a3 0x26cc50e448d8d42))) (q (q (w 0x26cc4e48846891f 0xf5c14883948923 0x12e604182ac8523 0xe6225fc38701f9) (w 0xf6c1ca44c787ae 0x132e0668b4a87b7 0x1392267c0d51569 0x134c18e44d781ae)) (q (w 0x29a2269c0d71822 0x1c0449444d982d6 0x14e422644ef9266 0x3dc27844ff8a5a) (w 0x23b441c442d885a 0x93e0f381eb049e 0x254228bc62b0b6d 0x2532292c98d0bde)))) (q (q (q (w 0x149629285ed0be2 0xa9429dc83b07e5 0x14f6146800d11d2 0x10be184842f1529) (w 0x22a445685df1155 0x178c2f689928a8f 0x262c2f3898c8aaf 0x14ea2a3c5470aae)) (q (w 0x1a7c22d453b8582 0x158632580128aaf 0x15ee15486471045 0x1636326863f0025) (w 0xe6c474819b0139 0xa34006820711da 0xb3c15186208b37 0x66c53d83f311d2))) (q (q (w 0x4c5138a6b0736 0x3426c808500fe 0x11342ed42a3851a 0x234c1da891e8b4f) (w 0xb7e0da82de8b93 0x24a2302c30915cd 0x18664c388dd076a 0x22a22b0c63d0ac1)) (q (w 0x18de33485250bd6 0x15ea16fc2df07f9 0x3426c82ef0b36 0xe541cd819b0546) (w 0x2b144ca459b851a 0x196645788fd131e 0x232444a8ac511c1 0x196632c83b511be))))) (q (q (q (q (w 0x196e47182e31129 0xed445782e31331 0xaaa32cc6590cb6 0x34a107c20f0ac2) (w 0x158623684650bf6 0x24ac475842f05ad 0x19ae4968663919a 0x19b62fd867f0ba9)) (q (w 0x24cc338c3b511cd 0x1ad62b684a48cef 0x1b264568a5f11c5 0x16c2365c9b703f1) (w 0xaa4152862303de 0x1d5c17b8a648d9b 0xa8c59346cf801a 0x1b461da88ea8547))) (q (q (w 0x1bc406485490309 0x1dd44e486d383f2 0xb261648c688dcf 0x19f413684b71395) (w 0xaa4152862303de 0x99411781ec8ddf 0x166c10682aa8e27 0x1cce2c684268e57)) (q (w 0x1d3e5498a0113c5 0x1dfe35d83751531 0x10323cdc529166d 0x234c46c88dd0832) (w 0x2e741f9440d90ca 0x4c310869b0dee 0xe6c0cd84d90ae2 0xaa441d83950582)))) (q (q (q (w 0x2424146800d0546 0x21d448889508faf 0x21ac488891e8ff7 0x176436a86989007) (w 0x203635b877f089a 0x175436f86dd02bd 0xe6c0bc86b70dee 0x244058880d0a76)) (q (w 0x79c51182c1060e 0x244443b82a91076 0x263c2ab897712a6 0x239400684d9041e) (w 0xaac10388af041a 0x20363eb82a3051a 0x2c9a40bc2c30cc9 0x23444ce480d901a))) (q (q (w 0x10f440684a50026 0x1c26c820f0aae 0x20363eb82a3051a 0x2e418382c1164d) (w 0x34154883b101a 0xa8c14682ab040e 0x1b6c29c89f8901b 0x205c23e843f08da)) (q (w 0xa8c107800f0a76 0x155c006800709b2 0x1a6437b828d072a 0x24405880b9072a) (w 0x1764161844b060e 0x1adc40685fb0baa 0x34154883b03ce 0xa8c14682ab040e)))))) (q (q (q (q (q (w 0x23f41e2874e8587 0x26544ce883f072a 0x24c41ad82c3101b 0x1f5c4c788e5115e) (w 0x83410382d31076 0x83c15582a903de 0x3426c828d0546 0x1f5e1e28b268587)) (q (w 0x8bc128882711f9 0x16c44ca868303da 0x1d8c4df8a17170a 0x1f5c38981fd0ec2) (w 0x17b414681fd06b6 0x1a4434183368e27 0x26fc50b85b10d23 0x8bc13287610ec6))) (q (q (w 0x42427e481783da 0x25fc22086b3103b 0x11b43cd84670a16 0xbfc34885af082a) (w 0xc1c04f80b10172 0x17ec0f6822f057e 0x205c0ff825d12ca 0x26fc16989990bda)) (q (w 0x1d8c50b8761151e 0x30140848c1685ff 0x1ac454a85cb067a 0xbfc4ca859f0472) (w 0x21643b089bf1386 0x205c0ff8453127e 0xbfe16989990bda 0xc4438d87890785)))) (q (q (q (w 0xf0e49f8859066e 0x110428584d11039 0x1e6c233846d12fe 0x7b415f83070172) (w 0x1c044c346918bf6 0x30a455b8a9c8f13 0x16bc20a8691132a 0x285c39f87510f5a)) (q (w 0xf0c3c087830f0a 0x24fc4b2838d03ba 0x11c40b81ff04ba 0x17b4169826b009e) (w 0x24c40ea82ff1332 0xc841a68b9911fa 0x284a17fc8e51572 0x2654294844b0bf6))) (q (q (w 0xf0e35986b112fe 0x1ca40848ab7130d 0x11b43ea897f0a6a 0x2c405c86910f36) (w 0x17ec0f682bf060e 0x8e417f46919262 0x97434889950b3e 0x2ae4190834d11fa)) (q (w 0x23945cc893103aa 0xf0c058806e85ff 0x21dc0ea87d705fe 0xc9c47e80c901da) (w 0x1c4c4728ab91732 0xa54003817104ba 0x263c4bb8999051a 0x602037c93105a6))))) (q (q (q (q (w 0x59c1cd42ff8942 0xa8403788af0d9e 0xf7c2c686231076 0xa8c10785570586) (w 0x1c00684d9051a 0x1c943a086ee80df 0x29ac47e81f90ef2 0x263c2f6899d107e)) (q (w 0x24c41ad899905c6 0x3241ca88af11ca 0xb0c2c6820f030a 0x8343ab800d09b2) (w 0xa34151806f054a 0x24443bf88768787 0x176c2fd8953089a 0x15ca348c6bb0baa))) (q (q (w 0x155c1e184a314e2 0x1364161858d00de 0x1e5c1fe43c3851a 0x17ec4a98abb0ff2) (w 0x2664171898f0baa 0x22bc472893106b6 0x1bbe35b81a3078a 0x7542c5879b12fd)) (q (w 0x70c057898710ee 0x4c53581bf0932 0x1bbc30d81db0cbe 0x263c4bb862311fa) (w 0x22bc107855707be 0x23940f381ef0eae 0xa8c03782a5041a 0x1364161858d1262)))) (q (q (q (w 0xf0c1ca800d000e 0x76c34841d5851a 0x155c4bb81d5107e 0x1d5c457820f131e) (w 0xa9410688e503ce 0x163414682a300de 0xd6c40684d90586 0x83c4c7893105c6)) (q (w 0x7bc3ab88af1332 0x1bc152820d11ca 0xb0c2c6828d0546 0xdbc5b4406f89b2) (w 0xf6c4ce41d58d76 0xa34161858d00de 0x8342cd406f89b2 0x1bc399872a8587))) (q (q (w 0x1be151828d09b2 0x160c46683551191 0x160e10688e68787 0x2aec2c5c5491461) (w 0x18ac21e88d3094a 0x1bdc2ea443d91b2 0x195a21ec43d0bf6 0x204419b8675046a)) (q (w 0x1fbc5018805137e 0x1b9437185b10f3a 0x10f434686810d12 0xf14535848b0172) (w 0x160c46883950026 0x7bc46788d51192 0x155c00384d9041e 0x20ec1e182d30b86))))))) (q (q (q (q (q (q (w 0xa3400682a30552 0x17b4037862b041a 0x23ac5b281f8887b 0x249442589211236) (w 0x16c43fc83b50efa 0x18ac34486e50dc6 0x20c436945838bda 0x18ac3fc8a030efa)) (q (w 0x159c0538b1a8b1b 0x105448f84a50f36 0x2e42c685171576 0xc1c49288eb0162) (w 0x288c160853b076a 0x81c5c786eb072a 0x122c2c185ed0c56 0x3415182a91076))) (q (q (w 0xa342ab806f03de 0x77621e82c303ba 0x4c59388d10a75 0xa8c154800d09b2) (w 0xed4497443d851a 0x10f40ee84a591c6 0xb0c5c7820d00de 0xa8c154800d1076)) (q (w 0x2c420eec207051a 0x20fc473828d107e 0x1bc154883b03ba 0x3414682a3041a) (w 0x17ec0ed85d483bb 0x19443bf85a68587 0x2044610867510ca 0x2aec3fc8a030ed6)))) (q (q (q (w 0x233446c865b11a6 0x200c49245838bda 0x25142ed458d876a 0x1dfc1a1844d07c6) (w 0xb0c2c1858d06ea 0x188c146883f03aa 0x169e38085728b07 0x154c60a465f8946)) (q (w 0xed430c88d90d23 0x1a4449446d38dd6 0x1c042e486d3124a 0x7bc0e181850192) (w 0x163420688cc8b93 0x172407e8185037e 0xf141f48a6b0cbe 0x1bac0078677072a))) (q (q (w 0xa340ee82a10c46 0x834006800709b2 0x1036151855700de 0x31b450b86890d99) (w 0x186433a88d9101e 0x1bac05382e3076a 0x14d42ce458d8bda 0x199458d858d037e)) (q (w 0xa8c2bd806f059e 0x155c328820d040e 0x3426c80130946 0x4c24c8b27051a) (w 0x17542ec861b0896 0xa84311840d0bf6 0x101a0dfc4d903ba 0x1c0078185097e))))) (q (q (q (q (w 0x1df43e18a1c881b 0x146c37888371062 0x2c9a25fc0d70aa6 0x1636006866f07ae) (w 0x23ba2e4c4a30ae5 0x1b9c28b88f50832 0x25c446c88a5142e 0x145e4e486f10aa6)) (q (w 0x154c0fc89cd0de1 0x234c4a488ef0c33 0x1dc54d465f929a 0x2aea03bc7a90cbe) (w 0x25bc47b894b0d96 0x1da32fc98311ba 0xc3a03bc65f0a2e 0x2294453889f0aa6))) (q (q (w 0x177422080771152 0x50c35b85d50bb6 0x1de064804700d2 0x13340a1c6b716a9) (w 0x186c51380770176 0x93c1078013164e 0x12cc0f782a90c46 0xf6c123857b15ca)) (q (w 0x17240c280fd05da 0x83426c806f0dd6 0xa34151883b054a 0x342ab8007001e) (w 0x1dc05d430f8b1a 0x12642068a270cfe 0xaa4311824f061e 0x2b94259820f03de)))) (q (q (q (w 0x3f417683db048e 0x1bc37585c9030a 0x20ec152820d09b2 0x1c007828d0546) (w 0x1de2c6800d0aae 0x238c45686191309 0x1dc47d898d12ea 0x15ec10782a90c46)) (q (w 0x3f417680c9048e 0x1bc37585c9030a 0x20ec152820d09b2 0x1c007828d0546) (w 0x1de2c6800d0aae 0x17b40fc89b70d99 0x264447388b111fe 0xbb403b86891336))) (q (q (w 0x17240c280c901fa 0xf6c03786eb001e 0x8342bd8557041e 0x20ec12382a3054a) (w 0x3400384d9051a 0x226a03bc70f0b1a 0xed4495424f876a 0x238c2c18894861f)) (q (w 0x7bc362824711be 0xaa412881ed041a 0x20fc161440d851a 0xa8c2bd82a90d8a) (w 0x9440f6820d048e 0x1fea161c4d9051a 0x22c4362830f0b06 0x7bc10682a9081a)))))) (q (q (q (q (q (w 0xa3441f825103da 0xed44924517848e 0x76c2ed45178a2e 0x91c2bd86c5107e) (w 0x136412881ed041a 0x76e14682a30552 0x944206877f0a2d 0x15ec16181db089a)) (q (w 0x155c26c82a3041e 0x83403b824700de 0x76e146825103da 0x91c45881dd1321) (w 0xa8c10786c5107e 0x9440f682a109b2 0x1ba0edc28d03b6 0x93e03b8247049e))) (q (q (w 0x6fa128c3130b35 0x6fe0f380770d6e 0xa8629a85fb08d9 0x2aec2508573123e) (w 0x2c405c8a17030a 0xc1c3b180c9016a 0x8bc15f8c750ece 0xa9415581ed07be)) (q (w 0x91c2cb86eb037e 0x23ac1848557124a 0x17b4037862b03b6 0x24ac1278251125e) (w 0xa34151820f00ee 0xa92161c00709b2 0x24bc16182d3037e 0xa34151820f1256)))) (q (q (q (w 0x944127807709b2 0xaac0f381dc84a3 0x77635b82a3051a 0x942161c7011309) (w 0xc3a128c06f076a 0x83c127825103fa 0x1bc26c828d0546 0x1a8458d424f80ee)) (q (w 0x83c46f899104a3 0x93c26c828d0546 0x26cc50b85ac861f 0x147420c826b0ec6) (w 0xfcc593440d80aa 0x76c03b80930122 0x7b415f83068a2f 0x145c0df8535854a))) (q (q (w 0x1dc12382a3051a 0x1a1c19a4517861e 0x14dc2ce4335867a 0x61412888dd01fa) (w 0x1c00785490aa6 0x26cc50b8bf4867b 0x146425e867d101e 0xb8c2f6870111ba)) (q (w 0x2c6a2c1c8d90c56 0x234c5f0846d0dae 0x170c46c833d0b06 0x2d4107800707be) (w 0x93c12880b90162 0x1bc0df82a50aae 0x29ac151830f09b2 0x3428b828d072a))))) (q (q (q (q (w 0x146c24887908173 0x18ec05c41bf93ca 0x196219ec4d90026 0x83433b883f0786) (w 0xfd431186eb03de 0x83c31d833d00de 0x4c1cd81670d9e 0x145e151828d09b2)) (q (w 0x96441f8b990ce1 0xcf428b81ed11d2 0xe6c0b386cf164e 0xcf603782a3051a) (w 0x23a412c883f1161 0x225228bc28d03da 0x145e28b820d076a 0x274c2c1c0ed063d))) (q (q (w 0x26fc19a458d869a 0x834128853c8b3b 0x145c0ed824f112a 0x1b3c593806f067a) (w 0xa8c146839b02ce 0x14f41288258867b 0x238c00a88fa8b93 0x96230cc35b06aa)) (q (w 0x7b4474853d1636 0x2c9c10686a1002a 0xa341cd81670d9e 0xed447140158546) (w 0xcf403780150a7b 0x5626c80130c76 0x238c2d88351085d 0x23ec0f7820d0b3e)))) (q (q (q (w 0xf5415285471326 0x24bc456883b00ee 0x2c9c1e2820f131a 0xa341cd81670d9e) (w 0x4c31d86230546 0xcf600a800d09b2 0x10be4df89e311fd 0x196647387ef132e)) (q (w 0x264432c899f132d 0x23fc1a888e68cb3 0xf6c03b83d50cb2 0xa3459383c5041e) (w 0xcf426c86230546 0x20fc1e186628cb3 0x2334127892d0cee 0xa34151820f0cb2))) (q (q (w 0x136459383c500de 0x233219ec33d002a 0xa9441d892b03fa 0x54107833d03de) (w 0xa8c146800d09b2 0x172441f8932867b 0xe6c0b386cf002a 0x7b459382a311d2)) (q (w 0x20ec146833d041a 0x3419e820d054a 0x22c219ec2a3051a 0x5419e889b07b6) (w 0xa341cd81670d9e 0x93c44a40158546 0x2c9c037889b0a2e 0x20ec155820d0d9e))))))))) (q (q (q (q (q (q (q (q (w 0x59c15180150552 0xcf6146800d0736 0xe6c0b381db0879 0x2b1221ec015051a) (w 0x237c47088c90c56 0x280454945c9876a 0x26343a788e28cb3 0x19aa32fc99311f6)) (q (w 0x20fc1e1865f0b92 0xb0419e843d0cce 0x834169883b05de 0xaac154862103de) (w 0xe6c1e28167002a 0xa8c1078013164e 0x1bc00684d9051a 0x1f5c1e1866a802b))) (q (q (w 0xcf417185c8867b 0xa34151820f00de 0x7b219ec3c309b2 0xa941ca82c104b2) (w 0xa8c19e81ef04ba 0xafc12c433d851a 0x6fe2a981be887b 0x834152843d03d9)) (q (w 0x97414682a3067a 0x14ec0df82c2867b 0x24bc5c788750192 0x1284323818512ea) (w 0xb4c1e2825d0c46 0x59c17741bf9446 0xf0c07e865f02fa 0x6fc15581ef041a)))) (q (q (q (w 0xa34151820f001e 0x1bc2ab800709b2 0xb4c1e2833d002a 0x197a0dfc00d1446) (w 0x7bc10683c30b36 0x136414682a3041e 0xb0e16983c5067a 0x3b430c86c91589)) (q (w 0x2634497899311f6 0x188c2508647030a 0x288c0df82c30556 0xa34151820f05a6) (w 0x97400a800d09b2 0x83425241bf867a 0xa8c15482a50c8e 0xcf400a806f051a))) (q (q (w 0xb0c0df8b268587 0xb0e28b889a837f 0x6fc161433d8eae 0xbfa161cb2700de) (w 0x81c36782ab02ce 0x2c9c19e8a230586 0x3414682a3037e 0x3f20dfc01500de)) (q (w 0x19bc05d8185029e 0x3c61982d11072 0x12642518557000e 0x8340f380150552) (w 0xa8c006883b054a 0x10644a7414f851a 0x26d44f185b712e6 0x7e43b98779137e))))) (q (q (q (q (w 0x1dca161c8e706a2 0x262c184831d085e 0x151c16188df11f2 0x3f403488ff1162) (w 0x72405d81850192 0x19840a783c5144e 0x191c24c81ef041a 0xaa415284a30c46)) (q (w 0x6fc41d83db0eae 0xa34151820f001e 0x155c006800709b2 0x53a07ec01508fa) (w 0x8345cc414f87aa 0x1bc330814f0cee 0x3f441f801508fa 0x191c154414f851a))) (q (q (w 0x63409d41bf85de 0x21140df814e8393 0xa34151801501fa 0x53e18780fd801a) (w 0x225c44a820d0b19 0x8345c542c39136 0xb0e1a682c30786 0x53c0ee86470171)) (q (w 0x1d2a168c01501fa 0x4242a98ab70922 0xa844be886f130a 0xbfe43a89750f36) (w 0xbfc292840d12a1 0x1bc168897510ea 0x188c0ed824f0586 0x1364107855707be)))) (q (q (q (w 0x8bc1698499000e 0x191c29a80b103da 0x1dc00a814f03ba 0xa8c15280fd048e) (w 0x3241908381051a 0xb4610686a1064e 0x76c168825111fd 0x30d44d342d181fa)) (q (w 0x24a422084d115ea 0xa84233886f124e 0x103448f85fb0f36 0x23ac497886b0bda) (w 0xe0406482d1124a 0xc9c169822f0162 0xa940f685350642 0xb0c037820d0d42))) (q (q (w 0x91c03b81db049e 0x83c2ab83df0c46 0x1c26c828d0546 0x53c0ee84990c8e) (w 0x2332058c01501fa 0x191c05888e30172 0x1dc00a814f03ba 0x22c200ac0fd049e)) (q (w 0x93c00a889504a2 0x285200ac0fd048e 0x2cd203bc6a106fe 0xf9c4ce40b18bf6) (w 0x53e0108b5e8173 0x25aa0edc6fd12d5 0x1adc2e941dd8dfe 0xc44081833a841f)))))) (q (q (q (q (q (w 0x7760ee8962848f 0x83e25884b5041d 0xcea128c1db12cd 0xd444f142a1817a) (w 0x154c51881d28547 0x7f41a882688587 0x83410f844885a3 0xc3e10a84b885ff)) (q (w 0x209219ec1b70e79 0xc9a153c2a701ea 0x1c721edc6a90442 0xc8a02bc057153e) (w 0x45c1a343df86ce 0x222459f82fe881b 0x120423b83bb1716 0x83a17fc6a108fe))) (q (q (w 0x7ac12a442f8be6 0x119e2d181e4887b 0x138c252ca7f0de1 0xc7a258c4190c56) (w 0x1c0c4b544b581e2 0xda61b482fe8973 0x7bc1938bed054d 0x1b7c107895f158a)) (q (w 0x4bc1dd82ff1112 0x2574327862b074a 0x11fc04c848108ee 0x26c18386a1109e) (w 0xb8c04a825d0cd2 0x23cc1aa86eb03ba 0x77625c892306d2 0x3d4224882503d9)))) (q (q (q (w 0x22240978bed07b6 0x120423b83bb074a 0x213c23f8099012a 0x77421782590442) (w 0x1a8412e809b06d2 0x25612884b91246 0x22ec0ed83b912cd 0x25625c8923012a)) (q (w 0x248a04cc32d1595 0x316462d409b8972 0xb8c1af85f100aa 0xed446b41db836a) (w 0x256128809b012a 0x77635280ed07bd 0x7b61a18b590681 0x228a107c0830305))) (q (q (w 0x42c45d4095812a 0x2541da83b911ae 0x43ad8204812b 0x25604a809a8003) (w 0x12d204dc62b0585 0x71445c42058432 0x96638f87a48443 0x2f72153c6c71555)) (q (w 0x25412842c38886 0x9461b98a4e812b 0x17f435b838913e1 0xd5620c8aa885ff) (w 0x15bc2ad856b1111 0x15b42ae8bb886d3 0x156c1edc977111e 0x17ec50543df890e))))) (q (q (q (q (w 0x1d9c4a9822f085f 0x1ab40fe85ed1222 0x112606b835f0d0e 0x16c223bc4150b71) (w 0x277c18e447f8bda 0x18ac4dc831c8903 0x1a0c34381fd0bda 0x101420083448973)) (q (w 0x16c42c5853e8803 0x17b425c862b0192 0x1a04493892b03fa 0x105451444058d06) (w 0x1a1c29f84eb0192 0x1366290869f0d06 0xa02275c5fd04a1 0x243c035822b05ee))) (q (q (w 0xd5420c8afc8457 0x1a1428e84d68a2f 0x1a1c06b848109af 0xf3e25283ce8a4b) (w 0x2ada252c9b50b5d 0x1a6229ac0d706ba 0xea4097453b8d5a 0xed4442455b910a)) (q (w 0x16f22b5c90b111e 0x10c4276456f8866 0x1314236458b81ee 0x254a2c6c05f0852) (w 0xed4457897702da 0x6441cf893082db 0x326c498459b825e 0x19744ca45b7949a)))) (q (q (q (w 0x16e647e8bb90d62 0x172647e86b312fd 0xa94251802f0309 0x35c25c44a3810a) (w 0x7f431585b08c33 0x23ac35989268b63 0x23ac358892c8c43 0x17241da86208c8f)) (q (w 0x197e36888fc8b93 0x254c3a589b309ad 0x152422583db0a6a 0x283c28184210202) (w 0x135e3568bb90b0a 0xf6c55081ef0a49 0x2a944a985490942 0x140c17b80c10896))) (q (q (w 0x204c37c8a6b141e 0x11f400a86ad181e 0x149604a885b010a 0x196032842918c9) (w 0x25da2b7c64b0add 0x188c250858b0a2e 0x2a8228bc6850d06 0x263c2f58517163a)) (q (w 0x1944a9851f0ade 0x26644c38525042a 0x12c2032c09510b6 0x1a1434085178aa6) (w 0x26541da892c8a4b 0xe7c5e689308adf 0x1bf42db458b825e 0x27604a809c8cc3))))))) (q (q (q (q (q (q (w 0x291a331c09514f5 0x2541314667812a 0xbbe04a82ee84c7 0x29aa335c0950f95) (w 0x2541f64671812a 0x19de04a8a2287db 0xbb21eec09507b9 0x25400942ed812a)) (q (w 0x19fe04a88388027 0x221a348c0951075 0x25456f46c9812a 0x4604a80108d97) (w 0xbca004c0950011 0x25424942f3812a 0x19be04a866e8927 0xbc2174c09505d1))) (q (q (w 0x25403742f1812a 0x15ee04a857a80df 0x9d2367c0950f8d 0x2541274275812a) (w 0x6fe04a81be849f 0x5207ec09501f9 0x1c6406c4015812a 0x19e204ac6230c66)) (q (w 0x1abc4ca46338e82 0x1abc49646d192fe 0x10542b046d3924e 0xd5628e83548dcf) (w 0x1bbe4ca86b111f9 0xe720f3c1e704a9 0x1e2237cc59b07ce 0x2b4c4ce47138dfa)))) (q (q (q (w 0x1abc4c047138e26 0x1cae3878c468e33 0x198a399c2170b7d 0x166c1f38c0f0c3e) (w 0xe623a7c85b0ad6 0x19c4141816b0536 0x18f430f80291772 0x1ccc2dd83cd0866)) (q (w 0x1cce2fe885b042e 0x25523abc719132d 0x25e405689910a2e 0x247a056c6850d02) (w 0x1cac27745178a4a 0x74c51283548eb7 0x74e4cb899112f2 0x1e164aa86111161))) (q (q (w 0x24c449286191255 0x263c48889768c33 0x12e41da8c8e8f8f 0x22c44c8897901ae) (w 0x1a7c34e869b133a 0x1be42e444b98a76 0x12e437cc7030d5a 0x14ec36c869b025a)) (q (w 0x14115809c8f97 0x27e4433844d059e 0x9340e385d50686 0x260435988ff04c2) (w 0x1be4115c6ad10be 0x1a6c09683130f96 0x1b5436c86d70d3a 0x245443042618a76))))) (q (q (q (q (w 0xb3c09c822a859f 0x1b6436a826106be 0x1a7409683130dae 0x1864497422b8a76) (w 0xb8c22442619136 0x26644c7893112ee 0x1a7c34e869b115e 0x982224c22b0a76)) (q (w 0x14ec34f869d0d36 0x1bfc22483b504c3 0x1c0c25c44498972 0xd7c16744498892) (w 0x11260968449059f 0x49c13980051425 0x28dc2ec8503033e 0xb3438840058896))) (q (q (w 0x112c05885030dea 0x14ec34d80fa824f 0x1154220891c833f 0x1f14032873b09ae) (w 0xd5420c84bd025e 0x146c1cf8a4d0bd6 0x263c498897712a6 0x242c342871308be)) (q (w 0x8ac09387010ad6 0x67c356869d0d3e 0x14ec34d84490bfa 0x24a428e852480cb) (w 0x2494495892f123e 0x67c3808065076a 0x1a7434d86ad024e 0x17f4115853b0d3e)))) (q (q (q (w 0x1bfc58c40658892 0x14ec34d80650cd2 0x26b2032c53b0dae 0xc4c032822b8272) (w 0x2b2032c449025a 0x1cac4ce89790a36 0x1a7434d897b0e06 0x1941c2853b0d3e)) (q (w 0x14944aa40658892 0x26444bc899b1312 0x2ac416f40ad933a 0x1e4c34d86d90e26) (w 0xc743b38777045e 0x26640fe80d705c6 0x22bc4c786ef12ee 0x4b418986870d5a))) (q (q (w 0x1a742a3869f0d36 0x9841da80650a76 0xb361da86d084c3 0x98613086ff0971) (w 0x24c41b9874f1499 0x19429d869b0dde 0x9860cf82610c22 0x18ac1e7c553079d)) (q (w 0x24ac494892f01ae 0x1a1434083b5124a 0x98429d869f0d3a 0x67c37f819f0e02) (w 0x1f24394853484c3 0x141c1aa89870202 0x24c44bb89530a4e 0x1a14356898f0da2)))))) (q (q (q (q (q (w 0x14ec34f869d0d36 0x67c032826101a2 0x11261da86d286ab 0x24a448f809b191d) (w 0xed4492892b125a 0x14ec34f869d0d02 0x26e1aa826100ca 0xd5404d85270891)) (q (w 0x19413080d1033e 0x218204dc53b0dae 0x4b4189809b0456 0x38e38780e28137) (w 0x25540e9862b12f5 0x23fc1b784b901c6 0x265c4c889790d62 0x1a7434d8685133a))) (q (q (w 0x26c032853b0d3e 0xb3c04dc09b0e06 0x18ac0e940e3825a 0x266c4ce899112aa) (w 0x38c41081390266 0x1a7434f80650136 0x4b4342853b0d36 0x26e34185b080cb)) (q (w 0x2400880130fb9 0x38e1d4888e8027 0x74e26d836907b5 0xdac174804316d1) (w 0x24941da89768457 0xecc1cf888284c3 0x162a174c55b059f 0x19742ed43558626)))) (q (q (q (w 0x14e427f833286d3 0x11260dc86628753 0x117e29185d10efd 0x2e0a25cc69b0a75) (w 0x117c26144d78c5e 0x148e2f78b6288bf 0x148a1b1c44106c5 0x183c04e45238d06)) (q (w 0x17e4022844d10ce 0xdcc27581c7162e 0x3420e3c24d0bfa 0x9e2275c5fd0c22) (w 0x244c0ad8677005e 0x24c257452780c2 0x151e38280fa8a6b 0x1a1420c851909c5))) (q (q (w 0x162e0328a528ab7 0x57a2d8c2e3187d 0x1a404e45d18386 0x94c08d809c8bb7) (w 0x1041f68343068a 0x3ac02d815e84a7 0xf9c60781c30dae 0x166c2b585b7076a)) (q (w 0x162c1ba825306ea 0x67c4e386ad0a76 0x183e3568bf08bf3 0x1bf429c85171261) (w 0x1ab464489250dc2 0x145c34d80a68a2f 0x1434497860f1256 0x21ac1ba8c89124a))))) (q (q (q (q (w 0x24a449386ad00ca 0x29e0cf85f90dfe 0x94c075805b0ba1 0x16dc1da83e7181e) (w 0x94e1ba859b0ad6 0x29e05386d50a75 0x94e529852d04a5 0x145e1ba852d18c5)) (q (w 0x19435684b904a5 0x1492129c19f014e 0x14ee48f85258a32 0x31fc495827b191e) (w 0x117c49286fd1262 0x24a41ba852d023e 0x194053825310d6 0x1bf416640a7833e))) (q (q (w 0x145c2c542538da6 0x29c12986ad0972 0x29e0cf8701033e 0x1ee10e807b0069) (w 0x19aa129c2451489 0x162a13dc04107da 0x1a6c35f42cd8dfa 0x117e37e85c887db)) (q (w 0xd541da806f17f5 0x1afa25cc56b0b6e 0x1bf425c45178d3a 0x29c22f844b0bf6) (w 0x1bd428144b9833e 0x280c2a982668b17 0x1014315809b04c2 0x24c449784ef0bda)))) (q (q (q (w 0x145c25c889b1256 0x1a0422586fd05c2 0x29c22f84f50b2e 0xed4377409b833e) (w 0x67c133c6470dfa 0x26e053809b0973 0x303c04182230549 0x95416282bf0596)) (q (w 0x115428c82608a2f 0x1eac2df8415086a 0x19ec60788110446 0x145c2ea86510dee) (w 0x1a742f98bfb0882 0x17c42db856b049e 0x145e38984bd115e 0x303c50b80830d99))) (q (q (w 0xb1415f82cb0ec6 0x1a0c117825518ea 0x16e42ea42bf915e 0x136c26c83df0ada) (w 0x16c22cdc98f0d5a 0x1d64408845506c6 0x106429187f71406 0xd8e25e85f10a32)) (q (w 0xecc1b1859b04c1 0x7f44a985f10ad6 0x1bea1b1c3b5131e 0xa940af85010cee) (w 0xa41b4828f1892 0x10ec2dc8033005a 0xf7c2b684f104ea 0x1ab426d84d901de)))))))) (q (q (q (q (q (w 0x9d64c7885b0a5a 0x31d40d1833107f9 0x1df43b5831d1456 0x98429187f90f2e) (w 0xd8c36a86df04ea 0x145c4c781fd057e 0x14b434386ad0e26 0x16dc2b5824f0cbe)) (q (w 0x22bc17189530be2 0xecc1cf812f07da 0xed42cb82cd08be 0x117c1da83ed1686) (w 0x93e04d819f014e 0x234213ac5450841 0x149413042bf851e 0x165c307892b080a))) (q (q (w 0x13bc498889b09ea 0x29c647845f138e 0x26c127891f033e 0x2e5204dc0a70972) (w 0x31342e488770712 0x12ba127c0650cc2 0x1254509861f05c2 0x2bec520870108d6)) (q (w 0x21dc2db838900da 0x93c294844b0dfa 0x93e2fe80650d5a 0x15ac1c482ff0e65) (w 0x1a743308c4d10ee 0xc6c2d942cd80ca 0x1a0c4d98a1709ce 0x162c2e9431b8d0a)))) (q (q (q (w 0xc6c3d484550882 0x10644cc84bd0bd6 0x98437f87130a32 0x263c1c4852d0986) (w 0xb3437e887712a6 0xe7c097845f049e 0x67c03286ad076a 0x93e04d85fd014e)) (q (w 0x14ea166c1c30139 0x1bfc2778c8f024e 0x31fc49289311256 0x188429684c30dfa) (w 0x17f4127886b0712 0x29c0cf80650d5a 0x29c0cf82670136 0x29e0758bbe8137))) (q (q (w 0xea2093c38710f1 0x17cc356887910a2 0x1c0c093870d18fe 0xbb431c419f80ca) (w 0x7540218493039e 0x21e40a683ab025e 0x1c0c384899d00ca 0x13c4014843a8087)) (q (w 0x25e2014c0ef02be 0x714014814d8a4a 0x2ecc4c889551122 0x10c4ce83bf0716) (w 0x1c240328127033e 0x1c3c38189890e06 0x26440a689548053 0x267443c811d1312))))) (q (q (q (w 0x1ab4014869f0daa 0x1c0c384870d0e1e 0x25ec021819f00ca 0x14cc05640298136) (w 0xa428588790a72 0x1c24386870f033e 0xa6032809b0e06 0x10041ee806902b9)) (q (w 0x141c02280d105b6 0x1d5c587852d023e 0x1c0c093802910f2 0xa604d80650d5a) (w 0x10e0e781c10139 0xa02032c5010df5 0xd0204dc24d05e2 0x55a056c371049a))) (q (q (w 0x476075805b0386 0x239a093c64d0559 0x17dc388414d8052 0x70c131419f821e) (w 0x15c421b41c182a6 0x1f72127c185006a 0x204a133c0df01d6 0xcca16dc0df01d6)) (q (w 0x1a6c18642ed8be6 0x2242178c8e701f6 0x1b1463c431b8766 0xcce6298ad08663) (w 0x2392198c33105e1 0x2aca1b1cc1d06aa 0x106450b89b31432 0x753)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(2,2743307479841852579837150326538911554578227352),(4,128657491853445),(8,128657491853459),(9,1053962173935091798),(10,102815948365981),(16,247),(17,9371954901324905283721),(20,974901),(21,71334740861516989435388037),(28,1582191373794443236556237485244420),(29,1582191373794258791636246970105860),(32,135252279746695),(33,869290396399902854),(36,1035923583283822759),(38,1144035259953479724),(40,139653681987788),(43,1582206226354241226135316910358532),(44,9740205152083120300036),(50,77078097870491797157298327),(55,842268249014116476),(56,628940037776913479627451900052),(57,12138371980050819596356),(58,900812294652502148),(59,12148088995),(61,567035781593571926162277466245),(71,14942214005766452543494),(74,571997516237329525892201685056),(76,17614096554156082120614530692296097798),(77,40878466961400845889198586502919028870),(78,95668115996806),(82,13577312604388730216457),(83,59243748473242993885773957),(84,130869171668525777130979336),(86,8523251546599669833878),(88,130857387614409),(92,1135012122008674428),(95,15237393441090730926099),(98,117658147291287),(101,292179540974397115527594188822),(104,15436677319),(105,15436792007),(108,129757876101284),(110,139653614968944),(113,1134992876326314037),(116,100617461989524),(121,4381456082568430915963916080717860),(124,2393581855892634958362446972370964),(125,139654889734197),(126,1035930730243580061),(131,37726371512884956802973384372658518878577282498566),(133,12148121769),(135,127557845835957),(136,10256632915856673923090),(137,10256777044239291965458),(142,7969700589106730508421),(146,968378385838825631),(147,9334975835989278490764),(148,963857191877664914),(149,963870386419851410),(151,1523770),(153,110512261234745),(154,968375087236694163),(155,6789221573774440579100),(156,140199075184697),(161,130857387499686),(166,17047126135),(167,253),(168,104466155430061),(177,19608222461947780761275046981909266440),(182,23021327165978226339456329898488127924239795134489),(195,12986944727638819987479),(200,105565600014461),(202,7969822189595405746312),(207,628949710807013588417247633589),(213,1108004269079306409),(214,905320293467455641),(217,864791195355127833),(220,8117346601489669456017),(223,72845344576067833320013958),(224,74356944617474937222013078),(227,5152341175650583891762889056772265),(228,693273020692386448246155976724),(233,1053963823134769180),(234,106115422937254),(235,6789181034780523896965),(237,2292152473993263838378638795153433),(238,1139511323186667673),(242,124825206662251983023669283),(243,819750800968704165),(244,134152566546580),(246,7010591510957521068184),(251,3800421132487614603289),(252,11363649243207575085076),(258,828761848581136517),(263,8117346601489736564869),(264,102763306790158905553362969),(272,7121298991500185804953),(274,69823915659915026832359586),(275,129205167038618),(276,8892253976570713374877),(277,9076667381809801404573),(278,106115422937242),(287,10846928735012479344649),(288,10847144907794660253730),(289,103366957998189880329822233),(291,93696104703966974746763283),(295,344403642622235656689043412658842315587717),(296,1099005866924236969),(297,70126146975197199200444552),(298,819750800968704162),(299,1035923583082487970),(300,12064467880474358890500),(301,1035927981531652258),(304,1135023667215499317),(305,9076626847212655263888),(307,7895936133009253769302),(314,999919526551707805),(315,986394433817075869),(317,77078097627279823079678096),(328,129205569806511),(329,128654404575399),(335,296760788041313190439944448717391366594693),(336,767558489734897463723427012627),(337,11437445230550093045801),(339,968378385771602073),(351,9408902456312050704557),(353,812122821726079750340384202820),(356,10967226299533143642259579686401130500),(358,6420192104062886551686),(359,102265050898485),(360,732891939054745133107468615688),(363,107599010140683813456879657),(365,9297888682611179692156),(366,972895730301067417),(367,6490995049355604497063292279652400),(368,140203907670214),(372,105565599793205),(374,76775645023141755411300550),(375,1085464828586475654),(376,1144041311831515316),(377,1085464828318040198),(380,34155733495848673559027785),(383,1099005316966981785),(384,2150175607069896720337866078683142),(386,2393542229418190921537392270819348),(389,2292174757820739162940200003551238),(390,16376455351),(391,8707655931444424056965),(395,70124486732196270763475077),(396,2393604140929220610521119094079558),(397,139648446242869),(402,623994323983044137830048964741),(405,2535581006038903833212672262348832),(406,119988322805682997972582406),(408,139653480448183),(409,2292152473388800982623866927480864),(410,11437260579666835849238),(414,1012664271464551554390421651462),(420,2048768509300306193827614299308036),(426,138551351525429),(428,421996660355358394052522362193109764456468),(433,1135012671697354817),(436,9408947492308324499622),(443,1098996520874180756),(444,421969742677092898114105378711087295365124),(453,1099005317101461688),(455,8117436673481881297029),(457,31058024950335131328817159705780938463465598664708),(462,74356833968549987819643032),(468,8458022326779873953882419053010980),(481,864791196093325353),(486,8523427202930136350852),(487,309521886043776930734474993684),(488,193137991266184144307630505990),(489,193137688850243785514731831302),(493,9298212976966775767068),(494,869299743725060230),(503,9076653869361651769497),(504,609136625549205299191700971689),(509,9371761233896813011009),(516,1531272257522393108),(517,179227241136199),(518,9076626847212990832787),(519,255045572327589054522597621764),(520,887298196832829572),(521,109412279795844),(529,11953940561512800755716),(530,8117553783565471350924),(531,9298244510966569345148),(533,31133566412661804620914708),(534,9002984002601251741829),(535,1108012516356202662),(539,1026937276964864197),(540,954875284611965060),(542,819750801170038951),(543,1026937276964839556),(546,179226167279687),(547,179227241021511),(548,544750141319921844904694808710),(550,14362935495),(551,120409275457693),(552,6899875013320668119180),(557,244),(563,124825317342716425280978979),(570,14942340130748496445506),(571,1099005867796045893),(572,923326993851793540),(575,107598567396306946577735716),(576,12580931688989460824084),(577,986377388634980484),(578,1058434982672908420),(580,126456052408487),(582,181),(583,8458527403595487221965543755251732),(584,126035128867282862048190484),(585,8523265057397478129798),(593,61963942288379895728021637),(594,15680218908594258329668),(599,1080987069898653840),(600,2535603291981925496576195246571593),(601,1144037465621479582),(602,828761848245592197),(607,2535603290470620616562527376277529),(611,869297544165146778),(613,12544200349672429264915),(614,1080987069898653896),(615,1032473428561955796012945842181),(617,254446340193222683494319122582185859870757734928556038),(619,18777455061154226343705024264940322861),(629,15637995689),(639,14564253849),(644,9076798001593365741705),(659,4381473423100591276289134458617989),(666,1080987069898653871),(670,1080962875004944449),(671,120960709206164),(675,139654151536693),(683,213),(685,102763085447249917576388681),(688,7969957324525483360392),(693,138551351279669),(695,1135033562820296757),(701,596752992034342884980420837516),(702,1576312102422495262),(703,9076811514592278274246),(704,2015445),(705,828761848245624985),(707,1080995317913796782),(710,8560262140434175893637),(718,15237289858851003482134),(723,9408974506208635027660),(726,7221379650771543236786418746949652),(728,111225344864155832655814697),(730,14351864145614343290884),(731,138551351410741),(743,139648446734389),(749,7416374830838089588870),(770,93694961032856553415680025),(779,12282405012),(782,130307900031163),(783,8560118007651766509701),(793,15680241429891399680048),(794,12986944728738331500553),(795,8412616109903590531145),(796,139654889570357),(811,1648378493627318318),(812,770029838001856142396757450788),(813,8855247895676850700337),(817,6899906537417474179206),(818,1144046262788374702),(819,842261651340263558),(821,74355948493299354684227718),(822,9076865564383869657254),(823,869290396399935622),(824,1148522920890466438),(831,58337570662409229239976070),(840,58337570675921678262050950),(841,107598382910851808959569961),(842,15532708014095745040434),(858,71334482607099957166186636),(868,57430765657770061112615070),(869,869292046472691846),(871,869292046204256390),(883,7969957324525482868805),(884,14499699355916580896826),(905,1015904),(906,14352044320389790793794),(907,14499438098204019703812),(908,139652338999399),(909,14647012050793696116740),(910,14610172612439680614406),(911,15089733908562725355524),(912,10293760624173689438274),(913,2393564522011669832017055712936006),(914,3481897),(915,3514709),(916,3547417),(917,1581152),(919,108203030288100962167349295),(922,14462598659850004201478),(923,15385134061506068627506),(924,14794640053176776130566),(925,3481929),(926,15089787958356128956422),(927,3481959),(928,3481969),(929,8449437541010284544133),(931,102816619421853),(934,3449113),(936,3514649),(937,106389641527147772021833753),(938,106390084249006641368006681),(941,786496),(943,3350823),(946,3449129),(947,2109509264084285687177835008262164),(949,3547433),(950,3219755),(952,583965419778733607391741866422706498641940),(954,3416373),(955,3449141),(958,3547445),(959,118209782268057),(962,139653613682728),(963,3547447),(964,140204644991072),(965,279798025256529416402686427142),(966,774708206148550700),(971,3547457),(972,982954919004746136508650536964),(973,8523364150336397279368),(974,14499618272979467206722),(977,3252551),(981,3449161),(982,3514711),(983,756693807639068712),(984,2924887),(985,111225344855152483302449200),(986,103367511405016791560798230),(987,62870636635070971071570060),(988,139648849559684),(989,15053020595190753755202),(990,108203214755541699262816303),(992,65289927187904618030112904),(993,3449173),(995,623990696393527666154492207129),(999,240188780772717486579109855257),(1001,729668911339962396),(1006,963859390498111574),(1012,3514721),(1013,810737003167514676),(1016,12544200349122673451028),(1017,107598235323379625314517013),(1018,3121509),(1023,864780198695960640),(1024,65288746528717261757423752),(1027,7969714099905612644361),(1033,1134996176338190460),(1034,11543740460),(1037,7221300422609028972431230869209108),(1043,93696104730989123407880230),(1044,93696104730989123407880214),(1046,936859236566376601),(1047,4320608862524291282464005604655240),(1054,62870636635070970534658181),(1055,140200283398314),(1065,2548021),(1066,564532698138107373520033136656),(1067,104466155282579),(1073,864791196094103609),(1075,1107986675685179551),(1080,17046667328),(1092,1053962173263609884),(1119,12885917760),(1120,15436619878),(1121,73751264213557606667878428),(1142,6494033130150792765585),(1154,837758600931737658),(1155,240188780772721990180549558340),(1156,16980476124),(1157,138551350435869),(1160,3726625148993387438105),(1179,9076838516946373992598),(1180,73753035317183457212530820),(1181,13134568226422339739683),(1184,693273021061321341265286209541),(1232,6937351636592926365221033232228383),(1233,1040450275608436759),(1234,139650056855581),(1236,106115624263830),(1237,71333670855769177309012108),(1238,1144019870548434969),(1239,6383294111765882896529),(1240,2150158270771006118228631549427716),(1241,3416405),(1242,3481957),(1247,3383607),(1249,3383655),(1250,2089204),(1251,2089213),(1252,3416445),(1258,32702415028987189600061777988242621852080230498310),(1259,8707655931444088512657),(1260,1112518865903722660),(1262,193140408490553001469529890820),(1263,2793781),(1265,93695551328666912121331753),(1266,96717644530288697490612249),(1268,13423353928),(1269,1661896990164615260),(1270,2892117),(1271,309521886043776935682948923472),(1273,11843246595068828188704),(1277,2150158270771006118235229424582662),(1280,2548009),(1281,3449189),(1282,9076897088482756337848),(1283,12581116358017210253344),(1284,1098979476296114323),(1286,70126146939162904623366280),(1288,12544177830023884120084),(1289,574473094970082794893887996036),(1290,1098979476296245411),(1291,3416421),(1295,869295345141883030),(1302,9076626847213192241302),(1305,941357886042505367),(1306,9335110950025413558412),(1307,1040450275608436886),(1308,1108013067051663544),(1309,139100570427556),(1310,108203214751036999385817126),(1311,72846340749789059542712456),(1312,1108002619811889321),(1313,1139511872942612643),(1316,12550619199),(1318,138550008356917),(1321,1135012669414613016),(1323,102265051390005),(1324,9076667381809868628118),(1325,8560118009301034098824),(1326,102266124640309),(1328,9408947465916891193494),(1329,104465954168982),(1331,2023526),(1334,1135009369000779821),(1335,102816619552941),(1337,842259452048605331),(1338,139649520476189),(1339,968378385838825622),(1342,9335151498367662792852),(1344,1745079),(1345,1144013822497169554),(1346,11806208975238510813193),(1349,1765463286772056094),(1351,3383639),(1353,732891636823294734149783724068),(1354,93695551328666912121307177),(1355,1927051767548320303795608844550148),(1356,9076766459352336089241),(1357,812122821504678280811744927752),(1360,8707786537483153735837),(1361,129205368479917),(1362,8117409651884117090444),(1363,8523368657784315240601),(1367,16442359860),(1369,102762421346446116274118676),(1371,693275741587177865995402526740),(1372,16442687540),(1373,107598567396306945705582628),(1374,1108013065172328601),(1375,9076897073087445803161),(1376,9076770979995400462489),(1381,14610298737421724516418),(1383,1108013067184693287),(1384,106389641527147773028802592),(1387,9076838520244976148649),(1388,9334975835989278490781),(1389,8707786535833684967581),(1390,14056905430107817787460),(1393,1099004216314503332),(1394,869297543829512349),(1396,13134590743870720876589),(1398,11363446581224343371796),(1400,1582191373794258791633498526580740),(1401,12544339963460102823956),(1402,102763306790159455309414420),(1403,2109598406346506581414622848909320),(1404,16980115520),(1405,905332389907341465),(1407,2072640),(1408,2535605757282980691381772666060804),(1409,139649519984693),(1410,93696104703966975753502742),(1411,127008023060630),(1412,732894659137843769623208861704),(1413,5152356035465265045673892768121016),(1419,628947897750361592996933664952),(1423,104465954168967),(1424,12349513876),(1425,12752183431),(1427,104466155413667),(1428,9076766462650938220691),(1432,99136086609449551411879961),(1433,9076640358562769789097),(1442,2695465),(1443,1053962173263904832),(1444,1053962173263806516),(1447,732894658104826098746225098777),(1448,693275741697817789794676277265),(1451,7221379648655332684584615657373716),(1453,886400735277397602011667947561),(1454,252563344724350988826827685894),(1456,123314344747336099095494722),(1457,107598235323386772274618404),(1459,5152336226610768157339082552688808),(1461,9372044984863868493993),(1465,1099008066820055204),(1467,17047724086),(1470,13023910282177444184112),(1472,103064911087296951567622185),(1473,2190757759251544668352068463411268),(1476,8702206000435757133753784281104404),(1480,12544222869320035377172),(1481,13134590746069945851940),(1482,125908511432888),(1483,869295894964731967),(1484,12282405028),(1487,1499317),(1488,70126146975193350909526149),(1489,1139544861513056429),(1490,139103590645933),(1491,65305546110558776927524043133746167844),(1494,139650124816541),(1495,15495557789980421390368),(1498,1657386792527921231),(1500,1135035763589218428),(1504,732891939054749633958316810245),(1505,980472087565787576298069237766),(1508,1585320401323098191),(1509,12544200351321898524740),(1510,105565196886075),(1514,139654151872612),(1515,7464832940408637196661156951228462),(1516,8707732492637753811089),(1517,6287839147908280022822314355892233),(1518,812122821726079750339444654148),(1519,309521886043776930733535469588),(1522,106390084321065884673318929),(1523,864791187838803993),(1527,604170356437463909980875096092),(1529,5152177735525100379534804260659225),(1531,1785062519713513823463338049437704),(1532,869299743993495686),(1533,8560329690579020873890),(1537,1144014372990296089),(1538,14499438109751106387972),(1539,9076622342513851834518),(1540,9371761230047985442948),(1543,76169337240737896247361660),(1544,93091014604860055328292869),(1549,524940984259424619270969106564),(1551,8671001134076987064454),(1553,134152700993684),(1554,134152566677652),(1555,16783288479585856710620094892066676758),(1560,13171389648178554486852),(1563,6957158679035360798895278043725865),(1565,844304426379994259533095682068),(1569,74357498235990273265303717),(1570,17614238568164229386743450646725435398),(1573,1098979476296147097),(1575,19608344260406572436250161416688418884),(1576,103367511432038939215175750),(1578,1139511872942612649),(1581,106389641527148872540430368),(1583,14362878038),(1584,1148536666665246870),(1587,812122821726039217393512292360),(1590,2535603291982257592019865177858096),(1591,8449437544859045273766),(1594,732894659137843769623208861734),(1596,2015413),(1599,127008962707640),(1600,1108011416911544489),(1603,16174710836),(1604,1108013065977659545),(1605,1098996520068776105),(1607,917568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2158014 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d5c2d085a31889 0x22ca1efc5b30752 0xfb652e88cb0742 0x100644a83b5115d) (w 0x293447283b91165 0x10863628936880b 0x285c4d981fd07bd 0x7cc38d43df8832)) (q (w 0x10ee2548b5c83e7 0x1a6222fc0eb0fd5 0x3c43ff44b98d4a 0xb1412b44c381c2) (w 0x21f226cc34b072a 0x7ac1ca44ef8766 0x180c2dd434b8696 0x26bc04e45018c82))) (q (q (w 0x176a28bc00b02d2 0xd2c26c403f807e 0x13662b880508697 0x122291c1bb02f9) (w 0xe541a18049858a 0x264460f8a348a4b 0x157c2b883df00a2 0x5143da81b90f9a)) (q (w 0x95c1a38101022e 0x217428580fd00fe 0x17a422189691286 0x1d1c04e88b1132e) (w 0x2c0c42f852507c6 0xe7c097453b8636 0x26044aa89790a76 0x14b435d85390a66)))) (q (q (q (w 0x14ee07d833106ea 0x239a2a2c419186d 0x14ee49989890a76 0x10642c5cc310b65) (w 0x2e7c29d45978b3e 0x9fe0f7827e8a77 0x552166c1bb0599 0x2722cdc0670386)) (q (w 0x166c0aa85a18376 0x1ffa2dcc06101d6 0x16822e4c2090432 0x92413c45a18b36) (w 0x1842dc82eb042a 0xecc44545b98006 0xe7c43f45d191b6 0x7040aa45db8746))) (q (q (w 0xbdc04e41c186e2 0x81e103827905d6 0x31a0e0c6bb0381 0x92404e80c782ca) (w 0x70403087b9068e 0x1aec516885f0b36 0x10645ee416586e2 0x182430689911336)) (q (w 0x1ec20a8bdc8383 0xcfc179866b1336 0x1ee410e87430506 0x1aec42f837104a6) (w 0x9fa03dc11b022e 0x106451e85b3045e 0x1ec4c8859f0bc2 0x285c39d873f0382))))) (q (q (q (q (w 0x52c3da87cd0fa2 0xdc428581650202 0x2554221853312f2 0x28b43dc407b8a72) (w 0x51407580df02cb 0x1aec1d9889100f6 0x2242129c3711266 0x17842cb807b0aaa)) (q (w 0x3a40f7821b1322 0x134429c89550a16 0x94c473853312f2 0x3c40a2816480f7) (w 0x94c473807b01c2 0x265c29689810d76 0xcc429d83711312 0x1d14119871680f7))) (q (q (w 0x5960d18806828b 0x56c0ac80af04c5 0x148a119c6c7023e 0x3c4209425382ce) (w 0x8cc283842101c2 0x9fe1b386c5023e 0x57400780071835 0x68401f8257013a)) (q (w 0x1dfc1a285050596 0x8cc16e804501a2 0x11635d8375023e 0x1b9a0d0c0ef14f9) (w 0x1aec25c4257896e 0x45c06f815a8597 0x28b429384128663 0x47c5608135015a)))) (q (q (q (w 0x2b612686c506e2 0x20b423d8033087d 0x2d405b84b30506 0x34413185050122) (w 0x47c16e815d09d6 0x4d61b886bb1902 0x1aec02080ad038d 0x183451f404186e2)) (q (w 0x63c05e82c8815b 0x26cc3da84f909ce 0x80c3d387a9151e 0x1064079845903ea) (w 0x178409684d10a1e 0x98c40040bd8886 0xdc417983030236 0x38408b815a831f))) (q (q (w 0x29e11180a6838f 0x103c08881450b95 0x15242a9804c8223 0x2b4406e8a38809b) (w 0x2a3c2a287e11322 0x165206ec4430f6a 0x26cc3f084e304ae 0x26420a2c7cd151e)) (q (w 0x9362ee85e31472 0x184c2d483b10099 0x198c1cf8918809b 0x95e0e18b0310be) (w 0x24641d880fd118d 0x57c07587b9073e 0xc6c1ba833104ae 0x3f6473893300f6)))))) (q (q (q (q (q (w 0xdd407e86a11895 0x10542cf858a84af 0x255430385611322 0x28cc4c084d101ba) (w 0x57c11981ef0202 0x265c12680e902b6 0x1aec1ba807b021e 0x22442aa8933035e)) (q (w 0xb2c58542639312 0xdd416e80d10593 0x1c42179c6a10d76 0x8bc16580f917aa) (w 0x37408083470597 0x6bc0878997049a 0xbcc4c088910aaa 0x3f412b82630192))) (q (q (w 0x262449983750d76 0xc0e4bc88b100f6 0x167c3178b8109c9 0x290c4cd8991118e) (w 0x2554585860b0c0e 0x32407887b90606 0x22c44cb824d04c6 0x15540e3810f0d42)) (q (w 0xbcc4c084d11122 0xdd435d80fd04ae 0x14344bc807b1312 0x25e407e82f31302) (w 0x2c5a07ec07b1312 0xbc407e41c78a8e 0x2604553895484af 0x98e4c4850d0a32)))) (q (q (q (w 0x6bc2aa8a0709c5 0x224426884bd0832 0x7744c0899b12aa 0x67c13f85f70bf6) (w 0x26441318257021e 0x25e41ba80fd18fe 0x3f603d89891266 0x13f427280cf0221)) (q (w 0x15dc54789c31366 0x1ea420b841b0af2 0x2a6c57b87230f4e 0x18044cd804d097a) (w 0x2f422189911472 0x2174194812d12aa 0x265c12689691286 0x14341ba86bb1162))) (q (q (w 0x198c463404d89a2 0x285c1cf8ae91232 0x26441718b090ec6 0x217c30586071336) (w 0x13403481c706b6 0x1aec4cb80471312 0x22c4499807b06ea 0x239c02289810636)) (q (w 0x3f403d893312f2 0x1360798990808b 0x7bc4c089550c02 0x3a41198b0b0e22) (w 0x1aec1ba80ed03ba 0x3a608786a1132e 0xb2a088c46101a1 0x4040ac8c070192))))) (q (q (q (q (w 0x265c126895501ba 0x8c1ba86bb1162 0x22442aa8933035e 0xb744c0850d01d2) (w 0x3f4022810f0222 0xb244c4897900f6 0xdd435d80450d42 0x116178802380f6)) (q (w 0x12f420c855515ed 0x266c4aa889109a2 0x17dc2fd81dd1302 0x43c0cf827f0bba) (w 0x31fc1318991008a 0x1ec07e80470046 0x8e4bc83751312 0x138c5b0875f047d))) (q (q (w 0x26cc3128655147a 0x1ea45c18c4f1386 0x266c0e084bd0f4e 0x80446380ad162e) (w 0x110c079841903de 0x217419480bd0bc2 0x26442cf89691286 0x265c1ba86bb1902)) (q (w 0x260426889890a1a 0x1ec0118041026a 0xcc0d6404592f2 0x2bec58b8a13031e) (w 0x34c02289550f0a 0x320412e885f026a 0x8c02083750d76 0xb744c0404580f6)))) (q (q (q (w 0x1b44aa80d1017a 0x21741948045008e 0x1aec64089911286 0x8c020899706ea) (w 0x231a022c07b12f2 0x315425e844309ae 0xb74388899b1302 0x177430685190832)) (q (w 0x6ac087895501a2 0x265c2cf804511ce 0x8c64080411322 0x1ec4bc83750d76) (w 0x16ca011ca811312 0x20c1274041883e 0x194411785d6808b 0x1f1434484a480f7))) (q (q (w 0x2f60cb83f2815b 0xcf2068c259088d 0x8e451e40dd8352 0x2d9c621850081d3) (w 0x3ce22586c30bea 0x10207ec0eb041d 0xcc234404183fe 0xd242d941119426)) (q (w 0x7e406780db09c2 0x1b7c236413583fa 0x10ba0c7ca350066 0x28d400441978d72) (w 0x157c2b880830446 0x63c004419f974a 0x6140af85710abe 0x16442c781a3096e))))))) (q (q (q (q (q (q (w 0x63e031808301d6 0x193431f816b0011 0x63c2a486f301fa 0x89c00840fd8d36) (w 0x157c008418f82d2 0x2f40be817f010a 0x215c1cd828f0516 0x952008c0df02d2)) (q (w 0x11a400384290a6a 0x7a20d5ca1308d6 0x14641ef41ad81da 0x66e0cd816e835f) (w 0x28da0e0c51915a1 0xe2c22581ab0292 0x1a6c2fd80f3032e 0x1cdc3f981f881e7))) (q (q (w 0x7f41848775142e 0x22d20a4c5e30b3e 0xe6a0e3c8c5074a 0x1a4a0cdc3950336) (w 0x18ac2f686f10fea 0x7a650b85b283bb 0x1824324821713b1 0x49c21b41ff9902)) (q (w 0x4ac04e8c8b05d6 0x57c0ad80350386 0x1840758083032a 0x49e1c481ff0d36) (w 0x168421b82eb15b1 0xd4001804502a6 0x4ae10a80610106 0x54e352837d1895)))) (q (q (q (w 0x285450482050ffd 0x7fe06d8c10832b 0x107c0ff89df09d1 0x85402240db81b6) (w 0x77c120404580c2 0x4ae075812a8403 0x4aa093c215024d 0x1160758045028e)) (q (w 0x1ed2095c213063d 0x346197823101a2 0x9942d8807b132d 0x1d8c40786dd01d2) (w 0xb8c0fe81af0ffa 0x26044aa88b10c6e 0x14b429c84ff008a 0xd3c4b4894310ba))) (q (q (w 0x26444bc87051336 0x6a40db803a808b 0x1e5c3c383fd104e 0x152c09a407b869e) (w 0x2aec271862d01d3 0x7f40fc87f30832 0x268c4cb41358bda 0xea0a3c9e31052)) (q (w 0x9941fe8a850316 0x26fc392878f04da 0x255407e81470f06 0x1f243f687f9026a) (w 0x21740fc80cf00f6 0x5c1a789691286 0x266c2f682e31312 0x67c4c881fd0e0a))))) (q (q (q (q (w 0xff40808164828f 0x1c943c9882904da 0x1dcc3bc8777137e 0xb8c075834f028e) (w 0x7f4382899b0bda 0x25520a3c19f1322 0xec4cb8053032e 0x9b41328a93045e)) (q (w 0x266c2f689691286 0x15043748a8a82cb 0x3f407989970292 0x6bc3f48b9312aa) (w 0x21743b18769142e 0x23fc4c489691286 0x266c2f689790dd6 0x67c4c888b103fa))) (q (q (w 0x1de2079c4f51232 0x7e44aa877b1712 0x8bc4cb80cf032e 0x3cc1328a9302ca) (w 0x5c1a781470796 0xb8c4c488ff008a 0x25e4382899b0bda 0x67c4c888b103fa)) (q (w 0x112c0d540f39232 0x7a20a3c1970bf6 0x2a4c3b3876309be 0x51c4cb82390b3e) (w 0x3cc28c895500c6 0x23fc022834f0612 0x266c2f682e31312 0x22c40fe89790e0a)))) (q (q (q (w 0x3ce48c819f1322 0x2f5a0a3c6591529 0x6ec04e82af0616 0x1ed40808157023a) (w 0x2e9c3d08805088e 0x18c07e85790aee 0x20645c9813512aa 0x1f243ea87ed0ff2)) (q (w 0x21740fc80cf00f6 0x5c42f89691286 0x51c28685ed01d6 0x67c4c882e303fa) (w 0xea03dc309069e 0x2684136810d150a 0x1c943c98829104e 0x1de43bb89bf151e))) (q (q (w 0x25a44a1807b0ee6 0x17b41718017069e 0x14340cf899103fa 0x994029803a80f7) (w 0x7f40d7876304da 0x2d6c27b80fc80a7 0x26fc4e187e90676 0x8e454987610ed2)) (q (w 0x285c2a880e8821b 0x2f5a074c7cd028a 0x15dc5d3830b100a 0x20445c980fd023b) (w 0x1da43b28a170fd2 0x99207ec50d0ec6 0x43407480fd01a2 0x33c029895500c6)))))) (q (q (q (q (q (w 0x25a44a1885d03f2 0x7f42f680170612 0x1344286819f1322 0x47427d40539302) (w 0x9945498b93065e 0x2a3c39289b50e82 0xfe402987730ef2 0x134403d83cb0792)) (q (w 0x7f407989810a1a 0x49c45882e30bda 0x266c0cf8991008a 0x1bc00887050f72) (w 0xe7c44888c71232 0x250c42e83b30762 0x1bac4c4885f12d2 0x8c47f8933069e))) (q (q (w 0x684448401192f2 0x4429989330766 0x3c43dc40118d36 0x12d43dc402381c2) (w 0xdf450a8a091506 0x14e35281ac808b 0x1be1c086a50645 0x1ee452183b7118d)) (q (w 0x14c448806f01e2 0x239c1c086a51412 0x2dca008c9330022 0x4407d40538d3a) (w 0xc8c076889080df 0x239c1c086a10776 0x24cc008899d00de 0x1be1c48c808023)))) (q (q (q (w 0x13c02a81f10725 0x1ee00d80d703fa 0x206a068c775091d 0xff43c88775142e) (w 0x1bca070c2e30bda 0x1652074c5710c9a 0x342079c5510976 0x184412840d18a92)) (q (w 0x2e44265809881fb 0x238204cc51b01ae 0xd9462a410d847a 0x49e6028378823b) (w 0x2e6408e802f17dd 0x1a94612837f00ee 0x13044f983fc80ef 0x3d43d7413585ce))) (q (q (w 0x224c00a814581ca 0x1d345d7414990f6 0x1de03b813682af 0x21ec52181451845) (w 0x1a9403b8893112e 0x4de0d9889680ef 0x1d8c4df84cf024d 0x3d440941278ec2)) (q (w 0xb60168438828b 0xd20a2c145111d 0x1a5c1a24165893a 0x5ba0c5c1171412) (w 0xe5408d81eb0906 0x3c41a28343072e 0xc8418f869701da 0x1eba078c18b163e))))) (q (q (q (q (w 0x5be449821f041a 0x84c10482190f19 0x1b1456b416f82de 0x21ec10c87d2832f) (w 0x3e62f080f88343 0x117a0d4c2130b05 0x19c0af41ab81be 0x31e09080c6835b)) (q (w 0x4860bf807f0ccd 0x2ee20d7c28b060d 0x15413541b3889e 0x5260a4832683d3) (w 0x39644780e50289 0x2ea0a2c1a51785 0x49c134420580b6 0x512093c03b0e6a))) (q (q (w 0x58c16a812703e6 0x49e0d281b10076 0x12c2d180cd0001 0x2aec22e85af0b5a) (w 0x134a000c51d0832 0x13f2025c7751366 0x14440848335159e 0x220a2c69709a2)) (q (w 0x16ec49c864b0c7a 0x192c31e8bb882c7 0x1b1c54c41a580a6 0x3c40c5816e8363) (w 0x62e1be81a881e3 0xe941b181c71106 0x301419c41a987ea 0x836162843c83e7)))) (q (q (q (w 0xbfa107c645084d 0x1af41b442198d3e 0x8fe3608a608467 0x6aa120c3f506c5) (w 0xa441340ed81da 0x93601488288357 0x1a62127c55f1745 0xf421d42518d82)) (q (w 0x4de5f38136807b 0x3e2065c0290195 0xdc413d40f98d5e 0x81e006820684af) (w 0xcaa0cac37d0329 0xa418242598a32 0x99635b866c84c7 0x6a2038c01500e1))) (q (q (w 0xdac04d41a98776 0x9ae36283f08137 0x1ea13dc091053d 0x1b0c0024037806e) (w 0x1ee351824e800b 0x6a2127c6c104ad 0x147c0ed41a98772 0x26e362809a83b7)) (q (w 0x4d212bc5190751 0x11ec13d4135836e 0x162ff8004836f 0x2091c12314e5) (w 0xd9453b40018bd6 0xd841ae889484f7 0x15b42ae818e84ff 0x14dc0a68010853f)))))))) (q (q (q (q (q (q (q (w 0xce0198410829b 0x6120abc157027d 0xd5c09b42af81ee 0x16942e3413787ea) (w 0x8f411d8038858b 0x2f2a11dc3370672 0xecc472423d8a9e 0x238422588da8593)) (q (w 0x54c0d08a3a8597 0x1a941be8a09142a 0xb624f802c8343 0x71e0e383b914d9) (w 0x63a164c3bb0591 0x60a16acaa5010a 0x5bc0a441218242 0x52643d86a110ae))) (q (q (w 0x230a0b7c28908cd 0x524350810b06fe 0x1a0c0f1833a8293 0x12140178b9883c7) (w 0x7b406181eb0526 0xd341cb83951642 0xed446440c39646 0x177c165846283d7)) (q (w 0x10542118c6d0bba 0x236c2be8529047a 0x78c34a41ed91a6 0x7b426881090d66) (w 0x1e7c38b8c050ca2 0x1cf439a86fb0fbe 0x2f940e08575096e 0x132c3aa859501e6)))) (q (q (q (w 0x20d44df87c30fd2 0x2354010882b1062 0x154c28d88cf1082 0x2d2421985c083c7) (w 0x2a3c12188db0b0a 0x7042c387e10df6 0x234c147828b11c2 0x88c02982ab01b2)) (q (w 0x188c31588df0d3a 0x1bfc29e81e30de2 0x841fa812d10c6 0x5c46e855303d6) (w 0x2c9c42b87eb0106 0x10141da83bb10fe 0x17145ed41e38dd6 0x202403c86570152))) (q (q (w 0x27ec38a84750e62 0x18f460f805280f3 0x10745a488d311be 0x161403c848b05f2) (w 0x1bec2ba87cf11b6 0x138c33c867d0ca2 0x26fc4d984910e82 0x1f843f687e30fce)) (q (w 0x1bfc29e830b0b2a 0x1a2c37186e50dda 0x5c0f1868d0d02 0x215c28d85530fd6) (w 0x235442088cf11ba 0x1014593887f1086 0xfe41dd83b9076a 0x7ac1e483cb07ee))))) (q (q (q (q (w 0xf1409787010042 0xfd409688630dd6 0xe7c4644079891a 0x1e62468079078e) (w 0x362054c44f0011 0xa6c05d41e38c96 0x7b609c827e83d7 0x2a820c4c1890391)) (q (w 0xdcc364821502ca 0x7260db803482cb 0x15446984c50852 0x32402381650802) (w 0x2d240c68189027e 0x2c9c3f5816b1546 0x29bc04e807f02d2 0xf141cb81671086))) (q (q (w 0x1c8211ec405025e 0x2e4424881130c4e 0x154c4d984cb156e 0x1740b241138a36) (w 0x17c0e4416580fe 0x16c446984c50852 0x44c06481650802 0x1d0411e83d3057a)) (q (w 0x1fb43f187e70e52 0x233c42088d50652 0x2c9c3f5851b036a 0x2d24245807f02d2) (w 0x27404f816b1546 0x210c375840514de 0x4bc1e2839702ce 0x44e24683bb10fe)))) (q (q (q (w 0x10a402f879b0b0d 0x15d425b88d30df6 0x44c3aa85950382 0x5a45a4809d0fd6) (w 0x2c9c43f816b02ce 0x20fc1cb8aa314de 0xf1409783bb080a 0x210c03c86c10dd6)) (q (w 0x23742a9851b036a 0x1c0446d86ff0a7a 0x4b40f683a5091a 0x126441e4113891a) (w 0x2041b986c9061e 0x44e1da81128103 0x3141a286d904a1 0xf1409688cb072e))) (q (q (w 0x44c27a80790d82 0x1e61da83a5091a 0x239a089c12d03d9 0x1bac246807901f6) (w 0x1a3c083407987ea 0x277400e84e70d16 0x10242be859318b6 0x1ce43ed8b910282)) (q (w 0x223c2b38986803b 0x72655c845a820f 0x4e445741ed80f2 0xd74171801c8273) (w 0x1c9c3a8877301ae 0x760da877b0fd2 0xbbc26481b71541 0xa2c04e844f041e)))))) (q (q (q (q (q (w 0x83e1cb8167072a 0x12dc4a984290f35 0x263a11ec59318b6 0x78e0f781f503c6) (w 0x6dc0d2842b131d 0x12dc4a9844513ba 0x1bec2ba859318b6 0xa3c14589950b0e)) (q (w 0x1cf43d28c0f002e 0x26644b28859013e 0x277c5c841a58f12 0x8f40f1857d063a) (w 0x303c1848021034a 0x216404f873d0fbe 0x1e244bf899912ca 0x182413e41a5808e))) (q (q (w 0x263c244823d85ee 0xdc0fa81e3115e 0x1df44d98aed03de 0x11c0d287ed0fc6) (w 0x35c09d81410072 0x5c47e893f12ca 0x8f201bc09f181e 0x22bc4c7848900ba)) (q (w 0x7bc19681f503c6 0x2fc3ba871715da 0x216406b87490e96 0x2fe00b88fd127e) (w 0x35c09d8109006d 0x146c3c4403791fa 0x78e0da8712834b 0x1cd438e80bf006d)))) (q (q (q (w 0xd7447e83c90796 0xfe40d2896510b2 0xa3c5dc820f02c2 0x27404f8c0f089e) (w 0x59c2db83950516 0x15ac1aa83c5072e 0x1e442d81ed07ea 0x2040b98164806f)) (q (w 0x161c032834a8103 0x196294879b08ca 0x5e40b981eb0055 0x131421481b7006a) (w 0xdc040816d00be 0x20c5dc809d041e 0x303c147828b02ce 0x16dc2278395072e))) (q (q (w 0x136c1fa856b06aa 0x1e442d81ed078a 0x53c4ce402b829e 0x522015c0790056) (w 0xf9c1a14037852a 0x2fe42981aa80f3 0x263a0a4c69b11f9 0x1fc20b0c69b0d3a)) (q (w 0x85401a41659876 0xec2ce405d80ba 0x277201dc0d50f1e 0x33401d416d85b2) (w 0x1a2423f403b8af2 0x188c24841798de2 0x29cc33880c913ae 0x301411d41a590ae))))) (q (q (q (q (w 0x85c0d287eb002e 0x2104358825911be 0x5446788d51086 0x237a0f5c5530a36) (w 0x69406482171566 0x26cc2a9884314e6 0x115c20b87ba834b 0x1bc409886e30dca)) (q (w 0x1fac18786230922 0x1e8c0f5840b034a 0x41438e873d0e6a 0x233c46a88410202) (w 0x154c28d84f5002a 0x2832098c9c9097a 0x18ac00041a58c12 0x8bc02381a511be))) (q (q (w 0xb640988335027e 0x285c3d582df05a6 0x26fc3cb87291366 0x1f843f687e30fca) (w 0x90409684bd0382 0x233c4208405052a 0x100416483b510fe 0xac2a98135036a)) (q (w 0x5b416f40018a36 0x4b43a4878f027e 0x7fc3cc4131836a 0xb6400e871d15da) (w 0x98c08181050612 0x6d428d80d70056 0x316c0ef8a96803b 0x1fa40d58aed1722)))) (q (q (q (w 0x1e544df87751366 0x2ee209ac78f0f22 0x2a8c60783970102 0xf9c3318747089e) (w 0x3184607413f90b6 0x1314214806482db 0x438088dc80cb 0x97446986ff11c6)) (q (w 0x624683b51192 0x59c5a4858d0139 0xe5c3f5828b051e 0x210c42b8395089e) (w 0x1424441a5802a 0xbdc476827d0506 0x1b64140400580d6 0x14088844b04b6))) (q (q (w 0xfa433882f700d6 0x43088529034a 0x5442184db025a 0x101412082c910fe) (w 0xed4246845b0d3a 0x1fac0408b488003 0x2a8c42b844f072e 0x41f386630e8e)) (q (w 0xed443f80151086 0x123420282410592 0x20636a81a48003 0x24ec37880f31601) (w 0x272426787e90996 0x1e443ca89b3142e 0x196c31585ed05be 0x146c2a986ff11c6))))))) (q (q (q (q (q (q (w 0x4b438088dd036a 0x233c46a88410056 0x10041da869d11be 0x6246845b0002) (w 0x127441e817300b9 0x27417b830f0932 0xa3c5a481670106 0x113c1cb87eb0516)) (q (w 0x544218857072a 0x6d42a9833280bb 0x1bfc471870111ba 0x1a7446f88d30832) (w 0x446d851109a2 0x3ce24683b508b6 0x7cc0a2810d0e69 0x4c44df8a8f066a))) (q (q (w 0x1f3c0b2857901aa 0x1c0446e81b50aa6 0x114c30886ff11c6 0x2324359810901e6) (w 0x233c46a88410056 0x97400088db0a22 0x21fc02e8671013e 0xed4421845b0592)) (q (w 0xf9c24684050482 0x21fc202824100ba 0x17624682c9076a 0xb84093865b02ad) (w 0x2fdc47080cd01aa 0x15420c81f70bde 0x210401588d3089a 0x144426888cf11aa)))) (q (q (q (w 0x236c46481090d66 0x1b5c0404055876a 0x59401d82de8103 0x23740da85530f9e) (w 0x204338809f0e02 0x42402a86ff0cb6 0x904015812d1192 0x233c46a8843080a)) (q (w 0x1a7446f82c910fe 0xee20083b511b6 0x215c09486d9047d 0x17401d83e70e8e) (w 0x4b41da887f0002 0x1234164824108b6 0x7409a82de8003 0x26640828103013e))) (q (q (w 0x59c1148263013a 0xa2c14781b51772 0xe5c00b8215050a 0x303c1ca8789089e) (w 0x24fc4b2802b025a 0x35c42c816110b6 0x223c09f81491572 0x123412084050592)) (q (w 0x5e28e845b0002 0x26cc50b804b0b59 0x78401c403b81ae 0x6ac4a082d9003a) (w 0x1e443c0874b05be 0x261c0da82630076 0x1bfc4cc85eb0e02 0x106400b8671013e))))) (q (q (q (q (w 0xac09689530a3a 0x58442d893f12ca 0x52418480d710b2 0x1014164888f027e) (w 0x455c848d0482 0x27200bc4f508b6 0x8541458167000a 0x216c6078395072e)) (q (w 0x98c080816c8077 0x261c10a81b50a36 0xec3388701000a 0x4b400b86110a52) (w 0x35c42d802b09b6 0x223c09f81490d3a 0x123412084050592 0x1622d80011572))) (q (q (w 0x144408481e304c5 0x4fc0a4800512fe 0x223c20282410056 0x2ae406b848d0592) (w 0x2c22002c45b0002 0x1c945e08379009e 0x1de417185ed137e 0xc240fc89990ee6)) (q (w 0x24fc4b281490dfe 0x5e55c802902c2 0x6cc02f820f00c9 0x29bc3318aa3181e) (w 0x1a5c015801707ce 0x223c42d84050482 0x1f1c4a980d70592 0x1a7424680050802)))) (q (q (q (w 0x422d8ab909b6 0x35c01580168077 0x2ae424680050802 0x158200bc00108b6) (w 0x10a4262823f0db6 0x215c0d9805f0252 0x198c3a38aa3181e 0x254c01d801707ce)) (q (w 0x1a7400284010f8e 0x455c885b111e 0x123412084050592 0x626d812d08b6) (w 0x2002c10904c5 0x2ac0bf4001829e 0xec443f40178306 0x13bc459403b876e))) (q (q (w 0x47443e403b8076 0x47444c404b90f6 0xdc0614055916a 0x1dc09c403787ce) (w 0xdc09783a50742 0xeec0e44037869a 0xd7409b8113006e 0x4b4000835706c2)) (q (w 0xde07a8c088003 0x1ee202ec3650255 0x5403d819f031e 0x78405f831c80bf) (w 0x23c3b7828703ea 0x217417382d9003a 0x1c144cd894312d2 0x1a6c074805f1322)))))) (q (q (q (q (q (w 0xec4463839f1232 0x98c08280050612 0x146c06b81b50056 0xecc44887071312) (w 0x123447383f501f6 0x18d402c401d8002 0x16d43ec872d0afa 0x5040fa81350e36)) (q (w 0x1fa457681ff1722 0x1e543ba89b30e9a 0x741fe87910f26 0x98c0028103020a) (w 0x250c42e802b0612 0x266c28d81b501ae 0x264438389890e0a 0x246434d80e900be))) (q (q (w 0x22441d888c7073e 0x123447380fb0766 0x3ec5bb800107ea 0x41fa848d11ce) (w 0x1e440688908800b 0xb8c07083fd0c46 0x17c4c8800503fa 0x266c07481b50a36)) (q (w 0x1c1c382869b1312 0xfd407d80d70056 0xec446383b31122 0x1234473839f1232) (w 0x80c3cc40058002 0x2e641fd8616803b 0xd844d681371162 0x61fa8001000a)))) (q (q (q (w 0x116a002c48d0809 0xa3c152402b8d3a 0x1660418035064a 0x4202fc55d0849) (w 0x2402032c1d10086 0x71c49888b7075a 0x1ee122820680ef 0x20629686b900dd)) (q (w 0x27e4bc800110f1 0x2ae337828b098d 0x2fe14786910551 0xb12061cbf90c39) (w 0xf5c0a840cd8ca6 0x1e6360807881a3 0x35637186290de1 0x1bc2070c0211579))) (q (q (w 0x17a40f440e995ba 0x192c31e8b4681e7 0xdd408f823e81eb 0x195411b85cc8207) (w 0x44e12f8200821b 0x47647283af10fd 0x38e08e8a5701c5 0x213442183b510b5)) (q (w 0x49e08c8506823b 0x23c221875d0225 0xd6400d80a113ba 0x4f409d81890572) (w 0x181419d87b5063a 0x26fc547877d0e52 0xc2401487bf0f92 0x4200dc10901ae))))) (q (q (q (q (w 0xa4281857f0b0a 0x2860558180811f 0x1bc2089c083055d 0xaa2094c6e50a9a) (w 0x19bc055828b02ea 0x4c60308ba08257 0xe5209ac6fd132d 0x5cc055413787aa)) (q (w 0x4ee29587c08273 0x4f6246856f11c1 0x4f209fc067049d 0x2bca09ac8c1026a) (w 0x1fdc0bc413d8e4e 0xe1c4174141906a 0x4ec50f8042828b 0x47209dc06d023e))) (q (q (w 0x1c0c42f411d8dfa 0xc08e87b88293 0x8463c800d0016 0x2b427140038292) (w 0x106428c85530962 0x362e180d28017 0x4d2056c5d30269 0x175409a40d38bb2)) (q (w 0x5262e1825a823b 0x4d20abc5c30911 0x17f409a41618bf6 0x5b6361813482cb) (w 0x4d20b9c5f30269 0x92c09a41798896 0x6965838134833f 0x4d206cc0d90269)))) (q (q (q (w 0x2fec09a41c18926 0x72663f8134838f 0x4d20e8c2250269 0xf3409a41df861a) (w 0x78e135813483c3 0x4d20f4c2650269 0x170c02441438286 0x7ae10c81348093)) (q (w 0x4d2058c0b10269 0x8cc09a409b8136 0x7ce15f813483db 0x4d204ac0950269) (w 0x170c29241f785da 0x4d60cb81348403 0x2c345868f01d1 0x154c2f584190c56))) (q (q (w 0x1a7c29884f08017 0x65e21886b481d3 0x26ac14581b70139 0x5dc36584a3055a) (w 0x125c250808302ce 0x5cc2df42038006 0xc04e42078d3a 0x8660018bf8813b)) (q (w 0x199a112c0030cc5 0xc17742298006 0x8de001866a8467 0xf7211ec0030ce1) (w 0xc33f42418006 0x92e00184788487 0x1b2a128c0030d21 0xc0e042598006))))))))) (q (q (q (q (q (q (q (q (w 0x96e001866e8383 0x6fa12fc0030d9d 0xc04d41bf8006 0x10e00180428137) (w 0x482131c0030891 0xc10741218006 0xce0018032841f 0x2aa132c0030599)) (q (w 0xc06140ab8006 0x2fe00180be8187 0x282032c00300c9 0xc09540a18006) (w 0x4e600181388257 0x30a001c0030275 0x5b434c40c3871e 0xa3400a819a8277))) (q (q (w 0x1a74571400f801e 0xb44027873c8337 0x270c39287a50f7a 0x4143b98779088a) (w 0x2bb421587670212 0xc2401480d70196 0x13e11c859f06a2 0xb4415980a300ad)) (q (w 0xcec151818d1526 0x8e41a883090052 0x28e08d809c80af 0xd02065c3710269) (w 0xe0c1ff825f0236 0x9cc5cb83368213 0x8641cb4135845e 0x49e0bc812684d7)))) (q (q (q (w 0x96414c81670141 0x14e40fb427384a2 0xe240f581c909fe 0x1a7429c8a048393) (w 0x6b60e781ac83d7 0xaaa0fbc1670139 0x8fa13fc28f0c7a 0x1c4a142c371022e)) (q (w 0xa1e24688dd076a 0x5e00b822902fd 0x2720bfc2870eb5 0x942114c2f705d6) (w 0x9642284287852e 0xa92144c1bd04b6 0x34412d428d84a2 0x160404f42938226))) (q (q (w 0x24cc01480110042 0x27e38486fd0023 0x259214bc3e11351 0x1c044b442a3829e) (w 0xabe38189688553 0xafe315859f0631 0x1834304896112b6 0x12b425484a70bba)) (q (w 0xabc1da8920858b 0xaa40bf42a38546 0x154c26887228553 0x14dc4ab895902fe) (w 0x129c28585330a5a 0x42164c4ab0952 0x46385870d0dfe 0x27a157c2af1241))))) (q (q (q (q (w 0x4157409f8e0e 0xb2e37e8968855f 0x34e0b6817901a5 0x5fa166c70102fd) (w 0x14bc0bf41cd839a 0xb762cc817e85b3 0x5fa16fc56902fd 0x158c0bf41cb8396)) (q (w 0xb9e2b2817e85c3 0x5fa175c56702fd 0x1624259417f8ab2 0xbbe2c484cc85db) (w 0x15ca178c589095d 0x16240ec42f38b12 0x38e1c680e283b3 0x6a2032c09300c9))) (q (q (w 0xd4c30241a98dd6 0xe1b6800285f3 0x6b2093c52b024d 0x9740d041ad8706) (w 0x4362f3810c8343 0x323a162c2c502c9 0xd9c0784095812a 0x506315814081e3)) (q (w 0x8ea00dc3530035 0x178c027423b8d62 0x2484000886c809f 0x12a425382be85ff) (w 0xafe1658965095a 0x255c1bd838105fd 0xbfe15188d50aae 0x18ac34089eb1769)))) (q (q (q (w 0x5844b0895b057e 0x154c2ee860b0c0e 0x255c16589650552 0x38443642bf8aae) (w 0x155c4ab82bf055e 0x1b82070c2a311aa 0xabc43680210592 0x155c4ab82cb12ca)) (q (w 0xbfc15188d50d42 0x241c23b8854855f 0x1a04342855b13de 0x2f243f189b3055e) (w 0x129c15485530a32 0x23404580890956 0x255c239847108de 0x1a8416589650aae))) (q (q (w 0x3844a382a311aa 0x1ac430b88f0855f 0x215457a81730192 0x241c3f184191366) (w 0x129c2a985191792 0x23404580890956 0x255c239847108de 0x235416589650aae)) (q (w 0xabc07089470546 0x2582044c2a90d0a 0x1c0c37f89210b62 0x22843f3874112d2) (w 0x154c28c82c51792 0x251c15780890552 0xb2c4b284ad01c2 0x862044c55712ae)))))) (q (q (q (q (q (w 0x22401c408b80fe 0x236044878a8073 0x2b2a070c0890e39 0x22457842a38112) (w 0xabe04487348553 0x1e7215fc0890e79 0x2244fd42c58112 0xb2e04483928593)) (q (w 0x275217fc08906f1 0x2241e843038112 0x37604480dc860b 0x8ea04cc0890131) (w 0x2244d8423b8112 0x6e044801a860f 0x15a027c089009d 0x2d1459840578112))) (q (q (w 0x2e544aa4089969e 0x5e0b58016861b 0x9864bc86fd04c1 0xc3e29c816108d9) (w 0x57a035c06b04f9 0x121c327427d85ba 0x62418242dd88f6 0x11ac24a84688633)) (q (w 0x3ac06f87b88637 0x31bc1eb8148863b 0x8ac00a822105ea 0x1bac1d5812f0c72) (w 0xc4c0a6870d0392 0x173c01083891902 0x52402288e68293 0x31c04e41498d3a)))) (q (q (q (w 0x31e08b80df0b36 0x1120a4c1491339 0x42c53a40458d42 0x44388bad1122) (w 0x2daa022c04510f2 0xdfc02289790d56 0x42e2af84d8808b 0x4720e4c0291609)) (q (w 0x4f425f411d82e6 0x35c0fe862b0282 0x4f61af851b0aa6 0x12fc346848115e5) (w 0x5ce28d855301ae 0x74432a85e70605 0xd640c489810072 0x217447f82ff0036))) (q (q (w 0x97406b80291286 0x7ec0f8845306be 0x29645ca80c48073 0x2bcc01c836f045a) (w 0x35c09680210d12 0x43201cc0011266 0x1e940d382cb088a 0x14a43b887c3040e)) (q (w 0x20c441a84150e3e 0x1bc45ef84d51302 0xc5401c83cf17e6 0x5cc0f781f103f6) (w 0x1e043fe874b16a2 0x844a1885d0922 0x146c2a980d70052 0xd7c1df8891002a))))) (q (q (q (q (w 0xef446383ab1232 0x114c473813d1322 0x31642b87b88073 0x43600a82ad0106) (w 0x8e44c080f30619 0x1240ea88ff0036 0x43416982510806 0x26406c87c90ed6)) (q (w 0x7f45ec89910432 0x146c4a1885d03de 0xd7c12e80011266 0x15b42ae80508133) (w 0x14404c82ea825b 0x26609689790a92 0x113c04c831d10f1 0xc241a882390ece))) (q (q (w 0x179c02481d511fe 0x189c473899101b2 0x32401b862b0c62 0x266c085817d133a) (w 0xa3c14c81bd02ce 0x96417e82191162 0xbec17a827304a2 0x5431182d3050e)) (q (w 0x5f401780c48093 0x80c3dc4099802a 0x142062c01502d2 0x4ac04c41a7889e) (w 0x3140284099850e 0xa7404c40c582d6 0x264204cc0c50732 0x14a44aa8ab30056)))) (q (q (q (w 0x15240bf85430a0a 0x2acc10b8990837b 0x2ec284895500ea 0x144175849705da) (w 0x1c9c17c8981037a 0x2bb43b9877b137e 0x37c06088791806 0xdc01788e70f72)) (q (w 0x1fc47f817d0192 0x8410c83d907aa 0x7bc1438099078a 0x4b44bc8549002a) (w 0x1eca03ac0c50156 0x12442f38955101e 0x264402480d900a6 0x1524175851b027a))) (q (q (w 0x22c417e899b05a6 0x2f6410c810d05ea 0x239c18e8879034e 0xa640be80c9006e) (w 0x2f6410c810d0732 0x42c4ce801500ea 0x314055812d12f2 0x1d638682dc8093)) (q (w 0xaa404680f30239 0xbfc1068955020a 0x97401c81fb06b2 0xc24014894310ba) (w 0x5cc010851b11fe 0xa0a01cc8e71806 0xe146378609026a 0xa2c33280391162))))))) (q (q (q (q (q (q (w 0x7bc5f2828d0536 0x1e043a587630fc6 0x190c4cd849102e6 0xc2428d8c0300ea) (w 0xc7447388790052 0xe34064803702f6 0x42c4ce8549002a 0x314055812d12f2)) (q (w 0x9dc47f817f0c46 0xde02484a100a2 0xdc13a808b02f9 0x12425080510a86) (w 0x25e201bc0c50156 0x22c44ce8293027a 0x19344cd88e71322 0x6fc10f8223042a))) (q (q (w 0xa2c14487b900a2 0x5d443c816902d6 0x7340c9812b04b6 0x5403881c50156) (w 0x27201cc03704e6 0xab414584990176 0x1ee401784a3004a 0x2140c0816902ce)) (q (w 0x1fc1354025802a 0x94028816b0142 0xdc13980390272 0x2fc01780c2804b) (w 0x1ee41478083051a 0x9423e8487031e 0x5dc0554037802a 0x50c06881e68073)))) (q (q (q (w 0x21744888955009e 0x7bc30d813711fe 0x239c05f863d1322 0xa3410a88b1043e) (w 0x63c3dc828f0106 0x54012847d090e 0x2ec07482ee8093 0x25e417082910486)) (q (w 0xcc01782510092 0xa3405f863b004e 0x63c3dc828f0106 0x54012847d090e) (w 0x9f2024c0370072 0x21e40a282f3070e 0x9c01b80390092 0x2fc146863f005e))) (q (q (w 0x4dc57287b90106 0x11f4243828f031e 0xc1a012c015004a 0x1a242d78041083a) (w 0x9e06a893b0de2 0x18e448c80251121 0x9637583ab077e 0xfa41f581c30a2d)) (q (w 0xde06f8857047a 0x2b6c55080b3035d 0x9fc004864b032e 0x10d4041803500be) (w 0xe60b2809a8013 0xe601c80670381 0xa0a020c37114c5 0x52c12f80498dba))))) (q (q (q (q (w 0x1061b880410236 0x9041ff80670091 0x8da020c3710082 0x19c024c2410d76) (w 0xdc40848279009f 0x6b4051815880a3 0x239a038c04306e2 0x2bfc011899d004a)) (q (w 0x914124807107ea 0x8e381804100a2 0x522020c52d02b9 0x3e44738991013e) (w 0x32401c8981008a 0x1aec1a3822f12f2 0xdc40aa829706e2 0xd02028ca1f0086))) (q (q (w 0xdc413780670482 0x14cc02840718046 0x10c038815d00e2 0x3fa028c371143e) (w 0x296c0878c89063a 0x1eda03ac6bb06e2 0x38a043c2ef010e 0x21a045c12f0e12)) (q (w 0x22c10982090496 0x8c017811708a6 0x21e028811b04be 0x3bc4c0804d12f1) (w 0x1d413881d5010e 0xe435d8c810e06 0x46c12f811703de 0xdc40af802f00a2)))) (q (q (q (w 0xbe395870d0046 0xdc40178241080d 0xbe028811b04be 0x13c01781cf0091) (w 0x167c2f08b62805f 0x25e422187b50f62 0x8c0f78c5f1322 0x1c64299850b0202)) (q (w 0x14401780390e06 0x87410587b8805f 0x45c0118703005e 0x10c020402f80a2) (w 0xbc08f8a1f00e2 0x34088402f86e2 0x184452081eb0a72 0xe41b8806d0006))) (q (q (w 0x27a2001c6bb0046 0xc5a001c003005e 0x924063402380c2 0x1f72017c3710362) (w 0x93c43381d700f6 0xdc4360840d027e 0xe8445e40399302 0x91403c8039121a)) (q (w 0x2604001892706e2 0x222c0c588bc8073 0xe7c1d183a111b6 0x98c25080128083) (w 0x17441568267089e 0x2a8c364807d042a 0xf9c12e88bd01e2 0xe414287dd049e)))))) (q (q (q (q (q (w 0x104486823f0236 0x26041b88003124e 0x236c25c897e8027 0x1b0400983b10772) (w 0x4e00189271302 0x68413d80b9122d 0x166c04e4039823e 0xec599874701da)) (q (w 0xedc1dc803907da 0x47c51682950762 0x166a01cc3710d8e 0x57201dc87f01da) (w 0xec0148065029a 0x19c11f8a2d0006 0xa9c1f28b33013a 0x26943638371023e))) (q (q (w 0xee1b8811f047e 0xb3c01785b91209 0x28b401d88cb07da 0xee1b886c7023e) (w 0x8fc02a81a9122d 0x97401c803b008a 0x17201cc11f06e2 0x12a01dc8c501ca)) (q (w 0xee12e803b02a6 0xfb401785b90fd5 0xe941d0803b0bb6 0xe41c6839f0746) (w 0xdc4363811f145a 0xbc2dc87fe8073 0xe341d382e9116e 0x1b1c08f8a2d0006)))) (q (q (q (w 0x24ca017c03906e2 0x23340178901047e 0xe408f800306e2 0xf040918884805f) (w 0xc7c45b80770b92 0x1a9449884c300ba 0xc01c802f032a 0xdc4363811f145a)) (q (w 0xc40af40038026 0x22dc38188c68027 0x20543758004805f 0x6c108402f805e) (w 0x1aa419040398a36 0x10618882a08077 0x6600c801f04d1 0x7e37186e50545))) (q (q (w 0x1db438b801d02dd 0x6ac0c682af01c2 0xb944df83090392 0x26fc63a80410032) (w 0x7638188908033 0x9a020c70311cd 0xba013c6f10dca 0x10e1f483b902a2)) (q (w 0x3b43f5806302bd 0x21fc1328037002a 0x239c46980050776 0x44328ab90d36) (w 0x10c02088cd155e 0x239c36c83a5025e 0x1655c8041119a 0x4a020c3e90729))))) (q (q (q (q (w 0x11ac5098469016e 0x8400286988027 0x10e119857a800b 0x321c166800b11c5) (w 0x2712022caaf1572 0x1c0c4668001155e 0x234c29c80048093 0x1a7402288de800b)) (q (w 0x1244328005138a 0x154c378400591ce 0x2ee416f8888808b 0x12417381068093) (w 0x12e10b802e8093 0x113200fc71b003d 0x5fc024404d8276 0x19f415a86728093))) (q (q (w 0x574060815e809f 0x1bac01280fa80a3 0x23ac001889a804b 0x156152802e8007) (w 0x17615d82bd0355 0x195a030c28b005d 0xb2440280a518ce 0xba032c673058a)) (q (w 0x88c017407185ee 0x1de10a802e80eb 0xba03cc63b005d 0xaac017407b810a) (w 0x20e041802e80fb 0xba042c28f005d 0x894017407f80fe 0x22e537802e810f)))) (q (q (q (w 0xba046c1b9005d 0x303c01740999546 0x28630f802e8137 0xba051c1b7005d) (w 0x5401740a5964e 0x2ae131802e802b 0xba059c2950b6d 0x63c01740a7814e)) (q (w 0x30628b802e817f 0xba061c163005d 0x48401740c5844e 0x32614f802e818f) (w 0xba02cc059005d 0x3d401740d1841e 0x386089802e81b3 0xba071c1f3005d))) (q (q (w 0x3c01740e58452 0x3a613f802e801f 0xba004c009005d 0xdc01740ed85aa) (w 0x8e011802e806f 0x3b2017c043005d 0xb0402a4017802e 0x44bb4043858e)) (q (w 0x1234002400190ee 0x944ce40118022 0x13ec0c3803c804b 0x1201ec30118a2) (w 0x224437e848d0ad6 0xadc00c401d803a 0x168c11881ab03ca 0x660fe8309137e)))))))) (q (q (q (q (q (q (w 0x19d415882b30355 0x144c161405d80ba 0x239c0a7802481db 0x280463a4025891a) (w 0xb8c11a83c90356 0x16607b805881df 0x92078c7030049 0x32400b40f3859a)) (q (w 0xe540198042802f 0x247a021c06109da 0x3261da8c8f0016 0x20c423f86890089) (w 0x18ac3bc8777136a 0x1fe43b5801881eb 0x35401383070fde 0x17b431580290252))) (q (q (w 0x3d40fc80cf0aa6 0x1dc02a401983fa 0x5c4024402781ca 0x123413080048093) (w 0x3561f38098819f 0x272020c0610081 0x940208265040a 0x16541fe84b705a6)) (q (w 0x302030c08301ba 0x215c1f183e504ca 0x34404c80a88183 0x3dc07388128153) (w 0x3a40e984f281a3 0x20c353843500ea 0x17ac5be40dd803a 0x10b44a98753097a)))) (q (q (q (w 0x1e416989990a42 0x20c03e80550c46 0xcc1bb4079836a 0x204c06e898f00f2) (w 0x152400a80d1002e 0x214529801d05c2 0x426d83b307b6 0xec41fa8355076a)) (q (w 0x1e61da80010d3e 0x1e400a80d10a7d 0xd541da83b10002 0x1e61d9801d07ea) (w 0x41fa81d905b1 0x22427b8c2680fb 0x226171835d03b6 0x72c044853112a5))) (q (q (w 0x68c03c897f14a6 0x1d44c781ef01c2 0xc4c40980770802 0x5c01984ed0a16) (w 0xd5400a800101a2 0xecc00e83b107ea 0x1d40044033876a 0x27403e80428013)) (q (w 0x20c0c180e10326 0x406880171026 0xcc4cc4043802a 0x64c02f8055005e) (w 0x10c05a80830306 0x5c40980e10626 0x541da800101a2 0x741d883f506aa))))) (q (q (q (q (w 0x28c02c40338766 0x2141c88bb90152 0x5c409808300be 0xca02ac01501a2) (w 0x2dc05a8055004e 0x60c0c98043015e 0x5c409808301c2 0x541da800101a2)) (q (w 0xecc00e83f506aa 0xf1404c40338762 0x294c3f6879713ca 0x10044cc82e305c2) (w 0x9c02f8313005e 0xcc1ed80850106 0x34400b881309b6 0x741aa8001002a))) (q (q (w 0xed41fa83b10766 0xc2c07788fc8087 0x942bb857901aa 0x263c02185950b22) (w 0x100401789990012 0x216449f8313004e 0x204c041805f06ba 0x152400a80d1002e)) (q (w 0x741708515036a 0x1854529807912fe 0xecc01983db010a 0xd541da800109b6) (w 0x2f2021c3b107ea 0x1d1c1cc817d047a 0x10c04b809102ce 0x20c01983db010a)))) (q (q (q (w 0x136c06880171026 0xd5400a83b50002 0xecc00e83b107ea 0x26411e80248003) (w 0x5e1d883f506aa 0x7b407181e90099 0x263c0fe81470d3e 0x2641e282db0012)) (q (w 0x11f424380bf1026 0x169c47e8309002a 0x26419483f304aa 0xbc4cc82e306b6) (w 0x5c16d808d0126 0x3140b380270802 0x20c18980850002 0x11f424380bf1026))) (q (q (w 0x741aa8015076a 0x261fa83b10766 0x26400480b911f9 0xfd41aa83b50762) (w 0x28c24d80348013 0x16c0d98017892e 0x21c055883f07ce 0x3044098083004a)) (q (w 0x9e00e801505b6 0x163c3d284f70815 0x1f8c030824d08aa 0x12f43c887810f52) (w 0x254c28c841904ae 0x17b40778147061e 0x29c01a898f03de 0x16c5dc84970936)))))) (q (q (q (q (w 0x94c0be809d02d6 0xdc13288130106 0xf6c02480250082 0x5416d88590a92) (w 0x9c47e8309003a 0xfd41aa80010012 0xb8c1ad83b10766 0x10041da80111332)) (q (w 0x10401240278626 0x2340638167013a 0xec400a82db004e 0xd541d9801d0002) (w 0x5a013c3b507ea 0x99404e818500b6 0x1ec02083950136 0x29240d9802502ce))) (q (q (w 0x5e00a82db078a 0x2ec0b584971771 0x2340e1807102fa 0x5416d807f00ce) (w 0x1040fb8396802b 0x9c00a8025047a 0xd540008009002e 0x741da83b107ea)) (q (w 0x601289c70766 0x2ca2004c04b0335 0x40c01240158d8e 0x9e0b68126802f) (w 0x6a017c389157d 0x1a4009401b8a22 0xce0fe80568027 0x9201ac3e70049)))) (q (q (q (w 0xfac01240378b0a 0x1060b5801c804b 0x72021c0df0039 0x3ac00e40498386) (w 0x1560dd801c809b 0x7202bc17f0039 0x5f400e40598306 0x16e0278064803b)) (q (w 0x11ac3ad801305e1 0x1a7429c86110636 0x1ffa008c06d0022 0xea009c04d0086) (w 0x233201dc21b06fe 0xee01d80438166 0x1d4a026c1df11d5 0x15c0d184e913da))) (w 0x10402c801d0a92 0x323c28e80d706aa 0x24c424688cd077e 0x1d923e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,532533),(1,7084238822330750910504),(2,1474612),(4,125907236102188),(5,4612194980717128228937),(6,14362927207),(7,119859318120492),(8,606654699734758841570701811776),(9,7084279391566741110812),(10,968378385838825619),(11,118210050842777),(12,19083155607911808006694200342821515552255996225906670533918724),(13,103064136238452171058913286),(14,41875124210162099326653175506565333017),(15,309522187094500574044067250180),(16,247),(17,70124486732194070666453036),(18,12819325087),(19,968384431072108646),(20,974901),(21,229),(22,116561655931021),(23,1108019662241996953),(25,3457018417376734261557510067379293882184417284),(26,12819325111),(27,14967070935),(28,309514329482587028516182892550),(29,9298190443028740046893),(30,144821575918031372891922556058394426221936355184036847113920970758),(31,905319193217540233),(32,120409073868828),(33,1135012671293751341),(34,14020088513050138386517),(36,88520954880028),(37,125905424130092),(38,1098983869040295990),(39,13577312604388730732591),(40,7969822190145161552008),(41,129757741654180),(42,88521357598748),(45,2256078885216614900203186155502369707308990874557736009734),(46,7464694291124311021021372642402351),(53,70125113921492577663877265),(55,1108011416911421593),(57,12138371980050819596356),(64,125908511170713),(69,102816619552812),(71,609132695986992818824632541237),(74,69218087483838888537800768),(78,11678236816),(79,2072629),(80,8560118005451132543020),(82,104466155331628),(86,1108016365787725926),(88,130856313757798),(89,138551350435885),(97,604184865318393909682302648364),(100,60453375093461248471900213),(101,855784545856987238),(102,108203214796076295335501894),(103,14228652116),(105,1044953324540182630),(108,8744788135112648163372),(109,250091696476507745731731668997),(114,97318121750572),(118,99136086636484344456749124),(120,193),(121,96),(122,765084727379647044602109960228),(126,1098997069824581801),(146,968378385838825631),(152,70126146975193350909665413),(153,110512261234745),(158,309519165702428380784952156185),(160,129359674893746038485884964),(171,100067035111527),(176,15638012006),(185,309517654397525850770360270873),(188,118210990497894),(196,84628054283738580041015316),(200,105565600014461),(207,96218610196582),(210,118210990096486),(227,8560181062994285052006),(238,309521886228262389717431394345),(240,8449563658842146898022),(241,70124781925143494643753062),(252,11363649243207575085076),(255,93091014735466093991051269),(256,74355948511322001544380519),(259,125907236061286),(285,51509674088281491799233474916081860612),(291,93696104703966974746763283),(294,11437260579666835972118),(351,1841997538375368710),(360,732891939054745133107468615688),(363,107599010140683813456879657),(384,2150175607069896720337866078683142),(386,19345137664821423367127046),(391,7674750865950683234406),(396,381130873757634925763728994176211452297222),(426,138551351525429),(462,74356833968549987819643032),(481,864791196093325353),(503,9076653869361651769497),(575,107598567396306946577735716),(582,181),(584,126035128867282862048190484),(639,14564253849),(683,213),(793,15680241429891399680048),(811,1648378493627318318),(913,2393564522011669832017055712936006),(915,3514709),(919,108203030288100962167349295),(928,3481969),(941,786496),(949,3547433),(958,3547445),(982,3514711),(1012,3514721),(1023,864780198695960640),(1119,12885917760),(1157,138551350435869),(1180,73753035317183457212530820),(1241,3416405),(1247,3383607),(1281,3449189),(1288,12544177830023884120084),(1325,8560118009301034098824),(1331,2023526),(1404,16980115520),(1407,2072640),(1433,9076640358562769789097),(1443,1053962173263904832),(1481,13134590746069945851940),(1510,105565196886075),(1518,812122821726079750339444654148),(1519,309521886043776930733535469588),(1522,106390084321065884673318929),(1607,917568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2158014 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xc400e803b01b1 0x81c0f08415005a 0x27c34e84db0b76 0xee24688cd0c12) (w 0x24c401d83bd0095 0xee24688cd013e 0x1f1202bc0b30095 0x4c427182d30c66)) (q (w 0x15c10381e1082a 0x249c05684d10ca2 0x154c28c84bd09fe 0x3cc1c4806f0102) (w 0x323c48f803b10d6 0x27c498809509b6 0x182424688cd14ce 0x284400d804c8077))) (q (q (w 0x21ac06b884b124e 0x299c34e803b005e 0x6e20a848d119a 0x186c5a380370a05) (w 0x6c0bc85290162 0x18242dd8207093a 0x15c34e803b14ce 0x6e24688cd013e)) (q (w 0x1234466809f0165 0x8401740378096 0x10e24680428077 0x334076841700b5) (w 0x14343fe87a9101e 0x12e25e84430bca 0x26cc27184150011 0x15e448d884b0096)))) (q (q (q (w 0x323c25e87230aee 0xec48f844309a2 0x233401485530036 0x249c498850d091a) (w 0x10c34e80f30102 0x10540398bdc8013 0x110c00486230b7a 0x24c42a9803b123e)) (q (w 0xdc00d8609191e 0x204493850d09a2 0x233404f869d01e6 0xd41ce4009891a) (w 0x13d401c88eb06e6 0x8424688cd1096 0x364029403b90d6 0x39403540418082))) (q (q (w 0xb1c0ab8025013a 0x3f4020839b072e 0xd5401d89270a52 0x123446683bd1216) (w 0xdc00d86090d3a 0x6e57c89310012 0x105401680310039 0x136c2df89390186)) (q (w 0x21ac01b86090d3a 0x2449883bd0036 0x1d6c57c848d119a 0x3e00787fe8013) (w 0x167c11d872f0631 0x7c5ef401b8bbe 0x19e42d582470976 0xacc15e805d0572))))) (q (q (q (q (w 0xeac0148189060a 0x5cc0fa830901b6 0x2f94407874b0f02 0x18ac28d84910fc6) (w 0x69200ec0d70aa6 0x6c00e824d0202 0x1ff43a587e317ca 0x124406d89270f02)) (q (w 0x35c28d80390756 0x246c425886b0266 0x24c4315875b0aa6 0x323c004892b15fe) (w 0x6e24688cd0612 0xe5c0cc819302b9 0x12404e401d81ca 0x464006819f077e))) (q (q (w 0x242c009401f822a 0x1ffc028801f02b6 0x184452d80230502 0x12344668aff1262) (w 0xbc008853900da 0x6c26d83890042 0x57448580548027 0x741aa401f81ca)) (q (w 0x4c072801f033a 0x1b457f848d119a 0x2cc00d85390712 0x4e57f848d119a) (w 0x340f180350195 0xbc001801109ea 0xdcc010861104ba 0x2843ff400391d6)))) (q (q (q (w 0x249c00a8125013a 0xec01a8b33014a 0xdcc00183550166 0x2bfc498801311d6) (w 0x136c308875b0042 0x1d6a001c48d119a 0x323c57f89310016 0xc48f80091256)) (q (w 0x233409e875a8007 0x1234001889b191e 0x7fc0194009917e 0x212c47583c30612) (w 0x143427c400b919a 0x13c49382e50602 0x11040bc868f0cfa 0x11a423f8b93096e))) (q (q (w 0x10745018741061e 0x7744188833082a 0xa448d884b008a 0x2443585390bda) (w 0x154c0a087ad0c56 0x123446681fd0eb6 0x58464780031136 0x202c2bc82be801b)) (q (w 0x195c172850d09f2 0x19cc33e804f124e 0x11a425b844102f2 0x17b4014884b061e) (w 0x1eb4004886b0a72 0x5843ad85530282 0x280c40886e30d16 0x18ac006868908fe)))))) (q (q (q (q (w 0x226c24688cd03fa 0x71a008cc8f0006 0x14344938179002e 0x1a2c008841509c6) (w 0x18c0038161001a 0x504393800910d6 0x23340fe875b0aa6 0x323c001889b091a)) (q (w 0x3601a8200800f 0x1dac00586bb06ea 0xb5c3f787f9137e 0x1bac07a8355000e) (w 0x23340fe8c8f0bda 0x21ac001889b091a 0x22fc229875b0012 0x233406488be800f))) (q (q (w 0x249a009c75b091a 0x8bc17280d3007a 0x174168826d1726 0x26fc3b58a030e82) (w 0x20ac41b88311066 0x7e400c84dd09be 0xa448d884b06a2 0x3d431584530bda)) (q (w 0x154c0a087e90f5a 0x5620e841f03fa 0x22c01a83ef007d 0x11c00a88eb06ea) (w 0x226c64784150022 0x2cc0b08a670006 0xd544988bcd0eb6 0x4c004886b15fe)))) (q (q (q (w 0x3a008c48d119a 0x249c0bc8027011e 0x77434584e30a1a 0x154c0a087270022) (w 0x2bfc49880b306aa 0x23340fe8c8f14ce 0x1d6c001889b091a 0x1c004886b0a72)) (q (w 0x340c840078026 0x2c1ba88bf0d76 0x1fe44df877d0ed6 0x323c2f6848d0fde) (w 0x4c22980031136 0x26003800910d6 0x1c00482d7117d 0x226c24688cd191e))) (w 0xac49540038006 0x155c06740038006 0x400240038006 0x78848d0006))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h58 h63 h89 h105 h113 h124 h125 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2158014 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,(R u128 Z1642 128),(R u124 Z2684 124)⟩,⟨⟨Z289,Z3963,Z289,Z289⟩,Z1021,(R u101 Z1896 101),(R u57 Z2919 57)⟩,⟨⟨Z493,Z4050,Z493,Z493⟩,Z1225,Z2214,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z702 u94 94),(R Z4146 u63 63),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u124 Z1436 124),Z2414,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,Z1734,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z339 7),Z3988,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1115,(R u101 Z1939 101),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z531,Z4068,Z531,Z531⟩,(R (R Z1336 u89 89) u94 94),(R u124 Z2252 124),Z3328⟩,⟨(R u71 Z751 71),(R u30 Z1502 30),(R u57 Z2493 57),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,Z1765,Z2790⟩,⟨⟨(R u65 Z415 65),Z4012,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2031,(R u121 Z3038 121)⟩,⟨⟨Z572,Z4100,Z572,Z572⟩,(R Z1388 u89 89),(R u37 Z2290 37),Z3401⟩,⟨Z790,(R u30 Z1520 30),(R Z2592 u113 113),Z3708⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,Z982,Z1854,Z2853⟩,⟨⟨Z469,Z4029,Z469,Z469⟩,Z1199,Z2135,(R u124 Z3102 124)⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,Z1411,Z2367,Z3508⟩,⟨(R u1 Z823 1),Z1586,Z2650,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z892,(R u37 (R u1 Z1666 1) 37),(R u124 Z2688 124)⟩,⟨⟨(R u7 Z306 7),Z3970,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1047 u5 5),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,(R u57 Z1239 57),(R Z2222 u105 105),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u7 Z713 7),(R Z4152 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u124 Z1440 124),Z2435,Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z914,Z1751,Z2758⟩,⟨⟨Z360,Z3993,Z360,Z360⟩,(R Z1126 u94 94),(R u37 (R u7 Z1971 7) 37),(R u121 Z2981 121)⟩,⟨⟨Z541,Z4072,Z541,Z541⟩,Z1341,(R u124 Z2257 124),Z3339⟩,⟨Z768,(R u30 Z1506 30),Z2541,Z3653⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,Z948,Z1791,Z2797⟩,⟨⟨Z440,Z4017,Z440,Z440⟩,(R u71 Z1171 71),Z2053,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z580,Z4105,Z580,Z580⟩,Z1392,Z2329,Z3432⟩,⟨Z798,Z1558,Z2616,Z3715⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,Z994,Z1868,Z2859⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,Z1203,(R Z2143 u58 58),(R Z3129 u63 63)⟩,⟨⟨Z631,(R Z4130 u63 63),Z631,Z631⟩,(R u124 Z1424 124),Z2371,Z3514⟩,⟨(R u65 Z843 65),Z1594,Z2657,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,(R u101 (R u65 Z1692 65) 101),(R u124 Z2693 124)⟩,⟨⟨(R u71 Z320 71),(R Z3979 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1064,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z514,Z4059,Z514,Z514⟩,(R u57 Z1251 57),Z2227,(R u128 Z3314 128)⟩,⟨⟨(R u7 Z725 7),(R Z4157 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1487,(R Z2458 u64 64),Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,Z1756,Z2767⟩,⟨⟨(R u71 Z366 71),(R Z3998 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,Z1359,(R u124 Z2263 124),Z3372⟩,⟨Z775,(R u30 Z1511 30),(R Z2563 u58 58),Z3660⟩⟩,⟨⟨⟨Z159,Z3924,Z159,Z159⟩,Z958,Z1817,Z2806⟩,⟨⟨Z453,Z4021,Z453,Z453⟩,Z1177,(R u57 Z2067 57),(R u124 Z3087 124)⟩,⟨⟨Z589,Z4110,Z589,Z589⟩,Z1396,Z2340,Z3437⟩,⟨Z802,(R Z1577 u63 63),Z2630,Z3721⟩⟩,⟨⟨⟨Z189,Z3952,Z189,Z189⟩,Z1000,(R u37 Z1879 37),Z2875⟩,⟨⟨Z480,Z4039,Z480,Z480⟩,Z1213,(R Z2167 u105 105),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,Z1428,Z2375,Z3545⟩,⟨Z866,Z1603,Z2666,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,Z1726,Z2722⟩,⟨⟨(R u71 Z331 71),Z3983,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1105,(R u101 Z1934 101),(R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u125 125)⟩,⟨⟨Z523,(R Z4064 u63 63),Z523,Z523⟩,(R u30 Z1300 30),Z2234,Z3321⟩,⟨⟨(R u71 Z742 71),Z4163,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1497 u94 94) u125 125),(R u128 Z2473 128),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,Z1760,Z2780⟩,⟨⟨(R u71 Z370 71),Z4004,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),Z2022,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z560,Z4090,Z560,Z560⟩,Z1364,(R u124 Z2269 124),Z3386⟩,⟨Z779,(R u30 Z1515 30),(R Z2588 u113 113),Z3668⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z968,Z1842,Z2837⟩,⟨⟨Z459,Z4025,Z459,Z459⟩,Z1191,(R u57 Z2080 57),(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z595,Z4116,Z595,Z595⟩,Z1402,Z2359,Z3477⟩,⟨Z809,Z1582,(R Z2644 u113 113),Z3753⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3959 u63 63),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1017,(R u101 Z1890 101),(R Z2883 u64 64)⟩,⟨⟨Z485,Z4044,Z485,Z485⟩,Z1221,Z2191,(R u128 Z3247 128)⟩,⟨⟨Z685,(R Z4139 u63 63),Z685,Z685⟩,Z1432,Z2389,Z3568⟩,⟨Z877,(R u30 Z1609 30),Z2680,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,Z884,(R u128 Z1650 128),Z2685⟩,⟨⟨Z290,Z3964,Z290,Z290⟩,Z1022,(R u101 Z1898 101),(R u57 Z2920 57)⟩,⟨⟨Z496,Z4051,Z496,Z496⟩,Z1227,(R Z2217 u105 105),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R Z703 u94 94),Z4147,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1437,Z2415,Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,Z1735,Z2753⟩,⟨⟨(R u7 Z340 7),Z3989,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,(R u101 Z1940 101),(R u121 Z2977 121)⟩,⟨⟨Z535,Z4069,Z535,Z535⟩,(R (R Z1337 u89 89) u94 94),Z2253,Z3333⟩,⟨Z758,(R u30 Z1503 30),(R u57 Z2497 57),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z944,Z1773,Z2792⟩,⟨⟨(R u65 Z418 65),Z4013,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),Z2034,(R u121 Z3039 121)⟩,⟨⟨Z574,(R Z4101 u63 63),Z574,Z574⟩,(R Z1389 u89 89),(R u101 Z2304 101),Z3412⟩,⟨Z795,(R u30 Z1525 30),Z2594,Z3710⟩⟩,⟨⟨⟨Z182,Z3941,Z182,Z182⟩,Z991,Z1865,Z2855⟩,⟨⟨Z470,Z4030,Z470,Z470⟩,Z1200,(R Z2138 u58 58),(R u57 Z3110 57)⟩,⟨⟨(R Z623 u5 5),Z4125,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1421,Z2368,Z3509⟩,⟨(R u1 Z827 1),Z1590,Z2651,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R u37 (R u1 Z1672 1) 37),(R u124 Z2690 124)⟩,⟨⟨(R u7 Z315 7),Z3972,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,Z1905,(R u57 Z2924 57)⟩,⟨⟨Z506,Z4056,Z506,Z506⟩,(R u57 Z1245 57),Z2223,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u7 Z714 7),Z4153,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1441,Z2437,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,Z1752,Z2764⟩,⟨⟨(R u71 Z362 71),Z3994,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1127 u94 94),(R u37 (R u7 Z1973 7) 37),(R u121 Z2982 121)⟩,⟨⟨Z545,Z4073,Z545,Z545⟩,Z1349,Z2258,Z3341⟩,⟨Z770,(R u30 Z1507 30),Z2557,Z3654⟩⟩,⟨⟨⟨Z156,Z3909,Z156,Z156⟩,Z950,Z1799,Z2798⟩,⟨⟨Z443,Z4018,Z443,Z443⟩,(R u71 Z1172 71),Z2055,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,(R Z1393 u89 89),Z2330,Z3433⟩,⟨Z799,Z1559,Z2618,Z3716⟩⟩,⟨⟨⟨Z186,Z3945,Z186,Z186⟩,Z995,Z1869,Z2862⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1209,(R Z2164 u105 105),Z3158⟩,⟨⟨Z635,(R Z4131 u63 63),Z635,Z635⟩,Z1425,Z2372,Z3515⟩,⟨(R u65 Z849 65),Z1595,Z2659,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,(R u101 (R u65 Z1698 65) 101),Z2696⟩,⟨⟨(R u71 Z321 71),Z3980,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,Z1288,Z2228,Z3317⟩,⟨⟨(R u71 Z733 71),Z4158,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1494 u89 89) u94 94),(R Z2460 u64 64),Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z1757,Z2768⟩,⟨⟨(R u71 Z367 71),Z3999,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z549,(R Z4078 u63 63),Z549,Z549⟩,Z1360,(R u124 Z2265 124),Z3382⟩,⟨Z776,(R u30 Z1512 30),(R Z2565 u58 58),Z3661⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,Z961,Z1818,Z2807⟩,⟨⟨Z454,Z4022,Z454,Z454⟩,Z1182,(R u57 Z2070 57),(R u124 Z3088 124)⟩,⟨⟨Z591,Z4112,Z591,Z591⟩,Z1397,Z2341,Z3439⟩,⟨Z803,(R Z1579 u63 63),(R Z2641 u113 113),Z3722⟩⟩,⟨⟨⟨Z190,Z3953,Z190,Z190⟩,Z1004,(R u37 Z1880 37),(R Z2880 u64 64)⟩,⟨⟨Z481,Z4040,Z481,Z481⟩,Z1215,(R Z2168 u105 105),(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z679,Z4135,Z679,Z679⟩,(R u124 Z1429 124),Z2376,Z3563⟩,⟨Z868,Z1604,(R u124 Z2675 124),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,Z1727,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z332 71),Z3984,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1106,(R u101 Z1936 101),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R u30 Z1305 30),Z2236,Z3322⟩,⟨⟨(R u71 Z745 71),(R Z4164 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u128 Z2481 128),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z1761,Z2783⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,(R u7 Z1148 7),Z2025,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z569,Z4091,Z569,Z569⟩,Z1365,Z2276,Z3388⟩,⟨Z785,(R u30 Z1516 30),(R Z2589 u113 113),Z3670⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,Z969,Z1843,Z2839⟩,⟨⟨Z460,Z4026,Z460,Z460⟩,Z1193,Z2117,(R u124 Z3094 124)⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,Z1405,Z2361,Z3495⟩,⟨Z810,Z1583,(R Z2646 u113 113),Z3754⟩⟩,⟨⟨⟨Z284,Z3960,Z284,Z284⟩,Z1018,(R u101 Z1891 101),(R Z2884 u64 64)⟩,⟨⟨Z486,Z4046,Z486,Z486⟩,Z1222,Z2193,(R Z3263 u125 125)⟩,⟨⟨Z696,Z4140,Z696,Z696⟩,(R u124 Z1433 124),(R Z2406 u63 63),Z3569⟩,⟨Z878,(R u30 Z1617 30),(R u124 Z2681 124),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z885,(R u128 Z1651 128),Z2686⟩,⟨⟨Z293,Z3965,Z293,Z293⟩,Z1023,(R u101 Z1899 101),(R u57 Z2921 57)⟩,⟨⟨Z499,Z4052,Z499,Z499⟩,Z1232,(R Z2219 u105 105),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R Z704 u94 94),Z4149,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u124 Z1438 124),Z2420,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,Z1749,Z2754⟩,⟨⟨(R u7 Z341 7),Z3990,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1123 u94 94),Z1957,(R u121 Z2979 121)⟩,⟨⟨Z538,Z4070,Z538,Z538⟩,(R Z1338 u89 89),Z2254,Z3335⟩,⟨Z764,(R u30 Z1504 30),(R u57 Z2499 57),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,Z1787,Z2794⟩,⟨⟨(R u65 Z424 65),Z4015,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2050,(R u121 Z3040 121)⟩,⟨⟨Z576,(R Z4102 u63 63),Z576,Z576⟩,(R Z1390 u89 89),(R u101 Z2311 101),Z3424⟩,⟨Z796,Z1553,Z2601,Z3712⟩⟩,⟨⟨⟨Z183,Z3942,Z183,Z183⟩,Z992,Z1866,Z2856⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1201,(R Z2140 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z626,Z4128,Z626,Z626⟩,Z1422,Z2369,Z3510⟩,⟨Z833,Z1591,Z2653,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,(R u37 (R u1 Z1677 1) 37),(R u124 Z2691 124)⟩,⟨⟨(R u7 Z316 7),Z3973,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨⟨Z509,Z4057,Z509,Z509⟩,(R u57 Z1248 57),Z2224,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R u7 Z722 7),Z4154,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1447,Z2439,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,Z916,Z1753,Z2765⟩,⟨⟨(R u71 Z364 71),Z3995,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1128 u94 94),(R u37 (R u7 Z1974 7) 37),Z2999⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,Z1352,(R u124 Z2259 124),Z3351⟩,⟨Z771,(R u30 Z1509 30),Z2560,Z3656⟩⟩,⟨⟨⟨Z157,Z3910,Z157,Z157⟩,Z952,Z1813,Z2799⟩,⟨⟨Z444,Z4019,Z444,Z444⟩,(R u71 Z1174 71),Z2058,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z583,Z4108,Z583,Z583⟩,Z1394,Z2332,Z3434⟩,⟨Z800,Z1564,Z2619,Z3718⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,Z996,Z1870,Z2869⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,Z1210,(R Z2165 u105 105),(R u30 Z3167 30)⟩,⟨⟨Z644,Z4132,Z644,Z644⟩,Z1426,Z2373,Z3519⟩,⟨(R (R Z859 u89 89) u113 113),Z1597,Z2660,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,Z1712,Z2700⟩,⟨⟨(R u71 Z322 71),Z3981,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,(R u101 Z1932 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z520,Z4061,Z520,Z520⟩,(R u30 Z1293 30),Z2230,Z3318⟩,⟨⟨(R u71 Z736 71),Z4160,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2461 u64 64),Z3618⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,Z922,Z1758,Z2770⟩,⟨⟨(R u71 Z368 71),Z4001,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z552,Z4084,Z552,Z552⟩,Z1362,(R u124 Z2266 124),Z3384⟩,⟨Z777,(R u30 Z1513 30),(R Z2566 u58 58),Z3663⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,Z964,Z1839,Z2813⟩,⟨⟨Z455,Z4023,Z455,Z455⟩,Z1187,(R u57 Z2074 57),(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z593,(R Z4113 u63 63),Z593,Z593⟩,Z1399,Z2342,Z3443⟩,⟨Z807,Z1580,(R Z2642 u113 113),Z3724⟩⟩,⟨⟨⟨Z191,Z3956,Z191,Z191⟩,Z1006,(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64)⟩,⟨⟨Z483,Z4041,Z483,Z483⟩,Z1219,Z2170,(R u128 Z3245 128)⟩,⟨⟨Z680,Z4136,Z680,Z680⟩,(R u124 Z1430 124),Z2382,Z3564⟩,⟨Z873,Z1606,Z2676,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1729,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3986,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,(R u101 Z1937 101),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z526,Z4066,Z526,Z526⟩,(R Z1312 u58 58),Z2238,Z3325⟩,⟨⟨(R u71 Z748 71),(R Z4167 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1499 u89 89) u125 125),Z2483,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3900,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,Z1762,Z2786⟩,⟨⟨(R u1 Z389 1),Z4009,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1149 7),Z2028,(R u121 Z3036 121)⟩,⟨⟨Z570,Z4096,Z570,Z570⟩,Z1366,(R u37 Z2285 37),Z3390⟩,⟨Z787,(R u30 Z1518 30),(R Z2590 u113 113),Z3696⟩⟩,⟨⟨⟨Z179,(R Z3937 u63 63),Z179,Z179⟩,Z970,Z1844,Z2843⟩,⟨⟨Z462,Z4027,Z462,Z462⟩,Z1195,Z2126,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z597,Z4121,Z597,Z597⟩,Z1406,Z2362,Z3505⟩,⟨Z811,Z1584,Z2647,Z3756⟩⟩,⟨⟨⟨Z285,Z3961,Z285,Z285⟩,Z1019,(R u101 Z1892 101),(R Z2885 u64 64)⟩,⟨⟨Z490,Z4048,Z490,Z490⟩,Z1223,Z2194,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R Z699 u94 94),Z4143,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1434,(R Z2408 u63 63),Z3570⟩,⟨Z879,(R Z1631 u64 64),(R u124 Z2682 124),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,(R Z1653 u94 94),(R u124 Z2687 124)⟩,⟨⟨(R Z298 u69 69),Z3967,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1044 u5 5),(R u101 Z1901 101),(R u57 Z2922 57)⟩,⟨⟨Z500,Z4053,Z500,Z500⟩,Z1233,(R Z2220 u105 105),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u7 Z710 7),Z4151,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u124 Z1439 124),Z2432,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3867,(R u65 Z64 65),(R u65 Z64 65)⟩,Z912,Z1750,Z2755⟩,⟨⟨(R u7 Z342 7),Z3992,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1962 7) 37),(R u121 Z2980 121)⟩,⟨⟨Z540,Z4071,Z540,Z540⟩,(R (R Z1339 u89 89) u94 94),(R u124 Z2255 124),Z3337⟩,⟨Z765,(R u30 Z1505 30),(R u57 Z2503 57),Z3652⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,Z947,Z1788,Z2795⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4016 u63 63),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1169 71),Z2052,(R u121 Z3041 121)⟩,⟨⟨Z579,Z4103,Z579,Z579⟩,(R Z1391 u89 89),(R (R Z2325 u105 105) u125 125),Z3430⟩,⟨Z797,Z1554,Z2615,Z3713⟩⟩,⟨⟨⟨Z184,Z3943,Z184,Z184⟩,Z993,Z1867,Z2857⟩,⟨⟨Z473,(R Z4033 u63 63),Z473,Z473⟩,Z1202,(R Z2141 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,Z1423,Z2370,Z3512⟩,⟨(R u65 Z840 65),Z1592,Z2654,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,(R u37 (R u1 Z1678 1) 37),Z2692⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3978,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1058,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R u57 Z1250 57),Z2225,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u7 Z723 7),Z4156,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1451 30),(R Z2456 u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,Z1754,Z2766⟩,⟨⟨(R u71 Z365 71),Z3997,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57)⟩,⟨⟨Z547,Z4075,Z547,Z547⟩,Z1358,(R u124 Z2261 124),Z3353⟩,⟨Z774,(R u30 Z1510 30),(R Z2562 u58 58),Z3658⟩⟩,⟨⟨⟨Z158,Z3920,Z158,Z158⟩,Z956,Z1814,Z2800⟩,⟨⟨Z450,Z4020,Z450,Z450⟩,(R u71 Z1175 71),Z2061,(R u124 Z3086 124)⟩,⟨⟨Z586,Z4109,Z586,Z586⟩,Z1395,Z2335,Z3436⟩,⟨Z801,Z1565,Z2620,Z3719⟩⟩,⟨⟨⟨Z188,Z3951,Z188,Z188⟩,Z999,(R u37 Z1873 37),Z2871⟩,⟨⟨Z479,Z4038,Z479,Z479⟩,Z1212,(R Z2166 u105 105),(R u30 Z3168 30)⟩,⟨⟨(R Z647 u69 69),Z4133,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 Z1427 124),Z2374,Z3524⟩,⟨Z864,Z1598,Z2663,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3831,Z35,Z35⟩,Z903,Z1723,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z330 71),Z3982,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1103,(R u101 Z1933 101),(R u121 Z2930 121)⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R u30 Z1299 30),Z2232,Z3319⟩,⟨⟨(R u71 Z739 71),(R Z4161 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u128 Z2469 128),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,Z1759,Z2771⟩,⟨⟨(R u71 Z369 71),Z4002,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1143 7),Z2011,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z558,Z4088,Z558,Z558⟩,Z1363,(R u124 Z2268 124),Z3385⟩,⟨Z778,(R u30 Z1514 30),(R Z2567 u58 58),Z3665⟩⟩,⟨⟨⟨Z163,Z3932,Z163,Z163⟩,Z966,Z1840,(R Z2832 u63 63)⟩,⟨⟨Z456,Z4024,Z456,Z456⟩,Z1189,(R u57 Z2076 57),(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z594,Z4114,Z594,Z594⟩,Z1400,Z2348,Z3469⟩,⟨Z808,Z1581,(R Z2643 u113 113),Z3752⟩⟩,⟨⟨⟨Z192,Z3958,Z192,Z192⟩,Z1016,(R u101 Z1889 101),Z2882⟩,⟨⟨Z484,Z4043,Z484,Z484⟩,Z1220,Z2188,(R u128 Z3246 128)⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,Z1431,Z2383,Z3566⟩,⟨Z875,(R u30 Z1608 30),(R u124 Z2678 124),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,Z1732,(R u101 Z2742 101)⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,Z1109,(R u101 Z1938 101),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z529,Z4067,Z529,Z529⟩,(R (R Z1335 u89 89) u94 94),Z2241,Z3327⟩,⟨(R u71 Z749 71),(R u30 Z1501 30),(R u57 Z2490 57),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z938,Z1763,Z2788⟩,⟨⟨Z410,Z4011,Z410,Z410⟩,(R u71 Z1161 71),Z2029,(R u121 Z3037 121)⟩,⟨⟨Z571,Z4099,Z571,Z571⟩,Z1384,(R u37 Z2287 37),Z3399⟩,⟨Z788,(R u30 Z1519 30),(R Z2591 u113 113),Z3707⟩⟩,⟨⟨⟨Z180,(R Z3938 u63 63),Z180,Z180⟩,Z973,Z1853,Z2850⟩,⟨⟨Z467,Z4028,Z467,Z467⟩,Z1197,Z2132,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z598,Z4123,Z598,Z598⟩,Z1408,Z2365,Z3506⟩,⟨(R u1 Z814 1),Z1585,Z2648,Z3757⟩⟩,⟨⟨⟨Z287,Z3962,Z287,Z287⟩,Z1020,(R u101 Z1895 101),(R u128 Z2887 128)⟩,⟨⟨Z491,(R Z4049 u63 63),Z491,Z491⟩,Z1224,Z2195,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R Z701 u94 94),Z4145,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u124 Z1435 124),Z2409,Z3572⟩,⟨Z880,(R u128 Z1641 128),Z2683,Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
