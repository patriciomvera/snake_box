import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (lf 55528894275619) (lf 13222035588) (lf 9372026984762366017742)) (node (node (lf 112711552868493) (lf 10469629980) (lf 112711552868493) (lf 112711552868493)) (lf 59926672416811) (lf 132506252353741) (lf 14093884496544902529118)) (node (node (lf 17044108140563) (lf 13087801408) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833321) (lf 123160135155916) (lf 3195163)) (node (node (lf 4228112407) (lf 16107044964) (lf 4228112407) (lf 4228112407)) (lf 35738356244511) (lf 1908841) (lf 3260753))) (node (node (node (lf 1089541) (lf 1105972) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1679555) (lf 141303419363505)) (node (node (lf 2214731785) (lf 13892911144) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 12544182333624451366932) (lf 17249067201)) (node (node (lf 84628054144109948558278664) (lf 1597524) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1387139475112869908) (lf 17114587295) (lf 3424553)) (node (lf 35736342749209) (lf 140200686117023) (lf 1925227) (lf 3277151))) (node (node (node (lf 1105927) (lf 15436144742) (lf 1105927) (lf 1105927)) (lf 31339370061861) (lf 5167947789) (lf 811091)) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 53332287234073) (lf 3293443)) (node (node (lf 32437539397651) (lf 15033172040) (lf 32437539397651) (lf 32437539397651)) (lf 35737953542169) (lf 9445746397716005191888) (lf 3359035)) (node (lf 88521357631641) (lf 1441187619047604256) (lf 68727060930661) (lf 3408231))) (node (node (node (lf 79790579942186610048679940) (lf 10201194520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 909391) (lf 8523849851)) (node (node (lf 29139004497941) (lf 15435874356) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 53332555817045) (lf 3211535)) (node (node (lf 121506840682651) (lf 1015887) (lf 121506840682651) (lf 121506840682651)) (lf 11585104749883086422042) (lf 13134550210374361710628) (lf 3342663)) (node (lf 8264866511433774596240) (lf 680003) (lf 131957301805228) (lf 3506545)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (lf 29139809902597) (lf 1035941177349128326) (lf 9372022478413690945710)) (node (node (lf 385041) (lf 126454307012636) (lf 385041) (lf 385041)) (lf 11068532859376786243596) (lf 1008921229322190992) (lf 14093884494345342271550)) (node (node (lf 10671562903) (lf 12885590080) (lf 10671562903) (lf 10671562903)) (lf 106114751733905) (lf 123160135041180) (lf 3490077)) (node (node (lf 12819112095) (lf 15436054630) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 62129454243913) (lf 3375445))) (node (node (node (lf 4630585349) (lf 1597447) (lf 4630585349) (lf 4630585349)) (lf 10847144907794593103878) (lf 1925327) (lf 9445818464107210014896)) (node (node (lf 5436088337) (lf 126455112319016) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 14967054487) (lf 17248952545)) (node (node (lf 84628054252200188107194376) (lf 1597540) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819308711) (lf 53332690051153) (lf 3195179)) (node (lf 35736342732825) (lf 140200551866543) (lf 7449960547) (lf 3408225))) (node (node (node (lf 581639) (lf 1106044) (lf 581639) (lf 581639)) (lf 89464347826477860678582308) (lf 14027432133) (lf 8523800679)) (node (node (lf 3422773267) (lf 11543740460) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 15101272217) (lf 3449251)) (node (node (lf 10404369013426501148690) (lf 1015880) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953526425) (lf 9445746397715736690848) (lf 3309887)) (node (lf 123705863954585) (lf 141300197744817) (lf 68727060930605) (lf 3539303))) (node (node (node (lf 92918464454789) (lf 10201366552) (lf 92918464454789) (lf 92918464454789)) (lf 32438747504683) (lf 1958095) (lf 8523833451)) (node (node (lf 46732801155093) (lf 105565599039546) (lf 46732801155093) (lf 46732801155093)) (lf 62125695639569) (lf 53332555767885) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 15033172052) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 855787295844155546) (lf 61029942616135) (lf 3457353)) (node (lf 2885984291) (lf 1613893) (lf 69826572574823) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 99135164195684672269221896) (lf 13577312605488510992432)) (node (node (lf 1433745) (lf 94569274638376) (lf 1433745) (lf 1433745)) (lf 103915460059301) (lf 48933972369477) (lf 140203773386943)) (node (node (lf 1302679) (lf 131954281152576) (lf 1302679) (lf 1302679)) (lf 8855301943827497287824) (lf 12913153249393756454942) (lf 3359011)) (node (node (lf 14966579355) (lf 17046683772) (lf 14966579355) (lf 14966579355)) (lf 12953575611) (lf 62129454227497) (lf 3490133))) (node (node (node (lf 4630814725) (lf 1695879) (lf 4630814725) (lf 4630814725)) (lf 15503532199) (lf 1053962173398220994) (lf 9445818463007429755056)) (node (node (lf 10805715085) (lf 11543150636) (lf 10805715085) (lf 10805715085)) (lf 4228243499) (lf 14899937430) (lf 1157564758318907584)) (node (node (lf 119307817394313) (lf 16107724912) (lf 119307817394313) (lf 119307817394313)) (lf 104465954029718) (lf 12986944728738600517712) (lf 3522861)) (node (lf 53330676293661) (lf 9371810785588751483038) (lf 16040943787) (lf 3539297))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 89464347826477860678565896) (lf 15906480325) (lf 2105529)) (node (node (lf 84672462880915) (lf 548916) (lf 84672462880915) (lf 84672462880915)) (lf 35737416622125) (lf 6241869851) (lf 3178761)) (node (node (lf 102815008776339) (lf 15033172047) (lf 102815008776339) (lf 102815008776339)) (lf 1515673) (lf 6778806307) (lf 3440961)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 68726792233005) (lf 3211631))) (node (node (node (lf 756683911430455428) (lf 139648178307096) (lf 756683911430455428) (lf 756683911430455428)) (lf 10994736874783114616866) (lf 62128917192781) (lf 208915598884972)) (node (node (lf 46732801122309) (lf 12482936890) (lf 46732801122309) (lf 46732801122309)) (lf 97318524526761) (lf 68725987057693) (lf 3293463)) (node (node (lf 8117414157133615890572) (lf 1015892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187741) (lf 108203214782563847118569510) (lf 3195211)) (node (lf 11476967587) (lf 46734143692805) (lf 69826438291503) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 11275395112) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 630851) (lf 13577312604388730732592)) (node (node (lf 1140957193) (lf 11274838056) (lf 1140957193) (lf 1140957193)) (lf 130304812884133) (lf 48933972254741) (lf 1153061708313116862)) (node (node (lf 31337759285257) (lf 1597512) (lf 31337759285257) (lf 31337759285257)) (lf 3959840803) (lf 17114603743) (lf 3227943)) (node (lf 1318945) (lf 12953575599) (lf 132506789404841) (lf 3244381))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 7315529805) (lf 974899)) (node (node (lf 11879587985) (lf 11543314476) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 1777753) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 17047249022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954029718) (lf 12986944727638820388896) (lf 3424565)) (node (lf 53330676293649) (lf 35738356162593) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 1695823) (lf 17248887001)) (node (node (lf 46730922074131) (lf 1695796) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 14832853147) (lf 3195149)) (node (node (lf 10478164982626875818004) (lf 15435874383) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12416524441) (lf 57731139018789) (lf 3547567)) (node (lf 106113677861009) (lf 9445602264933327044768) (lf 132507057627309) (lf 3408241))) (node (node (node (lf 9887797121271134789636) (lf 102265050841116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 129205167038635) (lf 62127843385361) (lf 208915598770268)) (node (node (lf 83572884127876) (lf 131953878499386) (lf 83572884127876) (lf 83572884127876)) (lf 132503030849705) (lf 105180088500219139439820828) (lf 3424537)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 103916332482716) (lf 130857454854342) (lf 3342667)) (node (lf 29139809902627) (lf 97926090784102505085681668) (lf 140203907735787) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (lf 29140078370853) (lf 1630279) (lf 8855513644349823500462)) (node (node (lf 95118293049477) (lf 10469670940) (lf 95118293049477) (lf 95118293049477)) (lf 11068262641749675245580) (lf 132505178579089) (lf 14093884496544902529086)) (node (node (lf 1252017190627065862) (lf 12885491776) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 106114751766673) (lf 123160135155868) (lf 3244315)) (node (node (lf 6375596055) (lf 1015908) (lf 6375596055) (lf 6375596055)) (lf 69823350956091) (lf 62129454243941) (lf 3342673))) (node (node (node (lf 872488965) (lf 12483354682) (lf 872488965) (lf 872488965)) (lf 56627600613411) (lf 1794253) (lf 132507057856721)) (node (node (lf 3288473609) (lf 11274977320) (lf 3288473609) (lf 3288473609)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 141304358904033)) (node (node (lf 84628054252200188107210772) (lf 15033172035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363446580124630417428) (lf 9371954918371161129118) (lf 3457321)) (node (lf 53328528793625) (lf 12819325103) (lf 7449976939) (lf 3318163))) (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (lf 26940786647049) (lf 7315628109) (lf 811059)) (node (node (lf 3422724115) (lf 11543543852) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 1843417) (lf 3318163)) (node (node (lf 50031738724379) (lf 819272) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 8302034753247350751392) (lf 3522875)) (node (lf 106113677910173) (lf 11806208975238511067168) (lf 62129722662989) (lf 3424615))) (node (node (node (lf 79791760533807327459983364) (lf 13892780056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 1712335) (lf 8389615723)) (node (node (lf 46731190542357) (lf 16107044916) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672337) (lf 68725987057755) (lf 3244303)) (node (node (lf 121506572230797) (lf 1695868) (lf 121506572230797) (lf 121506572230797)) (lf 105015911211163) (lf 13134568224772871192612) (lf 3375433)) (node (lf 8265006124671624741008) (lf 811075) (lf 1957999) (lf 3539313)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 48933703852101) (lf 1974385)) (node (node (lf 385055) (lf 131951865233436) (lf 385055) (lf 385055)) (lf 97318390292645) (lf 6107603027) (lf 115457101795695841518534718)) (node (node (lf 1253527) (lf 123158187999296) (lf 1253527) (lf 1253527)) (lf 132504104607913) (lf 1826911) (lf 3522845)) (node (node (lf 14966595743) (lf 139653412798566) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 62129454243881) (lf 3391829))) (node (node (node (lf 1409392645) (lf 589831) (lf 1409392645) (lf 1409392645)) (lf 11342766243) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 5436219409) (lf 131952670539816) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 14564253847) (lf 17248952513)) (node (node (lf 88520954929289) (lf 15435874371) (lf 88520954929289) (lf 88520954929289)) (lf 12819308695) (lf 53332690051105) (lf 3309867)) (node (lf 53328528777241) (lf 140200551866527) (lf 7449960491) (lf 3440993))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 89464347790445215167578120) (lf 14832771277) (lf 205617131085926)) (node (node (lf 5570256915) (lf 139649520484396) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 1794139) (lf 3482023)) (node (node (lf 102815008792731) (lf 17046683720) (lf 102815008792731) (lf 102815008792731)) (lf 1581241) (lf 9445746396616225063072) (lf 3350935)) (node (lf 123708011454623) (lf 141300197744801) (lf 68726792429645) (lf 3359083))) (node (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (lf 32438613270563) (lf 1712209) (lf 8523833435)) (node (node (lf 29139004465157) (lf 13087752250) (lf 29139004465157) (lf 29139004465157)) (lf 62126769446929) (lf 68725987057749) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 819284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 6644080675) (lf 46734412161093) (lf 62129856897071) (lf 3228023)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 55528894275589) (lf 99135754527523827993837576) (lf 111225344864161882050265136)) (node (node (lf 1433759) (lf 11274715176) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 51132995624981) (lf 140754603065566)) (node (node (lf 1253401) (lf 12885917760) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 12913288357382577569822) (lf 3457315)) (node (lf 12819095703) (lf 106115691405487) (lf 57731139051561) (lf 3539285))) (node (node (node (lf 10000343173) (lf 688135) (lf 10000343173) (lf 10000343173)) (lf 11745419427) (lf 1679437) (lf 1007735)) (node (node (lf 10805715081) (lf 102266124582956) (lf 10805715081) (lf 10805715081)) (lf 7449468971) (lf 14497136790) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 1015875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12752191654) (lf 12986944728738600517664) (lf 3178801)) (node (lf 35736342700049) (lf 1581121) (lf 130857723322538) (lf 3375461))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 15906611405) (lf 1908953)) (node (node (lf 1220629) (lf 1597492) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 6376087579) (lf 3211529)) (node (node (lf 981871590655615122) (lf 15034081376) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 7181492323) (lf 3473729)) (node (lf 106113677893777) (lf 9445602264933595545776) (lf 110016382146554406048989228) (lf 3285391))) (node (node (node (lf 1155085) (lf 92369446043676) (lf 1155085) (lf 1155085)) (lf 10994736881380318601250) (lf 62127843418129) (lf 208915598884956)) (node (node (lf 86321931657363) (lf 123157785346106) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 68725718556749) (lf 3326231)) (node (node (lf 1302559) (lf 17046683732) (lf 1302559) (lf 1302559)) (lf 103916399599773) (lf 131407277777095) (lf 3244363)) (node (lf 11476983971) (lf 55530236715013) (lf 110620845065368920025317422) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 11543085063) (lf 1597587) (lf 1597587)) (lf 94569275629730) (lf 745549) (lf 132507192107241)) (node (node (lf 2214731789) (lf 13087604776) (lf 2214731789) (lf 2214731789)) (lf 6936768500368374268044) (lf 51132995510293) (lf 140203706269886)) (node (node (lf 31338296188937) (lf 1695811) (lf 31338296188937) (lf 31338296188937)) (lf 31339638579221) (lf 15101321375) (lf 3309863)) (node (lf 18144022470681) (lf 12953575583) (lf 15638257833) (lf 3277149))) (node (node (node (lf 11074183301) (lf 819207) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 5436448781) (lf 1007715)) (node (node (lf 14027071633) (lf 11543371820) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 53332287332425) (lf 3252619)) (node (node (lf 7969822190145161560200) (lf 647240) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12752044182) (lf 123710025179297) (lf 3473717)) (node (lf 87045020344130017658339344) (lf 35737953509409) (lf 68726792478821) (lf 3506533))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289417) (lf 663631) (lf 17248886969)) (node (node (lf 29139004465171) (lf 688180) (lf 29139004465171) (lf 29139004465171)) (lf 26941055115281) (lf 14967070875) (lf 3244301)) (node (node (lf 10478164982626875768844) (lf 15436734566) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1531963) (lf 59930162274341) (lf 3178821)) (node (lf 123705863905425) (lf 9445602263833815416992) (lf 131957302051020) (lf 3441009))) (node (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 62128917192721) (lf 2089087)) (node (node (lf 85771907383428) (lf 12483264570) (lf 85771907383428) (lf 85771907383428)) (lf 132504104607919) (lf 105181121531399715726917660) (lf 3473689)) (node (node (lf 6375612447) (lf 15033401440) (lf 6375612447) (lf 6375612447)) (lf 105565801250972) (lf 130857454854310) (lf 3490125)) (node (lf 55528088969251) (lf 97926681079912863791333380) (lf 140203907735783) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (lf 24741763391493) (lf 12027628456416746422278) (lf 9372026984762365821102)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 11068532859376786292772) (lf 132506252353681) (lf 14093884496544902398014)) (node (node (lf 10268893331) (lf 12885549120) (lf 10268893331) (lf 10268893331)) (lf 132504104607917) (lf 1008927827197264028) (lf 3277083)) (node (node (lf 6375858207) (lf 17046683748) (lf 6375858207) (lf 6375858207)) (lf 69823350956079) (lf 57731273498697) (lf 3227987))) (node (node (node (lf 1409359877) (lf 12885426183) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 1925325) (lf 132506789224625)) (node (node (lf 5435957257) (lf 123156577386536) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 12544200349672429617172) (lf 141304358904001)) (node (node (lf 84628054252196339615170568) (lf 15033983072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1387137825643986964) (lf 1843297) (lf 3506473)) (node (lf 53330676293663) (lf 12819325087) (lf 7315742819) (lf 3342687))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (lf 31338833158153) (lf 7315496973) (lf 679987)) (node (node (lf 3422740499) (lf 126455380754476) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 15101272217) (lf 3326211)) (node (node (lf 10404224882845128286226) (lf 15435874376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 9445746397716005191840) (lf 3211583)) (node (lf 123705863954589) (lf 1441187618644951072) (lf 62129722662957) (lf 3457383))) (node (node (node (lf 79791760605864921497911300) (lf 10201235480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 1695943) (lf 8389615707)) (node (node (lf 29138736029701) (lf 1015860) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 68725718605909) (lf 3260687)) (node (node (lf 121508719730837) (lf 17046683727) (lf 121508719730837) (lf 121508719730837)) (lf 104466222637226) (lf 13134568226422339960868) (lf 3408201)) (node (lf 1335331) (lf 1614019) (lf 62129856929895) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 44535120437257) (lf 62129856946257)) (node (node (lf 9961593105864873607174) (lf 10469998620) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292621) (lf 5704933395) (lf 141304358887615)) (node (node (lf 10671546515) (lf 12885721152) (lf 10671546515) (lf 10671546515)) (lf 132503030800529) (lf 69825498701915) (lf 3178785)) (node (node (lf 10671579287) (lf 16107143280) (lf 10671579287) (lf 10671579287)) (lf 11732417495893935505438) (lf 57731273269289) (lf 3424597))) (node (node (node (lf 2483134469) (lf 1105992) (lf 2483134469) (lf 2483134469)) (lf 127004935774371) (lf 1925315) (lf 9445818464107209818288)) (node (node (lf 82209907429036952849055752) (lf 11275305000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228259887) (lf 14966907031) (lf 17248821441)) (node (node (lf 119307817394327) (lf 15436636262) (lf 119307817394327) (lf 119307817394327)) (lf 12416508055) (lf 53332690018337) (lf 3440941)) (node (lf 35736342732817) (lf 17114325167) (lf 109412288176133265261609002) (lf 3490145))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 89464347826474012186542088) (lf 15906513101) (lf 2105577)) (node (node (lf 10134659219) (lf 12482723892) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 6376104027) (lf 3514795)) (node (node (lf 102814874558611) (lf 688207) (lf 102814874558611) (lf 102814874558611)) (lf 12416524441) (lf 6913040483) (lf 3375425)) (node (lf 88521223381137) (lf 141300197695649) (lf 68726792429613) (lf 3195245))) (node (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 32438747488291) (lf 53331750395977) (lf 8523833403)) (node (node (lf 46731190509573) (lf 12482838586) (lf 46731190509573) (lf 46731190509573)) (lf 91880723694654925561987088) (lf 53332555767837) (lf 3227927)) (node (node (lf 8117414157133615939724) (lf 15435874388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104466155389082) (lf 108203214782563847118798886) (lf 3539273)) (node (lf 87650737709102135901454371) (lf 55530505183301) (lf 69826572574767) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 88255274378863047984037892) (lf 99135754527527676485877768) (lf 13577312605488510795824)) (node (node (lf 927837191354318982) (lf 102265856147496) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 46734814781461) (lf 140754603065534)) (node (node (lf 18143619751945) (lf 139650862661696) (lf 18143619751945) (lf 18143619751945)) (lf 3557187619) (lf 15101321435) (lf 3178789)) (node (lf 14966579351) (lf 106115691405471) (lf 62129453998121) (lf 3359067))) (node (node (node (lf 11074084997) (lf 1106004) (lf 11074084997) (lf 11074084997)) (lf 15503515811) (lf 5436448837) (lf 974947)) (node (node (lf 11879456905) (lf 105564659515436) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 122060287819926) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 1597564) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12752191638) (lf 12986944728738600452128) (lf 3375413)) (node (lf 53328528744465) (lf 35738356228145) (lf 1941613) (lf 3391845))) (node (node (node (lf 22541666164741) (lf 10200973336) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 14832738445) (lf 1908921)) (node (node (lf 15944596496403) (lf 589876) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688745) (lf 104576584825608357357961242) (lf 3227913)) (node (node (lf 981886983952621714) (lf 819279) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526441) (lf 59930162520101) (lf 3506497)) (node (lf 123705863938193) (lf 9445602264933595545760) (lf 110016824868412175078228012) (lf 3309935))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816082665643) (lf 62128917192777) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 12483067962) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849709) (lf 68725718556701) (lf 3375385)) (node (node (lf 2214846491) (lf 15033204832) (lf 2214846491) (lf 2214846491)) (lf 106115557073053) (lf 131407277777063) (lf 3260747)) (node (lf 93469629776035) (lf 55531042086981) (lf 110621361574202983892762670) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (lf 92370051022980) (lf 12175328519692063703106) (lf 141303419363565)) (node (node (lf 3288473613) (lf 11274879016) (lf 3288473613) (lf 3288473613)) (lf 8707709976289488486564) (lf 12544200349672429731908) (lf 17249067249)) (node (node (lf 48930482233353) (lf 1695939) (lf 48930482233353) (lf 48930482233353)) (lf 31339638464533) (lf 140202833862815) (lf 3375401)) (node (lf 35736342749213) (lf 17114341567) (lf 16175145129) (lf 3211615))) (node (node (node (lf 13221798021) (lf 1106020) (lf 13221798021) (lf 13221798021)) (lf 26940786663433) (lf 6241755205) (lf 1007699)) (node (node (lf 14027202705) (lf 13892943916) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 53332287332377) (lf 3260675)) (node (node (lf 1269787) (lf 1695816) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 123710025113761) (lf 3506485)) (node (lf 87046200935750735069642768) (lf 1441187619047669808) (lf 59930565189677) (lf 3539301))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 647239) (lf 15638143161)) (node (node (lf 46731190509587) (lf 15033172020) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 122060556427418) (lf 3326221)) (node (node (lf 88521223397525) (lf 16107044943) (lf 88521223397525) (lf 88521223397525)) (lf 11585104751532957909034) (lf 13134568226422340206660) (lf 3227973)) (node (lf 123708011454617) (lf 565315) (lf 131957302050988) (lf 3457393))) (node (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 69826975096895)) (node (node (lf 85772108734596) (lf 139650460008506) (lf 85772108734596) (lf 85772108734596)) (lf 106114751766697) (lf 123709890977949) (lf 3490073)) (node (node (lf 4228112411) (lf 139653010145376) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 127558852591782) (lf 3178833)) (node (lf 29140078338083) (lf 97926681115943859833552900) (lf 132507192058031) (lf 3473789))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 55528357437477) (lf 12027736546106338197510) (lf 9372026984762097385646)) (node (node (lf 253969) (lf 10469802012) (lf 253969) (lf 253969)) (lf 11068532859376786292748) (lf 1080987069898670284) (lf 14093884496544365527102)) (node (node (lf 10268893331) (lf 13893107776) (lf 10268893331) (lf 10268893331)) (lf 132503030833297) (lf 121510666272924) (lf 3391773)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 57731273498665) (lf 3277139))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 10846892702916925472774) (lf 1794255) (lf 9445818464107210014928)) (node (node (lf 3288604689) (lf 11275108392) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 14967054535) (lf 141304358772929)) (node (node (lf 84628054252200188107210760) (lf 819267) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1387139475112755220) (lf 53332690051161) (lf 3522857)) (node (lf 18143888220177) (lf 17114325179) (lf 7315742763) (lf 3375457))) (node (node (node (lf 319495) (lf 1015815) (lf 319495) (lf 319495)) (lf 89462576903014139050622984) (lf 100344827939109294114897932) (lf 13651140118577370775602)) (node (node (lf 5570224147) (lf 131952938975276) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 1777817) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 16107044936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526441) (lf 9445746397716005126304) (lf 3277119)) (node (lf 106113677910169) (lf 141300197744829) (lf 68727060930637) (lf 3506535))) (node (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 1400875) (lf 1827023) (lf 8389615675)) (node (node (lf 46730922074117) (lf 17046683700) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446953) (lf 68725718605853) (lf 3326223)) (node (node (lf 6936696433977169445004) (lf 17047347326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 104466222637210) (lf 1892455) (lf 3424585)) (node (lf 2617548835) (lf 1630403) (lf 69826572574827) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 99135754527527676485877828) (lf 13577312605488510992464)) (node (node (lf 1302673) (lf 139648446742556) (lf 1302673) (lf 1302673)) (lf 130304007577771) (lf 12470404363979179180050) (lf 141304358756543)) (node (node (lf 1237139) (lf 126456722931776) (lf 1237139) (lf 1237139)) (lf 132504104607889) (lf 69825498701855) (lf 3211553)) (node (node (lf 12819095707) (lf 139654083887216) (lf 12819095707) (lf 12819095707)) (lf 11732696719070832476190) (lf 62129454227529) (lf 3473749))) (node (node (node (lf 4630618117) (lf 1695751) (lf 4630618117) (lf 4630618117)) (lf 11745435815) (lf 1925339) (lf 9445818464106941382832)) (node (node (lf 9731940489) (lf 139649252048936) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 14899937478) (lf 141303419248833)) (node (node (lf 101715094446217) (lf 16107044931) (lf 101715094446217) (lf 101715094446217)) (lf 12819161239) (lf 53332689952801) (lf 3457325)) (node (lf 53328528777233) (lf 17114325151) (lf 16040960235) (lf 3514795))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 89464347826477860678582280) (lf 14832738501) (lf 2105561)) (node (node (lf 10403111059) (lf 12885426228) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 6241869907) (lf 3547567)) (node (node (lf 120409073885339) (lf 1695828) (lf 120409073885339) (lf 120409073885339)) (lf 1515689) (lf 7181475939) (lf 3408193)) (node (lf 106113677893785) (lf 141300197630113) (lf 59930162339885) (lf 3309933))) (node (node (node (lf 684626317392527492) (lf 10201563160) (lf 684626317392527492) (lf 684626317392527492)) (lf 10994520702001000833058) (lf 62127843418185) (lf 1711436586065690716)) (node (node (lf 46732801187861) (lf 13893058618) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 68725987057741) (lf 3277079)) (node (node (lf 8117414155484147122316) (lf 16107044948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187757) (lf 108203214755541699262988326) (lf 3162443)) (node (lf 11208532131) (lf 55531042054213) (lf 69826438324327) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 11274616839) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 99135754527527676485861384) (lf 13577312605488242360368)) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (lf 130304007577765) (lf 51133264076821) (lf 140754602934462)) (node (node (lf 31338296188949) (lf 589891) (lf 31338296188949) (lf 31338296188949)) (lf 3557187603) (lf 140202833862875) (lf 3211559)) (node (lf 14966841503) (lf 140200686117051) (lf 16175145191) (lf 3490139))) (node (node (node (lf 10000375941) (lf 15033171975) (lf 10000375941) (lf 10000375941)) (lf 15503581351) (lf 6241787981) (lf 974931)) (node (node (lf 14026940553) (lf 11543273516) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 14899789974) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 17046683715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12349390998) (lf 12986944728738332016672) (lf 3391797)) (node (lf 53330676293657) (lf 35738356228129) (lf 62129722712165) (lf 3424613))) (node (node (node (lf 40133852209157) (lf 102264782405656) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824393) (lf 8707854109071898083468) (lf 1777849)) (node (node (lf 29138736029715) (lf 647220) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 14967087323) (lf 3178765)) (node (node (lf 1286173) (lf 1695844) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 55531981545509) (lf 3522881)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 9887797121270329483268) (lf 10469408796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102815948431523) (lf 53331750363153) (lf 1711436586065690716)) (node (node (lf 85772108734610) (lf 126456320278586) (lf 85772108734610) (lf 85772108734610)) (lf 106114751783081) (lf 68725718491165) (lf 3408153)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (lf 105565801365676) (lf 128108608413863) (lf 3293515)) (node (lf 1351717) (lf 55531042021381) (lf 132507192090855) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 425991) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569275629700) (lf 1695949) (lf 132507192074417)) (node (node (lf 5435957261) (lf 11274936360) (lf 5435957261) (lf 5435957261)) (lf 8707655931444491223180) (lf 12544200349672429731860) (lf 17249067233)) (node (node (lf 84626873552489231146975240) (lf 688195) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1387139475112869924) (lf 17114587355) (lf 3408169)) (node (lf 53328528793629) (lf 140200686117039) (lf 131957033582760) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 15435874311) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128487) (lf 7315497029) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 11543412780) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 48933972287513) (lf 3285391)) (node (node (lf 32437673631771) (lf 688200) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542185) (lf 123709622460577) (lf 3522869)) (node (lf 87046201075363972919820304) (lf 1441187619047669792) (lf 68726792478765) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 10201137176) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 778319) (lf 140753059381432)) (node (node (lf 46732801122323) (lf 819252) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 1810525) (lf 3162383)) (node (node (lf 88521223397517) (lf 16107823216) (lf 88521223397517) (lf 88521223397517)) (lf 11585104751532957909018) (lf 13134568226422340206628) (lf 3211591)) (node (lf 123708011454609) (lf 581699) (lf 130307833036972) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 10469572636) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 101553901283135817486237712) (lf 69826438225983)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 123709890863261) (lf 3522841)) (node (node (lf 6375596059) (lf 15435874404) (lf 6375596059) (lf 6375596059)) (lf 35738356244527) (lf 1071984270166769830) (lf 3244369)) (node (lf 55528357404707) (lf 13691822274) (lf 140203907735727) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a4c9c2e10779 0xfbc24e442d885a 0x265647688f511e2 0x265e2cc823104c5) (w 0x2524ccc6910c59 0xa824cdc1d5038a 0x1cca4cec37306c6 0x1cda4cfc6df0fe2)) (q (w 0x199c33849a18ff2 0x269636487389347 0x1dca4d3c42f0a0d 0x2c20e86b90fda) (w 0x26ae3fc878a9353 0xc7a3abc6cf0ead 0x1f7c3dc49ad8626 0x157c4d8c73b135f))) (q (q (w 0x1ae635d86b89367 0x26d636d86bb8016 0x23435b87f30dc1 0x1fbc3a849b78016) (w 0x26ee08783369373 0x1efa4dec0b70c61 0x27063d989bf900a 0x1d3c4e1c7f90fed)) (q (w 0xefc4e3c673138b 0x272e4e283be9393 0x9f24e4c1b71391 0x7c615282a103e2) (w 0x1e424e6c3130641 0x130c32f49cf8d9a 0x274e4d287fa93a3 0x275618986770642)))) (q (q (q (w 0x2524ebc4c70cbd 0x2524ecc1cb03be 0x84418f49db83a6 0x277e101831e93bb) (w 0x1b1e04686c70dcd 0x1fc15246e78ec2 0x278e3f2864693c3 0x9924f2c1db0129)) (q (w 0x13d433949e783ee 0x27ae4e7873c93d3 0x19cc3f288050fe9 0x1fe437b47e58c8e) (w 0x1cfa4f7c73713db 0x20143a6473f8d9e 0x27ce0d483c493e3 0x14ca4fac8051005))) (q (q (w 0x12ca4fbc4ed0362 0x1fbc3e149f98216 0x27ee08583348f87 0x1a0c4f8c9f11005) (w 0x27fe4fa87d693fb 0xf12500c9c30fb1 0x1fe43d44a038e9e 0x14cc503c7f7140b)) (q (w 0x1eb63d787ac9413 0x27141e24a0b8eaa 0x283e0ca8696941b 0x1dc2508c42f0a09) (w 0x23420e86e10fe6 0x17ae2f585e51427 0x54a50ac8050fad 0x27d43d34a178322))))) (q (q (q (q (w 0xef250dc6811433 0x1aac4554a1d93fa 0x7744ba4a1f912e 0x208c00f4a21921a) (w 0x1fbc3db48eb91d6 0x20d44a780948f6f 0x2486490801e9447 0x1d3a394c7f30e51)) (q (w 0xc2c4634a259342 0xc044884a27916a 0x1e2a513ca2705fa 0x1cb2502c539140a) (w 0x1c02514c7390fde 0x13d433b47018fe6 0x28b6278815a9457 0xd9a361c6c30de1))) (q (q (w 0x1fe43da46f1872e 0x1594518c7d9145f 0xbdc04a4a338c32 0x1cbe3ef872e946b) (w 0x1b3c3854a378ffa 0x28e6365873a8e17 0x28ee17b822f04c5 0x1ffa0c4c1890129)) (q (w 0x8ac1984a3d8f5e 0x29061cc8338947f 0x1f7c3c74a43845e 0xe5404a4a458f72) (w 0x29264d88560948f 0x4e2525c39d0d29 0xc8a526c1dd0992 0x8ac19b4a4f8e7e)))) (q (q (q (w 0x294e3ef87fc94a3 0x28de1448a370ce1 0x128c52ac63d0ce5 0x2966333867294af) (w 0x296e33085cd0ce1 0xc9a52ec30104c9 0x29861e28a5f944a 0xf12383c7f90e0d)) (q (w 0x27ac2504a63944a 0x299e117809494cb 0x1efa534c3910669 0x13ac29c47bf942a) (w 0x98c0f78264942b 0xe7c1d0809494d7 0x29be4fa87f494db 0xe6c1e84a718d0a))) (q (q (w 0xa242d3827294e7 0xe9c19a4a758506 0x29e6178809494ef 0xdaa523c393148d) (w 0x85c12e4a7b84ee 0x29fe28c869694fb 0x2a061d483ab0129 0xd92384c6cd0e11)) (q (w 0x1dc420e4a838746 0x2a1e2f4860e950b 0x2a2624584e50945 0xd9a541c2751505) (w 0x254545c14b074a 0x18fc3394a8d9506 0x29f617e8a7c951f 0x1b343fd879114ad)))))) (q (q (q (q (q (w 0x1b3639c873d0d92 0x1fec3c6c7ef0f19 0x191433984a314af 0x1b3636683250c7e) (w 0x2a460e781d11215 0xc7a549c4eb0d99 0x2a5e2b08a959362 0x2a3254cc63b0c7e)) (q (w 0x18fc3424a9b80fe 0x19b41ae4a9d8c72 0x1a243198686953f 0xc8432284a08d0f) (w 0x103a344c0e9097e 0x1572550c413014a 0x1fea2d4c5a30b52 0x274c3384aa38fde))) (q (q (w 0x19c2552c313064a 0x11ec30c4aa78cc2 0x2aae3f986b69553 0x1072556c54d0abd) (w 0x25235ac6b50ede 0x25215fc0b9057e 0x15f23b7c30f05f6 0xbe404a4aaf8462)) (q (w 0x200c402873485f3 0x2ac60cc83be9007 0x12ba559c1090129 0x2e404a4ab58a2a) (w 0x1f4c3a34ab78316 0x2341c787478dca 0xc241a983d89573 0x4410f4abb83b2)))) (q (q (q (w 0xe441b3421b8436 0x2af60748326843f 0x2afe0db8a0d0ce1 0x2b061ec851d0edd) (w 0x287631f86391439 0x157c561c63b0ce1 0x1ed63da87f7158b 0x276a3fbc9c50779)) (q (w 0xdd41e983db0742 0x2b1e085833693b7 0x277a4f2c1c913c9 0x18ec2af4ac98626) (w 0x1fec3dc8acb8cee 0x1ce439d86c90d96 0x2b364dc86f88d93 0x552567c7af0df9))) (q (q (w 0x2141524ad1831a 0x107435f877495a7 0x9423bac79b0d7f 0x8ac1994205840a) (w 0x4ae095825c95ab 0xcd256bc0e90941 0x4a256cc10b069a 0x2b7625f8adb80be)) (q (w 0xcca56dc1ab15b5 0xfbc2524adf86fa 0x2b8e1f7894a95c3 0x2b82572c4c312f9) (w 0x19042504ae18976 0x13b45704ae78ac2 0x2b42575c0ef15d3 0x6dc0914ad1819e))))) (q (q (q (q (w 0xd3c19a4aed897a 0x2bc6110824895df 0x2bce1f7858f0ac9 0x1c7a57ac54d0ab9) (w 0x2be62b28af7945e 0x1bea57dc9ed0f15 0x107257ec7230fbe 0x11d429c47738ee6)) (q (w 0x26e64dc872095ff 0x1c82580c0e315b5 0x26e412847218fde 0x2c1611883329607) (w 0x2343be87f10dbd 0x1b2e3658722960f 0xc92584c37d07b1 0x15342b54b0b9362))) (q (q (w 0x2c3e4f78128961b 0x2452370c6e10119 0x1b3c37f4b118682 0x1be63f786f88d9f) (w 0x1bf237fc5c10ce1 0x130456d46fd947a 0x2c4e2608afe95b7 0x19bc3dcca530f71)) (q (w 0x2c560d5853894a7 0x23258bc7b90ab9 0x2c66176899f933e 0x2c6e18182f30129) (w 0x19c458eca010c31 0x2c86110824e963f 0x127a591c7b70ab9 0x2c9e33b8b2594ae)))) (q (q (q (w 0x2af4391ca390e45 0x2ca6322849e9473 0x1cdc3c58b2b8646 0x1e2e1f78af48e6f) (w 0xcda57ac341064d 0x18f424f4b2d8442 0x2cc6275849e965f 0x157a599ca450ab9)) (q (w 0x190c33b8b358f72 0x7dc12e4b378c7e 0x295c3394b3980a6 0xcd416381889677) (w 0x11dc20a4189866e 0x4a44f78320967b 0x1ed63fc87b4967f 0x1fe60938acd0789))) (q (q (w 0x1cda5a0c2210675 0x3a4275812913da 0x16441284737897a 0x3a459f49ed8416) (w 0x27bc08f4b43897a 0x10725a3c321168b 0x4c425847798ef2 0x19ca098c1870316)) (q (w 0x2d2e3338b4989e2 0x127a5a6c6b10cbd 0x2d461908b4f93d6 0x2a4a38ec9bf0e39) (w 0x130c2584a9387de 0x290e1a38a4296a7 0x1b525aac5fb0af1 0x1a3419946d58fda))))))) (q (q (q (q (q (q (w 0x1d725abc2310af6 0x1acc005475d8fda 0x7340b84b598fe2 0x1a125adca8d1536) (w 0x1fec3374b5d8cc2 0x2d86189832496bf 0x85c116827703e9 0x85c13b829a845b)) (q (w 0x191418d84a096c7 0x1ce455186728637 0x2d42551c3210e73 0x140a5b2c6390c6e) (w 0x1862281c5090846 0x10bc280450988ea 0x17342e4898096cf 0x2dae184809496d3))) (q (q (w 0x2db6339863d0939 0x1e463c88a3d0cf1 0x28f623484630c5d 0x2524d3c425134d) (w 0x28d25b7c3ad075e 0x3bc4274b718612 0x2dd628c84ae96e7 0x2dde1088203114d)) (q (w 0x2de659b86c9063d 0x2dee1cd83990129 0x2df61be80ff0671 0x140e0e781dd0a05) (w 0xcca39cc6610e71 0x42c09a4b7f845e 0xccc0848a669703 0x11942bf4a67866a)))) (q (q (q (w 0x12542b0457f88d2 0x18f43374b838c82 0xc8c3918248970b 0x17e42eb862c970f) (w 0xdbc1cb83d69713 0x2e3622985009717 0x1b925c7c20b1185 0x1d1c04646e58fa6)) (q (w 0x107c21385068e8f 0x2e4e33086729723 0x1c32551c0ef1545 0x6ec386c6df0fe2) (w 0x1c340464b95811a 0x2e5e5c1849c8e1b 0x21a25ccc20b1301 0xd925cdc8510416))) (q (q (w 0x2e7e1b98b9d84f2 0xcc6026804f0661 0x42c25a4ba1812a 0x2c965928672896b) (w 0x2e8e026804f0675 0x19cc5d2c9d3064d 0x114c22a82a0974f 0x2ca659483209753)) (q (w 0x2eae199822f13b1 0x12ba5d6c1110669 0x1fec3394baf8a16 0x2ece1b1829a9763) (w 0x17cc3b887f30fa1 0x1ae438145f3883a 0x9dc1b246b98016 0xc1c17a80948e07))))) (q (q (q (q (w 0x1dc640289e285eb 0x85435987f10e29 0x43c19a46b38016 0x2ed6321855e93c7) (w 0x1cd43a0c8050e81 0x1d643a14bb786be 0x29f23a1c80106be 0x16d414e4a7d80da)) (q (w 0x1a412e429d84ce 0x1ade35b800a9773 0xba43a3c7470719 0xb543408611030a) (w 0x1aea5ddc6830c22 0x2ef618b83150412 0x1baa551c4f51545 0x232375c00b1556))) (q (q (w 0x14642a246e58dca 0xf625dfc6a71557 0x19ca353c39d0d4e 0x15342b64bc1965e) (w 0xf625e2c5e91787 0x10225e3c39d0d4a 0x11a4304440987ce 0x181e23486068c13)) (q (w 0x1802302c4690c09 0xf94200460188d2 0xf961f283fe8803 0x180a1ffc4670a45) (w 0x13c11c452388d2 0x121e23184868473 0x1ba244c4630911 0x12c038406f8096)))) (q (q (q (w 0x180e2338ab680e3 0x1a6a15fc469057d 0x1140814ab7874e 0x11f622d847c8207) (w 0x101a202c0490809 0x10c03044078092 0x18e021806280c3 0xfe2032c04300c9)) (q (w 0xf741fe43f987ba 0x144622f851087fb 0x17d2289c45f0a25 0xf741fd45f588c2) (w 0x11fe22d847e87f7 0x89a247c3e1091d 0x11c1144227808e 0x29361ab8a4c8453))) (q (q (w 0x29f251dc3471475 0xdcc54d4a7d86a6 0x2c0625d8b009537 0x299a2f9c4610be5) (w 0xdcc5ad4a67869a 0x16bc30e860496b7 0x1b140054bc98d1a 0x1af635e800a8d8b)) (q (w 0x232005c6c10015 0x1b7c04646c18dc6 0x2b637480ac811b 0x7b236fc71303d9) (w 0x1ddc20e41ed8e22 0x111e3bd8446883b 0x123a371c787091d 0x1e5c26a448f8f0a)))))) (q (q (q (q (q (w 0x13563ca84d48dd3 0x191a2d6c7cb0b59 0x1f9c32347118fd2 0x192e3f5864a8c8f) (w 0x13520f6c80503d9 0x20142d644d5900a 0x1c4e3ef87688b5b 0x1f723b4c7df0f89)) (q (w 0x1f7c05647778fbe 0x1b7e3ef86de815b 0x111a3b5c7af0ed5 0x1ebc37444478f5e) (w 0x1d9e3f787668dd3 0x1c9a398c7590e61 0x1fc404647278eb2 0x1b663f986d8811b))) (q (q (w 0x1ada3acc7f30f99 0x1fcc54246b78fe6 0x1bb63f686ec8ef7 0x123a38cc7ed0e31) (w 0x1fb4325448f8fda 0x1e063e987808c97 0x2a35ec7d30d79 0x1e8c20e400b8f46)) (q (w 0x1b763a586dc883b 0x1b12379c74b0de5 0x108400f46c58e96 0xf9e1f3801e8843) (w 0x7a215c42b003d 0x247400f474b9052 0x1e1e48c801e8f0b 0x7a3cac89b003d)))) (q (q (q (w 0x24a400f47979272 0x1ebe496801e8f47 0x7a3e2c8d3003d 0x217400f47cb9202) (w 0x1f4e49a801e8f9b 0x7a3eec925003d 0x6c218401f9262 0x4e00984308037)) (q (w 0x101200ec01d0861 0xf7c203440587be 0x101622e8404880f 0x1e12203c45d080d) (w 0x119420444319062 0x1e161658bc88813 0x1d2a1f3c05107cd 0x20b43c3474b8082))) (q (q (w 0x1e5640c87948f0f 0x1e8a3cbc84d0f2d 0x21043d747a3907a 0x1f7e41a89208f5f) (w 0x1f2a3e2c8210f89 0x204c3e647cb904e 0x1f4e42487d28f9b 0x7a3eec8390fb9)) (q (w 0x199c552401f908a 0x1fa61b98a8c8fcf 0x175c00e80130439 0x8523f5c2a10536) (w 0x1aec38a87730b96 0x6c3ef421596b2 0x9dc13c80130e2b 0x82c44347ed929e))))) (q (q (q (q (w 0x13641b547ef90e6 0x2540a583688fe3 0x170445547f3948e 0x15443b84805914e) (w 0x1de435f86e30d8a 0xc0c3f946e38a1a 0x2fa40cc36f05e6 0xe9c1b2482980d2)) (q (w 0x52c1d283689063 0xc5418b86ba909b 0xa54149803e90bb 0x226e1d3836c852b) (w 0xf42469cb9d0035 0xcd2480c2fd06a6 0xd241e88b1b0212 0x2e8248cc39106de))) (q (q (w 0x1e9248ec2ff05e2 0xdcc4f049218d8e 0xb5c2dc8a12924b 0xdcc03f829a9253) (w 0x227c44c89b6925b 0x24d610382509263 0x101a49ccacd0251 0x1862373c45d0dce)) (q (w 0x9a44db4a8585ba 0x1c5600e8714951b 0x23aa552c3e70965 0x1a0a475c01d0036) (w 0xb641de4bc993ea 0x105c24d85389797 0x17c2ca847515ba 0x9c25e6c1b7097a)))) (q (q (q (w 0x9c62d5800b0e56 0xc822d5c7130df5 0x4c3e2472b81d2 0x127a5e7c01d0036) (w 0x130c5df4bd1891a 0x17c2ca8250977f 0x1640da812897a7 0x14342878a1297ab)) (q (w 0x23ae00988ea97af 0x2f662c983ef15cd 0x1a0a5edc7670fb5 0x217a5eec6490bd2) (w 0x11b45eb4bdf88ea 0x27c45ee4be188ee 0x19b41c189f1877a 0x1384274877897c7))) (q (q (w 0x2f9e1f7856097cb 0xb742e284751465 0x37c07889a89467 0x15f419684b297d3) (w 0x1be41a28bcc865b 0x1d543d687510ece 0x2fae3368bdc979b 0x127a5f6c2c70471)) (q (w 0x2fbe25e80e309da 0xf0a5f8ca310c21 0xd1417381b7179a 0x6dc0d48884979b) (w 0x2fd607f812497e7 0x2f3a5fbc2070abd 0x26ac5704bcf91b2 0x26bc2b04bf98dee)))))))) (q (q (q (q (q (q (q (w 0x2ff6517876497f7 0x38c2768bf91601 0x2fe636287829603 0x2ffe23f86b50ef9) (w 0x30062a685870abd 0x300e1c283870d81 0xefa602c20314c1 0x298c4e64c07944a)) (q (w 0x302e39182509813 0x303602280430249 0x301a5c7c203171d 0x2b72603c9cd0706) (w 0x2f624f7cabd13de 0x3fc19d4c0f897e 0x12ac19b4c118442 0xf541cd8b1a9827))) (q (q (w 0x48a60ac34b07b6 0x191456b4c178346 0x1eec39f89cf0646 0x1c5260cc5610f7a) (w 0x289418f47158026 0x30764ff86109837 0x1a12392c7ad0e49 0x16dc3084c1f8716)) (q (w 0x138424f4c218bce 0x153c2af4c238916 0x19243404c258b6e 0x30a62858c278bd2) (w 0x25ea615c7190451 0x82c6074c2d8986 0xe0c5f54c0f81d2 0x7400d8794985f)))) (q (q (q (w 0x3a46034c318026 0x30c64508c30980f 0x19b41c485ed0d05 0x15445c187709867) (w 0x143c60f4c3583f6 0xf8c3b84c1f8cda 0x117c3404c3787c2 0x1c340df4c3988c2)) (q (w 0x5e40bd8684837f 0x128421e83fa9877 0x1d6c35b848d093e 0x40a61ec08d0dc2) (w 0x3a44e646eb8dd6 0x122c266849e987f 0x6840c181229883 0xb4c1bf83bc9887))) (q (q (w 0x6841c083be988b 0xf841ee84a0988f 0x312e35b87169893 0x13ee35f879b09f5) (w 0x1e6e24f843d0941 0x313623884e90a61 0x313e22d845f0a6d 0x314621b84350949)) (q (w 0x314e22d84610c2d 0x31560228043024d 0x2f2a62bc4e10a65 0x1e6c27d4c598706) (w 0x14e227dcc41093e 0x6cc09441af835e 0x1aec601479b80b2 0x2d061be8b409883))))) (q (q (q (q (w 0xc5418b82091881 0x316e0fd855e9883 0xcd262ec85d0ee5 0x8842b64c5f81fe) (w 0x93407f8b2c98c3 0xb6e16d8250965b 0xef238ac94f0e29 0x31961c18c6385ce)) (q (w 0x1a12633c1b7077d 0x6c3e94c698a16 0x31ae4b1801d0026 0x31b630885e30b65) (w 0x1282583cb0708f9 0x1b142468c6f81b2 0x170c2db855b0ef2 0x3046608824e98e3))) (q (q (w 0x93a639c08508ad 0x1b0263ac25103ce 0x1541024c778366 0x17962f2856a840b) (w 0x2554493883b1425 0x30346248a1298f3 0x316e2a88c5a98f7 0x31f61f083dd0939)) (q (w 0x31fe22d845f0a61 0x320627985c70cdd 0x13e2641c39d0669 0x2eb458d47758eea) (w 0x179c3414c8587a2 0x32260d983c4990f 0x248c5094c8b85ca 0x24bc5094c8d906e)))) (q (q (q (w 0x122c24e4c8f9086 0x174c20e87ce9923 0x174e0818126883b 0x1f3e37081f90d6d) (w 0x2b9a649c2e51425 0x28bc4d583f7041a 0x68415c8a12992b 0xef4331866509e6)) (q (w 0x322c3388679078a 0x326611a857a992f 0x326e16983850779 0x284c0d08387077d) (w 0x154435d4c9d9936 0x8841994c9f8ee6 0x328e114824c9943 0xd7a652c2af0be5))) (q (q (w 0x199c4f4417582ea 0xadc1578248994f 0xe040ba83be856f 0x5dc0c1853282eb) (w 0x32ae2a78bf69953 0x184264ecc8b1939 0x278264bc2e7192e 0x254464649e18606)) (q (w 0x1fec3c6849c991b 0x9f6161827c995b 0x32be3fd878d0949 0x19ca658c5e30c4d) (w 0x199c0db82e7141a 0x272627589c89967 0x30fa65ac4bd1661 0x2dec1ea4cb78686)))))) (q (q (q (q (q (w 0x1d9c3fd4cb98696 0x13ac23a866f082e 0xd142758cb29977 0x11ec23885ea9967) (w 0x28522f5c6190c22 0x32f625f84750356 0x66e09f819b02b1 0x12f423d81b51429)) (q (w 0x329c5038cbc997f 0x27ce17389f2997b 0x19ba660c7130f1d 0x330e25e84eb195e) (w 0x331643b83751161 0x331e46083751109 0x2c7a50dca1b0a61 0x2aaa664c5c905ba))) (q (q (w 0x19ca555c69f0986 0x332e24584e5195a 0xd1407181a915b9 0x1574320849c95bb) (w 0x333e1f78593199b 0x2fda668cafb0249 0x274c52c4cd38b9a 0x329a65bccb719ab)) (q (w 0x335e07184f5195e 0x1b1266cc34b0669 0x2e0c3bc8c35041a 0x16ec3228637091a) (w 0x333c665849d0b96 0x1fd41f7859315c2 0x19cc3fd87b70f1a 0x284a5c1c4bb09d6)))) (q (q (q (w 0x12ec2528c2307d6 0x333e4e9831e986b 0x17041058cdb8ce2 0x337e500860e99bb) (w 0x1ff43384ce18ce2 0x334c2e68ce3935e 0x339e37c87aa99cb 0x1ddc3a787fb192d)) (q (w 0x2af439d89a1134a 0x325e1a285c10416 0x33a65538a010c21 0x33ae34089ff0c1d) (w 0x32aa506ca0d0cf1 0x8dc5594cab8b7a 0xd245bd8333066a 0x33b61a188e49567))) (q (q (w 0x260c4bd8b011291 0x11d45028ae099df 0x2634678c949140b 0x260c67788ad0b3a) (w 0x13b40d584bd01c6 0x38c6784cef92f6 0x33c627681ab097a 0x22b2679c98312f6)) (q (w 0x33cc4c6859d19da 0x82c60c4cef99de 0x38c67688e51833 0x260c2a683ef097e) (w 0x16744c488ad1292 0x2af2679c5810b2e 0x88456f4cf59362 0x1dc36c86e099ef))))) (q (q (q (q (w 0x33e60ac815b02fa 0xc8a67dc5670b3d 0x3064321864114ca 0x239460cc3430416) (w 0x16044a484bf07de 0x8243e74cfd81c6 0x33f667e89828f9f 0x33fe4d089ab0d11)) (q (w 0x34062f48b751321 0x12ba681c4c316e9 0x2eac1ec4d058986 0x48c67f86f69757) (w 0x12fc07181a90682 0x1a2c33688fa9a0f 0x884199837d0722 0x19243e088070ada))) (q (q (w 0x8041098c709a13 0x1294573855d099e 0x34244d58a2f0942 0xd3c4728d071226) (w 0x341428584b301fe 0x130c6808d031322 0x260c25f854d07de 0x166c4a489890812)) (q (w 0x33cc4c68cfd115a 0x24cc42380e319de 0x33be2c0884912c2 0xd9a17cc30d05f1) (w 0x1c0c3e94cf3829a 0x84c1914cfd99e6 0xf1401389389a03 0x159249cc0e514c2)))) (q (q (q (w 0xfbc2c98ae1148a 0x2f3c19f8c309a0f 0xb1c16486949a13 0x6dc1a08b429a17) (w 0x34360d283be9687 0xdb41b2837102a5 0x19d450086149a1f 0x2c0e58183c48ceb)) (q (w 0x34461a282e717a5 0x1cd2689c1ab0245 0x2bec0914d158ee2 0x306268bc1a9093e) (w 0x1b2c5784c1981d2 0x34661f788ec95e3 0x127268dcaf311d9 0x28943954d1d948a))) (q (q (w 0x348616e8bd29a3f 0x348e0e9830907b5 0x2dec0e18a3507a5 0x28d61aa8d231972) (w 0x3de07b800f01f9 0x127a07ec7bf0ad5 0x171430847bf9356 0x349651283209973)) (q (w 0x349e23a85950c2d 0x185a694c50b0d25 0x131c42b4d2b81fa 0x13842748be89a5b) (w 0x30061058c0097d3 0x27ba56dc0e115b5 0x19042b149ef81d2 0x34c641184089a5f))))))) (q (q (q (q (q (q (w 0x34ce47684bb11e1 0x97269ac66b0d01 0x185c0fb8053059e 0x1dac3bb8561082e) (w 0x201c406880b145e 0x34e63358a129a6f 0xfb45438a310ab9 0x34ee23a854d0b86)) (q (w 0x1d8a69ec3f310b9 0x34fe207856b137e 0x15f269cc6691a71 0x1b5c03a4d418956) (w 0x15aa6a2c08d1a87 0x319a6a3cbdd0c76 0x11d429b4d259a4a 0x352e11884089a93))) (q (q (w 0x2c6c1e94d4d866e 0x128c2ad86769a9f 0x1cfc3c487f5064a 0xcea6a8c7110ee2) (w 0x13ac33c4d53846a 0x23c26abc8f11aab 0x15726acc8ed097e 0x34cc4794d5b8c6a)) (q (w 0x357647486ad1a67 0x357e19a868f0961 0x194425c8d618216 0x14943588d5910ae) (w 0x358e3058d5d0766 0x2c325e2c5831789 0x2c362c186490bd2 0xccc16581090761)))) (q (q (q (w 0x9226b2c57b066e 0x1644173820b067e 0x35941108231112a 0x27e42018b0d11ee) (w 0x1fd440089bf0e4e 0x233447a85c1154e 0x23cc34f88fd0c9a 0x215c32884b91ac6)) (q (w 0x23ec6ae83b31ab2 0x23e43548d329ab3 0x281c2984d339ab2 0x29bc5534d598cde) (w 0x28543d687ba9abb 0x358e2e084750f16 0x23b251cca391a21 0x163c58f4d678f16))) (q (q (w 0x1efc3d44d698b82 0x330c08c8cba8f7f 0x4662e083ef0b1e 0x179c08b81a31869) (w 0x183c65f85390bda 0x1ffc3c687770f5a 0x198433787fb0ffa 0x105a08bc47509d6)) (q (w 0x11b45094cbb9982 0x1a3416583b0997f 0xefc5be81268d1b 0x2d725bec7570d9e) (w 0x28243394cc193ea 0xc9c5de83209413 0x17b42f38a129ad7 0x35be33186709adb))))) (q (q (q (q (w 0x35c616b89291426 0x23ea6b7c5b91add 0xe1c5094d738cf2 0xc9a6bbc3851aeb) (w 0x82c1244a6594ca 0x82c1934d798b22 0x159454c8ce29af7 0x215a6bec33f0416)) (q (w 0x8c45ab8ad71aca 0x1e2c2ae88f70c82 0x35961f7878d0f6e 0x2a9c479869f11f9) (w 0x22546b287fb1aae 0x23b42c783ef1afa 0x19343288d330b82 0xecc47a88cd11e2))) (q (q (w 0x35344fc4d3391f6 0x2b8407488570216 0x19cc3fd878d1046 0x23cc27588fd0cc2) (w 0x2334327865111da 0x23e4354869d11ea 0x353647d88f11a66 0x4d416381310761)) (q (w 0x42c19a8337026e 0x2af4193885701a6 0x353444a833f0416 0x198433988010e7e) (w 0x1a7447988fd09d6 0xecc69988f90d52 0x23c4327865111f6 0x2e02098c8f5119a)))) (q (q (q (w 0x3a443c8857039e 0x23b2163c0d301de 0x1e3447982c715c2 0x17042758d730ff6) (w 0x1aac35688f911e6 0x233447a813111d2 0x23ec328864f11e2 0xb1e2f18c608263)) (q (w 0x31861ce8a4b0666 0x17a43408d31175d 0x23dc32488fb0cc2 0x12fc60c4d3193ea) (w 0x10241f789f910ae 0x167444a882311da 0x4c447a865f0b02 0x34c43d98d669a67))) (q (q (w 0x23dc69988f90b82 0x23d432f858111f6 0x1fec5534d318262 0x346c6b2c7b71a9b) (w 0x23e444a85c10416 0x23ec69885970b36 0x346e09888f50cbe 0x23b41ec81991ac5)) (q (w 0x12f447c859f04b2 0x15d442b88f71a66 0xcd419988f30216 0x23f41ce8a4b14fe) (w 0x160447d88e91a36 0x346e09888f50cbe 0x2a9c4798b7511f9 0x1e2c3db87fb1aae)))))) (q (q (q (q (q (w 0x160441188ed0812 0x23d42e088f70cbe 0x34cc47c88fb0262 0x17041f78d7c9a63) (w 0x166c47c889511da 0x23d468d8d310b2e 0x4c447d865f0b02 0x26bc60788ec9a37)) (q (w 0x2af439e873b139e 0xcf447a8c0f8416 0xd4442b834f112a 0x164464b4d1b9a36) (w 0x1a5c2548334992f 0x2b02699c39d1a63 0x2b061ce86970a76 0x303a6abc4c311e5))) (q (q (w 0x167444a88f50686 0x358e1f78c18981f 0x12946abc4eb1aad 0x18ba6b3c4b911f6) (w 0x2540f082c90a7e 0xccc1e9818706ea 0xd2c5bd8cd907b2 0xd0c6bd453f860a)) (q (w 0x99440088950e7e 0x13ac2da82990cf2 0x2cc05d88f30c62 0x3a41ec83d303be) (w 0x34646614895860a 0x2ec47986310b6a 0x35ce47d866103be 0x1fec3c68d191acd)))) (q (q (q (w 0x21e427a86731a33 0x19846b98c1506ea 0x14fc44a839d11fa 0x23ec4778823060a) (w 0x3a40898d1b0262 0x14fe1a588f5181e 0x23ca44ac0e91a31 0x2a9c27588fd1582)) (q (w 0x22cc2e688950cf2 0x208c1a588f50a7e 0x346c09888fb11de 0x1cac31e8b4e8263) (w 0x14fe0748a8f0ce6 0x1fec39f878d1651 0x14fe074853f1002 0x4c447483411aae))) (q (q (w 0x34b468d84b911f6 0x18ec33741319a36 0x1e344d787fb0aba 0x170427589950f1e) (w 0x2aba411c3ef0b1e 0x18f466148958b36 0x215c47980e91046 0x12e41f784c70986)) (q (w 0x4c447c85c11a36 0x19e2098c8ed11f6 0x4c447a4823963a 0x70c5bd8d4e8263) (w 0x61c19a485783a6 0x4c609888f09167 0x23a62e0820b1559 0xc82476cbb5063d))))) (q (q (q (q (w 0x1adc47cc85d01ae 0x217247ec6e10d82 0x2bd418f899581ca 0x6a45878af4955b) (w 0x2bd258ec34101c2 0x208a5a2c341168a 0x15d41994b4f85ba 0x23325dac39d1496)) (q (w 0x6e41e241318262 0x28045434c0f85ca 0x2e0a68cc6610cde 0x164c10583ef1532) (w 0x110c27187729a37 0x19ca696c6730ce2 0x2ff42074d4f8cca 0x2f742f48c1c9aaf))) (q (q (w 0x18645ed84169acf 0x35ce2728a1297b7 0x26a260ecc1d0d05 0x14ca6bdc5bb03f6) (w 0x14ca50cc6851432 0x6dc6bfc4bd09d6 0x360e24486309b03 0x361627184ef0ef5)) (q (w 0x361e1aa86ad0cbd 0x24a617585c71251 0x26ac2758a551969 0x160c6b34a559386) (w 0xf5430186969b13 0xbdc1aa86a114da 0x1e8428946038612 0x36362cd84089b17)))) (q (q (q (w 0x19c26c7c1b70789 0x98a6c8c6630b7e 0x2e1424e4d93859e 0x36564e189ab170b) (w 0x17ec34981970d29 0x146435186929b2f 0x28c05286188d47 0x366e0e180949b33)) (q (w 0x366a6cec30115a5 0x82c2b24d9b83a6 0x368610086ba9b3f 0x368e18f86430ac1) (w 0x15b26d2c0db0641 0x1b026d3c2af0556 0x14e429980ab030a 0x139c6a74da9855a))) (q (q (w 0x296a6d5c7731a9f 0x153c64f4dad966a 0x31c424584a0993f 0x19042ae4c718ab6) (w 0x16ec3384daf8942 0x35c1914db18cc6 0xf4a6d9c20b062e 0x36de3528db5873a)) (q (w 0x4a26dccb2f0cdd 0xef26ddc05f0982 0x19da6dec2e7067e 0x26844e1831f0c7e) (w 0x8c42cd857a9b7f 0x370e1a083be9b83 0x244c5a4c6611691 0x1d440d58dc3122a))))))))) (q (q (q (q (q (q (q (q (w 0x48437b86f91386 0x1f9a6e2c1ab01c2 0x23744bc80e10b8a 0x219c460897b12ea) (w 0x3bc07088649b8f 0x3a42e487e69b93 0x21dc4458875111a 0x252243ac84f1106)) (q (w 0x25c44c18dcb95d6 0x26944e787fb1696 0x37366e483250e7a 0x215446a8cbd11c5) (w 0x373265ec8db11ca 0x21d46e38cbd0626 0x98c2d880af0542 0x1aac1e383c90c0a))) (q (q (w 0x2d5c3c2868d0d5a 0x14419b8193012a 0x15ec165857f155e 0xd6c11883330b36) (w 0xdac06781528f0b 0x2d12067c42f0b62 0x21d6433890b0352 0x217c4348a9310dd)) (q (w 0x12f44844cbd90ca 0x32f40d58dc5168a 0x330a43acdc910ea 0x17341f780e30cc2) (w 0x236c42a88d511ca 0x237447388b111be 0x19844e4487590ea 0x223c4468341168b)))) (q (q (q (w 0x2214441887710f6 0x98c0298875109e 0x33c30286a90c42 0xf9a067c0ff06f6) (w 0x97c1318035021e 0xe4406782ff045a 0x2d5c1be87850262 0x64c04a8c130cbe)) (q (w 0xb2c2bf8051066e 0x8c455783330af6 0x2d413040cf8b36 0x42c067426184be) (w 0x64c04a826103ee 0xcdc19980510596 0x8c42bf8aaf0af6 0x6410e40cf8b36))) (q (q (w 0x164c6b1421d801e 0x1e164ba837b897e 0x2f0243ac4bf0a7d 0x1cf44d289cf0ff6) (w 0x227419f8902955f 0xcfc1a18858997b 0x225c1a088509ac7 0x13ac3394d639ac6)) (q (w 0x1fd41da8bc89b8b 0x19242f48aa719d2 0x356c3424bc98cc2 0x1fd43fd89f50f6e) (w 0x22ac402858f154e 0x22bc45286610d52 0xdf4285868f0976 0x12c445688a307de))))) (q (q (q (q (w 0x1a3e25c88a7066a 0x356e09a80330271 0x358c085868f1979 0x1c409c468f867a) (w 0x373611a83369b8f 0x1ab445284bb1145 0x36ea347c68f113a 0x26da6e7c1b7068a)) (q (w 0xee41ae81e90552 0x12ec43342a98372 0x217c2048b7510ca 0xf7425149b78972) (w 0x43419a4b7587c2 0x15342c1856c9ba3 0x37563fa89bf1ba7 0x16bc3044dd78bd2))) (q (q (w 0x18c431782c91bb3 0x37760c586969bb7 0x377e04a8a6d07b2 0x378623484670d25) (w 0x1f2a6e8cdd10129 0x241a6f1c7c50682 0x37426f2c8d90682 0x19246eb4dd196f6)) (q (w 0x244a6f3c66f1baf 0x25ba6f4c8e50682 0x25e26f5c9090d56 0x263a6f6c90b0d56) (w 0x239a6f7c6a10d56 0xd044714b119622 0x2f126f9c9111be3 0x19846f34df58c92)))) (q (q (q (w 0x2dcc1924de78b82 0x1efe3df853296e7 0x37de2a685830abd 0x37da6fcc50f0d09) (w 0x1fec33c4dfb8b82 0x1a526fec4eb0f6e 0x38061cf8dff8bfe 0xccc1ec822f1b35)) (q (w 0x17044344e03873a 0x381e1c883d29c0b 0x98a704c3411211 0x366a025c04b009e) (w 0xc92705c3d1059a 0x1ab44884e0d955e 0x1a744884e0f8d52 0x2632708cdef122a))) (q (q (w 0x2d82709c9130d56 0x19147064aaf955e 0xdc46cd83d09c1b 0x17046b28dfa9c2b) (w 0x273c3fd8db89c2f 0x37ec3dd87b71c33 0xb844624e1b8b82 0x1e4424f4e1d921e)) (q (w 0x33a23c8c0e309ea 0x17046c44e1f8b82 0x13b43df4d898cc2 0x283c19a47bf8362) (w 0xc3417c8a0f96de 0x19e452b8b30861b 0x304a598c4eb063a 0x19846e24e218462)))))) (q (q (q (q (q (w 0xe142f886829c47 0x28043374e258c92 0x28062e084eb0c22 0x389e46f83411219) (w 0x26fc714c2211ba5 0x18441be87d70666 0x17a42e085831b12 0x63410f4e2b8c92)) (q (w 0x8bc70a8309012a 0xe441b883350666 0xcdc0c9868c9c2b 0x1a36118857b0666) (w 0x38b64708341121d 0x2a9a704ce0911b5 0x38345924e2f8b92 0x242a718c0e91c1b))) (q (q (w 0x992719c8dd0682 0x38d617f80690432 0x38de12f803504c5 0x38e62e08ce31bf5) (w 0x38ee481834111a9 0x160c6fecdfd0f15 0x37c47084e3d8b82 0x389c7168e3b1c7a)) (q (w 0x38cc6f48b571c12 0x1a74350867b067a 0xeb41994df18d3e 0x281c33c4e3d845e) (w 0x281e0d584f10a72 0x365650a8d950f51 0x38fe026804f066d 0x5400680171bc5)))) (q (q (q (w 0x37c63268df09c83 0xeec3ff87ad1429 0x390e27588230cf2 0x2db64d589c316d9) (w 0x3916411858f10d1 0x39143d683bb1429 0x11d470286790ffe 0x1a8442c869d10da)) (q (w 0x2194275885f0976 0x1a7c6f8886710de 0x11d425d8e429be3 0x391628585349c87) (w 0x3522723c6031b69 0x183c1dd85e31a52 0x1edc3d687db0c32 0x183a1ddc4750f76))) (q (q (w 0xe9c1e940fd81fa 0xf6c0cc8d949a53 0x170443188130c06 0x21626cac4eb10d2) (w 0x11d425d8d951c86 0x217c2c7886507de 0xcf46f888690b82 0x32bc33c4d9590de)) (q (w 0x2bca657c4f51b92 0x1edc252831d863a 0xfbc33c87fb0f1a 0x2aaa725c5c11c93) (w 0x266c7258e4d89be 0x218c4098caf109e 0x170442f886507de 0x21bc6ca886710d2))))) (q (q (q (q (w 0x32be19e8e3d10aa 0x12e432f859b136d 0x37c419e8caf1026 0x32be3198670936f) (w 0x1edc4df87fb0ada 0x16142a6878b0f66 0x178c2da822110d6 0x18bc3188263132e)) (q (w 0x36562ce80bb0166 0x36540c481870129 0x365643488631026 0x1a5a507ca0f0129) (w 0x393e32f8e4b8952 0x3bc26f816d109d 0xd7c5b08677027a 0x1edc3a0873f0ff6))) (q (q (w 0x16d42b087b30f7a 0x21ac31885850a9a 0x22540fb80af016e 0x97c13186670626) (w 0xe9c19781311826 0x21a41f78e4f06fa 0x21541868d950cbe 0x218c2ce8e3d141e)) (q (w 0x1a4425b4e519026 0x394e05b862f0d23 0x213c3e6807b02cd 0x4f406980ef01a2) (w 0x1d0439f835f16c2 0x7dc2b087b30f7a 0x199c1898e5304ca 0x102409885850a9a)))) (q (q (q (w 0x8ac1be83a710d6 0x394419b83350462 0x38f41868d95141e 0x204c4db886d0b3a) (w 0xfbc42a886f10c6 0x37c4434885f10ca 0x1a44314407b867a 0xddc72982650532)) (q (w 0x8c41ce83a70812 0x283c1868337066a 0x204c4318e3d0b3a 0x98c14c89bc8d23) (w 0xe9c197837704be 0x283c3488e4f073a 0x218c409859d061a 0x38e443543779c7a))) (q (q (w 0x984333889503ee 0xe9c19781311826 0x38f4507865f10d2 0x197c725881310c6) (w 0x390c68188668d23 0x1fec6578c6110b2 0x1e2c3d987b7137e 0x166c43584090a9a)) (q (w 0x163c43288130d22 0xddc43685c110be 0xcf46f8886900f6 0x199c671469190de) (w 0xe9c43581310f16 0x1a4419b83350462 0xddc436858f0b82 0xcf46f8886910be))))))) (q (q (q (q (q (q (w 0x1ee03d886f10ca 0x1a4a1bbc3710261 0x2d542fd8691894e 0x1edc18e8dae936f) (w 0xc762c783ef0f1a 0x1024630c5730d25 0x340c28c865f00a2 0x2aaa6caccc70986)) (q (w 0x390443d8e3d1336 0x378403d833d1216 0x8441924aab9be2 0x180a6cacd951c97) (w 0x392c6da82fd103a 0x13ac27a8aab1b2a 0x273c18d84a509be 0xcf43de87bb0e7e))) (q (q (w 0x3a41a08df11bc2 0x2b0c2ae431b80f6 0x170418e87fb0636 0xfbc03d84bf0b1e) (w 0x1e2c06788e08c07 0x13d4252878f135e 0x12fc1f7815701c6 0x1e343db8ccc903b)) (q (w 0x2efa555c6770ff6 0x4c43338aab09be 0x207443b81d706e2 0xfbc2c7833d11ba) (w 0x21da40ec5c1097e 0x464503866706ee 0x12fc2e0881d08ea 0x4c41d38a7e86ef)))) (q (q (q (w 0x163c72188dd0cce 0x20761bb88cf0b82 0x266c40e8e4d1555 0x20841f784bf1bc2) (w 0x390c46e833d1c7a 0xddc46785c10b1e 0x1e4431e8aaa86ef 0x37c41bb887709ea)) (q (w 0x1ec25f858f0b82 0x23721bbc60307de 0x4c41dd83a714fe 0x170431d86670aba) (w 0x363432f43bb8b1e 0x46446e84c31a06 0x37c419e88cf0776 0x20841f7807b097e))) (q (q (w 0x20841bb8e470c06 0x37c46f0833d0c06 0x130423a8a0686ef 0x380c4b488830777) (w 0x65451183091756 0x38f41ce8697066a 0xcf41bb88351c12 0x17046f88de100f6)) (q (w 0x282431e879086ef 0x250443f84eb097a 0xf645d58e030332 0x142c0ca80950612) (w 0x38f41ce8697066a 0xddc4168e3b127e 0x378403d833d0b82 0x95401f43779be2))))) (q (q (q (q (w 0x12a4087865f085a 0xf9405880b301ee 0xc2421283d91c06 0x65411880950a46) (w 0x1a5c56a83350666 0x389c71e839d1496 0x378403d833d107a 0x13b450240f79be2)) (q (w 0x380c0cc897b111a 0x25418483d91756 0xe7434b8335032a 0x25c407484bf1c7a) (w 0x23944248de91292 0xcf46f080f706ee 0x3de305807b1be2 0x1a9a12ac29f06f1))) (q (q (w 0x119c29d851d16d6 0x37da1bbc39d0d2e 0xf962e282111616 0xf6c1e9839f1b35) (w 0x14ee1d38694885b 0x2742301c9c10ad5 0xcf46f88df30b3a 0x2b02353c0f700f6)) (q (w 0xc2c32f804b1bc2 0x197a3c8c33d0b3a 0xccc5d5837704b2 0x21144af839d1c7a) (w 0x3dc6f8833d0f22 0xa7c46342598d4e 0xf645b481f70162 0x16142a6878b0ac2)))) (q (q (q (w 0x16c42d7831b0612 0x148c1f78095130e 0x1a5c4b781950462 0x38f419a83331496) (w 0x2604471839d0982 0x25e4422895f128e 0x37c412c80f700f6 0x12a466c431b867a)) (q (w 0x197c1bbc39d0d2e 0x37c418d859d0d4f 0x1fec5c2431b867a 0x15743dd87b7139e) (w 0x96471984eb0972 0x38ec2c28e0907de 0x197c4db8e2d0a9a 0x1ec18d8e270b3a))) (q (q (w 0x12723c8c33d1be2 0x26fc4e7856d0c6e 0x8842b087b30f76 0x2dc132826303ee) (w 0x16d431486310bc6 0xfbc2c2854d0f22 0xc347048e2d09d6 0x12e44db8e3d141e)) (q (w 0x379471d8e411c66 0x389c12c859d0cbe 0xcf46f8807b0636 0x3dc03d831b1be6) (w 0x96407b898c84b3 0x197c1bb8de881ef 0x1ec12c80f70b3a 0x177a03dc33d1be2)))))) (q (q (q (q (q (w 0xf6c30486290532 0x120c05d842f04ca 0x2dec6ed83ff016e 0x336419b88950736) (w 0x197c25484a71486 0xc2c02586ab147a 0x352c25b40f78b3a 0x37643174259866e)) (q (w 0x15f405b8631061b 0xe645bd832f04c6 0xc6e185804b147a 0x376c11780bb0129) (w 0x44444a83d90666 0x3dc12c84ab0636 0x12c3558a3d0cbe 0x197c261859d0616))) (q (q (w 0x1222025c59d0d56 0x18a4317844d0176 0xcf403d804a81ef 0x96633086808097) (w 0xfbc27585851555 0x38b4704831b8cc2 0x37a471d8e271c66 0xc6c43543779622)) (q (w 0x2194437886910ce 0x16d41bb885f10e2 0x197c03d84b90096 0x1a0a18dc59d067a) (w 0x1ea44038539076e 0xfbc275864916da 0x219c43588590cc2 0x21c4432886f10d2)))) (q (q (q (w 0x46c29c479190be 0x2db43b287a9082e 0x38241f784eb0b0a 0x38ec7138e331c5a) (w 0x11ac3c8811b9bd2 0xc6c31486310bc6 0x197c25c804b00f6 0x197c261859d067a)) (q (w 0x225218dc59d067a 0x197c18d87919c42 0x218a18dc59d067a 0x65c25b481d9bca) (w 0x102417c8111175a 0x20d67208812905b 0x211619b81930665 0x1e4440e88351059))) (q (q (w 0x167419e865f0096 0x17bc435431b8636 0x27066d88d2c905b 0x219c33984eb10c9) (w 0x1ec43886610d52 0x14e2502c31b10de 0x15ea507c4770372 0xfbc4344ac18462)) (q (w 0x21aa561c637093a 0x1a041be8649160a 0x12ec4324b0b8d0e 0x1924560886a96d7) (w 0x28241db8b858d0a 0x138c2868b0b0bc6 0x216403d88710cc2 0x1fd44fa886f0096))))) (q (q (q (q (w 0x1aa44338b6b140a 0xcf42ce885f0636 0x2c2c2f18b849757 0x284c118882c970b) (w 0x14dc27784770666 0xe1c1db83850a66 0x21845858b8506fa 0x12c42c885b1022)) (q (w 0x1ec438886f0cc2 0x1ffc3d687f513ea 0x1aa44338b6b140a 0xcf42ce885f0636) (w 0x15345f344779756 0x7dc434882d8b0a 0x1f34034886504ca 0x43c17c809510d6))) (q (q (w 0xcd45d68231045e 0x16741be8ad50666 0x2c2e42f88631026 0x13ac5078cbf0a71) (w 0x389434188650bde 0x2044430886b0c92 0x2e16330885f10b6 0x2b0e5b584eb1585)) (q (w 0x1842088569082d 0x30d436883eb01e2 0x17bc297808d1426 0x2b044358b851c4a) (w 0x2044430823b0bc6 0x283c287866110b6 0x217c5b5886509d6 0x184561868280c3)))) (q (q (q (w 0x2eac23b8b0b10ca 0x1d9c3c687b70f5a 0x1fd43fd87ff13ea 0x219c3308855140a) (w 0x217c438885910de 0x12c2ce807b067a 0x2c92030c31b0d52 0x32b452d441181d2)) (q (w 0x85c71388b107de 0xd44dd84bf0f8a 0xcf4118899704be 0x12fc31b84110b3a) (w 0x19243108e2d0cc2 0x11de08784b68823 0x19242088ac11c59 0xc6c025859d0d06))) (q (q (w 0x38b2208c0610cc2 0x46a297c0610096 0x23fc412811b97c2 0x207c08d4569897e) (w 0x1aa42b4834111a2 0x17c42f78685097e 0xc6c025852f0c92 0x2b0423080610cc2)) (q (w 0x167427584110bc6 0x10464e186728237 0x1984275811b100e 0xc6c354804b1c66) (w 0x1840258e3b00c2 0x22c42e683768237 0x9940fb8e311c4e 0xbe404a80691c6a)))))))) (q (q (q (q (q (q (q (w 0xccc5d68231045e 0x38ec260837d067a 0x378a1bbce3309d6 0x20d419a8377021e) (w 0x46c1be8ad5103a 0x1aa4025807b0cc2 0xcf42ce80610636 0x184025807b1622)) (q (w 0x3824030804b1bd2 0x2faa025c0610096 0x38c574406194de 0x130433081188237) (w 0xf5417b8d9a8233 0x1da4714431b87a6 0xdde2a6880b1a6e 0x2f7440389c31c45))) (q (q (w 0x1234625452f8cc2 0x79c1098b31044e 0x379c70d8a010556 0x13ac33085830b82) (w 0x1a413245698bd2 0xdf431b86828be3 0x2b04199849f0bc6 0x166c11889f50f1a)) (q (w 0x19bc4a287f50ff6 0x3a427585c10ad2 0x198449f8943097a 0x245c415823b067a) (w 0x8442e28df68ad3 0x23542b489488da3 0x22741a188d48ad3 0x12722b4c5691017)))) (q (q (q (w 0x46446d48359976 0x15a46768a0591be 0x28142b44a0f8686 0xe8c1994a0591ca) (w 0x2eb404a4a6f845e 0x1bc51d4ac396f6 0x1704670406f8122 0x2a1a574c5e90cc2)) (q (w 0x2c2e2e286d11462 0x97a598c1191311 0x8bc17b806f006a 0x1624574406f9476) (w 0x11d44b6896b16d7 0x194c71a8ac2970b 0x255c23b84af0f46 0x346428585c91186))) (q (q (w 0x19242f485891436 0x2e1408c84eb12fe 0x8bc23a84c1067a 0x15a402784090456) (w 0x389a329c6610462 0x11d43298e2d16d6 0x31c2329c2310ad2 0x117402b8b6b8402)) (q (w 0x34fc20b8ae70092 0x163c07483ef1892 0x2a1c4b880578a9a 0x26ac517876b0fae) (w 0x374c3e087c7137e 0x11d426086490bd2 0x8c44c44ae78b1e 0x2b9c5024bab8ca6))))) (q (q (q (q (w 0x2eac32985690442 0x1a0a329c6531306 0x27d42b6863b15be 0x194c19e8789137e) (w 0x15a42c485e90c92 0x2eae65a898295bf 0x6645dfca151305 0xdf4257865907b2)) (q (w 0x202434086830a16 0x15b43e387c30f5a 0x3a45d5863d0c82 0x24342f4864912d6) (w 0x2b9a3e3c5670812 0x2b9e2c4847515d2 0x2dec04a81110671 0x24343e3830905ee))) (q (q (w 0x130419e8ae712ae 0x1f1e2c4834108ea 0x4c43e1880917d5 0xce45348dd306fa) (w 0x19240268827107a 0xbf471b47c38bd2 0x172456a88c30f46 0x260c297811706fa)) (q (w 0x255448689bb12d6 0x2b9c3e389271076 0xd04260833d0f86 0x194c5028adf0b12) (w 0x3fc09047c38ad2 0x1d9c02b831c8f8f 0x1f643ed89ab145e 0x105c59c856080af)))) (q (q (q (w 0x260a404c54d07de 0x1ccc17688278b92 0x2efc0d181b5011a 0xb3c155880912aa) (w 0x1ddc3d58a870c2e 0x1e3c3c68713135e 0x16242f484750982 0x79c55741a3808e)) (q (w 0x143c3a286c5071a 0xad43bd877907e2 0x16e42e384a51436 0x11d4275852f022e) (w 0x16242f486490682 0x3a46248c23008e 0x18f424689830982 0x45e07489551756))) (q (q (w 0x40c20b85ab0241 0x143c29586f300b6 0xaac3408be517ae 0x18f4246845d0b6e) (w 0x128469f8a870c2e 0xfbc02b8ae106ee 0x312408b854d1a76 0x130419e80e90346)) (q (w 0x17a4324834108ea 0x25c202bc0470b12 0x1f0c2b38057170a 0x194c5028a0f0ad2) (w 0x25b4598897e80af 0xf1c07c816a822f 0x10bc32f850115a2 0x2b0430284ab084a)))))) (q (q (q (q (q (w 0x166c1cc83911376 0x2541848e37019e 0x33c2bf857d1b36 0x44c1cc81170b36) (w 0x15a4292860b0cf6 0x211419b83331c7e 0x15e19e865300ae 0x389c6f481191211)) (q (w 0x28141a0856900ae 0x228c08c88ac80af 0x4662e0866e822f 0x283c02b8117114d) (w 0x8645dc40578ad2 0x68e1c88332822f 0x343a155c3ef0941 0x54a0c6c36d031a))) (q (q (w 0xd9c05f845702c2 0xd4148828b0526 0xa4603e800f007a 0xbb62a685850abd) (w 0x27ca184c5c11af9 0x13ac29f4377868a 0x1e5a255c4bd071b 0x14ae4b3801d0036)) (q (w 0x14be1f982130ac1 0x197a2b4c9d30cf1 0x48a329c59d0d52 0x9e41b546f3959a) (w 0x1f0e2ce865e8e8b 0x1dc43d948099c22 0x27ce391831e907b 0x345a502c3570cbd)))) (q (q (q (w 0x10142f24a0f89ea 0x8e2202c7610ef2 0x1b1420245e583e6 0x14aa202c48b091a) (w 0x1b02295c9670026 0xef41e2837f0372 0x102602884088ec3 0x37b2475c8ef11d5)) (q (w 0x1243734a879c1e 0x27861ba89e08dcf 0x3802067c34f019d 0x16143c546a58d4a) (w 0x45e17f81168f17 0x322a3cdc3450f35 0x19946654ac1868a 0x2b9e2ec8d9c95bf))) (q (q (w 0x1ba574c3af1165 0xd0c6d9406f868e 0x62671f81889663 0x1fca498c8171261) (w 0xd0460347f386e2 0x2e164ae8c8e9673 0x27ba5d5c37319f9 0x162c47449ef8686)) (q (w 0x2ee600a8dd091d3 0x2f5a5dfc3471c29 0xd0449c4bd788be 0x2f862308d6c9273) (w 0x28e242bc37510ad 0x16146fe4a398682 0x28ce2ca8a3297d7 0x36a2603c3411a49))))) (q (q (q (q (w 0x37846ef4c4b989e 0x13ee22f84fa98e3 0x32722f5cc530bd5 0x2dd461a4c8b868a) (w 0x30d66248c3c96eb 0x2eea61ec2eb1ae1 0x117c3714bbb9872 0x177421285e08dc7)) (q (w 0x17861a08c3e8bbb 0x28ca632c33f18c9 0x38c5074a33840e 0x323e1a38e02941f) (w 0x1b8a27dcc4909f5 0x1b409946e3986e 0x53c26e4c4986a6 0x13241ac865289bb))) (q (q (w 0x32ee1a788ac993b 0xdec65fc35110dd 0x175c2fb85b29997 0x332c65d4ccd84f2) (w 0x165c32f88e512e2 0x31aa665c9491306 0x1022676c5d90bae 0x2522665c4b31996)) (q (w 0x25c467ec98306f6 0xd3c65f8d17915a 0x25c265fc8e50cbe 0x42c4378d1986f6) (w 0x167445689491996 0x32fe4728cbf1306 0x2bca49ac5931269 0xdec4724af795ee)))) (q (q (q (w 0x1c340de4ccb9306 0x1c361a48334837b 0x349610481f90d75 0xccc0fa82c30761) (w 0x6dc6e14d37908a 0x200443287571a77 0x22fc5118a5b00da 0x85c422837d11b6)) (q (w 0x8d41a78ad5132e 0x37ac2fd89730bfa 0x3264310860b12e2 0x17f635489690b2e) (w 0xc7a6a5c07f0541 0x27d44d086830c72 0x236c6e1874d0e9e 0x19840fb8345036e))) (q (q (w 0x35b61be88a312e6 0x21946b8c351158d 0x17ec2f182351ada 0x25a42cb8c991bd6) (w 0x17f430589710d52 0x26544e04d6d92d6 0x26844e18af5063e 0x363602f8126932b)) (q (w 0x265437b893f0982 0xd4443288db036e 0x354c19980ff067a 0x19842fe88a31ada) (w 0x37ac354897112d2 0x182c48f894d1066 0x25cc11a81f712d6 0x17f62cb8c990bf6))))))) (q (q (q (q (q (q (w 0x19cc2e584e31425 0x32663308db1154e 0x2b4c6a9c4830521 0x9dc3f687df0bb2) (w 0x1fa46798365029e 0x5cc5d1837306ce 0x37244788ab91106 0x25344198af5135a)) (q (w 0xdf41a28113129e 0x354c3ef4d6d8416 0x53c49282770fda 0xd9c3f48cf306ca) (w 0xe0447883731746 0x138c4418a1302e6 0x19cc2da85cb09e2 0x26943fd8db10ce2))) (q (q (w 0xb644b788bf1ada 0x2b0416782d305ce 0x20cc4ca874f1b1e 0xd1448f894f129a) (w 0x1c525d1c20b06fa 0x9d451182791aa6 0x13c46e481589aa7 0x8746a987de9adb)) (q (w 0x17645694d5384ee 0xd9c0a787151aa6 0x220c1b98b9f06ca 0xdf40b9817d1ada) (w 0x172c277867882fb 0x25bc45f817d1426 0xb3c16982e705b2 0x1d443fd8d8f1582)))) (q (q (q (w 0x23c439e89a50e12 0x199c3318665063e 0x247c4a688330c7e 0xd1411d81b70226) (w 0x1cfc556417d8416 0x2b043608c991002 0x2e8c3a78385070e 0x20cc105817d132a)) (q (w 0x5f61a2891f129a 0x2e8e6338cc10e99 0x1b94660c6ef0205 0x354e0a783668dcb) (w 0x19da6b6c2750535 0x36563338b6113a6 0x2caa6cec5cd0422 0x270c6dc4da99356))) (q (q (w 0xfbc5554db39356 0x132432f4db58b9a 0x1640934db986ae 0x1a1415c86809ba3) (w 0x376e04182a49bb3 0x377e2e68207146d 0x36726f1c3131c95 0x83c42e4d9d89d6)) (q (w 0x37b620484b69bcb 0x28ca65bc4eb196d 0xe4c1b44a3387de 0x37de1cb83649be3) (w 0x14c2114c7170451 0x19ac28686810c1a 0xba416a8bd68c1b 0x37f606c8bd08e2f))))) (q (q (q (q (w 0x127a64ac0e71929 0x2dac1914e0181d2 0x29ea5b5c0e91a02 0x217253dc373029e) (w 0x10945084d0181d6 0x270c54783209423 0x10945b34e039342 0x2cf602e8b3c96cf)) (q (w 0x38564c2869d1301 0x386e433869f10e1 0x388648a869f1215 0x2f4a711c69f1195) (w 0x358c2c985c115f2 0x233c489890d112e 0x2be648888591206 0x251a714c5c10ac9))) (q (q (w 0x250a718c9810b26 0x38c671885910b2a 0x229c45585831151 0x161c2c889869c67) (w 0x25fc2c589809c6b 0x1faa719ce331c6a 0x2a6a3f5c2a10bb2 0x163c4534e35802e)) (q (w 0x224a71ec60b1c62 0x215447188d517a6 0x229417389789c83 0xef46df874e9c87) (w 0x238c17388929c8f 0x26143308bdc9c9b 0x1d3c4fa8a2f11d2 0x22a2727cdbd0e9a)))) (q (q (q (w 0x229c45588af1b12 0x22bc70b88a89ca3 0x394e45388ad1156 0xb9c5178dfb1219) (w 0x19845ee8d67100e 0x245472788e69acf 0x2e644714d679ace 0xbfc53c4b999156)) (q (w 0xef253cc01716c6 0x271e4c78661138e 0x16446de87b50e9d 0x37ee6158c028f6b) (w 0x3956124822103e9 0x251a72bc37b1281 0x35c472cc86d06f6 0x39761bd89029cb7))) (q (q (w 0x7bc6b84e5f90b2 0x25c44a4837b10de 0x85c45688e51306 0xdcc71a82770546) (w 0x181e41886068547 0x2c346138403175d 0x7d2586c9bf13ea 0x28bc6008989046a)) (q (w 0x82c19f8e550e3e 0x2634472859104ee 0x395648982cf1306 0x3954456884d14f1) (w 0xa8c2da8819052e 0xdcc00b82771c6a 0xdec6b8886e8547 0x22b44c189711292)))))) (q (q (q (q (q (w 0xa6c47281ef16c6 0x9dc1b98e350546 0x2d8e1a581a28547 0xa8472ac84d05e9) (w 0x29ec1b982a319da 0xa8e71a8277002e 0x9dc00b83731ca9 0x2bcc26f8a529cab)) (q (w 0x170420088d508ae 0x396c4714e6191b6 0xfbc57c4e6392de 0x1c0a57cc9091206) (w 0x399e3da8e6586fa 0xb3c10b8d7115f2 0x7dc1508e630b82 0x2bdc7204af984ee))) (q (q (w 0xccc19e835111aa 0x39a6167821703ee 0x743db87db18d9 0x4446a8e6115e6) (w 0xc4405e88db0b82 0x239c3308e69057a 0x17042c88af911b6 0x206472a88311cc6)) (q (w 0x7dc15182a1059e 0x29ec13b8e35042e 0x2152188c373002e 0x1ef43938d111ae2) (w 0x233c46d88d515e6 0x31b672f890895f3 0x2d8c57c8d711cce 0xc4457cc5b506e6)))) (q (q (q (w 0x2caa72ac2a303ee 0x20043fd873f0f1a 0x3a427584bd0cde 0xdcc1c887029cbf) (w 0x5c46b880f89cc3 0x4411a8e350032 0xfbc3664e6386e6 0x1b3645388a3113a)) (q (w 0x395448682e71c8d 0x7d40fb8e610546 0x25ba723c277046a 0x391e72389811cb6) (w 0x7dc7308d630d9a 0x1c0c1be84df0b6a 0x7d43f582a31ae2 0x38d41508e63046a))) (q (q (w 0x8b41b98a7b04ee 0x238c57c88928d9b 0x7d40fb822d11be 0x9dc1b982a1046a) (w 0x137c2da8e469cb7 0x396c381837d0542 0xa8c11a822d0fd6 0x38d41b98a7b04ee)) (q (w 0x228c07488509c8f 0x396c6b186cd1c8e 0xa8c7318d711cc2 0x38d411682350fd6) (w 0x1b361b98a7b04ee 0x22bc44e8d6515e5 0x391e45388a31156 0x398e43489ef1285))))) (q (q (q (q (w 0x391c7318af91cb1 0x7dc15085b51cb6 0x9dc418823503ea 0x25aa57cc22d06e6) (w 0x2be4484896f1cce 0x8b472d8d711c8e 0x8d40fa81f71062 0x9dc1b982a10b6a)) (q (w 0x38d43f586cd0332 0x398411682a314f6 0x391a366c27706e6 0x27f46de4af9900a) (w 0x35c443449fd8cc2 0x25ac48689431472 0xa8c57c83111302 0x7dc4188e61045a))) (q (q (w 0xbd411a81f5052e 0x9dc42680170d9a 0x3954449429786e6 0x8b414b88df11c6) (w 0x1b3417a823503ea 0xdcc13b884d002e 0x26bc3fd8ac4845b 0x49214bc73b134a)) (q (w 0x17c25f824f15fa 0x25fc3da88e08623 0x2382366c3b31ace 0x239a57cc97f0416) (w 0x2be472788df1b12 0x38cc41886cd15fb 0x1c0c1be82e7045a 0x9dc1b5814b14f2)))) (q (q (w 0x175c2da83731c6a 0x391e1518a7b003a 0xa6c16788311ca1 0x394a72ac37d04ee) (w 0x9dc72a81f71062 0x1c0c1518e47045a 0x9dc1b5814b14f2 0x742eb83731c6a)) (w 0xe4794f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1080952980809744496),(37,132502493790265),(43,572019281593049113),(48,14056991003448674074683),(49,9740205143287027277828),(50,9740205152083120300036),(55,1044941228167471256),(56,92368641532036),(61,140199075184697),(70,14351918195407746891782),(86,128451320029296518781566984),(103,15503532188),(123,77380144857964064881901729),(126,2393604140929220610521119094079558),(129,152834129715218),(139,6789181034780523896965),(140,14020088513050473963612),(141,102762421346442267177754649),(149,455615133428830169469295992983),(152,1523770),(186,792376530320781444725915140127),(190,2535551293663944921236690677604377),(196,927842689113833616),(198,65893578467996486855745682),(205,85837127659277656353087508),(209,106115422945446),(215,106389051208817216625811473),(222,1947304454500553425822304321011718),(223,1947304459941199242945950717706246),(246,124825206662251983023669283),(248,584378427639960483573290868876),(258,732891937394506636878170759173),(266,11419197076555677939049360733958707010131013451780),(269,11544101029),(270,11275640979),(271,106115490078874),(275,1324083581899038754),(276,1765467132109578274),(278,8523323606392999534749),(284,1035923583082487970),(298,584364827150657803404757401740),(300,14093884498194169970782),(304,8560118005452542083217),(312,2251510887994791519974630409420804),(318,1053947328648798370),(328,296760788041313190439944448717391366594693),(330,71636086715060426458071173),(331,11400650846886532259876),(334,6936768500367971164203),(337,7600900826617349382268),(340,1924905699427054138844654218362020541764606029068599607300),(341,102762421305909871135760404),(347,89464606297072073175277604),(351,1076457628526428294),(355,108207679151342560238952546),(365,732891937394493123879929782280),(374,13134568225872584187940),(378,8892258482369632387206),(380,8892258482369363951750),(388,309519165813126850280675516457),(390,5192925804921310035144062535073966),(392,17281688130776389207947751796959789076),(397,5192806948168694611135518435680390),(398,8539174250230955512685298392178741),(406,1044962121640100025),(408,12752191623),(443,11806425149668885504025),(445,3726625148993387438105),(454,37782510927670961573896217),(477,37783101313559911037378585),(498,34155954888285161131450388),(499,109412279795844),(508,11953868503918762827780),(509,11953940561512800755716),(510,11953940565911115702276),(511,1144037465621479582),(512,1613956),(514,2194621922925888921612304527504330226430357436364415352836),(515,21878325319),(516,1884359),(520,229256563998812),(526,2271899778577775274351287710793772),(528,923326993851793540),(533,986377388634980484),(534,5192928270221664172614446094721158),(536,113810326306948),(547,129661279064764051601522700),(571,14899789971),(574,12396644407632368042000),(575,12396716465226405969936),(579,131956429430988),(580,123159329734800),(583,1787978535727161362),(597,4612122914324245553177),(602,122060287819929),(618,124826092304153396034289690),(622,999920078253678749),(637,56494705102122083458993476406652141588),(641,121508988199065),(644,111225344855152483302449200),(648,1576312652513886238),(649,1576329145188302878),(657,1080995317913796782),(661,1144042962843959422),(663,107598235323386771469148165),(669,140754603065531),(671,37782326460230224478380057),(692,169882935984220),(703,127558852665510),(724,13134581738870691110980),(725,2695449),(726,124826092376219787239112746),(745,5679763010282744601127854014611464),(750,16108069036),(752,11363577191111498047513),(754,1035923583283822759),(757,500914421643819640010762882085025894088710),(760,70124486732194071404748933),(761,277332120402588647808542720046),(762,13503584176538450182190),(766,9482711948401573126228),(768,1144046262788374758),(769,107900983327660189825122374),(770,1144046262788374702),(771,72544367756476264587051178),(772,1144045712696983726),(774,63477776521382655778766344296101273688),(803,15643388478538002350130),(805,218261514805350),(809,1085491219751436457),(826,309521886228302930911781584944),(835,1720444884026638398),(836,841892317138444206068432543769),(838,77682044239927205229428905),(839,9482383107556200849448),(840,1153061708313075911),(849,140203907727585),(850,140203907358895),(851,1153061707910226104),(857,2028404381750012634529708617285636),(858,14352044320389790793794),(859,14499438098204019703812),(860,10441154401987918348292),(861,14647012050793696116740),(862,14794586003383372529668),(863,14794766178158820032578),(864,14610172612439680614406),(865,3318039),(866,15089733908562725355524),(867,15089787958356128956422),(868,93394131737694472273362980),(869,3481897),(870,42207654129899084809607694051461898276),(871,3547417),(872,13134590743870720876589),(874,3252489),(876,3219725),(878,3350797),(879,128451984121095870547787811),(880,14462598659850004201478),(881,309054892253195809515466024032834398810279675540062212),(882,23575750718060684598444038),(883,459406197741830160),(884,129661795582611912733114394),(885,19948530537359028045004804),(886,3252503),(888,1148524020469555354),(889,97019543903250137147949076),(892,3449113),(894,3121433),(895,1711436586065731685),(896,3219739),(897,855787295844180131),(899,3416349),(900,3514653),(901,3547421),(902,106115624018070),(904,15938536383717355175986),(905,3481929),(906,128657491853396),(907,21103786607843360405955800021114101766),(908,3252519),(910,2941225),(912,3449129),(913,2531625),(914,2892073),(915,3547433),(916,3219755),(917,11363577186163293044761),(919,3481901),(920,3547437),(923,2535541386515820107624435880763400),(924,169883070341212),(927,3547445),(928,3383611),(929,14056968457410037825562),(930,1058449279075852442),(931,193137991266184144307630505990),(933,89070240825351),(939,3547457),(940,3219821),(942,3252549),(944,65803276402610448316462843953429069830),(947,3449161),(948,3481959),(949,3514697),(951,8892258491165993844870),(952,15237560108916392214578),(953,14610298737421724516418),(954,2150173130585465956269840052797468),(955,3481969),(956,15053020595190753755202),(957,14499618272979467206722),(960,3285329),(962,67703388056127490075467801),(963,89070240825416),(965,13134568225872584286281),(966,3449173),(968,127008157139113),(970,756693807639068712),(971,1144003375592931454),(973,84628054292737532555853841),(977,89070240825444),(982,3514721),(983,1035916984536039526),(986,2535581007550060963601474855968804),(987,3449189),(988,3121509),(991,240188780625134525141582323732),(993,1153054010255016105),(994,89070240825396),(995,84630378686068663586553864),(997,864780198695960640),(998,729666712316706840),(999,12961311729172319095035640455412973574),(1001,89070240825468),(1006,1008895386771816544),(1007,89070240825428),(1010,37783433399989785114329138),(1011,4612172439626294001684),(1012,7600900826616946622598),(1013,4888600518603797476624914449760396),(1014,8043699253277296517204),(1015,756690502862282780),(1016,995415926790119594),(1017,510089633756239082487679156358),(1019,1715907196317270064),(1020,217897094025047192737782349832),(1025,3137845),(1026,1080956277935153192),(1028,72845750453976498927697984),(1029,92363809038361),(1036,510089633756252594936701231238),(1038,113812339621945),(1041,37783101313563760603562032),(1043,62129722654765),(1044,62870636635070970534658181),(1046,13134545706773861965860),(1048,140200350539946),(1050,2109598406346506581414622848909320),(1054,13171524772660922433586),(1058,12349391007),(1062,846779545692659869),(1067,633887566915096824052733681798),(1070,14647012061241271173124),(1082,37782326446712828526501913),(1098,15503769769),(1101,140200283291802),(1113,104465953988767),(1129,539804124335263322627856769171),(1140,107599010140683813456879657),(1141,1053962173263855674),(1142,881506399244266231986234236964),(1148,8052879203663255250238558894604292),(1150,3434420939639462207996009697555111797843869700),(1152,58337681405925716353351833),(1164,62266800995634103197048966),(1166,62266690301661061953429662),(1168,12949965645805820968966),(1170,71333523232275341860118673),(1172,20771479616322655426023469252228661254),(1174,56523776100114064710279313),(1176,415961757322706005379592093700),(1178,732891031327367254858969456648),(1180,26598766346968594762637317),(1225,11806425149670295011373),(1226,38091780385586143998081506818097288760665661710342),(1227,8892371076208808763528),(1228,633902378027508749007809142960),(1229,8301962670360853979270),(1230,584365431650461100515561529484),(1231,11252865191024542220294),(1232,3416373),(1233,208915598770235),(1234,3449141),(1235,15772393628),(1236,2150158270771006118228631549427716),(1237,3416405),(1238,1387141124581662756),(1239,3481957),(1240,2924853),(1241,11400574283493642354724),(1242,9924645567924050903044),(1243,9445881516150992199897),(1244,2629929),(1245,12349390995),(1246,77380144848956862405681289),(1247,3383655),(1248,980563363679120080605477978178),(1249,3416445),(1250,3121473),(1251,5152326288329445618211130062602288),(1252,309521885637894506920878211097),(1253,1715907196317270048),(1254,1387141124581662740),(1255,3514709),(1256,140753059455160),(1257,3121461),(1258,309521886043754398440942379028),(1259,140753059119257),(1260,8301962680807086891142),(1261,42540468389655872754447559922822652038),(1262,11363649243757330972717),(1263,11363446580124630491177),(1264,8707732492637753811089),(1265,12752191635),(1266,8301962670360853946502),(1267,8560118009301033877541),(1268,1711436586065502237),(1269,2793781),(1270,732894659137843769623208861704),(1271,25692367130158954212229145),(1272,314473646385412903172473028656),(1273,1337599879211794468),(1274,3383679),(1275,106389051217824416216391709),(1276,14497136793),(1277,12752191641),(1278,2576175540341064627133942006718505),(1279,3137905),(1280,2535603291982257592019865177858096),(1281,1873533182872518688),(1282,1153049062452764825),(1283,37782916796574630708224025),(1284,37783433305411993916342304),(1285,2892097),(1286,37782916774043986577195040),(1287,2535519103596072255525511036608534),(1288,129207650459804),(1289,2150158270771006118235229424582662),(1290,106390084249003342833516576),(1291,1004422574141300882),(1292,2576168112700238546999185020272672),(1293,2576168112700718175857000131002448),(1294,38387453349228756796334128),(1295,1157517470727667752),(1296,725163659357847616),(1297,95668115996756),(1298,2629941),(1299,797230050293841964),(1300,2531629),(1301,14020088513050138288157),(1302,85838345315523856779345932),(1303,3416421),(1304,3023205),(1305,34155881083312061513310249),(1306,77378853383192729034662022),(1307,37783433354926297895436300),(1308,279800141245680150874348093465),(1309,1044941228167471240),(1310,1153054011328946352),(1311,855785095612883094),(1312,869295894897672342),(1313,106114617516182),(1314,2924885),(1315,7600927858112328761478),(1316,11400556267445663858724),(1317,140754603065537),(1318,1013416029299327112),(1319,15975132598552018321428),(1320,101166412488854),(1321,1607853794636169308),(1322,15385147560759205765140),(1323,3121493),(1324,208915598639163),(1325,1711437685778587693),(1326,72846340749789059542712456),(1327,1445686270268571668),(1328,19647110842791150504640532),(1329,1391648022743875616),(1330,217903139613466042905118670868),(1331,7600914335216537043078),(1332,106115422945430),(1333,8560118009301034098824),(1334,9408767325230800699526),(1335,102816686661801),(1336,14056991008397483294782),(1337,7121289990348714803359),(1338,6085460710890110692861538700902412),(1339,140200283406486),(1340,510088122598960060052230357132),(1341,986391134342504605),(1342,58337054131054968615149713),(1343,140754602959038),(1344,9408767324131020636294),(1345,103366643802285),(1346,111225344855152482161369129),(1347,141294761148480),(1348,12544348970109400285204),(1349,103366643671197),(1350,106179065807071620372715647736749119029252),(1351,208915598639155),(1352,725165861937872960),(1353,309515538777341534515153371156),(1354,1607815856854024228),(1355,257522057164172480577295237156),(1356,37178306330818128227246116),(1357,7600900826616946598022),(1358,1720444882952634419),(1359,11585127269531094761514),(1360,99135754527523827993837585),(1361,37783433251347905049411613),(1362,972866590021402756),(1363,208915733127276),(1364,111225344855152483302244369),(1365,2535603290470878943056946906439748),(1366,8052879203663587305158078852440070),(1367,309512818362206000576156958740),(1368,1441240395807178808),(1369,8523323609690192085126),(1370,123709756735686),(1371,140203706269883),(1372,311984466277949301900057903110),(1373,9445602264932320223377),(1374,11363577186163292930073),(1375,309521886043776919737614073881),(1376,1441187617638129681),(1377,7600927854263165649030),(1378,114861087508179586827198500),(1379,12349391001),(1380,11363460092572981370921),(1381,940942028867007175288410570788),(1382,2629913),(1383,3514649),(1384,119859250946199),(1385,71334187369106840803901597),(1386,104465954054307),(1387,102761941677051505598177305),(1388,12752068761),(1389,693275741144415474181533311001),(1390,84627943648315082530856985),(1391,562999987106652228),(1392,102762421346446116274118676),(1393,1143983581363347525),(1394,139652540383328),(1395,72845344643623477736407197),(1396,140200081891487),(1397,102762421346442267177951261),(1398,693275741587177865995402526740),(1399,12752068758),(1400,128454530014980119596441636),(1401,107598567396306945705582628),(1402,11363487112520337137684),(1403,89766911556991165378666532),(1404,126450682634277),(1405,2793753),(1406,5152301529528696682494939353128997),(1407,106389641527147773028802592),(1408,250093207523047756379608817689),(1409,257511175282179366483094929416),(1410,127006345199785),(1411,1947311891813782304172406491709446),(1412,9445602261634255159359),(1413,314470925970277396722475245613),(1414,124829560440674535284203621),(1415,93392766444406249623814152),(1416,1144019866924556313),(1417,106389641527147772021833753),(1418,106389051208817216625811481),(1419,14056905430107817787460),(1420,1582186420220897410657437207363590),(1421,7600927850414807957638),(1422,26598766346961997491544072),(1423,37783433377477285340905520),(1424,89466672332408328712167432),(1425,15532644956004581916740),(1426,37783433282890696774795284),(1427,309521886043754414385807376404),(1428,841892317396766186440625659924),(1429,6896781864114308599321605406228500),(1430,732916117681822387135441985544),(1431,12544339963460102823956),(1432,11363649242107258019859),(1433,12581165904211053658180),(1434,14056905430107817787428),(1435,37782916828106975730884644),(1436,38386531012023421849829401),(1437,187475122143324),(1438,812120101421584147896101838865),(1439,217894373831281602579136675848),(1440,10066845735),(1441,29319587364910404303265800),(1442,314474552489400738992355737625),(1443,138665304511891020929669693448),(1444,1711437685778554909),(1445,1711436584387567645),(1446,76775645027642606527971512),(1447,309519165960714326864380141609),(1448,227807566732857310913233305620),(1449,15101313174),(1450,1148550411701772486),(1451,9482774999350541484201),(1452,14351864145614343290884),(1453,544755883865138966982951075974),(1454,14093884498194169839678),(1455,1891580571160510556),(1456,1387141124380196884),(1457,12953542822),(1458,35968937730808280716320788),(1459,15772418269),(1460,131949784834093),(1461,254446340193222683494319122582185859870757734928556038),(1462,15385147558010628513860),(1463,1148531167496110214),(1464,7600927850414539522182),(1465,762618217914952253392118120472),(1466,3791270979592536053018604915250385118984011782),(1467,92362533871653),(1468,309517654655852345187742687268),(1469,927847638929375366),(1470,8782738970489298747239170568298504),(1471,104465954103465),(1472,972878685320454292),(1473,20771662138204163540983990606809604102),(1474,594245072691046850945888796688),(1475,2109509264084285687177835008262164),(1476,77380661380310575825158317),(1477,77380661164111403284799648),(1478,130307162087642),(1479,94561557094437),(1480,14832754844),(1481,208915733127260),(1482,1582186419313723367543556622385158),(1483,59157542089216054855065195877165727765),(1484,131952670539813),(1485,756688303839027224),(1486,1058450378654703789),(1487,1058450378587480221),(1488,7600914343464283652240),(1489,2576175540340474259265989263163417),(1490,1715902247910801428),(1491,37783433282873102440890388),(1492,8154384221869138354346),(1493,7010605016258240872572),(1494,12752191647),(1495,14497136735),(1496,230905831440476),(1497,472949921420412164803229081740),(1498,9445881511752878268600),(1499,11400637310795862392858),(1500,7600927854263165673616),(1501,34897455101275552323147618288940118525485949198342),(1502,119988322805688495799312390),(1503,7600927855912097652870),(1504,114860497212360430954651668),(1505,108203214782563847118823462),(1506,108203546859990918712041510),(1507,9408924951217289167008),(1508,314474553079800153585719189561),(1509,11806208975238511042601),(1510,279803768465896887926399508505),(1511,128657491853364),(1512,12544200349672429223955),(1513,732894658104826098746225098777),(1514,693275741697817789794676277265),(1515,2576128492272046993798200480104454),(1516,7221379648655332684584615657373716),(1517,2292179711696442697310855957446664),(1518,14093884496544566927422),(1519,684609272277508120),(1520,2576145827663652890332513010057222),(1521,38387564200831634362531888),(1522,123314344747336099095494722),(1523,107598235323386772274618404),(1524,17614238568164229386743450646725435398),(1525,37782916823603376439337033),(1526,1035932928931324066),(1527,12544222866021097381913),(1528,13171484235866900856880),(1529,1008892082800304153),(1530,84630378686081857726087176),(1531,107598382910851810972770345),(1532,12433402761948549922820),(1533,15680200892546279833636),(1534,2924873),(1535,2271892346101135253292025345753104),(1536,13134568225872584024105),(1537,119688341966159519812812806),(1538,160949132024145109882421641236),(1539,29318849481636657039089684),(1540,19647221536769141228437524),(1541,93393356740225405496360968),(1542,10330573028832560971783),(1543,11806353092075854307345),(1544,732917931070551812927830286344),(1545,119310367785126),(1546,77378853383192729303122054),(1547,693275741697817784297118154772),(1548,257522056795314166893839196185),(1549,1445686270268686372),(1550,2576168112700828914875934930616368),(1551,14093884494344469569567),(1552,111225861386506195044180016),(1553,12544222869320035377172),(1554,13134590746069945851940),(1555,14093884496544566927454),(1556,14094316844858177626215),(1557,1787985130246430754),(1558,14563639392),(1559,14093884491596093202491),(1560,1053962173263708200),(1561,14093884494345543311407),(1562,31058024950335131328817159705780938463465598664708),(1563,1860053724232704050),(1564,1720444884832141391),(1565,14093884496544901898271),(1566,517249969199395741771411336494911381028870),(1567,11363577187812761837593),(1568,172876403707595627457809703618777637322758),(1569,693275137234948523123475161108),(1570,11806208973589243617321),(1571,11806208973589243486233),(1572,58336906516562834594365585),(1573,8032705742153564118512365650313222),(1574,106389641527148872540528717),(1575,1585320401054588960),(1576,12544182333624384331796),(1577,1657386792259280944),(1578,10330573028833030774791),(1579,106389051217826065685323808),(1580,96718751334931471333171241),(1581,13134568226422339739683),(1582,2150158270771006118239079124484100),(1583,12752191511),(1584,9445881511752878506183),(1585,11806425149670295011369),(1586,96718751551107552183230505),(1587,11806353092076257083417),(1588,14094316844858177667134),(1589,128657491853436),(1590,7084234326977460740137),(1591,102761941677051505597947923),(1592,633902376256387104910263582854),(1593,71334740861516989100040349),(1594,89464347826477860678557704),(1595,980472087565787576298069237766),(1596,32040223973968166032490512),(1597,254443782487278882599412736104065745586019662980874256),(1598,1531274456747122755),(1599,1585320401323098191),(1600,14020088513050473832525),(1601,140200686059670),(1602,510089633866982605022374920326),(1603,115457101795695841719967806),(1604,11806208971939439124497),(1605,435582533303392589543607963695420784451590),(1606,554629177676250378731163729936),(1607,633902376736042983223022821510),(1608,12544200351321898524740),(1609,144294678971646624732516993322805027389446),(1610,1032473428561955796012945842181),(1611,170159960854643537020378042922129953071110),(1612,517250301749810843667535316035428029693958),(1613,11806488200064675471401),(1614,132506252026009),(1615,2048768509300306193827614299308036),(1616,12752191527),(1617,49187399129987718734547296325957074952),(1618,277332120402588647808542720049),(1619,1711436583582261277),(1620,12986944727638819987479),(1621,13134563722822712401961),(1622,14056833363716612964420),(1623,208915598860396),(1624,9445818463007429754991),(1625,309519165554800374005033672729),(1626,102763306790157805840179220),(1627,37782510914145868839198745),(1628,111225344864159682825420845),(1629,12416155688),(1630,864783492264173621),(1631,140753663361148),(1632,219904339009554),(1633,309521886043776930733535469588),(1634,869298635421351964),(1635,8265010643660253265948),(1636,37783433377475084706750505),(1637,558493087937404953),(1638,1085496718316232877),(1639,1715902247910916132),(1640,103064173001319434529439752),(1641,107599010100150317097525289),(1642,169882935853115),(1643,37782178872757490272149529),(1644,12953567382),(1645,37783433354930696478933028),(1646,309521886228262369925215436841),(1647,14056927951404959334480),(1648,37783433377478385121165392),(1649,196271215165548),(1650,37783433336941040000933929),(1651,2892057),(1652,38388006967750141965828144),(1653,2576168112700828914875934930878544),(1654,1085497816955330684),(1655,1049406888602738713),(1656,37480869827131057157414937),(1657,855787295844049043),(1658,13171358105386828988441),(1659,12348547111),(1660,25942680003083386629978382538154258800297690316804),(1661,131957033074791),(1662,558493086595227673),(1663,126033652970117782038814745),(1664,119988322805688494993874950),(1665,17114603718),(1666,15101313222),(1667,2190750330402161762012256058769428),(1668,8634058123376297779257),(1669,140754602549415),(1670,11806353092076257083423),(1671,65893578467996486855803026),(1672,89464679944441726964629529),(1673,693275741697817783197606526996),(1674,11400637341584805478450),(1675,92367298666521),(1676,4575247433978064740377),(1677,170157966931520221232220264438032161382406),(1678,13171389648178554486852),(1679,11843192532079741386777),(1680,732894658104826097096957657113),(1681,77378373745326615426211985),(1682,119988322805682997972582406),(1683,111225344864155832655675433),(1684,77380661164111953778901168),(1685,2393604140929073032062179803185200),(1686,980563363679120083354257047618),(1687,13134568224771864559652),(1688,1153061706903568568),(1689,1153061706903593144),(1690,14093884494345342271579),(1691,76773873933023953963745443),(1692,2576170576490284032236265043787782),(1693,11806353092076257058841),(1694,982954919263072627079889969158),(1695,19608344260406572436250161416688418884),(1696,1044962121706946711),(1697,14315015690164528848900),(1698,1582216129874555527191914881269764),(1699,63477898215840277688793395428265082942),(1700,106389641527148872540430368),(1701,71333560125763489681875089),(1702,230905965682796),(1703,208915598630941),(1704,170161456580979378439659007933887854034964),(1705,986392784616775837),(1706,1711436585126076501),(1707,107900466719733738002497604),(1708,309521886043776935682948923472),(1709,7969822190145161576581),(1710,210565000568940),(1711,1157565306463781014),(1712,1157565306463781017),(1713,864783497632882741),(1714,196271349407852),(1715,42206883398334146046131604946633957412),(1716,37783433377473435439538224),(1717,983017480915924713164960333830),(1718,56826413396900891879309452),(1719,208915598811243),(1720,1360025),(1721,170158797617887948390144828080598986915846),(1722,172881056492390895521514969161321307832326),(1723,21103644591356310488466182758950109190),(1724,732894659137843769623208861734),(1725,1393944954803470532306562123364968728857985028),(1726,309517654655852331994207133737),(1727,106390084249006641368006681),(1728,106390084249006641368277017),(1729,633898146602654643219579928720),(1730,118781573940590636859768898),(1731,1044958823105175721),(1732,38388006967746293205024816),(1733,1801509126556827678),(1734,693273021061321334668216442902),(1735,11806353092075854364697),(1736,208915598762029),(1737,8560118005452541853745),(1738,37782916774040687840886804),(1739,1153061708514517151),(1740,13577312604388730216457),(1741,7600927848764735201414),(1742,309515538777341526818572050452),(1743,107598382910851808959569961),(1744,982954919004746136508650536964),(1745,881506399096678750455733854244),(1746,11363446580124630360083),(1747,108203214755541699262816303),(1748,8458527403595487221965543755251732),(1749,980563363679048010365646946333),(1750,314474552895314696800511041572),(1751,7221379650771543236786418746949652),(1752,208915598762085),(1753,126035128867282862048190484),(1754,2535603289261842402443279603408941),(1755,9408924951217557668016),(1756,1153049063056744601),(1757,693275741144415467583859531796),(1758,11806425149670294986793),(1759,126035128867282859900444708),(1760,15973802153),(1761,11806208975238309609497),(1762,1711436586065600597),(1763,534845713757813220527953805444),(1764,83566440718357),(1765,102763269914690654201880605),(1766,127005942374550),(1767,84628386370172851560062996),(1768,693273020434064477219409018897),(1769,108203214796077944535818278),(1770,115154538258862062290378790),(1771,14056991003448674394150),(1772,14093884496544902397999),(1773,71333560125763489279221893),(1774,1153061705091391647),(1775,37783433323401100503883788),(1776,17181958351),(1777,11363649245406598373396),(1778,119988322805688496067747846),(1779,38388006967746293205270566),(1780,105561438232601),(1781,141294761050176),(1782,15436857494),(1783,141300197212272),(1784,7121289991997915218074),(1785,1080969471201845273),(1786,13208440776058035019814),(1787,1148524020469555370),(1788,115457101795695840645857311),(1789,21103563432003405450316180622955118598),(1790,12544200349672429264915),(1791,1153061708514181295),(1792,102762089264516544363667481),(1793,15385147558008480768020),(1794,684615870421245976),(1795,9445602263834016809136),(1796,105558753878041),(1797,323983044844600406346863452066827094696070),(1798,309521885453440587977176940564),(1799,141302344581184),(1800,141295700803648),(1801,141295566585920),(1802,141295700803684),(1803,4686036006804967432228),(1804,1062279495530088269697377804308),(1805,1157508675574431768),(1806,8486367059600433004593),(1807,38388006967750141697368112),(1808,1157530665806987328),(1809,1157548810836099116),(1810,14093884496543895527471),(1811,105559827619865),(1812,107599010140684363212816420),(1813,55615273738279747003916336),(1814,1035933474257051673),(1815,1711437685778685997),(1816,16106987561),(1817,131956831748201),(1818,7600900826617349382285),(1819,8560118009301034123397),(1820,4612235519711247114276),(1821,105557948571673),(1822,92366560895049),(1823,1507463),(1824,732933045004912587190349201444),(1825,8855446054062535483441),(1826,12987512183940916576288),(1827,4807441169023748128990768546062401),(1828,20771479613850100410064573185057562677),(1829,11363649242107862163476),(1830,1080956273908154417),(1831,628911323058264203968731586601),(1832,628946083992409004766667341864),(1833,9372026979810132951076),(1835,67703572573114420141826073),(1838,58032165966646245971009561),(1839,2535603290470620616562527376277529),(1840,869297544030871709),(1842,846779545894019135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296213 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263a72ac33f11c5 0x300441887b71a9a 0x16d4471822d130e 0x29e445582a31302) (w 0x38d413b836b0296 0x742eb8e4706e6 0xe444884d4d94f6 0x742eb83730e06)) (q (w 0x359a723cd4d14f6 0x3984116890f1062 0x1c0c1be82a304ee 0x391c6a685b506e6) (w 0x243410588ce9cb3 0xdcc0fb829b1032 0x1644730890c9cb7 0x398c72d8e589cc7))) (q (q (w 0x9dc00b8d4d1c8e 0x398444b4e479c6a 0x52c53c8d4d1c8e 0xdcc71a827706d6) (w 0xaf411686069a9b 0x353415085b305ea 0x74381836b0296 0x5c53d82771c6a)) (q (w 0x17044bf42bd86e6 0x38cc72786cd0c0f 0x394253dc23b0c16 0x3e26a6c2cf05ea) (w 0x366c05f8171025e 0x6470582cd0fe6 0xa842268ba90022 0x206414d81ef057a)))) (q (q (q (w 0x9dc1b98e35002e 0x243c6b389108023 0x461c88010825f 0x238c166cd651801) (w 0x1b344c08987131e 0x4be7198e53025e 0xb3c6a68afd1cb5 0xdcc0fb8b990536)) (q (w 0x170453d88de8d9b 0xc9c078885c8fe7 0xef43a789a1063e 0x271c2dd84e50ee6) (w 0x24bc4c0896f11c6 0x1fcc72a895d1086 0x24546c489108fe7 0xb3c3f9890d121e))) (q (q (w 0x394c09785b50542 0x180400883730d9a 0x10cc21282a3002e 0x213453c8831057a) (w 0x461b98e3504ee 0x4be17a85d90541 0x238c43684ab12f1 0x3994008443392de)) (q (w 0x38d415e884d025e 0x461b9801704ee 0xaf64b580e910d1 0x42300c1810245) (w 0x271452d4011845a 0x11d430746cd877a 0x2bcc2c787b70fb6 0x211453780948fe7))))) (q (q (q (q (w 0x348c523831a909b 0x160c5f8431b86e2 0x30024e3c5c50da2 0x97a53cc20b152a) (w 0x26c44d64a7b869e 0x15e257ec20b1802 0x1e2c49e4bf18b2e 0xb6410182849a47)) (q (w 0x16662cc857e9a9b 0x359e214841f0bbd 0x284a218c4770861 0xe7434c447785be) (w 0x23ac55b89669b13 0x107c23486670cc2 0x23ae213842908ce 0x29ec71b82170861))) (q (q (w 0x16742328467069e 0xbb449e44318602 0x256c691894e9c17 0x2a9c3fd87b70462) (w 0x28f434e89670862 0x33b418089570b3a 0x257c21388a11ace 0x1a746f044318b6a)) (q (w 0x1e2a51ec2cd12ce 0x2362691c4eb14a6 0x256a51ec5b5147a 0x11a46768a3d17e2) (w 0x10c44af8465084e 0x255c214841f0bbe 0x119c2348d888863 0x2fc61c883d4947b)))) (q (q (q (w 0x33b610c80370549 0xc9a6b3c2191bb5 0x8c42cc4d898406 0x2ef65de8abc8b33) (w 0x256c3fd87b71c15 0x16642e6821114b6 0x23646848301117a 0x189c34e896312ce)) (q (w 0x118c20f84690c56 0x10c44af84270852 0x1674684459992ae 0x109c214841f0b32) (w 0x346c4a7441f92be 0x107c48d882f08b2 0x257c354895312ae 0x7445c84427927a))) (q (q (w 0x218c26485490a82 0x255c233894f06f6 0x253a214c463127a 0x24f421489531706) (w 0x116447588d9084e 0x22844ab891b105e 0x27ec431442792c6 0x1b34330837d157e)) (q (w 0x258c4a989670b9a 0xc04354869d117a 0x16743158627059e 0x118c234841f084e) (w 0x107e4ab843112be 0x22842c088eb19c9 0x18b418288bd0b3a 0x189c2cb895b0a9a)))))) (q (q (q (q (q (w 0x10c420f89070d56 0x255c4af846908c6 0xdec46c441f92c6 0x119c6824427929e) (w 0x2ff4209442988ca 0x10a621489528b33 0x255a45ec34b083d 0x24f42ce88a1084e)) (q (w 0x118c234862712be 0x280a213c43112be 0x20bc22c820b132a 0x198419e89571236) (w 0xb3c34e896712c6 0x11a420f865b0c56 0x254c0db843108c6 0x241c4af84270d52))) (q (q (w 0xd3c20f4427917a 0x228421388d88863 0xd4443144278862 0x19ca20fc41f084e) (w 0x27d44e18681099a 0x109e33087d70fb2 0x10c669680d71a49 0x119c22cc4c7095d)) (q (w 0xdec49e446588ca 0x1194431894f12ae 0x18ae52b866e8c4f 0x196e1f785c1093a) (w 0x2ada313c62711b1 0x1dca3ebc46708d2 0x8845b1482f9a4a 0x23ae2e08956917b)))) (q (q (q (w 0x349442e80df0641 0x257e68083269237 0x280e1a481cf07a1 0x284a55bc5c90ce1) (w 0x13dc33c4b91886e 0x171c33c4bfd8b8e 0x218c29f894e9a03 0x151c25c84c909be)) (q (w 0x118e23184670a92 0x2284118859b0afd 0x23ac33845478c4e 0x198420f88071386) (w 0x151c4ad457f92ce 0x107c2bf8bdd10c7 0x23ae3eb89670cc2 0x26fc1a78ca11ba5))) (q (q (w 0x255c2e08aa70fea 0x107c2f486271142 0x259c2a3895b0c92 0x151e3eb88eb06fa) (w 0x107c4b3857f185d 0x20722bfc54711de 0x253a232c3b308ca 0x199c2e0893d1a46)) (q (w 0x189e20f854711de 0x1a64231837d1561 0x11a431389530d3e 0x1d5c232857f08ce) (w 0x199c2e086711002 0x236420f854711de 0x33a2231c86312ae 0x28f2232c2e10b92))))) (q (q (q (q (w 0x348a233c9670d42 0x24f44ab84698b82 0x253c3308863083e 0x118c2338906883f) (w 0x118c20f842888c7 0x10a60e78900883f 0xf120d7c47b035d 0x119e0dc846385d6)) (q (w 0x23f22a3c2eb1911 0x1c64601457f8402 0x107e20f89628c4f 0x1f5e3c58a310c1d) (w 0x2b5a40ec59d130d 0x1e4432f486387de 0x364a46cc34f1143 0xdf409383c300a6))) (q (q (w 0x1d5c19b833301fe 0xe0c1df48eb8d9e 0x17562ea861091df 0x174a480c0e912e1) (w 0x11fc6dd805f01ae 0x23429b86ed0efa 0x319c1c3867d1806 0x1eb43a88c55189e)) (q (w 0xc7c39e89a5159e 0xb4c0db83430c72 0x14da2e9c2e505ce 0x319c33e8533086e) (w 0x1cf44d287ad0ea2 0xd0c0db8639063e 0x18e466e44378ba6 0x306c1e245378c66)))) (q (q (q (w 0xd0c21b85d38c72 0x82c4c14437836e 0x6dc31c8b3e8cfb 0xd0c0898243057a) (w 0xc823bec4370416 0xf143a789a1057a 0x18e421b820b0efa 0x10de0db83430226)) (q (w 0x10dc26084bd127d 0x12fc6688e00886f 0x9423bec63701d2 0x25ba483c63913e6) (w 0x1aa465f493d86f6 0x254e67b8dbc929f 0x18e419187231a21 0x19f448089490686))) (q (q (w 0x25ec616894f131a 0x13946454723886e 0x20ac49f891712af 0x36c42e58b931276) (w 0x26943a887fb154e 0xd0c31c820b063e 0x32044ab495b8e46 0x1d443fd8b931ade)) (q (w 0x18cc31c872b134a 0x250a4abc7230686 0xdec4bf495b92b6 0x256c324896d12c7) (w 0x4c00d8aa492cf 0x168428a8481003a 0x31e42a2854b01fe 0x68435481251936))))))) (q (q (q (q (q (q (w 0x13cc27281990366 0x2604567875109be 0x1cf44d2853f167e 0x25ac19084bf12ae) (w 0x255441d8927057a 0x1c8c1a181130c72 0x107c261895b00be 0x17dc240871492af)) (q (w 0x322c31486310996 0x1aa42cb82cf0ea2 0x26942da85bb0b96 0x20cc48f896f120e) (w 0x164c18f8297129a 0x18e4105853706f6 0x256c02f87230686 0x25a22fbc95712ce))) (q (q (w 0x256c21b85f70f0a 0x17de6fd824e886f 0x1c8e2e2859117ed 0x1c8a3c2c5910abd) (w 0x24f44a347238c6a 0xdec4a2493d9302 0xc8a4abc96d12fe 0x273c65a495b93d6)) (q (w 0xc8c4a489410e7a 0x18dc31c80e906f6 0x4924b3c20b0686 0x1cec56786cb165a) (w 0xd0c31c83230e7a 0x28f66a083369463 0x17c2c989f30499 0x18e41058967127e)))) (q (q (q (w 0x13ac5b249f38686 0x25ac15e8975154b 0x28f411089f31306 0x165c32f84b90986) (w 0xd2c1a181130d56 0x4c407f8a689563 0x2ac449e477d8efa 0x24324abc64912ae)) (q (w 0x27ac3954ab19cba 0x2ac6558890893d7 0x2ac24abc43712ae 0x259c4c14437886e) (w 0x18dc39e89cf196a 0x1df2558c52501d2 0x17c1a184eb196e 0x82c1a589431306))) (q (q (w 0xd0c31c8ab10646 0x30523bec0e9086e 0x2a8c3f781d706ea 0x28c471f8983171e) (w 0xd2c356805f097e 0x18cc31c89751286 0x3a421b83430476 0x107c4ab860b1c62)) (q (w 0x157c2e08948886f 0xdec191873b135e 0x18e471884370416 0x255c30583430c6a) (w 0x26cc191443781d2 0x18e410585910b82 0x1df421b4a318c6a 0x25ac29b8970886f))))) (q (q (q (q (w 0x10de4ab8343086e 0xf361e683cb0669 0x18e439cc739063d 0x255e2cd889c8efb) (w 0x13ac65a88050c55 0x228c45288ad01d2 0x182c21b86370c66 0x3e45b381709563)) (q (w 0x98c71b8605015e 0x1bc1e383cb16f6 0xccc4dd884516e2 0x33c32f8e3f169a) (w 0xd3c6e0859b0462 0x182c089867b1562 0xfbc5994ab1883e 0x38f44028b2d90c6))) (q (q (w 0x227445688a7097e 0x182c31b86351146 0x2dc05e82629667 0x38ec3be8948817b) (w 0x18dc25f8e0096cf 0x2fde31c80e912b6 0x2fde5fb877d12e1 0x389c70484bf0cb5)) (q (w 0x137c5b38bf71bd2 0x9840fb80bd0a86 0xb2c256884d1336 0x38fc19983370d1a) (w 0x8c40678d8711b2 0xd3c44a8dc10b36 0x18dc3198ab11666 0x2c92558c41f086e)))) (q (q (q (w 0x3a425e8b6789d6 0x18cc45188a5115a 0x25025fbc4370c6e 0x30be25e8c1b897e) (w 0xc8c39e8acf024a 0x14c1f385fd01d2 0x12c31082631c6e 0x166c6e081130c72)) (q (w 0x7dc1a782311376 0x2d8c55781308bfb 0x1ac407484eb097a 0x17f44b7898d12f2) (w 0x3fc04a826103ee 0xccc19b88450596 0x166c118865f1c7e 0x2fdc1a788951b82))) (q (q (w 0x17f620f8ab10cf6 0xcf44ddc9eb10c5 0x227432f84bf114e 0x22ac45185970d52) (w 0x2ac421b86370c72 0x137c2a14c4f8bfa 0x12b40ea80bd0a7e 0x37cc19b884d097e)) (q (w 0x1a344b7898d128e 0x361c329865f00a2 0x22542cd8231019e 0x2ac42fe8c4f069e) (w 0x18ac65a45fd883e 0x262427585c10c57 0x3a44bf86370c66 0x19242fe897712da)))))) (q (q (q (q (q (w 0x313e25589889563 0x25dc55889870096 0x17f4454896d0226 0x1caa558c649086e) (w 0x18e47168aa713a6 0x12fc5964c558c92 0x31546c389450b02 0x194c4c389890b82)) (q (w 0x25b44bf834f1562 0x18dc31a85fd1152 0x1caa21bc4370c92 0xd3c3c845fd94c6) (w 0x10dc261843717ee 0x18dc3198b668f23 0x25b44bb80e91312 0x12e432487910986))) (q (q (w 0x26bc2ae4437886e 0x298e0d181308f23 0x2ac6074834115d9 0x25224ddc4bf1375) (w 0xec0b84b2d9996 0x2d9e042829b1752 0x157a518c0e91461 0x5525fbc20b0b82)) (q (w 0x5560b3817109b2 0x18cc62ac4eb0cb5 0x26cc18f4c798c6e 0x322e25589729367) (w 0x2524cdc41f1335 0x107c5234095883e 0x1fa620f87e8948f 0x27624edc41f13b5)))) (q (q (q (w 0x107c4f249d9883e 0x2a6e20f8a9a93cb 0x2d6a3b7c41f0edd 0x107c0c44b5b883e) (w 0xbd620f82f48313 0x299a5d0c41f1741 0x107c5364a67883e 0x2a0620f8a8094db)) (q (w 0x2dea5b7c41f16dd 0x107c48c4b7b883e 0x7620f801c9233 0x247240cc41f1031) (w 0x107c58d491d883e 0x234e20f88d29637 0x4a00dc41f0035 0x107c6424013883e))) (q (q (w 0xbe620f82f8990b 0x3052559c41f1565 0x107c6cd4c15883e 0x215e20f8856996b) (w 0x28d2647c41f191d 0x107c5614a35883e 0x2ee620f8bb89587 0xa8a5dfc41f177d)) (q (w 0x107c21642a3883e 0x1fae20f87ea885b 0x8b25b8c41f16e1 0x107c097422d883e) (w 0x4620f8010825f 0xc6a426c41f1099 0x36c4509431b883e 0x25c417385fc883f))))) (q (q (q (q (w 0x10c419045fd931a 0x16e43a789a11386 0x247c55f8d8f0ba6 0x12ac173894d1066) (w 0x18e40db85fd0866 0x228a218c1130c66 0x10c621888ad0956 0x17f65bb8b8f1121)) (q (w 0x146453f832b16a5 0x164c2c38944971f 0x22742c288a89997 0xd2c4854ccb9996) (w 0x34164b3897499a3 0x1b6a431c4bf10c5 0xb846c74c2b9856 0x264434f897a9a13))) (q (q (w 0x3506350897c9a47 0xb5c4904d878d5a 0x35246c781830a26 0x2b3c3d687511562) (w 0x16c39e89a509c2 0x18e45a1832116a2 0x12f407484370c6e 0x6146a44183836e)) (q (w 0x1cfc3d68dc311fa 0xb5c40087ff0eae 0x32bc109820105d6 0x24862e08e391ad2) (w 0x25cc4c28c551295 0x2d0e21b86370c66 0x1d3a62acd871c41 0x5f410583bf132a)))) (q (q (q (w 0x253448f883312d6 0x211c0c14d499146 0x60e1a0897112c2 0x20cc4b5892112d9) (w 0x60c255894d123e 0x6dc1a0863308ea 0x25d43c589768307 0x25a443189749243)) (q (w 0x2cce59988aa9b27 0x18e44b489eb1b25 0xdec4b949eb8c6e 0x218a6c9c8af130a) (w 0x25cc6cdc78b148a 0x30526edc98b130a 0x11a44874de190ae 0x244448689131212))) (q (q (w 0x2a960748aa49c03 0x382e25c8949127e 0x2a964898aa51211 0x844710c375117d) (w 0x17041dd8e391106 0x25ac4b6896f12e2 0x2424518890c9c6b 0x34644c14a319226)) (q (w 0x364e6c9894a9a33 0x1a844574e37886e 0xca434a4e3b9ac6 0x28c44884e478af6) (w 0x229468289689463 0x25d464b89789a0b 0x248c41b896912f6 0x225a728c43112a2)))))))) (q (q (q (q (q (q (q (w 0x18cc37f4a319462 0x22862cd88a09cab 0x396639589d31ca9 0x28c4218c4311a09) (w 0x391c5c785fb1cb7 0x195432884371b26 0x1a7c72d46558696 0x31825c7ce370d3a)) (q (w 0x2ccc7288d030a32 0x2cce5c78a311c6e 0x2ccc32f84c30861 0x10c632a8b8f1462) (w 0x17ec5aa86910cbd 0x38dc5c784310b2e 0x2ed432f44318caa 0x38dc35086550d23))) (q (q (w 0x38dc3508d330862 0x1a9a218c6550862 0x358c71d88af176a 0x44c218833d0686) (w 0x26ec4a44431886e 0x18dc31c898312e2 0x27ae4f589408cab 0x263a518c34f0861)) (q (w 0x26444c289731cb2 0x2d5c599c4370c72 0x28c4218859b0cbe 0x25f4645899096ab) (w 0x197c5aa86a90d3a 0x28c4218859b086e 0x2d5632788d89463 0x28c6218859b1462)))) (q (q (q (w 0x28c45c7c07b1621 0x28c621884370226 0x26444b984bd1685 0x10dc6f786a11b0e) (w 0x10c42cd88d91462 0x146420484ae8863 0x6dc6a44a318986 0x17fc04a4b438956)) (q (w 0x2dbc34b86950a42 0x13402884b29917 0x18cc5a189ea9a93 0x24244b3890c9687) (w 0x340c68b8b43112e 0x259e2188e370812 0x25f45a1c34f0ca5 0x26444b98b330956))) (q (q (w 0x18aa599c967086e 0x1b3c558462b89d6 0x218c4bd80ff0f26 0x25c44a48d030966) (w 0x102431b89831226 0x197a6f7cb330862 0x25bc2ce8e378d3a 0x24fc1a784c10306)) (q (w 0x60e21889eb0956 0x11a41a788091c01 0x2434487890b1206 0x10dc31981831212) (w 0x37bc59989670862 0x10c42048b331a06 0x25cc2558ae48307 0x11a632a8183086e))))) (q (q (q (q (w 0x80426880d70429 0x14bc6578db10ce6 0x26541af832113ba 0x1d044d08a2f1386) (w 0x370c098874d0e9e 0x1614698837d074e 0x247c419896b12da 0x12ac70581b7129a)) (q (w 0x18d4319863913d6 0x130c32786570862 0x340c552890a8c9f 0x12e432a84690c9e) (w 0x259c11d84090306 0x2e3c6b141838862 0x60e21b81130306 0x26144b989bb1295))) (q (q (w 0x11a621b86370c72 0xe74199822113e5 0x60c451896b0696 0x19562758b508c9f) (w 0x18e432780e9097a 0x341468b84690c6e 0x11a421884091a06 0xe7471a83d28c9f)) (q (w 0x1a842188633127e 0x60c327835508d2 0x33bc647888c9013 0x3a425e86550d42) (w 0x11a431b86391012 0x2dc4327859d0306 0x12bc6a4865f032a 0xd5423486a10966)))) (q (q (q (w 0x10c420481830c9e 0x11a43508d3313d6 0x340c0c1864f06aa 0x11a621884690812) (w 0x22446188081053d 0x20142e685f90c3e 0x2b0c0f78b270b6a 0x8e42f284bd09d6)) (q (w 0xccc452851f1a16 0x3a432f8a7f0d2e 0x38fc699839d1496 0x38ec45188ad114e) (w 0x60c31b8633115e 0x10c42348343067a 0x376a0c1c113086e 0x26444c2894b0b82))) (q (q (w 0x60c025807b131e 0x44c31b843108d2 0x3fc0934183886e 0x10de14b831e8863) (w 0x2fda234c5fb0d45 0x4c3d7461f8c6a 0x14c2327c01b003a 0x11ac316465588fe)) (q (w 0x4c00e87dc8d47 0x2c40f148098036 0x5be0b5816f030e 0x20220f1c22f0129) (w 0x26c42b14967829e 0x26ee133829a932b 0xd1c5df804f0345 0x27ce255884893d7)))))) (q (q (q (q (q (w 0x23f22bfc57f063d 0x37c6924aa58342 0x13ac5cd877c95cb 0x19244354b3390ca) (w 0x10242594b8f90e2 0x2fde2638bbf8216 0x2ccc4374caf971e 0x219c4388d631667)) (q (w 0x7dc3be4d058306 0xfbc2c98a969a17 0x260c4a48a978416 0x376e31a863912e2) (w 0x1a1c1248db11949 0x27d436587fb0b26 0x269448f896b127e 0x13ac27787350e76))) (q (q (w 0x37be31c877d063e 0x221c5b280d316b5 0x250c55184eb0976 0x37bc10585fd12d6) (w 0x25d25b2c6330c72 0x2d944b48941152e 0x2a5e31a86391bb6 0x12ec1f78cad1725)) (q (w 0x227445388ad09d6 0x2d9631b88a51146 0x2a5e5b2833f152d 0x24244818b831219) (w 0x23fc412890b1c26 0x135c5b28a97120a 0x65c1ff83b10996 0x88411b837d0a16)))) (q (q (q (w 0x1446b883350962 0x18cc263810b0966 0x1ac468285670c16 0x82c70a40518ca2) (w 0x19cc400873f063e 0x25f44c884eb067e 0x1444b98915115e 0x1ac430586330c72)) (q (w 0x21a2028c183195e 0x21c2328c86d0a6e 0xcf41a888671666 0x15dc2594a978306) (w 0x131c0858d710cbe 0x14454b8d0517ee 0x1cec1f78bfa80a3 0x35bc6ba4a9790ca))) (q (q (w 0x1d443fd8dbd1936 0x139427989a50142 0x1df418f85d3120e 0xc7a2e9c2e70c72) (w 0x21a45cd8593152e 0xcf41a8885110be 0x1df60c186350c72 0x241e35485970cbd)) (q (w 0x130c434853710da 0x21446b18b8f10de 0x376c4564a978306 0x8d41168d369667) (w 0x4d46ad80f30f46 0x221c0fb85fd03a2 0x249c4b58aa30ba6 0x18e44c089551076))))) (q (q (q (q (w 0x38c40858b330c66 0x1df454b84c90d52 0xfbc4a345d380a2 0x25bc39d89af0ac2) (w 0x174c1058537063e 0x2ccc31a86391c62 0x39522e9c0510d52 0x2d961f7858f162e)) (q (w 0x228c44e88a7100a 0x18d459985d31156 0x1fea2e9c0510d52 0x22b44028e55063a) (w 0x22ac45188a70d1e 0x1aa42e98cbd067e 0x14dc4bf45d380a2 0x26244548987067e))) (q (q (w 0x14435486490ba6 0xcfc29b89848ba7 0x174c4578d23131e 0x14de02886a90a4a) (w 0x38c42e08ce30c3d 0x225c7078913121a 0x14431986a90a6e 0x35c42bb89f88a6f)) (q (w 0x13242e9cbbf0aef 0x2a5c26485370cbe 0x2f9a028c0510efa 0xe0c09845378b26) (w 0x14de31a85368d1f 0x1df61de8b41048d 0x21bc12f84eb1a15 0x197c5a6804b0c42)))) (q (q (q (w 0x3704118887110ce 0xd3c5c7859b10ca 0x2e3c2cd8b550306 0x166c204425f8306) (w 0x35c411884088c43 0x131c54bc10b0966 0x2d9212fc25f1667 0x21a4436885f0b82)) (q (w 0x130c329886510de 0x97c1a781830c6a 0x2d561188d709683 0x2d045b2c4c9152d) (w 0x1272028c05104be 0x97e31b83ef0976 0x21446b1865110dd 0x69415446518306))) (q (q (w 0x3d4033813a8553 0x282e50583c49683 0x2e6c18f89d31381 0x358c433886f10d2) (w 0x18cc31c886110b6 0x357c32f49c18306 0x27041a884c70216 0x14433d85670c96)) (q (w 0x270626385768c97 0x165c32884c70ba5 0x12ec63c45d38c96 0x21942758bb08c97) (w 0x21bc5cd831f134a 0x18cc31c8d6310ce 0x131c4fc46398306 0x174c5fb8638971f))))))) (q (q (q (q (q (q (w 0x18e62fd86928ba7 0xd445c78c610cbd 0x194426185190d3e 0x28c428c869f0c72) (w 0x194608584b08c73 0x174a5d8c4c30a32 0x299a2e9c0510c72 0x97a31cce3f16de)) (q (w 0x299e31984eb1676 0x22842cd834f16ad 0x2545b78bac9143 0x2d5e325885e9677) (w 0x21b40c1886510d2 0x19ec0c1886f1c36 0x131c6b04bfb8d3a 0x217a5fdc34f17f6))) (q (q (w 0x21bc261886714ce 0x31860c188650cbe 0x340c4338a6710dd 0x2194630862110be) (w 0xd3c5fd818310d2 0x2e3c310865e94cf 0xd3c5fd8a67098e 0x93a028c0510ba6)) (q (w 0x291425145d38142 0x299e31b86350aba 0x1f525fdc6331b89 0x1e8a3eac5f50016) (w 0x3186009801b003a 0x31e634e869f12f1 0x275a656c1cd0129 0x147c26e4d0586b2)))) (q (q (q (w 0x1a4c253857889bb 0x15e62e08d64894f 0x42c534461f8c3e 0x21a430f88509a17) (w 0x14da30fc18310e2 0x11d425d83ef1aae 0x2524201820b0b22 0x25c45aa89f9115a)) (q (w 0x60c437898312f6 0x219c5ab88649a47 0x17044614b5790d2 0x7c42fe87e716d2) (w 0x2bc211842f0bb6 0x4d409c83ff01a6 0x8dc04783c9078e 0x1c341e684b10262))) (q (q (w 0x42c6858d711566 0x1a8435586ad16aa 0x1ab46918b571a92 0x251a057c1830696) (w 0x2d5450f8deb1706 0x210c4ae892f1302 0x2bc436898d12f2 0x1aac35683b30c66)) (q (w 0x21ba057c0510306 0x2bc263886d16ae 0x60c02886ab0d5a 0x1440c186a1195e) (w 0x21b430f886e815f 0x166c2cb85770306 0x7c61a5865f0b02 0xf1e4288b9b0a6d))))) (q (q (q (q (w 0x1e3c2cb89af11b2 0x13ac325825f10da 0x21a4432885f10de 0x7c426184c710ce) (w 0xd2c34841f18306 0x13ac32d886c879b 0x129c433885f0bf6 0x197c43784b90986)) (q (w 0x2ed443286370c66 0x7c40c188690696 0x187e23584168aef 0x15dc26383cd03e1) (w 0x16744d783c683e3 0x192c12f886d0f1e 0x21bc275886910be 0x60c1a588650cbe))) (q (q (w 0xd2c65788671a66 0xe7453f818303e2 0xf1e0c181f1195e 0x32bc1ce810b0e19) (w 0x2bc1e3818303e2 0x71c04a405180a2 0x113c28040af83b2 0x7c628f869a8307)) (q (w 0x2521e3cb350ce1 0x172441143cd8a42 0x192e0698b248aef 0xd2405782371481) (w 0x1c3615c8ab88d23 0x1a5a50fc0ef0f7d 0x53406843cd879a 0x26b45128c5881a3)))) (q (q (q (w 0x143c5ae4a41867e 0x1adc35d86e11806 0xc9c061831501e2 0x1cfc3fa89f5063e) (w 0x198427586731002 0x29061018a408187 0x198455186451649 0xb646024b5781de)) (q (w 0x17343218436976b 0x164c602c33f19ca 0x3d43ef4c598406 0x3d43e94caf81e6) (w 0x28944d64d2381e6 0x368a632c33f18ca 0x203c403873f145e 0x37642f986809a6f))) (q (q (w 0x326c4dc82b69aaf 0xfbc53242b78be6 0x1ee42b245f38416 0x29960d285329373) (w 0x28bc4d58b9715c1 0x15445f44b9787de 0x15845cb8bd90a9e 0xfbc51789ab0416)) (q (w 0x300c16983c2972f 0x257c18f4bd98d82 0x2b9657289cc92bf 0x257a5f4c3871a19) (w 0x6b4360495f9a4a 0xb946014d5f833a 0x359607a87c49ac3 0x8e26bac2d90789)))))) (q (q (q (q (q (w 0x371619d83650582 0x5560aa818f02cd 0x371419d81f306c9 0xe0c05383bc83e7) (w 0x23bc6228175037a 0x6f219dc66d0626 0x23be1de83bf05ca 0xccc160c2c10bc9)) (q (w 0x26ac59445e586ca 0x2fb419a4b299342 0x34544d64bed866e 0x2d5e27a8b569b8b) (w 0x15341f78d1d0ac1 0x286431e8a1e9a3b 0x12da50fc4ed0362 0xce225bc63d18d2))) (q (q (w 0x32b20f1c33103c6 0x7340994c698382 0x70404a4cad80da 0x1ac07a8cad0266) (w 0x3d407987dc9bb7 0x380607987ae9bdf 0x382e4c786d11195 0x97417882ff0129)) (q (w 0x143462b4e13842e 0x14b629683be98af 0x35d270ac00d0fd1 0x138c20e8a130372) (w 0x19845c9867109de 0x6225f4cbe91936 0x42c09b81350166 0x15342c38cd28313)))) (q (q (q (w 0x386e2788e029aeb 0x357c1df8d610789 0xc5c6d24d5f9936 0x36966af895f92be) (w 0x369271ac0970fd1 0x1d5c4a68833123e 0x20045a44e3b8e7e 0xf9a723c9711c76)) (q (w 0x394608584b31b9a 0xcfc1018a5f1795 0x1d5c39f8da494bf 0xcfc5a488011797) (w 0x7d613381f49cab 0x201a72cc2e71c55 0x396e2758b5d1c06 0x348c25d8a1f1119))) (q (q (w 0x34c19f8e5b1292 0x2b844e7880c943f 0x235447284eb16ba 0x20360698a1f11be) (w 0x25c46578e551105 0x236c419891f129a 0x2db4403480d901a 0x13ac5ae83ef0976)) (q (w 0x228c45688a7113a 0x12c41be850b101a 0x42c6e68189066a 0x2036263835117ee) (w 0x27d44d08a9d063d 0x287e1df874d0e9e 0x2e0a328c50b0ca1 0x198441288ff120a))))) (q (q (q (q (w 0x242448689031226 0x15c2406c80d112e 0x18ec4d945718e3a 0xcfc5e5471d8c7e) (w 0x23fe1898dc4904b 0xcd4285837d0d09 0xfbc69b810b0962 0xcfc33089410b26)) (q (w 0x25d4105897b1216 0x25a446e88a506a2 0xf1404d81bc9367 0x20041c383850eae) (w 0x296c2e68a370d9a 0xcea366c66105b2 0x1cd44d287410ea2 0x131c4d94a9d935a))) (q (q (w 0x3cc09b480d901a 0x167452e49b3820a 0x131c54b880c94bb 0x1f3e62287ce901b) (w 0xc4c5a8848b0a25 0x6143638ab90f4a 0xefc4fb82e505a6 0x2ca43a787a9078a)) (q (w 0x13b407781b1067e 0x27de25d894a85a7 0x42c72880f5026d 0x2fdc1a884c71366) (w 0x26ce4fb897c826f 0x239c09b82d3111d 0x25f448a89651096 0x20344b989b3115e)))) (q (q (q (w 0xfbc3b28412826f 0x100c4a58593172e 0x259449b884b13f2 0x239c4c289b312fa) (w 0x25cc09b8053115e 0x131c54b84c7101a 0xb4e6c286e0826f 0x203646183ef1171)) (q (w 0x59c01f84d90305 0x1e420c1c08302e2 0x3423c8c78f0c76 0x272c5c949b3820e) (w 0x26ce07989b29397 0x2d424fbc0a50a71 0x246c0614bcb891a 0x1d5c64d873f0d82))) (q (q (w 0x198427586731002 0x5343a2801a9237 0x25fc3308cdc8e8b 0x12ec5cb4bf79312) (w 0x63e0c78152972f 0x2f42657c4bb15fd 0x34e43414bd181be 0x63c1b54d2397c2)) (q (w 0x13cc652418f86ca 0x36161788d6c994b 0x3716230845f0d0d 0x6e41e180ab0a71) (w 0x2f2e06f8bca9ca3 0x2d32532c50f14c9 0x443e24b4d8b36 0x1e34697849c9cab))))))))) (q (q (q (q (q (q (q (q (w 0x14b45ae4d2f8f6e 0x1fd440089f50eae 0x396e69787fa8a5b 0x83c730c1fd0d6d) (w 0x27744e98a5a9cc7 0x26fc4fa8d469ccb 0x17342b44d478bd2 0x2ac4408456993ba)) (q (w 0x2ac2733c0451066 0x1cfc3678b310206 0x1cf45678ab09663 0x1e4c6fe8b2b0206) (w 0x29945ec86ed1662 0x299625e80e9036e 0x10f621e84430ac9 0xf7448f8ad710b5))) (q (q (w 0x143434243e187c2 0x217418f4b2b8cd6 0x1442734cd251663 0x19a427d4c439886) (w 0x2f2a27dc6870c7a 0x39ae0818bcb862e 0x37026d4c9a11b51 0x2f74341886b0bc6)) (q (w 0x166c1188a7a9cdb 0x13a4238853894f7 0x39c61fa84a49cdf 0x1baa4cfc99f05dd) (w 0x399c576850f0062 0x1a1456b8abd07c2 0x27d44d089ab0df2 0x18fc3228315062e)))) (q (q (q (w 0x301c3a6874f0ea2 0x12f407483411b86 0x13b473543e1836e 0x1e942884e678dda) (w 0x379455e4e6b8d8e 0x3fc5774de58e56 0x395e72b88a495df 0x178c4358dc110a1)) (q (w 0x1d5c3418bdd1b7a 0x2e4c3fa880113ea 0x219c437866109d6 0x39ce2cd88d89b83) (w 0x8c444a8c131699 0x325c4ba4895869e 0x20dc49189511827 0x17046ae8bdc9ceb))) (q (q (w 0x182c44a897512ee 0x25ec73a88a50cc2 0x37041f081371b82 0x82448d4dc1826e) (w 0x21ac1108de69237 0xd3c73988690666 0x246e48d80c29ceb 0x39d44288d6308ce)) (q (w 0x13ac5c988010eae 0x216c408886710de 0x182c358813710c2 0x374c3b486fa9ceb) (w 0x3fc11085e91562 0x1be45ea88fc8df7 0x1d3c3a881f91342 0xb9c6c78a611272))))) (q (q (q (q (w 0x26223b4c1b70682 0x260c19a83330df6 0x1da4456834f112a 0x12f4499884712c2) (w 0x3a41a0860b0956 0xdf41c383851cea 0x35bc6b946fb9b82 0x6cc3fd8b931902)) (q (w 0xd0455e8a61134a 0x31723b4c66101d2 0x2684701832109ca 0x39de3fd8b929ba7) (w 0x23f450989a509ca 0x16e46e9874f1582 0x39e607483410b8e 0x1d5c39f8ac111f9))) (q (q (w 0x82473c8aa71002 0x390c73dc76903f2 0x25441a0860b114a 0x2a9a721c8371246) (w 0x8846eac5e91baa 0x25d419989770b82 0x25ec721834f112a 0xe1437d8e750c16)) (q (w 0x1bee6e0837d070e 0x326c2968e511235 0x216c43088511ac6 0x1eb440087571022) (w 0x27d45ae850f0ffe 0x37062758b930fea 0x2343998e6305dd 0x394415780c30dc2)))) (q (q (q (w 0x12c29683bd17a2 0x1a0c2878dc10476 0x204442d886116ba 0x1fd44fa866110da) (w 0x1fec3c688010eae 0x13ac5c987ff0f5a 0x358c607891a811b 0x204442d886110a2)) (q (w 0x13ac5c988010eae 0x1a44f380c285df 0x25417c87cd012e 0x29bc19a8bad021e) (w 0x2b54408885b10c2 0x12c1a78e3f0d1e 0xe1c1c282ef0b3a 0x21bc436808d06fa))) (q (q (w 0x2b5a046c13710ce 0x1541fb812915f6 0x30e074864510ba 0x1e61a80070205) (w 0x4a2177c48d0ee1 0xbbc081452d80aa 0x13a45f28d390a9e 0x4a402a800714ca)) (q (w 0x273c3d68ab11b9e 0xc8c39a873d159e 0x6dc25e80e90682 0x30c4c140078d8e) (w 0x1a02ac8471266 0x1bb402a8323144a 0x24cc25e80e91806 0xe1c0db8961108e)))))) (q (q (q (q (q (w 0x38d41a084ab070a 0x19f40db8b390262 0x2ed446483410956 0xd0425580e9036e) (w 0x357c7338ab0800f 0x13b4594874f0dee 0x12f40748007111a 0xd042558961108e)) (q (w 0x17c43e94007870e 0x43c0fb82cf012a 0x1d4455e83c5175a 0x2ac437b86f91342) (w 0x29bc56a833501fe 0x1c456859d069e 0x2ce409883e106fa 0x12ac0db89f3131a))) (q (q (w 0x1bec0468341026e 0x156272877a800f 0x68437084430b46 0x326c5608aa71726) (w 0x1d443fd86831b86 0xd0439a89a513ea 0xc1c49240c38cc2 0x13d44e542ef8fd2)) (q (w 0x19f64428bf307c3 0x2af4347c20b12e9 0x20dc49189510186 0x139464647338682) (w 0x6cc0d084430b46 0xef45538b93055e 0x1d443fd86831b86 0xd0439a89a513ea)))) (q (q (q (w 0x8444ba491b8cc2 0xd0448d8abd13cf 0x10741098dd293e7 0x2a9c27284f30bde) (w 0x27d44e18e030d06 0x2896330874d0e9e 0x270c55385b505dd 0x6844cf8e25100e)) (q (w 0x28946e183bd0366 0x23041808a7b12ee 0x2af409881f713e6 0x1ccc452891b0bc2) (w 0x254407483410cfa 0x25e441c88371246 0x144434042ef8cc2 0x32343d285a30cfb))) (q (q (w 0x198441b89510d8e 0x1cd44fa8385070e 0x2e4c2728aa70886 0x47a399c9a50ff6) (w 0x2294051834f18be 0x1ccc0d98ac114c2 0x1cf44d28acf0ea2 0xdf40748341157a)) (q (w 0x2b9c6a988088e67 0x1bda48dc373173e 0x2fcc27a811f1c06 0x2974029891b110a) (w 0xcd407f80e90682 0x279c460491b869e 0x7dc34788a51236 0xdf41c181310e66))))) (q (q (q (q (w 0x1c4bd897905de 0x25aa003c6fb011a 0x80c20e408d8b82 0x35c60342ef8416) (w 0x84c10a86fb90ba 0xbbc3b9841d0402 0x83c37d86c485df 0x2ab404682ef03fa)) (q (w 0x168c22187790ee6 0x270c3418aa71726 0x1d3c28689f51342 0x20cc6338ba30e9a) (w 0x83e330894d123e 0x26844e18aad1a59 0x363c55f874f0b72 0x26943fd8c9885df))) (q (q (w 0xbac6018aad12d6 0x253448f883305de 0xbbe1c283870cc2 0x270c69688f91a49) (w 0x2afc3a785b91342 0x110e17382091b1e 0x8842e08dd512d9 0xd3c199896b112a)) (q (w 0x182c17784431146 0x19844a6891f1066 0x38244b8820f06fa 0x1c09b886512d2) (w 0x1a0429480ac85df 0x13bc6c885a300f2 0x27d44e18b931a5a 0x1d343a78753157e)))) (q (q (q (w 0x39456082e500b2 0x2ab419386db1806 0x1dc203cc661036e 0x39406b885d091e) (w 0x31c18b8770815b 0x149c05681230206 0x16942d186ed0d02 0x2e4c5f48c0309c6)) (q (w 0x1d443fd8c0f154e 0x1cf44d289f5159e 0x391c0be80790e6a 0x6dc4a6891f1066) (w 0x1e61c389710cc2 0x2b604b8bad1741 0x247c4198aad1806 0x31e1be8865129a))) (q (q (w 0x25c0b7814b1741 0x20cc45f899f06e6 0x364423b416f929a 0x33b406680f88887) (w 0x110c45f816f06e6 0x16d426f84ef09c6 0x2a9c5c982cf1106 0x1d443fd8d8f1692)) (q (w 0x29bc19a80c7134a 0x20cc03c88a3069e 0xe1c1be894d123e 0x83c1c18131070a) (w 0x21944b48e0912e2 0x25c40be896a80f3 0x2b9c6a98714818f 0x47a07ccb9f06e6))))))) (q (q (q (q (q (q (w 0x220c0708b490dfa 0x3fc52e805301f2 0x25aa07cc34f066a 0x228c07c88bf0422) (w 0x25bc03c81f7018e 0xdf41c1813105de 0x38244b881b7041e 0x4dc003886512d2)) (q (w 0x358c0258df2800f 0x15b203cc85900ae 0x1e0c32a40c7856a 0x1cda07cc6c717ae) (w 0x36a43d481b513ee 0x5be07484bd09d6 0x12f403c838d1225 0x1c42c890b1212))) (q (q (w 0x2f3446a4007826e 0x1c94657407991c6 0x238c72688d51c82 0x110416c8cf882fb) (w 0xefc64d8ac1005e 0x1d440ad84a5078a 0x1bdc37c87071356 0x34ba107c0e3068a)) (q (w 0x249a177c4350872 0xe361f183dd0ac6 0xa1223bc6f30785 0x363423f452784ce) (w 0x1b1c37687830206 0x14a61c283871806 0x1ffc33f87ad1b01 0x17042c8866f1402)))) (q (q (q (w 0x2d7a2d1c4eb0cc2 0x19ba177c5cb05de 0x16ec2d2c3ef1cb6 0x14e41778a1308fe) (w 0x1e0c275866118ae 0x1fa2177c8df0d8e 0x272442a46559a96 0x1bb64728661026e)) (q (w 0x14a6294846d11a9 0xbba208c4110f51 0x20845d68095012e 0x12f446b88d1103e) (w 0x14a2177c60b036e 0x1b3c3c68c0f1bfa 0x2e4c40087fb0eae 0x224c46b881f0c16))) (q (q (w 0x12f40db84eb0a72 0x21540db817d11ca 0x10420bec8e509d6 0x5f447284eb0cc2) (w 0x238c20882ee82fb 0x88411888e11bce 0xd3c1998a6f11be 0xe1c1c2813102fa)) (q (w 0x2154376837d0706 0x23942758661026e 0x238c025889282fb 0x5f4177c057068a) (w 0x14b20bec13710aa 0x114372441181ce 0xecc003817c8a53 0x156c252417d8cf6))))) (q (q (q (q (w 0x2bb437b89ab1b66 0x90c29481268a5b 0x1e345608d8f1bfa 0x20043fd87570d9e) (w 0x12f40db84eb1726 0xbbe17788548487 0x14b625e84eb0a59 0xe1c1c288d70485)) (q (w 0x2542f887c48487 0x20845d6810f05f2 0x237c6f384330b3a 0x29bc56a823111c2) (w 0xcd411082431126 0xdf41c188cd0666 0x2154275817d03ee 0x19ec09b800705de))) (q (q (w 0x39445ec455b8766 0x3643a887ab0d76 0x13ac093852d0df2 0x7ec10684bd036e) (w 0x156c1778b448be3 0xecc003813710aa 0x1554337455b8cf6 0x1e3406287fb0ee2)) (q (w 0x12346fe852d0f12 0x31625e84eb01b2 0x5f41a782431125 0x156c19e813710aa) (w 0x90e33d83b3000e 0x19bc29c85cb08fd 0x1d3c3aa89c30f5a 0x17c402c805f17b2)))) (q (q (q (w 0x1aec3c186ef0206 0x7ec06286c50d7a 0x12f450c850f041a 0x237c2758661036e) (w 0x207c0be80790c16 0xcf412188d711a2 0x4dc00388550ab6 0x224a03cc3b30cf6)) (q (w 0x1c2ad8079069e 0x11da03cc67b0766 0x2392062c0d90202 0xecc33d800700f2) (w 0x4060d986e080f3 0x19ec1d9800711b9 0x38ac434407980f2 0x21b4199823110d6))) (q (q (w 0xecc42a8d630096 0x5f61da837d067a 0x1724121c5e919d1 0x11de1be89fa876b) (w 0x387a0bec17d067a 0x27ea296c5e90b06 0x5f41be886f067a 0x156e272867282fb)) (q (w 0x21a42e08d5d1cd9 0x358c025886d0cc2 0x5f442a886f0766 0x1af62e08bc88be3) (w 0x1b161ef83e30ad5 0xfbc2e08ce31c51 0x173410389b88dcb 0x13244fc46ed94b6)))))) (q (q (q (q (q (w 0x17c420480790ddf 0x239419f88ac8de7 0x1c1e0798d648df7 0xf04544819d1a45) (w 0x1d5c3c6846f08f2 0x20043fd8d6913ea 0x1c1c43b89e90fea 0x234440f866101a6)) (q (w 0x37340c483ef11ae 0x170460e85ed0216 0x38c446f88e31c9a 0x241c37d8661067e) (w 0xf0603c833d0992 0x1fd44fa865116b9 0x1bec1e08805154e 0x1e419e84c9120e))) (q (q (w 0xf0419f88d48783 0x5f437983c1113a 0x1024377417d8be2 0x17c45aa86f28783) (w 0xb8465c417d82fa 0x1fec3db878a8be3 0x1a0a377ca5b0b9a 0x1bee33086f39aba)) (q (w 0x1fec3c687b71b5d 0x1c962e083ef0ce2 0x1af2372c58f0dc9 0x12c6f988df0b06) (w 0xd0408983451126 0x1af61d9817d1c5a 0x178c1be85c10df5 0x8c42bd83331c4e)))) (q (q (q (w 0x37cc19e86bd0b36 0xd141a088930096 0x37a41d9817d0226 0x21a20bec17d0766) (w 0x21bc436886b1cb2 0x1bee17389f08d7b 0x1984412880113d1 0x237c23b8e4e8e67)) (q (w 0x19ec17386bd1c56 0x1d4419d813088ef 0x1cd44d280110e82 0x3d40798327003e) (w 0x2574421886d01a6 0x7445c0833b9116 0x1ccc602888b118e 0x238c4c08b990992))) (q (q (w 0x21b4421895d125e 0x5f403c852508ee 0xc9a23bc6611c66 0x170459b82970936) (w 0x25fc57c830917ee 0x5f423b88e1130e 0x254c5e244779c66 0x1cd44d289bf0ea2)) (q (w 0x624069820b064e 0x26344c489830992 0x1e423b886f11ca 0x189c113447782fa) (w 0x27d45e28bdd0937 0xbac16b87f5137e 0x20142968201154e 0x22a44538e530cc2))))) (q (q (q (q (w 0x205c44f88ad1156 0x11de33d84771126 0xc9c1998af10e75 0xb6452f820306fa) (w 0xf141c381bc8c4f 0x1af61738c9b1b7a 0x1cde1bb89c513d1 0x1da410481f91cf1)) (q (w 0x33a41c28387112b 0x2054440887d13fa 0x198439b82e710ee 0x1bec1be85e48e6f) (w 0x119445883730cc2 0x225243ec58b0bd2 0xc4449d89171056 0xcd419980ff0442))) (q (q (w 0x33a41be8385070e 0x1cdc43e80e913fa 0x17a42c582e702fa 0x2b74566837690fb) (w 0x13ec5ee4377911a 0xccc4fa89ab06fa 0x49411086f50dee 0xa8c5f680ff0622)) (q (w 0xddc0ab86271192 0x3a44a484bf00be 0x2f8c098887d11ca 0x1494173858b0bd2) (w 0xa8e23b817d00f2 0x2e12188c1a907c1 0xe1c560867309ca 0x1fec2dd85cb070a)))) (q (q (q (w 0x269414b80c30ea2 0x38cc4c08b99064e 0x24bc4ae884302fa 0x263447180e90cc2) (w 0x374a151c4770546 0x17da1bbc9c31ade 0x1c7c64d8dbd1582 0x7e427983770e9e)) (q (w 0x17c51c853f0412 0x3a44a284bf0b2a 0x26244c382e711c2 0xa8c41f89591256) (w 0x1fe2151c47702fa 0x27c21f0c1b300b6 0x33a42dc83e11aee 0xf862c485e90cc2))) (q (q (w 0x30f427dc6fd0245 0xdda2fbc3870772 0x13cc0748cff07e2 0xf821f8c4bf0a7e) (w 0xdf419a80ff0bee 0x13941f8880717ba 0x227425f853f09e6 0x22a4330889301d2)) (q (w 0x226444f88ad1156 0x5f423b82a3102e 0xefc0bd88ee8547 0x37c1bb43e19936) (w 0x9441f8c2091a4a 0x1f6421387270ee6 0x2a405086170fc6 0x1e429283c50d7a)))))))) (q (q (q (q (q (q (w 0x171c2dc873302fa 0x2c0a23bc2e719d2 0x1dcc05480a507e2 0x19cc30b84e51aee) (w 0x1d3c3a989c30eee 0x204442d886108ee 0x5f433086fb10aa 0x17a467485c70b72)) (q (w 0x22521f8c2e70b16 0x22c445b881b1176 0x192c0b845f785ce 0x11f427f8085097e) (w 0x122c3c18bcf0c2e 0x1b1c26584e5084e 0xf1456081991aee 0x171c2dc80790a4a))) (q (q (w 0xe141c385f70e6e 0x33a40be86610df6 0x17a42c5846505ce 0x35dc23c88d4884f) (w 0x1ddc339861709ca 0x109c3a787531386 0x2e7c1b985c70b72 0x1cdc1be84650bee)) (q (w 0x198437d8385070e 0x162c2f48ce902fa 0x17a4674889505ce 0xe1c1c282e70b16) (w 0x109e0be86610df6 0x10c0238571049d 0x2b0458344658092 0x1f243e0875719fe)))) (q (q (q (w 0xf8c46886c51a56 0x149421383df07ba 0xe1c1c2846500f2 0x171c0be86610df6) (w 0xb9c2c585e919d2 0x30e44ff8c5287bf 0x109c1ef83f0884f 0xf7e33082e70b16)) (q (w 0x94430b8059160d 0xfc638f87d917a6 0x119602c805f160d 0x5f45f183df0261) (w 0xf7e151835105ce 0xb9c1c283871cf5 0x270c6408dd28ae3 0x2af42f3874f0412))) (q (q (w 0x15c406189fd1b7a 0x24ac470886b01d2 0xd441ef883f12b2 0xf7e33082a302fa) (w 0x29843a782091ba5 0x32439545f7878a 0x200426a873f028a 0x122c38086730fea)) (q (w 0x6cc6bb86e109ca 0x3a439986610bee 0x3261c383850706 0x2b043958c411579) (w 0x20043a786278e7e 0x3a433086731c06 0x17bc33f80c88c97 0x1442064c64b09e6))))) (q (q (q (q (w 0x1a04395885d0f3e 0x1d3c10489f51342 0x14941e28a610e9a 0xe1c074866100f2) (w 0x1b160be864b09ca 0x19f237acbf50ef9 0x19f6193873513ea 0x19840be80790a4a)) (q (w 0x123468a46fb81d2 0x7e4692885d11fa 0x1e9437d86fd8412 0x300c6bb86c70aa6) (w 0x198406486c50366 0x13942798387070a 0x19f2064c17d0c96 0x1e9437e80e90cc2))) (q (q (w 0x35dc36385ef0aa6 0x139406482e51806 0xe141c3864b09e6 0x19840be80790a4a) (w 0x326c5608aa48193 0xc541048a251b86 0x30c52f872b157a 0xd4443680e90192)) (q (w 0x2574497898711c6 0xa8c0be83df1086 0xb961a888508193 0x1cac544803110b9) (w 0x20043fd873f0f1a 0xf7e07484e50ce6 0x16243bb847d0c29 0x16e46b78ce90ffa)))) (q (q (q (w 0x1b1c3c183df1aee 0x1da42f486611806 0x47a2f7c387070a 0x9c27286bf1982) (w 0x380c37c8d6f0002 0x1d3c3a889c306ee 0x3a42f781b3078a 0x61c383850ed2)) (q (w 0x201c2398e6b184d 0x13cc2e38e030cea 0x17a433080010836 0x61c3838501d2) (w 0x3a427283df174d 0x9bc18a872a804f 0x20042a985ad0e7e 0xb8461e877b0fea))) (q (q (w 0x24a417586e10e52 0x27d42888c2684df 0x9c4948aa70fea 0xbac60186c70f4a) (w 0x19841c283870002 0xb5c0d0826e8003 0x1784013cc8109ca 0x270c70183bd077e)) (q (w 0x203c40387570e7e 0xb94074800117ba 0x22ac45485e91126 0x32440b8899113e) (w 0x5f403c85250cc2 0x26841f840c98546 0x154c2ea426f864e 0x1cd439d87710eee)))))) (q (q (q (q (w 0x349442e88fd091a 0x80c60186e10eb2 0x9bc0fc82090416 0x17a40748385070e) (w 0x14940be82e70b16 0x304408f426f80f2 0x1643a886f90e42 0x1caa08fc1b31582)) (q (w 0x34e413742e5977a 0x1ddc30886170872 0x47c60182e50e76 0x5f41be8385070e) (w 0x3a42f4858b05ce 0xef450e8d1e823f 0x17a4173817d023e 0x9be6a98c6a823f))) (q (q (w 0x25841a8811f10dd 0x262447288471266 0x324151898d115a 0xcd408588548193) (w 0xd4442a411f86fa 0x13946bb411f823e 0x1d3c4e186731ade 0xa8e39986610d7a)) (q (w 0x1d3c38f85d30789 0x137c041816885cb 0x38bc33980d310a6 0x216c33089c306ee) (w 0x165442f43df8042 0xf7c20dc2e507e3 0x254086814b0f9a 0xb9c29282a3012e)))) (w 0x4c41998221066a 0x213c4cd837d0706 0x43671f885b0e66 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95044101707478595036936650367910845509264387256557574),(3,9371954901322623270965),(5,14942159955973048942596),(8,102815948365981),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(19,1280648894834215741978554035055226562614319477620859427741235117498374),(37,132502493790265),(40,974901),(42,973058653721300478358670901314),(43,572019281593049113),(48,14056991003448674074683),(49,9740205143287027277828),(50,9740205152083120300036),(55,1044941228167471256),(56,92368641532036),(60,1008876143438897217),(61,140199075184697),(70,68727060930644),(74,95668115996806),(86,104465954095121),(87,869290396399902854),(94,8560230603689764896913),(97,28226666638433960599983164996951048839765021630470),(98,14623232119401330517482902300387385363),(99,886400735498763035597200678959),(100,72544035435826221182263361),(103,15503532188),(104,842259452048605331),(123,77380144857964064881901729),(124,2157848764453330850056594713403330192255145474539879792646),(126,2393604140929220610521119094079558),(128,970568567251504534098876243974),(129,152834129715218),(134,758324201961967306223195133981359247636630995788089433144846815789062),(139,6789181034780523896965),(140,14020088513050473963612),(141,102762421346442267177754649),(143,4228284440),(149,455615133428830169469295992983),(151,596749063320563530166000779398),(152,1523770),(155,1144037463540572278),(170,472949921383446610264605212812),(183,309514329408669446731498463249),(186,792376530320781444725915140127),(190,572022029566877753),(193,4543725268964838428998696873033861),(196,118759605084308),(198,65893578467996486855745682),(199,8043627195683057139858),(205,85837127659277656353087508),(209,106115422945446),(215,106389641527147773028442129),(222,1947304454500553425822304321011718),(223,1947304459941199242945950717706246),(241,7010591503260402761872),(246,124825206662251983023669283),(248,140203706245310),(249,8486358061202237882518),(250,91270472294443),(258,732891937394506636878170759173),(263,3133427579123855402170244827257285444032995334),(266,11419197076555677939049360733958707010131013451780),(269,11544101029),(270,11275640979),(271,106115490078874),(275,1324083581899038754),(276,1765467132109578274),(278,1040434329870950557),(284,1035923583082487970),(289,38388006967749042185756720),(298,584364827150657803404757401740),(300,14093884498194169970782),(303,102763085447249917576388681),(304,8560118005452542083217),(311,70729687574825176061419644),(312,2251510887994791519974630409420804),(318,1053947328648798370),(328,296760788041313190439944448717391366594693),(330,71636086715060426458071173),(331,11400650846886532259876),(334,6936768500367971164203),(337,6378301695488709287614897545629752281639527916105510309462022),(340,234973840262091569683185329389895085664624758602383364),(341,102762421305909871135760404),(347,11601918239148144921601668024386151288284230524964),(350,83569595031573),(351,1076457628526428294),(352,126455314186407),(355,108207679151342560238952546),(358,38388006945228295068098601),(361,20771337609745775615846075549136060422),(365,732891937394493123879929782280),(370,1029997547155075326627019014161),(374,13134568225872584187940),(375,5608382208891056234548),(378,1085464828586475654),(380,1085464828318040198),(388,309519165813126850280675516457),(390,5192925804921310035144062535073966),(392,314474552046588807581108772889),(397,77378373740823015798841478),(398,8539174250230955512685298392178741),(406,1044962121640100025),(408,12752191623),(413,21924453777252611123137004837669166626700049743896),(443,4649875533854165032661794198217658786698543108),(445,3726625148993387438105),(454,195720318050340),(474,38388006967746843094941741),(477,37783101313559911037378585),(480,15436882073),(483,37783433354957087979618340),(486,9445881488109552664710),(496,3568292111159958510854785162196822760781709318),(498,34155954888285161131450388),(499,109412279795844),(504,684609272814051352),(508,11953868503918762827780),(509,11953940561512800755716),(510,11953940565911115702276),(511,1144037465621479582),(512,1613956),(514,2194621922925888921612304527504330226430357436364415352836),(515,21878325319),(516,1884359),(520,693273021504043192437245681669),(525,69122938986869476434218618548186710033),(526,2271899778577775274351287710793772),(527,517249968956006826527591291397097729949702),(528,923326993851793540),(531,38387896309805346844172336),(532,58337681405925716353327257),(533,986377388634980484),(534,633902376256405123706953900166),(536,84630378686081858195890184),(537,8855446045268389003320),(539,309517654655852325396332036132),(542,13134550210374026240036),(545,4237311743859676034839742205266676305816174598),(547,129661279064764051601522700),(556,14899789977),(561,11806425149669892161553),(562,15952379017738503676527144149654249478),(563,11806425167262682382353),(564,140203907670241),(571,1961689336410100982770338669173896903231837637742738735110),(574,12396644407632368042000),(575,12396716465226405969936),(579,131956429430988),(580,123159329734800),(583,1787978535727161362),(589,21103076621985871698679991323070693382),(595,9445881514501724758233),(597,4612122914324245553177),(602,122060287819929),(603,115459721359460046180343870),(618,124826092304153396034289690),(622,1148538865956905117),(637,115153431197469574768541716),(641,121508988199065),(644,111225344855152483302449200),(649,1576329145188302878),(657,1080995317913796782),(659,11068816619138860818468),(660,2877899257575767162896),(661,1144042962843959422),(662,4686036006804967432240),(663,107598235323386771469148165),(667,107598788725701835930017828),(669,140754603065531),(671,37782326460230224478380057),(675,11806425149669892104209),(685,1711436586065551445),(692,37782658519622006639837229),(696,11602063196710704555098871376057536486190518312966),(699,37783101295542764218744877),(700,1607854894349164645),(703,28135032812431472718133781302013325607156880293892),(716,107900466719729889510457352),(721,172884213875433257170070192198125877534745),(722,2535603290470768222057908778115108),(724,13134581738870691110980),(725,2695449),(750,16108069036),(752,11363577191111498047513),(754,8486358061202238013608),(757,500914421643819640010762882085025894088710),(760,111225344864159682825560109),(761,2048741273108432201379575635451924),(762,13503584176538450182190),(763,93545788185412955661904504961401285077314253032161286),(766,94569274712101),(768,693273020692386448246155976724),(769,107900983327660189825122374),(770,1144046262788374702),(771,1035896641356144742),(772,1144045712696983726),(774,63477776521382655778766344296101273688),(783,99139628415845147576139784),(784,15637995689),(787,39555456352376892149073197488237010468536081129478),(789,309521886043776930734474993684),(796,1148519071391883408),(803,15643388478538002350130),(805,11602063168126985733740040445134069461921988550662),(807,1053968771273293926),(808,14496768095),(809,1085491219751436457),(810,584364524956096389544552931462),(813,2535603291981925496576195246571593),(835,1720444884026638398),(836,841892317138444206068432543769),(838,77682044239927205229428905),(839,1008859096646230053),(840,8523265045302850273414),(849,9445818464107209556049),(850,140203907358895),(851,1153061707910226104),(857,2028404381750012634529708617285636),(858,14352044320389790793794),(859,14499438098204019703812),(860,10441154401987918348292),(861,14647012050793696116740),(863,14794766178158820032578),(864,14610172612439680614406),(865,3318039),(867,15089787958356128956422),(868,93394131737694472273362980),(869,3481897),(870,11602063180378978631385550788314982820713412624390),(871,3547417),(872,13134590743870720876589),(874,3252489),(876,3219725),(878,3350797),(879,128451984121095870547787811),(880,14462598659850004201478),(881,309054892253195809515466024032834398810279675540062212),(882,37783433377473435775082532),(883,459406197741830160),(884,129661795582611912733114394),(885,19948530537359028045004804),(886,38388006927212794832330793),(887,38388006922709196346040365),(888,1148524020469555354),(889,38388007008286936792924222),(890,3568522172612098959252764297435630521502826504),(892,3449113),(895,1711436586065731685),(896,3219739),(897,855787295844180131),(899,729669461565677620),(900,3514653),(901,3547421),(902,311994440469385969397242396678),(904,15938536383717355175986),(905,3481929),(906,128657491853396),(907,21103786607843360405955800021114101766),(908,3252519),(910,37178453918299658727628836),(912,3449129),(913,13134617770966043172905),(914,2535603291982036217573034150141972),(915,3547433),(916,3219755),(917,11363577186163293044761),(919,3481901),(920,3547437),(921,21104029944759379108411043335368843270),(924,38388006873144859285667876),(927,3547445),(928,3383611),(929,14056968457410037825562),(930,65893984287358909412515987),(931,193137991266184144307630505990),(933,89070240825351),(939,3547457),(942,3252549),(944,65803276402610448316462843953429069830),(947,3449161),(949,3514697),(951,1085473624947933318),(952,15237560108916392214578),(953,14610298737421724516418),(954,2150173130585465956269840052797468),(955,3481969),(956,15053020595190753755202),(957,14499618272979467206722),(960,3285329),(962,107598567396306946577735716),(963,89070240825416),(965,13134568225872584286281),(966,3449173),(968,12581233460404688822340),(970,756693807639068712),(971,1144003375592931454),(973,84628054292737532555853841),(977,89070240825444),(982,3514721),(983,1035916984536039526),(986,2535581007550060963601474855968804),(987,3449189),(988,3121509),(991,240188780625134525141582323732),(993,1153054010255016105),(994,89070240825396),(995,84630378686068663586553864),(997,864780198695960640),(998,729666712316706840),(999,29230902565526147099770555262764960634806340812806),(1001,89070240825468),(1002,20937592543552548705730212672303054852),(1003,2292184664666116057855129167724617),(1006,1008895386771816544),(1007,89070240825428),(1010,37783433399989785114329138),(1011,4612172439626294001684),(1012,842268248611356806),(1013,596752992329490790159773663372),(1014,8043699253277296517204),(1015,756690502862282780),(1016,995415926790119594),(1017,279807698323486981245152862244),(1019,1715907196317270064),(1020,217897094025047192737782349832),(1025,3137845),(1026,1080956277935153192),(1028,1053965472738410592),(1029,92363809038361),(1030,94563704807468),(1036,58337570675921678262050950),(1038,1049465168356835430),(1041,37783101313563760603562032),(1042,8782597818727640525625098340900870),(1043,62129722654765),(1044,62870636635070970534658181),(1046,13134545706773861965860),(1047,17614096554156082120614530692296097798),(1048,140200350539946),(1050,2109598406346506581414622848909320),(1054,13171524772660922433586),(1058,12349391007),(1062,6899911038818682273926),(1067,77378373727306169065906310),(1070,14647012061241271173124),(1073,102762421292397422382063641),(1082,37782326446712828526501913),(1101,140200283291802),(1104,140203236196521),(1113,104465953988767),(1118,12953542695),(1129,65893984296366659362726035),(1132,140753059504297),(1140,107599010140683813456879657),(1141,71949171246499636506070957122147057689),(1142,881506399244266231986234236964),(1150,3434420939639462207996009697555111797843869700),(1151,302093036513242584691908190244),(1152,68173277896725),(1155,1085494518890561720),(1164,7121285480700699680902),(1166,7010591507659456061598),(1168,107602884456841599544631369),(1170,71333523232275341860118673),(1174,56523776100114064710279313),(1176,415961757322706005379592093700),(1178,732891031327367254858969456648),(1180,26598766346968594762637317),(1182,1080925486777180185),(1191,132506252411004),(1195,128108607373352),(1197,12580931688989460824084),(1199,983017480915924713164960407558),(1201,69516998146478318352146457),(1203,70730425507637967457575008),(1225,11806425149670295011373),(1226,11400574281844173340708),(1227,8892371076208808763528),(1228,633902378027508749007809142960),(1229,1013405584475791494),(1230,584365431650461100515561529484),(1231,2271823009066154195719340926566406),(1232,3416373),(1233,208915598770235),(1234,3449141),(1235,15772393628),(1236,2150158270771006118228631549427716),(1237,3416405),(1238,1387141124581662756),(1239,3481957),(1240,2924853),(1241,102814874542227),(1242,9924645567924050903044),(1243,9445881516150992199897),(1244,14056905430107817541668),(1245,6936768500367971418155),(1246,77380144848956862405681289),(1247,3383655),(1248,15638257817),(1249,3416445),(1251,34156213151735780800331821),(1252,309521885637894506920878211097),(1253,38388006873149807692021792),(1254,1387141124581662740),(1255,3514709),(1256,140753059455160),(1257,3121461),(1258,309521886043754398440942379028),(1259,140753059119257),(1260,1013416030708703366),(1261,5192928266292323163424881217085574),(1262,11363649243757330972717),(1263,11363446580124630491177),(1264,8707732492637753811089),(1265,12752191635),(1266,1013405584475758726),(1267,1008859096646262821),(1268,1711436586065502237),(1269,106115422822557),(1270,732894659137843769623208861704),(1271,25692367130158954212229145),(1274,3383679),(1276,14497136793),(1277,12752191641),(1278,2576175540341064627133942006718505),(1281,7121298999746992775321),(1282,1153049062452764825),(1283,37782916796574630708224025),(1284,37783433305411993916342304),(1285,1589806406348177440),(1286,37782916774043986577195040),(1287,2535519103596072255525511036608534),(1288,129207650459804),(1289,2150158270771006118235229424582662),(1290,106390084249003342833516576),(1291,1004422574141300882),(1293,2576168112700718175857000131002448),(1295,314465182133603517159004471328),(1296,725163659357847616),(1297,95668115996756),(1298,16120375857754640685805397030660630346688238596969655420747782),(1299,797230050293841964),(1300,2531629),(1301,14020088513050138288157),(1302,85838345315523856779345932),(1303,3416421),(1304,17114644705),(1305,34155881083312061513310249),(1306,9445602263832808628358),(1307,37783433354926297895436300),(1309,1044941228167471240),(1310,1044962121707094182),(1311,855785095612883094),(1312,4685765761137155350569),(1313,106114617516182),(1314,2924885),(1315,869299743993495686),(1316,11400556267445663858724),(1317,140754603065537),(1318,1013416029299327112),(1319,15975132598552018321428),(1320,101166412488854),(1321,1607853794636169308),(1322,15385147560759205765140),(1323,3121493),(1324,208915598639163),(1325,1711437685778587693),(1326,8892159400978538594440),(1327,2398355981899217051668),(1329,106115221471290),(1331,294662374184427781890899476500),(1332,106115422945430),(1333,8560118009301034098824),(1334,1148524020670529670),(1335,102816686661801),(1336,14056991008397483294782),(1337,7121289990348714803359),(1338,6085460710890110692861538700902412),(1339,140200283406486),(1340,32644797613768524131876905),(1341,127005405552804),(1342,58337054131054968615149713),(1343,140754602959038),(1344,1148522920890466438),(1345,103366643802285),(1346,111225344855152482161369129),(1347,141294761148480),(1349,103366643671197),(1350,106179065807071620372715647736749119029252),(1351,208915598639155),(1352,725165861937872960),(1353,309515538777341534515153371156),(1354,1607815856854024228),(1355,14496899225),(1356,37178306330818128227246116),(1357,842268248611332230),(1358,1416228001496883671478506718241116601255657478),(1359,11585127269531094761514),(1360,99135754527523827993837585),(1361,37783433251347905049411613),(1363,208915733127276),(1364,111225344855152483302244369),(1365,2535603290470878943056946906439748),(1366,8052879203663587305158078852440070),(1367,309512818362206000576156958740),(1368,84628386424216047893815318),(1369,1040437627063500934),(1370,123709756735686),(1371,1711436586065731629),(1372,311984466277949301900057903110),(1373,9445602264932320223377),(1374,11363577186163292930073),(1375,309521886043776919737614073881),(1376,1441187617638129681),(1377,869295894830383238),(1378,114861087508179586827198500),(1379,12349391001),(1380,11363460092572981370921),(1381,940942028867007175288410570788),(1382,2629913),(1383,3514649),(1384,119859250946199),(1385,71334187369106840803901597),(1386,104465954054307),(1387,102761941677051505598177305),(1388,12752068761),(1389,693275741144415474181533311001),(1390,84627943648315082530856985),(1391,562999987106652228),(1392,102762421346446116274118676),(1393,1143983581363347525),(1394,65969186483454131038848320650711703558),(1396,140200081891487),(1397,102762421346442267177951261),(1398,693275741587177865995402526740),(1399,12752068631),(1401,107598567396306945705582628),(1402,11363487112520337137684),(1403,89766911556991165378666532),(1406,32644797613770173600669737),(1407,106389641527147773028802592),(1408,250093207523047756379608817689),(1409,257511175282179366483094929416),(1410,127006345199785),(1412,9445602261634255159359),(1413,314470925970277396722475245613),(1414,124829560440674535284203621),(1415,93392766444406249623814152),(1416,1144019866924556313),(1417,106389641527147772021833753),(1418,106389051208817216625811481),(1419,14056905430107817787460),(1420,1582186420220897410657437207363590),(1421,869292046472691846),(1422,26598766346961997491544072),(1423,37783433377477285340905520),(1424,89466672332408328712167432),(1425,15532644956004581916740),(1426,37783433282890696774795284),(1427,309521886043754414385807376404),(1428,126033911292098154231930900),(1429,14093884494344469831742),(1430,68175425511449),(1431,12544339963460102823956),(1432,983017480915924713164624674820),(1433,1384601),(1434,14056905430107817787428),(1435,37782916828106975730884644),(1437,1148519071727353990),(1438,812120101421584147896101838865),(1439,217894373831281602579136675848),(1440,65288783381671362860032133),(1441,132506252411049),(1443,138665304511891020929669693448),(1444,1711437685778554909),(1445,1711436584387567645),(1446,628946084029554744529723523241),(1447,309519165960714326864380141609),(1448,227807566732857310913233305620),(1449,15101313174),(1450,15503532185),(1451,38388006855146403896139805),(1452,14351864145614343290884),(1453,66497819940297229447889030),(1454,14093884498194169839678),(1456,1387141124380196884),(1457,12953542822),(1458,15100879001),(1459,507612242114560930430376452229),(1460,131949784834093),(1461,254446340193222683494319122582185859870757734928556038),(1462,15385147558010628513860),(1463,140200551514246),(1464,869292046204256390),(1465,762618217914952253392118120472),(1466,3791270979592536053018604915250385118984011782),(1467,92362533871653),(1468,309517654655852345187742687268),(1469,106115691053190),(1470,8782738970489298747239170568298504),(1471,104465954103465),(1472,972878685320454292),(1473,20771662138204163540983990606809604102),(1475,2109509264084285687177835008262164),(1476,77380661380310575825158317),(1477,77380661164111403284799648),(1478,130307162087642),(1479,1622169),(1480,17614157431096965618529854730591666182),(1481,208915733127260),(1482,1582186419313723367543556622385158),(1483,567608270036834116992248358965404722601990),(1484,131952670539813),(1485,756688303839027224),(1486,1058450378654703789),(1487,1058450378587480221),(1490,1715902247910801428),(1492,8154384221869138354346),(1493,7010605016258240872572),(1494,12752191647),(1495,14497136735),(1496,17114603673),(1497,472949921420412164803229081740),(1498,19647110842789501572743188),(1499,11400637310795862392858),(1500,869295894830407824),(1501,34897455101275552323147618288940118525485949198342),(1503,15436808345),(1504,114860497212360430954651668),(1505,108203214782563847118823462),(1506,108203546859990918712041510),(1507,9408924951217289167008),(1509,3394597273062768812051),(1511,128657491853364),(1512,12544200349672429494291),(1513,732894658104826098746225098777),(1514,693275741697817789794676277265),(1515,2576128492272046993798200480104454),(1517,2292179711696442697310855957446664),(1518,14093884496544566927422),(1519,684609272277508120),(1520,2576145827663652890332513010057222),(1523,107598235323386772274618404),(1525,37782916823603376439337033),(1526,1035929080640585878),(1527,12544222866021097381913),(1528,9445602263834016809120),(1530,84630378686081857726087176),(1532,12433402761948549922820),(1533,1711436585864274005),(1534,1711436585461456925),(1535,2271892346101135253292025345753104),(1536,13134568225872584024105),(1537,119688341966159519812812806),(1540,19647221536769141228437524),(1541,93393356740225405496360968),(1542,10330573028832560971783),(1543,11806353092075854307345),(1545,2497853622196183023341002566227418882366447622),(1546,9445602263833077088390),(1547,693275741697817784297118154772),(1548,257522056795314166893839196185),(1549,1008859099062509593),(1550,2576168112700828914875934930616368),(1551,14093884494344469569567),(1552,111225861386506195044180016),(1553,12544222869320035377172),(1554,13134590746069945851940),(1555,14093884496544566927454),(1556,14094316844858177626215),(1557,1211524377943007266),(1558,14563639392),(1559,123151275696153),(1560,1053962173263708200),(1561,14093884494345543311407),(1563,1860053724232704050),(1564,1720444884832141391),(1565,14093884496544901898271),(1566,517249969199395741771411336494911381028870),(1567,11363577187812761837593),(1569,58159404127992294759079410113970380820),(1570,11806208973589243617321),(1571,11806208973589243486233),(1572,58336906516562834594365585),(1573,8032705742153564118512365650313222),(1574,106389641527148872540528717),(1575,69516998200528111151783961),(1576,12544182333624384331796),(1578,141295700672576),(1579,106390158035981287140532256),(1580,309521885785414416314422108201),(1581,13134568226422339739683),(1582,2150158270771006118239079124484100),(1584,128657491853412),(1585,11806425149670295011369),(1586,38387564029691549584793636),(1588,783714856385847430),(1589,128657491853436),(1590,7084234326977460740137),(1591,102761941677051505597947923),(1592,633902376256387104910263582854),(1593,71334740861516989100040349),(1594,89464347826477860678557704),(1595,980472087565787576298069237766),(1596,141304357847136),(1597,254443782487278882599412736104065745586019662980874256),(1598,1531274456747122755),(1599,1585320401323098191),(1600,14020088513050473832525),(1601,140200686059670),(1602,58337681405931763935740038),(1603,115457101795695841719967806),(1604,11806208971939439124497),(1605,1153061708513804422),(1607,77380661164105355500953734),(1608,12544200351321898524740),(1609,144294678971646624732516993322805027389446),(1610,1032473428561955796012945842181),(1611,170159960854643537020378042922129953071110),(1613,11806488200064675471401),(1614,132506252026009),(1615,2048768509300306193827614299308036),(1616,12752191527),(1617,49187399129987718734547296325957074952),(1618,20771459338869648520338351395581739057),(1619,1711436583582261277),(1620,12986944727638819987479),(1621,13134563722822712401961),(1622,55616823408919120069165201),(1623,106389641527147772827476000),(1624,9445818463007429754991),(1625,309519165554800374005033672729),(1626,869290396399935622),(1627,37782510914145868839198745),(1628,111225344864159682825420845),(1629,12416155688),(1630,864783492264173621),(1631,140753663361148),(1633,309521886043776930733535469588),(1634,869298635421351964),(1635,8265010643660253265948),(1636,37783433377475084706750505),(1637,126455112343653),(1638,1085496718316232877),(1639,1715902247910916132),(1640,123157718237248),(1641,107599010100150317097525289),(1642,169882935853115),(1643,37782178872757490272149529),(1644,12953567382),(1645,37783433354930696478933028),(1646,309521886228262369925215436841),(1647,14056927951404959334480),(1648,37783433377478385121165392),(1650,37783433336941040000933929),(1651,2892057),(1652,38388006967750141965828144),(1653,2576168112700828914875934930878544),(1655,1049406888602738713),(1656,37480869827131057157414937),(1657,855787295844049043),(1658,13171358105386828988441),(1659,12348547111),(1660,25942680003083386629978382538154258800297690316804),(1661,131957033074791),(1662,558493086595227673),(1663,126033652970117782038814745),(1664,1711436585461579853),(1665,17114603718),(1666,140753058996377),(1667,2190750330402161762012256058769428),(1668,96718234970215894076465177),(1669,106115422945433),(1670,11806353092076257083423),(1671,65893578467996486855803026),(1672,89464679944441726964629529),(1673,693275741697817783197606526996),(1674,11400637341584805478450),(1675,92367298666521),(1676,558486489525461017),(1677,170157966931520221232220264438032161382406),(1678,2109625644956638054969594528473124),(1680,732894658104826097096957657113),(1681,34894767849227468224415885537433830870050612051974),(1682,119988322805682997972582406),(1683,111225344864155832655675433),(1684,77380661164111953778901168),(1686,980563363679120083354257047618),(1688,1153061706903568568),(1689,1153061706903593144),(1690,14093884494345342271579),(1691,115758484605769024583147556),(1693,11806353092076257058841),(1694,982954919263072627079889969158),(1695,19608344260406572436250161416688418884),(1696,1157548262489571424),(1697,14315015690164528848900),(1698,1582216129874555527191914881269764),(1699,1022576860198437436877838008382),(1700,1769607),(1702,90673421260580225223573545),(1703,208915598630941),(1704,170161456580979378439659007933887854034964),(1705,986392784616775837),(1706,1711436585126076501),(1707,519972560624373217060128007931353023217730),(1708,309521886043776935682948923472),(1709,7969822190145161576581),(1710,210565000568940),(1712,980486897386778786308777385990),(1713,864783497632882741),(1715,71333560125763489614766213),(1716,37783433377473435439538224),(1717,983017480915924713164960333830),(1718,56826413396900891879309452),(1719,208915598811243),(1720,1360025),(1721,170158797617887948390144828080598986915846),(1722,13134644787066249257001),(1723,21103644591356310488466182758950109190),(1724,732894659137843769623208861734),(1725,1393944954803470532306562123364968728857985028),(1726,309517654655852331994207133737),(1727,106390084249006641368006681),(1728,106390084249006641368277017),(1729,633898146602654643219579928720),(1730,56826413392396192471875724),(1731,141300197212256),(1732,11363446580124294914068),(1733,1801509126556827678),(1735,11806353092075854364697),(1736,208915598762029),(1737,1144006672784990233),(1738,37782916774040687840886804),(1739,1153061708514517151),(1740,13577312604388730216457),(1741,267426182052122370021991555097),(1742,309515538777341526818572050452),(1743,107598382910851808959569961),(1744,982954919004746136508650536964),(1745,881506399096678750455733854244),(1746,435612607512698110753791309850351847579654),(1747,108203214755541699262816303),(1748,1032469801304868079467978063892),(1749,980563363679048010365646946333),(1750,314474552895314696800511041572),(1751,7221379650771543236786418746949652),(1752,208915598762085),(1753,126035128867282862048190484),(1754,2535603289261842402443279603408941),(1755,9408924951217557668016),(1756,1153049063056744601),(1757,693275741144415467583859531796),(1758,11806425149670294986793),(1759,126035128867282859900444708),(1761,11806208975238309609497),(1762,210015244378174),(1763,534845713757813220527953805444),(1764,83566440718357),(1765,102763269914690654201880605),(1766,127005942374550),(1767,84628386370172851560062996),(1768,693273020434064477219409018897),(1771,14056991003448674394150),(1772,14093884496544902397999),(1773,455614528965879823710009999493),(1774,1153061705091391647),(1775,37783433323401100503883788),(1776,77378373745326615694647430),(1777,11363649245406598373396),(1778,8052879209406021841815715455377414),(1781,141294761050176),(1782,15436857494),(1783,8264871014483444801632),(1784,7121289991997915218074),(1786,13208440776058035019814),(1787,1148524020469555370),(1788,115457101795695840645857311),(1789,21103563432003405450316180622955118598),(1790,12544200349672429264915),(1791,1153061708514181295),(1792,69519212080070323577323622),(1793,15385147558008480768020),(1794,684615870421245976),(1795,9445602263834016809136),(1797,881490083615948128473408380981),(1798,309521885453440587977176940564),(1799,141302344581184),(1800,141295700803648),(1801,455614226734465457947457683590),(1802,842268248611356805),(1803,4686036006804967432228),(1804,1062279495530088269697377804308),(1805,126035128817723472588546068),(1806,8486367059600433004593),(1808,869298642468110380),(1809,1157548810836099116),(1810,14093884496543895527471),(1811,105559827619865),(1812,107599010140684363212816420),(1815,1711437685778685997),(1816,16106987561),(1818,842268248611274769),(1819,1148550411701649592),(1820,4612235519711247114276),(1821,1072094460515257851687804936221),(1822,92366560895049),(1823,1507463),(1826,12987512183940916576288),(1828,20771479613850100410064573185057562677),(1829,11363649242107862163476),(1830,1080956273908154417),(1834,6899861492624369156148),(1835,67706044459344344820129817),(1838,58032165966646245971009561),(1839,2535603290470620616562527376277529),(1840,973040820109890091590711558148),(1842,38388006913677255932002349),(1844,8052879203663255250247354920517636),(1847,106389641527145573804253216),(1848,102762421323925919114043412),(1849,17181761705),(1851,230905965682780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296213 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28344e1841b0379 0x43427985c71902 0x1984292885b0e66 0x8841c3838505ce) (w 0xc22086c37d0666 0xc261ee89270b22 0x6f427985c71419 0x25c18487330546)) (q (w 0x8d40868109012a 0x38fc19a8333046e 0xe141be82e70a4a 0x2e6c193410d870e) (w 0xf7e33988010e7e 0x2843bd8c750451 0xb9423b83c50bce 0xe14173874f0e3e))) (q (q (w 0x1e4292817d0546 0xddc10483268453 0xf7c27282291342 0x5f442d86610ace) (w 0x31d435c814485cb 0x122c33f80a109aa 0x1c9c1148477078a 0x1fd440089c30eae)) (q (w 0xe0c17386610ce6 0x5f41518733070e 0x1dca0a2c0790a4a 0x26844e18d6f1cd2) (w 0x37c0a284e50452 0x159c0be82e501e2 0x4341a883f110b6 0x217a0a2c07902fa)))) (q (q (q (w 0x2a404d844707d6 0x320450687ff037a 0x1ccc0a284f30b8e 0x47c086835110b6) (w 0x3240be80790a4a 0xe1c1c282e70cc2 0x270c4f488148137 0x93c09d871f01ea)) (q (w 0x2544f2859100ce 0x8dc11a883b0e96 0xcd41998109020a 0x10440884c906a2) (w 0xdf404d8043008e 0x1984064817d00f2 0x3814553404185ce 0xb9c1de874f1386))) (q (q (w 0x43606981888137 0x5f43638c3b0bee 0x38d4493883b0cc2 0x5165728c64823f) (w 0x13241a88e3f023d 0x237c0a2813100f2 0x249c46187790ee6 0x1704272883b110e)) (q (w 0x2a9c3398d6f0bda 0x1a0c71789e91902 0x1d3c4fa89a11386 0x19840be83bd0e9a) (w 0x170446f411f85ce 0x10408f809a828b 0x2174551404182fa 0x4ec07a889310e6))))) (q (q (q (q (w 0x8404b80671806 0x8d43ca809513ca 0xccc0848105046e 0xdf41a88e3f066a) (w 0x132444c88170cc2 0xb5c01889308137 0x1e341de83270946 0x6b40ce874f0e7e)) (q (w 0xc5418b88010ff6 0x27a44e58e030c8a 0x198407784f51546 0x5ec17581bc823f) (w 0x2d741de83bf0bda 0x20044fa87570d06 0x2a9a0bdc6610fea 0x224c08f817b100a))) (q (q (w 0x10440b88510136 0x3240be80790a4a 0x109c2ca893a8083 0x10444f82e70137) (w 0x314423240418cc2 0x456021811d022a 0x45412780471bf5 0xe142c88c5b163e)) (q (w 0x1edc3c68727070e 0x1d5c1e28ac10ff6 0xb9c33086711002 0x159c46f81158b82) (w 0x32403c852502fa 0x2bdc688411d8082 0x104c0d086e6823f 0x1fec3ab87670786)))) (q (q (q (w 0x684062419d9002 0x13943b98a130d76 0x11bc23c819d0cde 0xfbc08f8bdb03f6) (w 0x179c0be84bf00be 0xb9c2c88c1d0bda 0x235408f820d0cc2 0x159c468881f11be)) (q (w 0x324020811d028a 0xf741f1855c818b 0xc2441d8570823b 0x47e2b38525022a) (w 0x82c184883b105d 0x2af464084e5062e 0x26844e18e030e56 0x27f46de85e70e9e))) (q (q (w 0x1e406280e9023e 0x10433080c902fa 0x26e33082e70136 0xc5c10985471261) (w 0x1cfc3958abd062a 0x229c55388010eae 0x3161c38385100a 0x6cc18a821311f9)) (q (w 0x1cac55e85ed0342 0x1d5c39f86831b86 0x2a9c3fa880113ea 0x19840be8805114e) (w 0x31444f8899102e 0x5f4020809b1126 0x2545a0801e8083 0x8dc11a8109020a)))))) (q (q (q (q (q (w 0xd4471f8333066a 0xf845ae409b86fa 0x1fd440089f50eae 0x534041801e818b) (w 0xdcc116816b02e2 0x231c19d8a9d0262 0x22ac4c08b990d9a 0x222c471895d1086)) (q (w 0x26c062867309be 0x238c399888b03a2 0x1e4292886d0992 0x210c455866102fa) (w 0x2b7200fc92f12ba 0x26e0d484f5041e 0x1d443fd8ac1083d 0x26045cc8abd134a))) (q (q (w 0x24bc4ae88431156 0x1d5c31340c591c6 0x13cc27280c4823f 0x22ac1c283870c96) (w 0x238c497895d1086 0x30c5cc8abc818b 0x24bc00f88e3018a 0x104455884312ba)) (q (w 0x239400fc0c902fa 0x369407a888c8083 0x19c4d087510276 0x1f4c04a871f0e42) (w 0x4240828d7913ca 0x88411b82351306 0xdf41a88333066a 0x21244b08933108e)))) (q (q (q (w 0x2232062c4c905ce 0x3bc1a8813b03a2 0x27b4193805301a6 0x268426482e70416) (w 0x36f43a887210e9e 0x1e40be80c51306 0x22b4064886f0082 0x31da062c01f131a)) (q (w 0x33f402040c98342 0x7e00f88ad018a 0x21542648351120d 0x1e41e088548083) (w 0x31600f80790082 0x6a407184fb13d1 0x26e25f809a828b 0x146c4cd8275025d))) (q (q (w 0x13fc04285410a96 0x2e7c1b98bcf0902 0x26c43b412f9042 0x22c42618ab5025e) (w 0x235c46f88d50dde 0xe0c09888e1103e 0x102403c86a906fa 0x1fac1b18166833b)) (q (w 0x12ca0dec0bf0066 0x83e55a812f0656 0x8a64fa8baf16b9 0x105c5c98db11721) (w 0x1fd45608c471936 0x8a402f874d0ec6 0xfbc56f858702fa 0x12140de4229897e))))) (q (q (q (q (w 0x25417a8a9b0f8a 0xe8c1d2810f1336 0x44097820f17da 0x2ad4114813106e6) (w 0x234403c86a90986 0x21dc46b881f1042 0x1bbc458817d0622 0x67446a88df11c2)) (q (w 0x67620480c5003e 0x4c41b98d53025d 0x4be354837d0706 0x32920dec6bb0191) (w 0x2db434183bd0b52 0x1d944fa8757145e 0x100c20987630eda 0x2b7c458812f065a))) (q (q (w 0x237c2c983ef0dda 0x182c0be84c3120e 0x165c2b3866100f2 0x21dc02f84bf11a2) (w 0x207c46b88d50136 0x224c00f80c5033a 0x158442e883c8137 0x172c2dd8c9f0ee6)) (q (w 0x35f456f80f101be 0x21a42c983ef0be6 0x218442d88111736 0xc9c5c98645092e) (w 0x1edc39f87fb063e 0x15341f785610f7a 0x5f44358b9b10d2 0x1edc2b040c58cc2)))) (q (q (q (w 0x1ce433986430ff6 0xd4432f412f8cc2 0x312107c4c9033b 0x26c1e0886b0b1a) (w 0x38543e640c580f2 0xdf46bb8cf3012e 0x16ec27282b70d06 0x4bc11683730b96)) (q (w 0x4c44298d7d1a6e 0x1b342c983ef109e 0x2e6c4348733153a 0x83c408885b10c2) (w 0x1aa4305817d0a4a 0x165c2b3866100f2 0x31600f809b018a 0x12143c38067017d))) (q (q (w 0xbd404a8a9b020a 0x2a2c5418e3f17da 0x441b981d106a2 0x7442cb820e83a3) (w 0x1b3454e88b90262 0x250c399820b10fe 0x217c49d89171056 0x1aa40be8525018a)) (q (w 0x31604d8079003e 0x2b3c36587510de9 0x1cf439d89a50772 0x12fc0748abd13de) (w 0x120463941d180be 0xdcc5cf8d5318c2 0xfa42da81d10bfa 0x1e4c4008ad7154e))))))) (q (q (q (q (q (q (w 0xdf41c1811f0262 0x221c41d853f09be 0x47e1bd84bf16ae 0x8240fc81bd167d) (w 0x47c0e88645091a 0x17c25f80e9070a 0x152a08fc37b1076 0x4c43f4848503aa)) (q (w 0x297c06188c30bc2 0x20ec4438d49023e 0x3a403c86a90986 0x14fc26f8b5706f6) (w 0x249a08fc17d097e 0xdec4aa811f06f6 0x36c42798d72823f 0xe141c3864b1582))) (q (q (w 0x269406187510ff6 0x250c0be820b157a 0x47c49d89171056 0x30e04d801f018a) (w 0x83c062c597177d 0x1e442884c90d52 0x2b4a08fc0c3003e 0x714006803d05ea)) (q (w 0x21422b854b0802 0x2e7c61885d90902 0xdf41c1813106e6 0x6cc4cf403d8d52) (w 0xf46e183bd0342 0x389444884c3156a 0x1e445484090dde 0x227c40b86610c16)))) (q (q (q (w 0x14fc26f8b5710e6 0x33fc403874f097e 0x22740be88a707de 0xc5c1098214807b) (w 0x2a9c52d8db1062a 0x1cfc3fd872b157a 0x310a042c7930f1a 0x36c435f8d570f42)) (q (w 0x21434489a50ff6 0x1bdc403803d0ace 0x149445383ef19fe 0x205c330860b00f2) (w 0x13cc074889f1132 0x227425f853f09ca 0x26c061811f02fa 0x30b44a7403d803e))) (q (q (w 0x7c01e80858a4a 0x79c24d401f80f2 0x27d45e28683008e 0xbac16b845b137e) (w 0x385c2968ce10fea 0x17a42e08661154e 0x7c11d803d8b06 0x23f406484628137)) (q (w 0x1cac109820110ba 0x24ac47080c3957a 0x684080411f907e 0x36bc3228b6a8203) (w 0x1cfc4d58a2f10c6 0x12fc074880f100e 0x9c1df41bd87de 0x1d5c4e18e03077a))))) (q (q (q (q (w 0x17a45ee880f100e 0x21ba013c0e90cc2 0x1e42b3809b0782 0x7461e0886a838b) (w 0x55c199837d02f5 0x2d5406782311022 0x1e4292834f03a2 0x27d461c801f02fa)) (q (w 0x19842e08aa70fea 0x2d544c4417b838a 0x7c0e2817b10de 0x1d5c39f80c282f7) (w 0xccc1108bc50f92 0x5f41be8385070e 0x7162928c2c8187 0x211c2c181bd1291))) (q (q (w 0x12ba0dec9611266 0x1cac39a8d470806 0x2f74343863f0a16 0x5f406181bd0bd2) (w 0x258449988470b06 0x7c1a78079038a 0x26e04d817b11ca 0x30e1be85e30de5)) (q (w 0xd3c11883330af6 0x327a0dec59b0cc2 0x36bc2ae80d901ce 0x71625f83ef0b1e) (w 0x26c00f81bd11c1 0x8c408f41bd8b82 0xdf41c283870666 0x68453d811e83a3)))) (q (q (q (w 0xef41df85ed059e 0x2af40fb81d10d06 0x27d43ab873f1872 0x2a9c3fa8801069e) (w 0x5f433085c1037a 0x47e04d817b003e 0x232416783730ca9 0x26943a88993077a)) (q (w 0x16c40fb884915ea 0x18141d882610b5e 0x15ec1be82cb012a 0x33c1188333108a) (w 0x239442483b3069e 0x23944c480e90b36 0x19ec0bd809b023e 0xf0204dc01f02fa))) (q (q (w 0x21a408fc0790ace 0x5ec5aa897e82f7 0x30fa0bdc01f10d2 0x19840138bdd1006) (w 0x1cfc57a40018002 0x1a0c130880f03ee 0xdf416580950bc6 0x8c419988450af6)) (q (w 0x9e2cd834f1c7e 0x5ec074800112fe 0x249c4aa88df0cc2 0x149404d89831076) (w 0x600f817d00f2 0x261a04dc11f10d9 0x7c436809b16aa 0x84c05688fc8137)))))) (q (q (q (q (q (w 0x210c3958abd062a 0x35da056c92f12ba 0x172c27287e9012e 0x2e4c6d8888b118e) (w 0x1fec4f48a5b154e 0x4c411780ad134a 0xe0c1c283870666 0x24bc4ae884306fa)) (q (w 0x2b61a78e3f0cc2 0xa9471285b51ab9 0x2a6c1b982cf0192 0x1aec46383bd077e) (w 0x7dc1088213144a 0x2af40988315062e 0x257442185e10e56 0x38fc0748661125e))) (q (q (w 0x2b4188888b069e 0x47e0be801f11c6 0x36c408085cb00a9 0x38941df8aa71726) (w 0x26944fa87510ff6 0x5f4056811f0e6a 0x24bc4ae8843003e 0x9c4c388e30cc2)) (q (w 0x238c330809b01d2 0x7c000898d1302 0xd3c26186528003 0x7e03c801f004f) (w 0x1562ce86a911b1 0x2382000c01f0001 0x172c337401f80aa 0x194093407989e6)))) (q (q (q (w 0x44404a406581ce 0xc5c190409b809a 0x1b412e40ad81be 0x5ee3568db8823f) (w 0x12aa0bec1d91891 0xd2468541bd8682 0x7561b9874483a3 0x384a0f3c34d0c71)) (q (w 0x346ed41f9802e 0x83e2c18b0a8413 0x2132114c33f15f9 0xf8c64f422d9c7e) (w 0x8de1988c84846b 0x1f5a127c3411559 0x14447f42618b12 0xb2e31b84b68547))) (q (q (w 0x2e5a16bc0511aa1 0x23c14842e58b26 0xbd66e28d228523 0x3e2184c6370809) (w 0xcfc5da40f998fe 0xcee10587b48623 0xa421b1c5851a39 0xb4422142918846)) (q (w 0x402888548747 0x299c20588d4874b 0x21dc27a8b25163e 0x34c38385c10b22) (w 0x131c6e6818911be 0x18cc47288e10216 0xb9c19e80510c6e 0xec61d280010c92))))) (q (q (q (q (w 0x1444498b5511c1 0x19241d283b10773 0x1fdc4f443b18002 0x6241be870710ee) (w 0x131c1738dcd13f6 0x23841dc83510216 0x1924028863311ca 0xe961d283b10002)) (q (w 0x1b9a068c10f01a1 0x104c30881a10bda 0x1d5c3b587db0786 0x1ef43dd87b708f2) (w 0xec61f7855d17b6 0x239432485a30229 0xd14173805111ae 0x14446f8001074a))) (q (q (w 0x17c1d841158002 0xb9c3248635097e 0x23542c883a5068a 0x239408a88df0b82) (w 0x196a08ac00100a2 0x23542a184bf09be 0x237c5a684ad1336 0x8b405e8a3d0afa)) (q (w 0x20843058a6f066e 0xd3c11880cf0b36 0x196c27981c4845b 0x39ca0e2c5c1097e) (w 0x166c1a7822d0d1a 0x239447081151126 0x18cc31b80510c92 0xe9433d83b30002)))) (q (q (q (w 0xd141a08892822b 0xd16085886e845b 0x21da1d2c5cb0ab9 0x1c1c28584bb0f7e) (w 0x62425888d501a6 0x131c0208dcd11ba 0x238c47083510216 0x192431b811510aa)) (q (w 0x11c2b740418002 0x1ee433940498092 0xec62c3854d0ac2 0x2a9a01ec6490079) (w 0x33742e08643166a 0xee6330833f0b22 0x353c6d885cb18b9 0x2004388855f0a5e))) (q (q (w 0x198402888250f7a 0x443243c18b26 0x236a1e1c85500a2 0x241c5df40418082) (w 0x228c10583b912de 0xecc09b897116ca 0x14400083510cf6 0x104028800112d6)) (q (w 0xada020c3c3098e 0x353c34185cb1b62 0x2094400880f154e 0xee419f866100a2) (w 0xc4c09842b78416 0xf7e2408cb08787 0x284c02e81ad1605 0x20046d88c931a9e)))))))) (q (q (q (q (q (q (q (w 0xe1c41284e709ee 0x236a02ec593070a 0x45447141ad8002 0x166429b438791b6) (w 0x100c46f83ef0b26 0x130c2cb8907065a 0x224c470805f097e 0x6b432488db11aa)) (q (w 0x26a21f0c041070e 0x1e406c84e50b76 0x270c250849d0aba 0x104c3b289ab145e) (w 0x165c483832d0806 0x17c25f85930986 0x23841f7820d03f6 0x235c46f88d51126))) (q (q (w 0x21446d881f11a2 0x18cc31a86370c92 0x1041c383e1035a 0x2162e68dac80f3) (w 0x236c0008649003d 0x35ea00fc079070e 0x14dc2ae8c5701b2 0x26bc3d58dcf0822)) (q (w 0x1e3c3c6846d0d9e 0x6dc12f88350f26 0x12fc1f7859309d6 0x235444988dd00be) (w 0x234446b88df11ca 0x18dc11688db103e 0x7c02081ad0c6a 0x8c41a788ea80f3)))) (q (q (q (w 0x12742ce88e10f26 0xbbc47186370c92 0x12fc1f784eb036e 0x235446e81150002) (w 0x1e446d88df11ca 0x7e0208113003e 0x164c1f685cb1af9 0x16ec267877480f3)) (q (w 0x6b632284370e72 0x3841e08645168d 0x17c10583410352 0x4046018dc28353) (w 0x27d43ab8e251582 0x1fd440086b70d76 0x2e4c18a831707e6 0x19841a08739025e))) (q (q (w 0x34520fdc5930416 0x836028824f10ba 0x97e5818d61143d 0xa9c242851b1445) (w 0x664064854b0a8a 0xecc003834104be 0x253441980510cf6 0x1cec4d7852e8193)) (q (w 0x1334064824f041a 0x6b426180c98eea 0x19842928341163a 0x25bc354859300be) (w 0xecc003820b0772 0x16ec2a680790cf6 0x25ac0fd84df059a 0x20cc4a6891f127e))))) (q (q (q (q (w 0xb2a127c0510002 0x6a402e880f01fe 0x20cc1a08e3b0782 0x6a6105891f129a) (w 0x12e40d481ad0191 0x16ec0fd84df049e 0x159c2a68409059a 0x253441985250682)) (q (w 0x164c02f8661123e 0x82c1dc896f0d52 0x1e433d83b3000e 0x144000893f12d6) (w 0x1c6c64d8ca28193 0x200400587570e4e 0x2e4c18a831707e6 0x164c1058739025e))) (q (q (w 0x12042ec8c728017 0x153c1068798825f 0x1c520d4c77509f2 0xfcc09781a90996) (w 0x2534419852507d2 0x4be44184df123e 0x133438a83df0d01 0x16d42dd87750996)) (q (w 0x22fc0978d7d1a6e 0xee44b7866118b2 0x82c2c98079035a 0x1c292894d123e) (w 0xd04028867b0766 0xc4c5db89ac825f 0x1dd409884d10706 0xd0409785a1199a)))) (q (q (q (w 0xecc00385250082 0x247c4a680510cf6 0x25bc3308c59117e 0x4be03c820b0772) (w 0x2c097805d056d 0xd04064896d0b2e 0x17c48f894d1066 0x1aa449f85930082)) (q (w 0x25ac10583b912de 0x19ec1d980070002 0x9c003400b80a2 0x25bc028867b0766) (w 0x14400088a3007a 0x15ec2e080c2804f 0x154118896f0666 0x19ec1d98007069e))) (q (q (w 0x166c33080510002 0x2c451802712da 0x144000897112d6 0xb645814001803e) (w 0x25dc1a78b048017 0x30dc39a401f914a 0xf62ec8630804f 0x2272003c051000d)) (q (w 0x251202ac5890b16 0x15602a88a90b2a 0x21202ecbb302cd 0x122c59240c38422) (w 0x16fc3bc40c989ca 0x6a6271812f8ba2 0x3840d6cb0f064d 0x83610589ac83f7)))))) (q (q (q (q (q (w 0x93e10585931816 0x25d44b4837b11b9 0x21dc1b988b084bf 0xb2e33086fe856f) (w 0xb365a480e11749 0x3792177c20b15e9 0xe8c36088010e7e 0xef40d081b305a2)) (q (w 0x190c2b1432d9b86 0xe1e2728c908707 0x1aec42e81fd063d 0xe8e00887ae83fb) (w 0x8d42b08d7b0ab9 0x19844b04387870e 0x19942ad43b99872 0x40c36187488783))) (q (q (w 0xf7e2798d008207 0x31f4331843f0d7d 0x26ac339867916da 0x2b021f0c9c30782) (w 0x29fa1f8c79b159a 0x1ea46bf43f38d3e 0x18f4507440194aa 0x111467c4145828a)) (q (w 0x4a40ad80a30046 0x2cbc3c986cf0e16 0x13d407189e90cf2 0x33e2202c145008a) (w 0x129405180230882 0x1c2c3c6812902b6 0x101440087fb0d9e 0x51402284f501c6)))) (q (q (q (w 0x270c59789e8808b 0x1141e2874f1356 0x29fa022c4f501c6 0x1fe20a2c8c11c46) (w 0x1641c780d90206 0x21e000808707e2 0x1d206cc7810e09 0xb61438285005a)) (q (w 0x3222081c4db142d 0x35bc1ef8a13187a 0xbe42ce8630850f 0xf141bb874e871f) (w 0x6cc17583f19272 0x6ce29f84f301d2 0x14fc27980e907e1 0x2a0c5ce852287e3))) (q (q (w 0x22c415b834f160a 0x11447182e11c9a 0x235c1be82ad05c2 0xdf41f9404591c6) (w 0x8b603d822c880b 0x30f20bcc1790c01 0x1fec143440b8ff6 0xa1e1e083410ea2)) (q (w 0x12fc6cd863d0e49 0x1a7c73944118b1e 0x49c11e856c8827 0x18c40c088930b02) (w 0x18ec2da8ab9071e 0x2fec33c82cf055a 0x20840008d8f1412 0x12f40db881f11ae))))) (q (q (q (q (w 0x1d5c3d389bf09d6 0x1ea44e187b10d9e 0x142c20288dd1b02 0x238404b85e30d2e) (w 0xdf434e86950bf6 0x199c50441278906 0x14842fc8bcf024e 0x1a54645850b0a3e)) (q (w 0x20841be869d0d2e 0x237427584bd036e 0x359c72a4127880a 0x393445882b70b6a) (w 0x342433c80d1059e 0x1d5c4e188771b1e 0x1ec43d480d301c6 0x13ac0db8d810802))) (q (q (w 0xf841e08d8a81a3 0x1141e2874f1386 0x34428581850d36 0x6dc46b837d0002) (w 0x10cc46e84eb097a 0x4c40898405024e 0x1b540328aec808b 0x37f46258caf0a52)) (q (w 0x1e343d68d8f08ce 0x1fec3ff87570d9e 0xe0465986731002 0x10cc022866706fe) (w 0x207c46b8113024e 0x237427584bd036e 0x116089822d080a 0xd3c032cd310cbd)))) (q (q (q (w 0x28a455e40d18b3a 0x49e1a082031a9a 0xf20c0c25f1281 0x229201ec483060e) (w 0x10cc63c80d10302 0x6f41be81858226 0x8f60228341080a 0x148c0938567003d)) (q (w 0x68455c82a70562 0x417085c907e2 0x25440d9860b06fa 0x10140de88371246) (w 0x304c00f425f8682 0x1fa404885230ace 0xdf4212825f1182 0x20dc491883912a2))) (q (q (w 0x13d4442860b0262 0x10140de83410a7e 0x404158802c84bf 0x172439d83f10e5e) (w 0x5146f286dd05c2 0x2e7c3b987790ef6 0x4c41be80010b42 0x20dc49189510366)) (q (w 0x13d444284f309ca 0x6f41a0823d0a7e 0x25d2016c405008a 0xac4093801f138e) (w 0xfc40d08ab90572 0xdf400082e10b92 0x20dc49189510366 0x7e1a08405037a))))))) (q (q (q (q (q (q (w 0x24746b3844d1051 0x2292040c081069e 0xfc40cc80811826 0x1bdc0bc8ab9055a) (w 0x33cc3ee802106ee 0x23043f4801106e6 0x97c34d8521003e 0x20e4074837d0002)) (q (w 0x248c4a881b30262 0x13d444284f3106e 0x6f41a0823d0a7e 0x202200fc405008a) (w 0x2214016801f09ba 0xd0429f84df09ea 0x10140228131037a 0x101402281bd1836))) (q (q (w 0x6f41a08184803f 0x26943fd8287005b 0x7c1bf83810bc2 0x6f44a88923106e) (w 0x7e202837d008a 0xa1a022c1130459 0x2d0c6c941018ff6 0x1c32093c4c30002)) (q (w 0x1f0437b856d02f2 0x15343cb802106ee 0x262c08782210b06 0x2c1419a8333130a) (w 0x212c1be834f15aa 0x3a4028893712ca 0x26120a2c53f09e6 0x6cc0a288af192e)))) (q (q (q (w 0x25944258127131e 0x25f41d98b11126e 0x400f88e7037a 0x51425f894a828b) (w 0x263a0a2c01f0002 0x17844d28101024e 0x25f40a2837f0702 0x25944738937037a)) (q (w 0x7e000801f1096 0x25ea080c4ed02b1 0x7c472414587e6 0x16441038248830b) (w 0x8b6245849e8367 0x8f62d882c50a45 0x51212fc47b0a71 0xf44644287897a))) (q (q (w 0xcd41888c6b0cba 0x12a4456851f0bf2 0x34464586970d2a 0xf6424869d197e) (w 0xbac0438cbb0669 0x5e40918ab901fe 0x211c074834106fa 0x21e00f800112c2)) (q (w 0x9bc14a815d0101 0x1a46b3836506ce 0x2e743f4817307d2 0x2b5c45683731756) (w 0xb3c17388c91572 0xf1468484670c8a 0x26844d587510e56 0xd6c04386f70df2))))) (q (q (q (q (w 0x211c1a0837d0002 0x6dc00f89611092 0x22b457781228103 0x302439e82e7159e) (w 0xd0400f837d0bc2 0xc54375415d81d2 0x1be4056872b0246 0xf143a787511342)) (q (w 0xd0404582ad1272 0x7c499884701d2 0x1bdc2768b288117 0x22c0408087111a) (w 0xf44c6815d11f6 0xa1c0c280e90682 0xdf400f8145036e 0x7e000801f1322))) (q (q (w 0x6841ef83c11879 0xcca01ec3bf077a 0x11d41fd4081874e 0x1a5c34e84330b82) (w 0x14e435a850b0eb6 0x19e4073843f1b02 0x29545b687ad074e 0x1d3c3aa81311386)) (q (w 0xefc33186650cce 0x6dc25e84eb1392 0x44c46b88d111ba 0x13a47384087803e) (w 0x39e1088af28117 0x21a0a2ce5712e9 0xe9c098415d837a 0x61631f86fe82e7)))) (q (q (q (w 0x1edc3ab87fb0079 0x71201ec01f0f7a 0x18ec32086ff14ae 0xfbc2c78adf0aba) (w 0x11a451841c5897e 0x25d40de88de84df 0xa562c28940850f 0x267c67f87c11b4d)) (q (w 0x5144a0823b07de 0x1534028883712a2 0xef419681a1052a 0x248c305801f1b86) (w 0x139404b883712a2 0x5cc01641a189e6 0xb63a789a10bc2 0xb40d08c2f0a7d))) (q (q (w 0x21c41c89771916 0xa1c34e860b02ba 0x1a54194865e805b 0x17ec2bd84a702e7) (w 0x9bc016869d0b2e 0x15cc195865e805b 0x130c5a986930812 0x14641f98d030d3e)) (q (w 0x170449089408343 0x22941a788a104df 0x254441b833b007a 0x17040ae80871246) (w 0xb40d08433050e 0x37fa016c01f0226 0x22b2043c0951502 0x28c44a484131a32)))))) (q (q (q (q (q (w 0x25ea0aec02d11ca 0x3fc53b41a19a76 0x25ec4568ab1069e 0x1be417785e10262) (w 0x6843a787511342 0x2394074898302ba 0x7e022802d003e 0x7c000812711cd)) (q (w 0x26440de88e6805b 0x4016897d0002 0x17040e2402d803e 0x261401e894b024f) (w 0x212c016898f1322 0x400f893712ca 0x41d9801f1622 0x1a410c803e803f))) (q (q (w 0x19bc31d8784805b 0x1a61098da0807b 0xb842f888270c21 0x173410882ec82bb) (w 0x268431f89dc8343 0x3424170874f157e 0x35c73041bd8b9a 0x27344d686e101ca)) (q (w 0x1d043ab873f02ea 0x1fd440082df05a2 0xc4c3338671157e 0x1dcc3328d2c838b) (w 0x167434e89d0850f 0xe9c0684295869e 0xa544b481c50262 0x20cc4a6869d11b6)))) (q (q (q (w 0x28c20e2c01f123e 0x6f446d42958826 0x25ac4b7829512d2 0x7c4b881c5003e) (w 0x25c42e6896a837b 0x7c451801f037a 0x27320dec01f117e 0xeea0e2ca5913a6)) (q (w 0x380c3d442a78b82 0x13440728214856f 0x19c40f485a70182 0xd7c4e689ad14b2) (w 0x1d044d089c306ba 0x199c1df874d0e9e 0x138c20540c18626 0x71460489a509de))) (q (q (w 0x7c46d4215939a 0x9e40a9889a858b 0x43c28f8523173e 0x2c140688bad0d2a) (w 0xe9c5378a770d2e 0x8544b742ef869e 0x3041be838101a2 0x253413f82ef0262)) (q (w 0x6f4162891f1066 0x228c14a8969036e 0x61419042ef803e 0x48c37b89a11386) (w 0x3fc49f896b0982 0x25a41a7813114ee 0xe0410a4123852a 0x1a744b781230182))))) (q (q (q (q (w 0xa544b481b705de 0x247c419894d04fe 0x6f400f88a3058a 0x1fb2091c01f12e2) (w 0x2494016892d08a2 0x1f7c041821905fe 0x38fc6a98b3b19e6 0xe9c537801106e6)) (q (w 0xbac39f857e805b 0x170437f8abf1002 0x2534068896b12de 0xa544b4891f1066) (w 0x2df44004185803e 0x14c49f86ff0982 0xbc4117825d12d6 0x8560db834f003e))) (q (q (w 0x25b44b582011c71 0xbfc3708a7b0d6e 0x247c419894d012e 0x86410a8b3b0432) (w 0x1a744b789e30fbe 0xe041988ad5030a 0x6dc060837d06fe 0x6f413f829512d2)) (q (w 0xd3c48f8833129a 0xc4c333801f1146 0x236c441802d0262 0x7c451834f037a) (w 0x236c6e480e501ae 0x44c4b8812301a6 0x13c457f402d803e 0x35e2eb80128183)))) (q (q (q (w 0x59a072c20b04a1 0x86c01d803906ea 0x76c05781368073 0x264400089128247) (w 0x2b120c2c3a70722 0x8ac0fc41bd8b9a 0x8562c98cd283f3 0x27d46fa8cf717b9)) (q (w 0xb740d94251937e 0x108c21785de8367 0xd741598682852b 0x7c43842b38712) (w 0xf12175c00112e6 0x9d46f842ef8362 0xa82178c373196a 0x277213cc2791032))) (q (q (w 0x17342d243078626 0xd7c0bf86848623 0x354c469417f8716 0x7d611081f48653) (w 0x2f02195c4c70271 0x1dfa196c9ab1386 0x1e74289433b8eba 0xdde2e486788683)) (q (w 0xb5617482d51425 0x233a1c4cb170cdd 0x244434e8e0f000e 0x31432f43bf9c22) (w 0x2452062c351098e 0x29241924007800e 0xdec062885887c3 0x161c3018c0087d3))))))))) (q (q (q (q (q (q (q (q (w 0xd9a1f8c0510a9a 0x2a0404386970322 0xfce30f86308323 0x9921fdc6671b69) (w 0x10060fb8211144e 0x233a202c07b1ac5 0x2434484889707d2 0xfca1f4c9031222)) (q (w 0x17342008a2700a6 0x15343c585610b6a 0x243c38989af0b0a 0x1c57089b70f1e) (w 0x233c07483ef09d6 0x2164485890d1226 0x131c26189031212 0xfa42ce865f0972))) (q (q (w 0xfce1a783e99222 0x225c1f4835118d9 0xfa6467890d07e6 0x1ffc07189cf0949) (w 0x240a1f9c4f50cde 0xefc1f4440b8dca 0xfa61018248877f 0x104e1a8810b14ed)) (q (w 0x10dc38e8643078d 0xa242208564878f 0x1734710441b8b9e 0x109e2ce8d04883f) (w 0x854219c5cd14a5 0x10de35580c4842b 0x4b4084876f07b1 0xcc4355865f19b2)))) (q (q (q (w 0x356c6e3412d86ae 0x110621b896e8663 0x2a7c09f81411519 0x291a221c66d06be) (w 0x111e1ed83d303b2 0xdda219c4331ae9 0x41c259437789e2 0xc945148288820f)) (q (w 0x2b2a226c20305ba 0x1572228ca2f1386 0x6f222bc5c10b1e 0x6f64e18a2f040e) (w 0x6a633981a90ce1 0x262a231c07b0059 0x5b2232c001005a 0x1a5a0b6c37305e2))) (q (q (w 0x187434b44678d42 0x1764327851f03e2 0x32b40f341f18bae 0x79a234c34d020a) (w 0x47e1a6822b023e 0x115a236c41311ed 0x1a74062446f8f6e 0x262c000890e88e7)) (q (w 0xf541cd8b7088ef 0x13b458a447987b6 0xbee17d83d28903 0x198447b83971315) (w 0x69c6e844978cce 0x24404981e0834f 0xd601a80be8937 0x1a5a102c2dd0409))))) (q (q (q (q (w 0x303c3e7449f874e 0x7c062886a8943 0x129e000898b0d3a 0x7ee260805f03f5) (w 0xa82253c4a712d9 0x32d4178827502be 0x291c67987ae895b 0x280a258c07f0106)) (q (w 0x4b225bc3710722 0x243c420806d16f6 0x4b448744cb894e 0x82470044cd894e) (w 0x13345bd832f02fa 0x132c51d8a6b04c6 0x243c1a3830b1082 0x132e305881d094e))) (q (q (w 0x243c305881d0259 0x2bac4b6412d894e 0x34c192873d139e 0x1004131832f0266) (w 0xd1c185897f0c16 0x1441ce83990246 0xc4c4208b7b00da 0x243c096839111ee)) (q (w 0x132c44488e1094e 0x48e4a2860b103a 0x210465a881d00dd 0x132e305881c825b) (w 0x1824068c39d01a1 0x126c05d86310b5e 0xc2c07b860b025a 0x16bc6c140bb921e)))) (q (q (q (w 0x2545748609084a 0x126c26580f70176 0x182c2928841025a 0x129c48783470616) (w 0xffc6f640bb8246 0x2f4304832f085e 0xd1c18586310c52 0xe6c1cc884116f6)) (q (w 0x3a46ce40bd921e 0xa64462896d1312 0x2dec43580b704ca 0x23841c888f71082) (w 0x2f1c1ec83db017a 0x243c1a3830b0176 0x1494253897f0246 0x2f1c29280bd061a))) (q (q (w 0xc2c05d83d90732 0x2074253890f068e 0x129c48786ab0c16 0x2f653683cc8177) (w 0x87413d81f10549 0x2c42d881030032 0xd9c35286950d2e 0xf5c42081911bee)) (q (w 0x2ec253890f072e 0x129c1a4890e81ef 0x21ac16689888247 0x22a4105833d0246) (w 0x48e470897f0176 0x243c07b898b1c0e 0xf5207bc889094e 0x21043b783951166)))))) (q (q (q (q (q (w 0x262a096c4a7121e 0xc3c09681230322 0x129c487884101ee 0x3bc4b640f79112) (w 0x332c59b86c9064a 0x238405d88a90416 0x23144bf85cd09e2 0x222407b836f1312)) (q (w 0x291a07bc4a7121e 0x48e1ea83db061e 0x74c65a8a4705f5 0xd2c091c3710246) (w 0x2104253890f01ee 0x20fc5c1894481ef 0x22a44bf89591256 0x3dc47b86670176))) (q (q (w 0x243c355898912da 0xe4466c40bb894e 0x262c03d88a881ef 0x261c47080570686) (w 0x2d3a096c86b0176 0x199406441918b92 0x3cc07a83a28193 0x142c204845883e3)) (q (w 0x11d419687a90a62 0x251425d80bb130e 0x25b44c480d309d6 0xd442cf865e843b) (w 0xd2c6f0427b898e 0xf541818a468533 0x12ac47042fb87b6 0x25b410e886b025a)))) (q (q (q (w 0x1a4612421d9312 0x4cc03587ae861b 0x294452180af1772 0x4ce420810b02fa) (w 0x29620bec2e705dd 0xb4e1c0837f05a6 0x284a060c1b10181 0x36120d8c6c1061a)) (q (w 0x12ec4b6430d8432 0xc744a24395928a 0x170427586790ff6 0x261c1ca897f1312) (w 0x79a1d1c8e10176 0xe0425043cd80da 0x1cfc6de80ad063e 0x29621ebc3130eae))) (q (q (w 0x93c4bf43ff89d6 0x243c17383a311c2 0x2312127c0bb130e 0x93c236442596b6) (w 0x4dc1e688a900a6 0x251447080510a4a 0x10be5058afe849f 0x19e447b85c90849)) (q (w 0x261c10e884107fe 0x4ea212c4eb0176 0x8742178199098e 0x93c1a883a3072a) (w 0x2ec4c3890f09d6 0x285407882a8849f 0xc4c33381c5135a 0x23dc3a0873f0f5a))))) (q (q (q (q (w 0x2d6c3fa88010ffe 0x24ac420883f084a 0x13ac5e5821d12b2 0x238448783a3072a) (w 0x261c1278e1d08ea 0xadc060424f8176 0xe54127888901de 0x13ac1d180bb130e)) (q (w 0x26244a288e1121e 0x3041ab81328183 0xb041b24133843a 0x8765b1839106de) (w 0x1eb4298850b08b1 0x87447b83ff0ffe 0x15423a8191118a 0x261c1ca8409128a))) (q (q (w 0x22a406084eb0176 0x3064b689890266 0x12c2099c4ab12d9 0x4ca127c0111082) (w 0x21ac4c488e1025a 0x136410f40c18182 0x4ce4e78b2e825b 0xf63ff87bb0079)) (q (w 0x87e4b68c4f11c1 0x1fc43d781d51421 0xa4c10c82170bb6 0x30422980bb0a4a) (w 0x7c4127805c83ab 0xbf41b781cf0852 0x4b6096850480bb 0x149422981d500ba)))) (q (q (q (w 0xdbc10f886b0182 0x17422a812c83ab 0xdbc0608525054a 0x163c4a2405d85fa) (w 0x7dc4bf85c1078e 0x87c43581d500ba 0x17605d898711c2 0x21ac2928413026d)) (q (w 0x1744708051043e 0x25b4073897e80bb 0x19e43fd87b711c2 0x30426f88c50b92) (w 0x251405d898700ba 0x115c24a896c80bb 0x30426f80510fca 0x4b605d898711c2))) (q (q (w 0x25b40eac4bb1555 0x25142c7812d0aae 0x26b43db81c50cce 0x200439f83130b82) (w 0x23dc52c87fb12fe 0x261c06084df00ba 0x1764c488e10176 0x140c096c4c71701)) (q (w 0x20fc4b683d7121e 0x71406989591256 0x2ec4c38a591002 0x17445480c109be) (w 0xd44470898911ee 0x36aa0f8c21f10d6 0x1d3c4d089c312be 0x93e2dc85c702fa))))))) (q (q (q (q (q (q (w 0x179412783731111 0x4dc17383a71046 0x644462821d121e 0x262402a894508ea) (w 0x17445481f106a2 0x24ac41f821f10d6 0x1494470805112b2 0x30426f80bb130e)) (q (w 0x25b425d8e4880ab 0x15406084df11c2 0x2ec4c389890b82 0x1c9202ac97f128a) (w 0x12fc47080e90cc2 0x261c4c589890b1e 0x1ec4a2896d12fe 0x23841a188a90096))) (q (q (w 0x1a7c23b405d90d6 0x2ee02a89770d5a 0x2514470896310d5 0xfbc4bf40c192da) (w 0x12fc47080e9094a 0x130c329898683e3 0xfbc431864108ae 0x1cec4e789af12fe)) (q (w 0x25144708c3f0e7a 0x243c1aa805512ee 0x22a4435805d08ca 0x25b410fc9890182) (w 0x2ec420831b11ee 0x174232890f06aa 0x93e06088a910d6 0x17041088a2707b1)))) (q (q (q (w 0xe44537897f13b2 0x1cac55e863f0cee 0x1e4c3c6873f0ff6 0x87c27a88f703e2) (w 0x2514127888912da 0x22a4232890f06aa 0x21044c480bb0182 0x21ac02a897711c2)) (q (w 0x199c55b405d80ba 0x1b2459b89de8183 0x2ec44c541f18b9a 0x17402a89770002) (w 0x93e1a48bf0843f 0x17402a84c512ed 0x356c12d8070856f 0x5ec0478193149a))) (q (q (w 0xd5c0ee83d507b6 0x2dc43b7827a811f 0x21041ed808f0327 0xadc02a897703ba) (w 0x87c48783570176 0x21040c9408f80ba 0x87c48780bb00ba 0xf6405f8a468327)) (q (w 0x29340ca88410326 0xd5c15b80bb0a92 0x17410f890f03ba 0x25213dc05512ee) (w 0xf6405f829f0586 0x114c13d83791636 0x3ec283803b006e 0x4ec0ca80cd02ca))))) (q (q (q (q (w 0x23c1ab8841149a 0xadc2a5854909ae 0x17410f890f03ba 0x2fe05d805512ee) (w 0x9ee1ec827d053d 0x9ec17e80b500e1 0x7dc00c845308aa 0x3ec4d3850706f2)) (q (w 0x34c019816516c2 0x1544bb81dd11c2 0x87c48783570176 0x262a019c8f700ba) (w 0xf641be8b5d073a 0xcc09a81950326 0x1fd440089f50e7e 0x238402888f714b2))) (q (q (w 0x137c4c4808f06ae 0x152c2a484d70a16 0x87c48781dd056e 0x2ec02a897700ba) (w 0x29c44c54033817e 0xdf424b83970ce6 0x238410f890f00a2 0x2d40ca833080e3)) (q (w 0x1c41ec819304b6 0x137c28580bf0066 0xadc0ee854b0a92 0x243c0bd83570176) (w 0x17402a8977043e 0x15dc4c340339312 0x11ac2c082cf0c4a 0x1c41c883d880e3)))) (q (q (q (w 0xdbc44488c509ea 0xd5c05d81dd06e2 0x25dc10f890f02f6 0x1c6047805d00aa) (w 0x2d64708de312fd 0x4ec05fc0b716f5 0x77442080b501a6 0x243c1ab805512ee)) (q (w 0x2fa05ac05d043e 0x2fe10f890f1082 0x338458f82af04e1 0xa7c2da8623130e) (w 0x33407d8021006e 0x7a405f8a4d0276 0x3bc0a08b6103ee 0x2d446283751112))) (q (q (w 0x1cfc1af835d04ce 0x20fc3fa88010e82 0x5ec2c082b71256 0x2384189846b011e) (w 0xdf403888f70cce 0x7741ab80bb07b2 0x243c02a897700ba 0x17344bf4021843e)) (q (w 0x329c4448375118a 0x23c10f890f0ce2 0x181c58f40378cce 0x841678625130e) (w 0x1c447b8667006e 0x5ec2c0803308d6 0x243c02e805512ee 0x864b68989043e)))))) (q (q (q (q (q (w 0x13c026834b066d 0x7c6b888128067 0x543ef80330f96 0x360278017001a) (w 0x1b4200ac4e50459 0x1a5200bc9dd1362 0x1e4424e4033872e 0xfbc25d84eb0cb6)) (q (w 0x1362cb8020806f 0x1022027c9970041 0x159c30440558ace 0x1c62fd802080bb) (w 0x8e2047c57b0041 0x166c01040b58ace 0x2fe11880208177 0x82066c5750041))) (q (q (w 0x365c01040fb9566 0x33e067802082cb 0x820c9c9b70041 0x159c16041959ce6) (w 0x7a64ab802083bb 0x8210fc9c10041 0x159c0f9422d8d22 0x8c62b385e483e7)) (q (w 0x8211cca7b0041 0x159c1374021960a 0x8f62b3823c84b7 0xe2210ec5670439) (w 0x170401b863d0c82 0xde275858f07de 0x99e31f8645164d 0xc9439e89a51c31)))) (q (q (q (w 0x9be27a80ef04ce 0x344a138c01f0fbd 0x30ec299427b81c2 0xa4404a427d8a1e) (w 0x2d9c152899d04ea 0x20c0a581611636 0x341b9844b08a6 0x236046896e82c3)) (q (w 0xa7e1a58e111c0d 0x291a04ac00d0129 0x343f442b7801a 0xb0e00689da8583) (w 0xafa1c4c00d0edd 0x3453642bf801a 0xe8e0068b6e872b 0x24621ebc00d16f5))) (q (q (w 0x342104409801a 0x109600688188843 0x2c6a215c00d0855 0x3417c442f801a) (w 0x3ee00680fa85f3 0x32d222ac00d1829 0x3442b4459801a 0x11b60068c8e88cb)) (q (w 0x31c223bc00d1469 0x345614495801a 0x10b6006842c892f 0xc6a24dc00d16e1) (w 0x34116431b801a 0x2be00680ae845b 0x21a1c7c00d071d 0x342234087801a))))) (q (q (q (q (w 0x129e0068c68888f 0x9e2178c00d05e1 0x340b64279801a 0x12b600684ac82db) (w 0x48a05ec00d0179 0x3414c4123801a 0xbee00682fa8533 0x21b2006c00d08f1)) (q (w 0x9fc2ee44798882 0x9dc008818e8963 0x71c21740198032 0x2520c7c2fb088e) (w 0xf5415d81870172 0x263a05cc3911c0e 0x24444368001005a 0x8ec19e835506b2))) (q (q (w 0x49e2bc8126838f 0xaee41b89511246 0x219c1a1807b1149 0x13160848094888f) (w 0x1b4a1f4c2dd07d1 0x132e03180750db2 0x2fd2266c3d707b1 0x2fc027833700a6)) (q (w 0x13460368138809f 0x25f4231c23b08c5 0x25f226bc1130002 0x13d46da44d98002) (w 0x1376091813089b7 0x13665438c7909b1 0x27e2274c6c90649 0x13d433c44f980aa)))) (q (q (q (w 0xa340a5816c89f7 0x2d420b6c425085e 0xbb2281c0ef09ea 0x12c0ca896919ea) (w 0x219c4a08181114a 0x173430584d913ce 0xa5a0c0c97b12ea 0x163c108897b0b92)) (q (w 0x25a2176c9791282 0x25ec223897d0576 0xaee4ba897910ce 0xbb415d8abd12d1) (w 0x6044a089750422 0x27ea0c0c8c110ce 0x1b944b442bb86a2 0x2504108897b0cc2))) (q (q (w 0x104c47942ed9182 0x25a43728667088f 0x8444a082ed12fa 0x25d44bd88c10302) (w 0x141626c80c485db 0x604176850792f2 0x3ee0ec80fa8303 0x7661e981d90729)) (q (w 0x10d41fc833b08f9 0x6060c088dc85db 0xcee4bd86ff12f1 0xcec1fcc69d084d) (w 0x4dc4d689a50ff6 0x7dc46e897500a2 0x199c26b88670766 0x2972213c97b11e6)))))))) (q (q (q (q (q (w 0x96a1e6c359079a 0xcec11c87fb0f6e 0x79c4b4897505fe 0x199c0c083cd12f2) (w 0x219c213897b11e6 0x10626b804112fa 0x135c43383f9026d 0xcee46e80510766)) (q (w 0x20c0c18d85094d 0x17044ba418380d6 0xfe64bd833b12f2 0x26cc3ee82190305) (w 0x60400883731bde 0x60e26b88670082 0x20405f825b12e9 0x221427d87fb0f6e))) (q (q (w 0x25a41ac83f90306 0x25ec19d89790082 0xecc26b8867026e 0x552020c8dd00a2) (w 0x55600780f50106 0x137c09e874314b1 0xc4c333817102ce 0x60c03f83d68307)) (q (w 0x25ec1be818106ea 0xd7414e89a28307 0x1cd44d287410ff6 0x34c6f789cd042e) (w 0x23cc33383130306 0x10a446e837d0722 0xdd417e897b1522 0x60e0c080411216)))) (q (q (q (w 0x136212dc35507a1 0xa764ba897b0b82 0x200439f872b12d1 0x60c433829d1346) (w 0x11dc46e831312f6 0x604020890b06ea 0x57c18687dc8307 0xdd422c82f1029a)) (q (w 0xf4214ec1810022 0x23cc14e83550722 0x242c17e83750306 0x25d20c1c1810082) (w 0x25d214ec97b0596 0xa743fa89bf1bea 0x2d8c26c8c550442 0xbf41c883d30042))) (q (q (w 0x242c0c0836f068e 0x2a8c4b440418082 0x23cc33388dd0626 0x60c442897b0082) (w 0x115c3dc8a2a8083 0x25e41f7854d0b82 0x2ec2ce894112ea 0x10419e897b0cbe)) (q (w 0x128c32084568307 0x1edc4a0829d87de 0x170433c87fb0f1a 0xbc64ba897b09b2) (w 0xfbc2518a4508ad 0x18f42ce894112f2 0xbc40c1865f0c76 0x13d4020833d12ea))))) (q (q (q (q (w 0x25a425c80ef12f6 0x49c4ba418391ba 0x25ec4a88923106e 0x25044bc897d12d2) (w 0x219c020804b00f6 0x18ec4d78456824f 0x163c2528aab0f1e 0x60c2e0894107de)) (q (w 0x2374077897b09ea 0x8bc0958a428307 0x60c283412b815e 0x60e093897512d2) (w 0xbfc17e81e7026d 0x79e0c088dd00a2 0x28fc08f839b026d 0x29ca08fc109042e))) (q (q (w 0x37bc2348137198e 0x424104811f0fba 0xcf413f80930382 0x60446e80510082) (w 0x24e0f38183110a 0x2540f18399026d 0x4140798cad08d2 0x1f741158a7c823f)) (q (w 0x12dc1e8815507ae 0x79c13f8cc7039e 0x23740288093023e 0xcf40c188850302) (w 0xcbc08b41558082 0x1b40fc87dd0412 0x24c08f83ad0746 0x55409b8041067a)))) (w 0x22140c088dd00a2 0x1178306 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(3,1144037463539843125),(5,257511175282165855684212817928),(6,9445602263833815359648),(8,102815948365981),(9,128657491853445),(10,12544348970109601751060),(11,34155954888286810600259629),(12,981888085410554019),(13,128657491853459),(14,128657491853475),(15,5704785945),(16,104465954054246),(19,1391679362986172466),(22,1148453642865803289),(25,1153061708312879291),(26,62870636617056572025176197),(27,4612194980717128228937),(28,58336869645596534072623237),(30,1059714456729599077424986136612),(32,123156644495416),(34,140192095084569),(36,13208400238713586335751),(37,132502493790265),(38,16175145062),(39,46527868368801669032747315702026936340),(40,974901),(42,1630311),(43,572019281593049113),(46,1144045712696524903),(48,14056991003448674074683),(49,9740205143287027277828),(50,1153061707910201528),(52,119989614136321549866778630),(55,1044941228167471256),(56,140203907735654),(60,37782658452077358883446825),(61,140199075184697),(64,140200283406502),(66,38388006927212796845596708),(67,9445881516147971702928),(69,102762421346443917250895892),(70,131949784834132),(71,130857454321766),(73,1008899235935101024),(74,11678236816),(77,11678179472),(86,1387155418232823827),(87,106114550341785),(90,783718705347706983),(92,77378373745328265700368535),(93,15637749862),(94,1153061705292824720),(95,11342766182),(96,1711436585461309485),(97,38388006927212796845662253),(98,17181843609),(99,886400735498763035597200678959),(100,562999987106652180),(102,131407277252710),(103,11342676070),(104,1153061708514205865),(107,8892398116500149739653),(108,2760987),(114,732891939054749636707565772808),(115,881447464110546499220133027885),(123,12953542806),(124,263409273004556988532299159350387844598478189591920646),(125,106113677860966),(126,2393604140929220610521119094079558),(128,85837312243812533516058644),(129,122606016749714),(131,118760544608403),(134,118759605084181),(138,69826572361793),(139,1008911331234095200),(140,14020088513050473963612),(141,102762421346442267177754649),(142,1603340847951945795),(143,554652754423263788073728761974),(145,9445818439364909662365),(147,123156644954208),(149,58337459990951436951494809),(150,101165808427156),(151,123315045777652445849600045),(152,1523770),(153,15827860408580403011604),(155,1144037463540572278),(162,8264898002541540188185),(170,1008912430745722976),(174,13577312605488242237485),(176,547231461933678811951114969221),(178,1153061708513927270),(182,8117436689976502100125),(183,309514329408669446731498463249),(185,9445881514501724635303),(186,792376530320781444725915140127),(188,84628054283738580041015316),(189,127558449897625),(190,96718234970215894076432413),(191,945881095376892777165056524319),(192,15033794656),(193,123156644495389),(194,12819325052),(196,118759605084308),(198,65893578467996486855745682),(199,77378373745328265700417689),(200,37783101295542764218720297),(201,9445881516150992085094),(202,17181253734),(205,85837127659277656353087508),(206,140753059381401),(208,107599010095646715792498733),(209,106115422945446),(211,693273020434064475570141577233),(212,1010273924621969205002758537261),(214,217894373831218552184353488904),(215,106389641527147773028442129),(216,266401149454668225563907486568313554251064058923057158),(217,89464680070537568997154854),(222,15385147564608570368041),(223,1947304459941199242945950717706246),(226,4612100382032457539604),(227,131953811857520),(232,12953542809),(234,20771662155537440301545029254714564676),(236,633902376256405123706953932953),(238,94019519832167),(243,1008903634652700768),(244,128099950329896),(246,124825206662251983023669283),(248,2535558722513401560500253858537508),(249,7010609527555187982439),(250,90170892574759),(252,6789181034780322676872),(253,1967574487726864710787018384449561),(254,8052879203663255250249553943773188),(258,732894659248524229666949767173),(262,11363649245406799765545),(263,38387564200851426981093421),(266,309521885785527021149855522857),(269,11544101029),(270,869297544030912615),(271,15637618790),(275,1324083581899038754),(276,32644797613773472336879657),(278,869283249037426790),(280,7010609527556261871719),(282,250093812170447533423001124868),(283,7121298999747529777312),(284,96768365985894),(286,131957435752551),(289,38388006967749042185756720),(295,9445602263834016612505),(296,124828379849053817872900197),(298,584364827150657803404757401740),(300,14093884498194169970782),(301,7121298999746992873632),(303,106389641527147773028466705),(304,279807698323495990643430916169),(307,37782916774056632907096084),(311,37782916756040582982565917),(312,729663412841750553),(316,584378730055891841214181515404),(317,693275741697817796392014520342),(318,7748752016770491319457928920629279),(323,980563363679048020811141709890),(328,4219248810406530747288944932692101),(330,15906594988),(331,11400650846886532259876),(332,1153027620096811165),(334,7221379655909810011544118534676500),(335,58337607614447468269142080),(337,36875853429412245696585764),(339,37783101282034713645785113),(340,234973840262091569683185329389895085664624758602383364),(341,102762421305909871135760404),(345,945881095376892777165056524335),(347,106115691405456),(349,1556633),(350,83569595031573),(351,131403519107230),(352,102815948316816),(353,633902376256387104910263820445),(354,4362502169),(355,108207679151342560238952546),(357,1711437685778686053),(358,314474552489270128004347174937),(361,517249969057436205706030699464956550709254),(362,18777495598732707710884511605890203654),(363,20771662138204466030724841440358580244),(365,732891937394493123879929782280),(370,69288058043844768866875220448814374918),(373,17046896705),(374,29017319088586640263872516),(375,11806353092075854364701),(378,4259615215970149929737662445656066197924478982),(380,132503030800542),(381,77378373745328265700417696),(387,11363649245406799765549),(388,267897727131297793740453417331652345778334388377927684),(392,2535603288354815978322932367990820),(397,9445602263284059545757),(398,8539174250230955512685298392178741),(404,61662227409873643433599123),(405,828750302635278472),(406,15385147558010628513812),(408,65288783417701809146478736),(416,1765480329537863710),(418,10134454296),(433,255046176864330879080394727460),(443,14020088508101597437981),(445,3726625148993387438105),(449,13134568224770857787428),(451,2182528079817193615768989173198098383392700791180299911172),(452,132504104607902),(454,195720318050340),(455,9445818463005818822814),(458,140200686117008),(466,107599010100150317097787460),(472,309521885859327508243240263716),(474,38388006967746843094941741),(476,210015244697679),(477,37783101313559911037378585),(479,12885819456),(480,208915598630997),(481,12482682931),(483,37782916828106973314981924),(486,9408924940221166157977),(491,12953575568),(495,1711436585461522509),(496,257522057164172478927826354196),(498,34155954888285161131450388),(499,109412279795844),(500,732894659248524234065264844838),(504,33249445000048515221987369),(505,309521886043736398336889167897),(509,2535558722513401704633035999633453),(510,11953940565911115702276),(511,1711436584387780667),(512,4705974641063778455861744703545381),(514,1148523468296757301),(515,21878325319),(516,869297544030847129),(517,475406758518963498997038710820),(520,20771479613850705205002256429122527252),(521,17114292377),(525,881503981245039526144649830436),(526,2271899778577775274351287710793772),(527,58337644372799588179681364),(528,112710814679172),(530,7121285482900595490973),(533,120407396073604),(534,77380661164111953577509021),(535,106114751766686),(536,84630378686081858195890184),(537,37783433332437439970910249),(539,16174817433),(542,13134550210374026240036),(544,106113140654164),(545,28683385836118142332270315980964047803659843584004),(547,1148541060550230074),(550,279807091831205613651263389708),(552,126035128867289459990429732),(554,1153027620096811168),(555,107599010140682713744089156),(556,106114550341789),(561,1148510823913103385),(562,9445602261634053841053),(563,140202632290494),(566,9445881489758954528925),(567,127244054709420437833064516),(569,17114734745),(571,1153027620096778397),(572,1080970020957880344),(574,12396644407632368042000),(575,12396716465226405969936),(576,106389051190801168848887833),(579,131956429430988),(580,123159329734800),(583,1787978535727161362),(586,77380661164109754017366160),(587,106115221536912),(589,106114751733918),(591,140754602934459),(592,29231114438939253028096805382097484339169475051526),(595,95668317429913),(597,4612122914324245553177),(598,584366036150313937223810293917),(600,16108068909),(602,122060287819929),(610,95667780509840),(613,188188647669256628425568886788),(614,9445602261634255159440),(616,65288783422205408773849233),(618,124826092304153396034289690),(621,2535603289261842384427231020949533),(622,9445818439364708114490),(628,2535568626940742411776338625331220),(636,14496768103),(641,309511609325692409056575504413),(642,1085490665767174240),(644,111225344855152483302449200),(649,1576329145188302878),(659,11068816619138860818468),(660,2877899257575767162896),(661,1144042962843959422),(662,4686036006804967432240),(669,140754603065531),(692,37782658519622006639837229),(725,2695449),(757,500914421643819640010762882085025894088710),(762,13503584176538450182190),(774,63477776521382655778766344296101273688),(784,15637995689),(789,309521886043776930734474993684),(803,15643388478538002350130),(808,14496768095),(813,2535603291981925496576195246571593),(839,1008859096646230053),(849,9445818464107209556049),(850,140203907358895),(851,1153061707910226104),(857,2028404381750012634529708617285636),(858,14352044320389790793794),(864,14610172612439680614406),(867,15089787958356128956422),(868,93394131737694472273362980),(869,3481897),(871,3547417),(872,13134590743870720876589),(876,3219725),(878,3350797),(879,128451984121095870547787811),(880,14462598659850004201478),(881,309054892253195809515466024032834398810279675540062212),(882,37783433377473435775082532),(883,459406197741830160),(884,129661795582611912733114394),(888,1148524020469555354),(895,1711436586065731685),(896,3219739),(897,855787295844180131),(900,3514653),(901,3547421),(905,3481929),(907,21103786607843360405955800021114101766),(908,3252519),(913,13134617770966043172905),(914,2535603291982036217573034150141972),(915,3547433),(916,3219755),(917,11363577186163293044761),(919,3481901),(920,3547437),(927,3547445),(928,3383611),(931,193137991266184144307630505990),(939,3547457),(942,3252549),(944,65803276402610448316462843953429069830),(947,3449161),(949,3514697),(952,15237560108916392214578),(953,14610298737421724516418),(955,3481969),(956,15053020595190753755202),(957,14499618272979467206722),(962,107598567396306946577735716),(965,13134568225872584286281),(966,3449173),(977,89070240825444),(982,3514721),(987,3449189),(988,3121509),(993,1153054010255016105),(994,89070240825396),(995,84630378686068663586553864),(998,729666712316706840),(1002,20937592543552548705730212672303054852),(1006,1008895386771816544),(1010,37783433399989785114329138),(1011,4612172439626294001684),(1015,756690502862282780),(1017,279807698323486981245152862244),(1029,92363809038361),(1030,94563704807468),(1041,37783101313563760603562032),(1044,62870636635070970534658181),(1046,13134545706773861965860),(1048,140200350539946),(1070,14647012061241271173124),(1073,102762421292397422382063641),(1082,37782326446712828526501913),(1101,140200283291802),(1118,12953542695),(1140,107599010140683813456879657),(1142,881506399244266231986234236964),(1152,68173277896725),(1176,415961757322706005379592093700),(1178,732891031327367254858969456648),(1182,1080925486777180185),(1197,12580931688989460824084),(1199,983017480915924713164960407558),(1203,70730425507637967457575008),(1226,11400574281844173340708),(1228,633902378027508749007809142960),(1232,3416373),(1233,208915598770235),(1234,3449141),(1235,15772393628),(1236,2150158270771006118228631549427716),(1237,3416405),(1238,1387141124581662756),(1239,3481957),(1240,2924853),(1242,9924645567924050903044),(1244,14056905430107817541668),(1245,6936768500367971418155),(1246,77380144848956862405681289),(1247,3383655),(1249,3416445),(1255,3514709),(1257,3121461),(1258,309521886043754398440942379028),(1259,140753059119257),(1262,11363649243757330972717),(1264,8707732492637753811089),(1265,12752191635),(1269,106115422822557),(1274,3383679),(1282,1153049062452764825),(1283,37782916796574630708224025),(1289,2150158270771006118235229424582662),(1290,106390084249003342833516576),(1293,2576168112700718175857000131002448),(1296,725163659357847616),(1301,14020088513050138288157),(1302,85838345315523856779345932),(1303,3416421),(1305,34155881083312061513310249),(1307,37783433354926297895436300),(1312,4685765761137155350569),(1313,106114617516182),(1316,11400556267445663858724),(1317,140754603065537),(1319,15975132598552018321428),(1324,208915598639163),(1329,106115221471290),(1332,106115422945430),(1335,102816686661801),(1338,6085460710890110692861538700902412),(1340,32644797613768524131876905),(1345,103366643802285),(1346,111225344855152482161369129),(1347,141294761148480),(1351,208915598639155),(1352,725165861937872960),(1353,309515538777341534515153371156),(1354,1607815856854024228),(1355,14496899225),(1356,37178306330818128227246116),(1359,11585127269531094761514),(1360,99135754527523827993837585),(1361,37783433251347905049411613),(1363,208915733127276),(1364,111225344855152483302244369),(1365,2535603290470878943056946906439748),(1367,309512818362206000576156958740),(1372,311984466277949301900057903110),(1373,9445602264932320223377),(1374,11363577186163292930073),(1379,12349391001),(1380,11363460092572981370921),(1383,3514649),(1384,119859250946199),(1385,71334187369106840803901597),(1386,104465954054307),(1388,12752068761),(1389,693275741144415474181533311001),(1392,102762421346446116274118676),(1393,1143983581363347525),(1397,102762421346442267177951261),(1401,107598567396306945705582628),(1408,250093207523047756379608817689),(1412,9445602261634255159359),(1414,124829560440674535284203621),(1417,106389641527147772021833753),(1420,1582186420220897410657437207363590),(1423,37783433377477285340905520),(1424,89466672332408328712167432),(1425,15532644956004581916740),(1426,37783433282890696774795284),(1428,126033911292098154231930900),(1429,14093884494344469831742),(1430,68175425511449),(1431,12544339963460102823956),(1432,983017480915924713164624674820),(1433,1384601),(1435,37782916828106975730884644),(1438,812120101421584147896101838865),(1439,217894373831281602579136675848),(1444,1711437685778554909),(1445,1711436584387567645),(1451,38388006855146403896139805),(1452,14351864145614343290884),(1454,14093884498194169839678),(1456,1387141124380196884),(1457,12953542822),(1460,131949784834093),(1461,254446340193222683494319122582185859870757734928556038),(1465,762618217914952253392118120472),(1466,3791270979592536053018604915250385118984011782),(1467,92362533871653),(1468,309517654655852345187742687268),(1471,104465954103465),(1473,20771662138204163540983990606809604102),(1475,2109509264084285687177835008262164),(1476,77380661380310575825158317),(1477,77380661164111403284799648),(1478,130307162087642),(1479,1622169),(1481,208915733127260),(1482,1582186419313723367543556622385158),(1484,131952670539813),(1490,1715902247910801428),(1492,8154384221869138354346),(1495,14497136735),(1501,34897455101275552323147618288940118525485949198342),(1505,108203214782563847118823462),(1507,9408924951217289167008),(1509,3394597273062768812051),(1511,128657491853364),(1512,12544200349672429494291),(1513,732894658104826098746225098777),(1514,693275741697817789794676277265),(1515,2576128492272046993798200480104454),(1518,14093884496544566927422),(1519,684609272277508120),(1520,2576145827663652890332513010057222),(1523,107598235323386772274618404),(1525,37782916823603376439337033),(1527,12544222866021097381913),(1532,12433402761948549922820),(1534,1711436585461456925),(1535,2271892346101135253292025345753104),(1536,13134568225872584024105),(1542,10330573028832560971783),(1543,11806353092075854307345),(1547,693275741697817784297118154772),(1548,257522056795314166893839196185),(1551,14093884494344469569567),(1552,111225861386506195044180016),(1553,12544222869320035377172),(1554,13134590746069945851940),(1555,14093884496544566927454),(1556,14094316844858177626215),(1557,1211524377943007266),(1558,14563639392),(1559,123151275696153),(1561,14093884494345543311407),(1563,1860053724232704050),(1567,11363577187812761837593),(1570,11806208973589243617321),(1574,106389641527148872540528717),(1578,141295700672576),(1579,106390158035981287140532256),(1581,13134568226422339739683),(1585,11806425149670295011369),(1591,102761941677051505597947923),(1597,254443782487278882599412736104065745586019662980874256),(1599,1585320401323098191),(1601,140200686059670),(1603,115457101795695841719967806),(1610,1032473428561955796012945842181),(1614,132506252026009),(1616,12752191527),(1620,12986944727638819987479),(1621,13134563722822712401961),(1623,106389641527147772827476000),(1627,37782510914145868839198745),(1628,111225344864159682825420845),(1630,864783492264173621),(1633,309521886043776930733535469588),(1634,869298635421351964),(1636,37783433377475084706750505),(1639,1715902247910916132),(1640,123157718237248),(1641,107599010100150317097525289),(1642,169882935853115),(1643,37782178872757490272149529),(1644,12953567382),(1645,37783433354930696478933028),(1646,309521886228262369925215436841),(1647,14056927951404959334480),(1648,37783433377478385121165392),(1650,37783433336941040000933929),(1651,2892057),(1652,38388006967750141965828144),(1653,2576168112700828914875934930878544),(1655,1049406888602738713),(1656,37480869827131057157414937),(1657,855787295844049043),(1661,131957033074791),(1666,140753058996377),(1667,2190750330402161762012256058769428),(1670,11806353092076257083423),(1671,65893578467996486855803026),(1675,92367298666521),(1676,558486489525461017),(1677,170157966931520221232220264438032161382406),(1680,732894658104826097096957657113),(1682,119988322805682997972582406),(1683,111225344864155832655675433),(1684,77380661164111953778901168),(1689,1153061706903593144),(1690,14093884494345342271579),(1694,982954919263072627079889969158),(1695,19608344260406572436250161416688418884),(1696,1157548262489571424),(1697,14315015690164528848900),(1698,1582216129874555527191914881269764),(1702,90673421260580225223573545),(1703,208915598630941),(1705,986392784616775837),(1706,1711436585126076501),(1708,309521886043776935682948923472),(1716,37783433377473435439538224),(1717,983017480915924713164960333830),(1718,56826413396900891879309452),(1719,208915598811243),(1727,106390084249006641368006681),(1731,141300197212256),(1732,11363446580124294914068),(1735,11806353092075854364697),(1736,208915598762029),(1738,37782916774040687840886804),(1740,13577312604388730216457),(1741,267426182052122370021991555097),(1743,107598382910851808959569961),(1745,881506399096678750455733854244),(1747,108203214755541699262816303),(1748,1032469801304868079467978063892),(1751,7221379650771543236786418746949652),(1753,126035128867282862048190484),(1754,2535603289261842402443279603408941),(1755,9408924951217557668016),(1757,693275741144415467583859531796),(1758,11806425149670294986793),(1759,126035128867282859900444708),(1764,83566440718357),(1765,102763269914690654201880605),(1771,14056991003448674394150),(1772,14093884496544902397999),(1774,1153061705091391647),(1775,37783433323401100503883788),(1781,141294761050176),(1783,8264871014483444801632),(1788,115457101795695840645857311),(1790,12544200349672429264915),(1797,881490083615948128473408380981),(1798,309521885453440587977176940564),(1800,141295700803648),(1803,4686036006804967432228),(1805,126035128817723472588546068),(1811,105559827619865),(1812,107599010140684363212816420),(1816,16106987561),(1819,1148550411701649592),(1820,4612235519711247114276),(1822,92366560895049),(1826,12987512183940916576288),(1829,11363649242107862163476),(1838,58032165966646245971009561),(1839,2535603290470620616562527376277529),(1842,38388006913677255932002349),(1847,106389641527145573804253216),(1851,230905965682780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296213 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2544148449090d 0xf3412e822f094e 0x8640358083007e 0x45c56a87dd1bde) (w 0x24c08f8155026e 0x23740288041067a 0x79c0c188850302 0xe741ec4041824e)) (q (w 0x1b944a0406b8d42 0x102447986670416 0x25ec1a188670302 0x229446e833f1216) (w 0x25e44b489750082 0x45e59b84e88127 0x25d410585c10b22 0x22144bc84f501de))) (q (q (w 0x219c19f80931522 0x237402088a50686 0x242c21b896912f6 0x23741a1833f10ce) (w 0x1412049c041114a 0x1040a2411f8c16 0x237408f886712d2 0x59c13c8966823f)) (q (w 0xadc19441278302 0x44041807f0fba 0x64c0b941558302 0x23e038804d011e) (w 0x1044528cdd12e9 0xc4c333811f12f2 0x5ce4bd809311ba 0x1164217839307a5)))) (q (q (q (w 0x60e1b782fb0386 0xdbc1528ad302a9 0x45466841558302 0x78e4b4811f12f2) (w 0x2a440a2c14510cd 0x354c5c6816d07a2 0xe4446e836f0082 0x454485818103c6)) (q (w 0x23cc4b4811f12f2 0x1a3c193416d82e6 0x28ac0f3c8010e7e 0x16d40b6888501de) (w 0x19840498041114a 0x5b646e896912f6 0x13d407781e71725 0x25ec0498041114a))) (q (q (w 0x5120f3c8dd12d2 0x52c14681671bde 0x5542178425079e 0x5b446e836f0082) (w 0x78c44281830022 0x45448581e70302 0x23cc4b4811f12f2 0xa2c212401182e6)) (q (w 0x51425683d0828b 0x79c44283910022 0x242c1b781e302da 0x25e44b48181022a) (w 0x460b988f3023e 0x5c401c8161024d 0x20c1b78041095a 0xe60c0803b028a))))) (q (q (q (q (w 0x1f7401c82931061 0xdbc1cb870319e6 0x23cc008897d0302 0x10bc6b6403982e6) (w 0xee1b781c308b2 0x4561b784250535 0xec14786a11715 0x1f740418039022a)) (q (w 0xdbc1cb870319e6 0x23cc0c0801112fa 0x2784160403b82e6 0x23cc0c080390076) (w 0x2f44be403982e6 0x444be86a10022 0x23cc0c082750606 0x99c59f403b82e6))) (q (q (w 0x16d44a08c2f00be 0x24c02088a5054a 0x5cc47984f506de 0x3bc4bd803b0302) (w 0x45601c888512d2 0x25d42e085910d91 0x2c408a81f7157a 0x2bc4338ddd03c2)) (q (w 0x1044528b8b0332 0xe5c08f89790126 0x25a427a801112fa 0x5cc479818104ea) (w 0xe444288dd0076 0x444be86a112f6 0xda408184668077 0x6041b7800f0076)))) (q (q (q (w 0x23cc008897d072e 0x3502007c03902e6 0x33441e940398022 0x54421783b30072) (w 0x1c0c00787dd0de2 0x444be836f072e 0x3e0c0817311e6 0x35ac69280f11661)) (q (w 0x25f40b984468073 0x25a400f88670022 0x385a007c00f1216 0x82c1e340118416) (w 0x1062e085910077 0x37e2049c36f031d 0x1044c8411582f2 0x2e101800a823f))) (q (q (w 0x14409b82eb000d 0x23ec10688ac800f 0x11842b541279306 0x15342c2814588ba) (w 0x16141f78d3e82a3 0x118422e845b0a9a 0x2594000890482ab 0x5520b0c69f0d5a)) (q (w 0x25344aa893b097e 0x3f20aac86100a2 0x25744aa85c10a9a 0x117422d85810b3a) (w 0x11cc4ae416d88c2 0x118422e83f10b82 0x5ce4aa896102aa 0x26b435580930261)))))) (q (q (q (q (q (w 0x173439f895d1176 0xfc410587c90b82 0x24141ab895502a2 0x24ec0b989650002) (w 0x2584230845d00a2 0x1aac682417382aa 0x131c71b41818b3a 0x16740c080070307)) (q (w 0x5cc44f8359193a 0x1e2c4a6400782aa 0x5143e08a2f1276 0x1c4ae85c10b06) (w 0x25544b080510a9a 0x5ce1f7893a800f 0x1f04517845712c1 0x257449d815107de))) (q (q (w 0x5464a6854d0302 0x1f0451781730ac1 0x227c2c3820b028a 0x1534028894d02a2) (w 0x197a0a2c15512aa 0x170407e415182da 0x54434e895d0b06 0x259444f8961098e)) (q (w 0x5144828001067e 0xcf44aa854d02aa 0x117422d8051000e 0xdc49d400788c2) (w 0x3c34e895d01fb 0x4620a2c94d02c2 0x1aac403895d1386 0x259409b86610772)))) (q (q (q (w 0x58400784eb028a 0x2ec682894d00a2 0xee208cc955000e 0x1a843d3896513ea) (w 0x7c275890518fe 0x253425e8161001e 0x259209bc161001e 0x1e240c989f504b2)) (q (w 0x24ec01b8ae112ba 0x117c230805109d6 0x516074865f000e 0x5140a8c4c3001d) (w 0x255409b865f129a 0x2ec028811910c2 0x4664b0834f000e 0x227c19f804112a9))) (q (q (w 0x198467541378232 0x51622f846108b6 0x292c0aac0cd0665 0xe74350817b02c3) (w 0x5b407e800e82db 0x16440a28965129a 0x4dc48289550b82 0x46444f800700a2)) (q (w 0x1340c140fd86a2 0x241435589d6826f 0x13409b89650002 0xd4400380fd12ba) (w 0xdec4a6400792c2 0x255400388611276 0x3a003c119113e 0x75c00740fd8d3e))))) (q (q (q (q (w 0x516356800e8233 0x3a0b6c4c9001d 0x1abc00741738d52 0x60627f800e82f7) (w 0x3a0c1c519001d 0x1474007418f8a2e 0x78628d800e83af 0x3a0f1c53d001d)) (q (w 0x13f400741e7890a 0x85e28a800e8413 0x3a0e5c1cb001d 0x77c00741c98392) (w 0x76e0ed800e83bf 0x3a10cc54b001d 0x1494244400f8a8a 0x96629285008457))) (q (q (w 0x83212ec5250d61 0xd1c006420d867e 0x99e0898462801b 0x39a035c34b00d5) (w 0xd0c56d40e78b8a 0x4ae1a9812a84f3 0xb920bec33f02f9 0x199c66e428b800e)) (q (w 0x5fe336817e851b 0xf2147c66d0565 0xd0c0fd403d8b82 0x7c610181f083f7) (w 0x346a149c58f0e49 0x60c34942b3800e 0x1e00388d68583 0xb96429801f1169)))) (q (q (q (w 0xcda178c0371205 0x4a407f80a71642 0x1c9c3678059024a 0xf6c1cd842e814f) (w 0xca6232830d87aa 0xcde441872b109d 0x2d219dc1df07ad 0x1c55c40b583de)) (q (w 0xd4e00386c083df 0x1b821c9c0070ee5 0x1c363439b800e 0xee600387788747) (w 0x1ad21e6c0070ef5 0x1c63d43f1800e 0x1076003841c87f3 0x6fa212c0071425))) (q (q (w 0x1c5c141bf800e 0x10a60038b74884f 0xaa221ac0071a89 0x1c3b042a9800e) (w 0x11260038b18888f 0xc2222bc00716d5 0x1c5ca4309800e 0x1176003874688b7)) (q (w 0x14a211ac0070469 0x1c4d4445f800e 0x4be003812e88c3 0x2ffa1c3c007070d) (w 0x1c2214463800e 0xb5600382d48887 0xb4a232c0070941 0x1c0d842d3800e))))))) (q (q (q (q (q (q (w 0x6a600381a88363 0x18b2003c007050d 0xd4442c428780ba 0xfe033803e88d3) (w 0x1de011843b00ed 0x562242c75d0725 0x29a206ac14101aa 0x77c15b40b98172)) (q (w 0xade1b782fb07a6 0x1a5a17dc33f0081 0xd0c45144878306 0x128643284898096) (w 0x121a251c66713a9 0xe742334487872e 0x7ec43244678306 0x82c0358199015e))) (q (q (w 0x1a94161888311b6 0x228c23386ab060a 0xb0e4b5893f0b3a 0x116446d81fb1105) (w 0xc3c1038bc70332 0x25ac16188bf017a 0x119c2ce88a3127e 0x110443286a50d56)) (q (w 0x1a9a161c34b0c16 0xb0e1a582c30d56 0x1b2c1ae82811269 0x29e439a873b0e82) (w 0xd0c19488bf1592 0xa62140c31300be 0xc3e45f829986ea 0xc4c140841f14f1)))) (q (q (q (w 0xd0c355812311e2 0x25cc4b8866111b6 0x79c31642818586 0x1a2c19985e307ae) (w 0x142c11082cf0b6a 0x12bc12680e51802 0x5444fa86cb135e 0xb3419387350e76)) (q (w 0x17c14088831b92 0x161c330893f00aa 0xd0c4b589710416 0x14416189730d56) (w 0x1002140c86511b6 0x54424b82cd016e 0x12c305806f0766 0x2de355859d0cbe))) (q (q (w 0x18bc31885af00b9 0x25ac4b8806f016e 0xc2c43282c312e6 0x1aac14088a30b3a) (w 0x26c40d0405d91b6 0x11dc1ba88bf13ba 0x23c4189896b12e2 0x24fc02e88830246)) (q (w 0xa04451804b11b6 0x1004166405d8d56 0x25444181df0166 0xccc4b8822f08b2) (w 0xf6466c896b030e 0x182c1d9830b0b3a 0x236c16189730d56 0x932037c37d10ca))))) (q (q (q (q (w 0x161c432805f1942 0x82c193873b0d96 0x228c4b588db1b92 0x24fc02e837d00de) (w 0x29e42e689708167 0x23c41898299117e 0x25ac05988830246 0x1bc45188db0d56)) (q (w 0x236c432848900ba 0x33c451405d886e 0x131c432893f04f2 0x55c5a488010d9e) (w 0xc4c732830e80df 0x48c478896b0942 0x197c4b8806f1106 0xb0c4b9805d009a))) (q (q (w 0x182c22088db0d56 0x174026865f02a2 0x25202ec34b0d56 0x3432037c1cb03be) (w 0x50c23040b38702 0x33ec0aa40b78282 0x139c33f84d48283 0x2f8421a8443016e)) (q (w 0x27c619802f02fe 0x159467486430c82 0x1c8c6558c5b0836 0x16446648ce51bbe) (w 0x19842e2820705ba 0x1862017c9f50e82 0x1ddc4d7856505da 0x72e17d890882ab)))) (q (q (q (w 0x77e29d82c716c5 0x60c13cc151095d 0xf5c5bf84968503 0xb1e10883c68587) (w 0x397a176c3430955 0x82c2e0803d0266 0xd0c25e84eb01d2 0x18fc4ad8b2e8267)) (q (w 0x12f427580e91cbe 0xe060a282b6861f 0x68a20fc5f50c25 0xb1a0d1c347017e) (w 0x34f400342c78b9a 0x28bc4e1831f1b46 0x1e1e385bb1342 0x110662a816d0cbd))) (q (q (w 0x2a629980a90a61 0xd4a17bc2f7015d 0xb4622382df05a2 0x7260ed81c90129) (w 0x99216fc4f50659 0xf5c1e4806d0cb2 0x2b1a132c34d15b2 0x1344161432d869a)) (q (w 0x8bc057834d0216 0x4aa132c265065a 0x2aec04a412b85ee 0x8bc1328109065e) (w 0x95c26642f7865a 0x4ac132834d00da 0xbdc095832b065a 0xf5c19c412b869a)))))) (q (q (q (q (q (w 0x4ac1a6825300da 0x4ac057832a8257 0x4ae1a6810b1486 0x3832129c31307c9) (w 0x382c47342578cc2 0xf5c0f3821884cb 0x8ae115862c85ef 0x4e2195c00111cd)) (q (w 0x12d209cc06d03b6 0x4e404a819700aa 0x5b4563822f017e 0x4e656c810b069a) (w 0xf641e9811906f1 0x18603080c0832f 0x30a060c21107c1 0x375c16541db8b0a))) (q (q (w 0x5ec03783d8845f 0x1cc43db802e82f7 0xb2c3fa88010ff6 0x232c00088b4805f) (w 0xcbe34e86ab065b 0x341401b859d118d 0x22e402a88c90502 0x5b21e4c8c3117e)) (q (w 0x197c46388c9006e 0x230c1e480bb026e 0xf261ac88b9117e 0xcb607e81450659) (w 0x22d21f2c16d0cbe 0x122600084438256 0x125e45f80371171 0x232c1e4869d118e)))) (q (q (q (w 0x230c1ac83e50002 0xf221f2c4431192 0xf9424488cb0c9a 0x231c06288528793) (w 0x230c464849707cb 0x122667d865e8887 0x110c0b6860b06ae 0x125e1f288530792)) (q (w 0xf2444882fb1161 0xe740b044a19192 0x129e0b683570cbe 0x1fec2538aa71195) (w 0x20344588d9f0f6e 0x170425088b5092e 0xf9422188c30b22 0x214c1e488911192))) (q (q (w 0xdc46143c9917e 0xcbc46388bf1172 0xf2419683c91192 0x44c17288be865b) (w 0xdec45842e5865a 0xcbe461832d117e 0x22e21e4c3550f85 0xf2444883e5865e)) (q (w 0x231c172814502a2 0x125e1a582e48887 0x1ecc1408b0d1195 0x22fc6cd878b0c7a) (w 0x2ec310832d1162 0xcbc44888c30b82 0xb940a281510cbe 0x232445c8443092e))))) (q (q (q (q (w 0x230c01b88be85cb 0xcbe45c88c905ca 0xf94448804b0955 0xcbc46388bf1162) (w 0x2324172832d0226 0xcb602b84aa85cb 0x7ca197c0690725 0x2f0c05f41f3874e)) (q (w 0x35bc1c943e58442 0x110e5fe8d4f12be 0x105a24bc0ab0891 0xf6a21cc43f0872) (w 0x125c30744a18232 0xe941c344978c22 0x129e320848d074b 0x97a256c71906a5))) (q (q (w 0x8442b241b98372 0x227453c894284bf 0xb8e1718aa8896b 0x1182063c2b9018d) (w 0x127425bc48d0916 0x1326270849c8987 0xff2266c50d1a69 0x126a1fec3dd090a)) (q (w 0x12161ea83db0742 0xe541ae80b11375 0x1a8424283d306fa 0x33a1aec2fd06aa) (w 0x30cc1cac4970bd2 0xd7444784d182fe 0xb1c4d682e503ee 0x14440a83b30476)))) (q (q (q (w 0x27d43a086670626 0x1ddc400873f0fea 0xd762e089a30ffa 0x14440a823b09a1) (w 0x1fd44fa87410626 0x17044d187fd0eee 0x76424244d184fe 0x134444786a100f6)) (q (w 0xd741aa83b305fa 0xb9436880ce83b3 0x268c3fd87b703b2 0x163c43f40cf8b82) (w 0xe52067c0cf03b3 0x1ddc147817f03b2 0x1fd43fe874113ea 0x20541d9823b0596))) (q (q (w 0x9fc2e0831300a2 0x4ac03d833683b3 0x1fec4d1407b911e 0x1704189807b134a) (w 0xfbc1fa830880f7 0x76403d43098a9a 0x21dc1ad80cf06f2 0x125a03dc887111a)) (q (w 0x124c4b940cf8bd2 0x94c3fd86470cee 0x1edc4d780510626 0x199c305826511ce) (w 0x76613f854d0b82 0x7fc05584ad044d 0x338440f82b50716 0x184042852d045e)))))))) (q (q (q (q (q (q (q (w 0x199c0ec85e90186 0x1862c1854d0b82 0x1282042c1510cbd 0xc244b940ab828a) (w 0x14418982010ee2 0x1fd44df884b11ce 0x1edc2ae8031023a 0x17042a686ff0ff6)) (q (w 0xc63338e390b06 0x30cc024838b092d 0xc42f486490d06 0x1ff44df89f50eee) (w 0x160c03086ff0fea 0x199c1d9823b0a9a 0xfec66240318b82 0x55c091842d119a))) (q (q (w 0x18646f88db0d42 0xcf41ab8b0110a9 0x1f1a0ecc8df11b6 0x46c3c98c830d9e) (w 0x12ec02f81ab01c6 0xf644cc84ae83ff 0x105c182846b044f 0x334c2da824505ca)) (q (w 0x1c4c4d7878b105a 0x16142a684a50f1e 0x12ec275805507de 0x7640ff8855015e) (w 0x1a9435083c91126 0x236c46f803711c6 0xb94182822683b3 0x1e2c669846b0b6a)))) (q (q (q (w 0xfbc38989af082e 0x89e02a854d0b26 0x2e240f28421179d 0xc14261851f00ce) (w 0x41c25780bd08d6 0x105c17285bb0b96 0x18f43b584db03aa 0x1e3c1d2849d0f76)) (q (w 0x37409d8053044e 0x207c0ec80d301da 0x12ec27583ef11a2 0x1aac35280af0b26) (w 0x215409b80550a9a 0x237c01b88e303fe 0x215426388e511b6 0x19e46d88df03fe))) (q (q (w 0x19c4738661084d 0x236c46f88d1103e 0x16d4351406791ca 0x1a0c33785390bc6) (w 0x1e344fa87fb0f56 0xb9205ec6610f12 0x5e422e40dd9b6a 0x2f44df86cf018e)) (q (w 0x46c66b87890f26 0xa6443b81ab01c6 0x1614324809701ba 0x12c0ca82c30a9a) (w 0xd54185812b10aa 0x13ac1f783b3103e 0xdc47186ab0976 0x239c33088db11be))))) (q (q (q (q (w 0x19c58040bd91ca 0x224a033c8df11b6 0x236c40f80bd084e 0x239c33088d111be) (w 0x10cc0b240c791ca 0x184182838905ca 0x12ec2758593018e 0x1aac09188cd0cce)) (q (w 0x236c46f803711c6 0x11b405e406191ca 0x1aac03088930616 0x236c46f803711c6) (w 0x2aec24a406191ca 0xc2c05e86a5073a 0x237c01b88e30d56 0xd8a076c8e511b6))) (q (q (w 0xb9410384330c7a 0x4dc057806b060a 0x238c25d84eb0d4a 0x239446d88df006e) (w 0xc42035c0ed1126 0x198425d84eb040e 0x19c030887681db 0x186063806b10aa)) (q (w 0x224c1e48d330179 0xdc47186ab00c2 0x18647288db11be 0x1840a840678696) (w 0x269c143406b8cae 0x37455582990b6a 0x1bc0f3821909be 0x5141f7839907ae)))) (q (q (q (w 0x65c2ec80d6817b 0x8cc687862d0f8a 0x5ec0f181dd0592 0xe2405e83d90666) (w 0x85c0878cfb0cc2 0x12cc32f88e703c2 0x1540a28281095e 0x237c47284bf00c2)) (q (w 0x236c00f88cf0696 0x2f6065848e80c3 0x1aac34e832b119d 0x3f401b88e2818f) (w 0x32e46d88e5018e 0xd4406bc21f0cbd 0x51446740dd89f2 0x238c47380370002))) (q (q (w 0x236c06e80c70196 0x31e46f88d511ca 0x31a065c36f05c9 0xd2c46740dd898e) (w 0x1c41604107803e 0xc1417240718d3a 0x215408388da821f 0x236c00f8854820f)) (q (w 0x1340c9411b898e 0x1ac46741658d3a 0x41a08dc8d50236 0x233a063c11b018e) (w 0x17042844107858a 0x19c23381068237 0x2152083c8d5020e 0x233a083c10701ba)))))) (q (q (q (q (q (w 0x41c473800100ce 0x129c637838680cf 0x1d944d58a2f192a 0x46410c846b082e) (w 0x137c27984f510ee 0x12fc1f788d1103e 0x1fea0bcc05f0b26 0x196c337864108de)) (q (w 0x5ee1f786610b82 0x5ec47180610099 0x12fc472865f02f2 0x233c033814511b6) (w 0x31c08388e70002 0x215446f85930476 0x4467806b01ba 0x652030c10711ce))) (q (q (w 0x21dc18d88cd0062 0x239433085c107e6 0x215425f88df07de 0x19c0a288db01ba) (w 0x41c4738001119e 0x31e0308893018e 0x31c471806b0791 0x19c0a280611126)) (q (w 0x41c4738001119e 0x13ac337406191aa 0x1ae14c82e480cf 0x2a66ec80a90735) (w 0x28408d8a1507f9 0x2a8420a80a30052 0xf34212875f080e 0x10ac12c402988ea)))) (q (q (q (w 0xb442840a18842 0x28e01b885e805b 0x21a423b86ab10da 0x217a063c86510b2) (w 0x1fec3c6886915c2 0x13ac3308dc90ce6 0x374063884e81bb 0x217c01b8868818f)) (q (w 0x4c4189856881bb 0x213c1ba837105ca 0x1844348b57018e 0x1aac02583c90972) (w 0xecc27580dd10da 0xed206ec865018f 0x13ac4a4417985ba 0x1114265417b927e))) (q (q (w 0x64e14182850046 0x1fec53a8d9105a5 0xc9c39d89a50e5e 0x1400180250046) (w 0x9c16940038086 0x1444d686670626 0x106421a8a74800b 0x261cd87290012)) (q (w 0x10c6c8800503dd 0x161de83c5034a 0x1cec4d6800103dd 0x6940218203077a) (w 0xcfc60782d9078a 0x1fec0008004804f 0x2442e831f134a 0xd4c39787290006))))) (q (q (q (q (w 0xbbc10180270736 0xf140d28c0f077a 0xe02182d9067e 0x261f886650351) (w 0x24bc49b8351026d 0x333c004402790b6 0x1b5c36e802710ba 0x11142df80750db6)) (q (w 0x64c693858d0046 0x1ddc1248283050a 0x10c10186cb0e5e 0x13ac48f84608013) (w 0xc5454784e309de 0x362418f8025062e 0x243fe873b1b22 0xad415883850572))) (q (q (w 0x303c1de82ef0406 0x10c16c833f1b1e 0x29044e980048013 0xb640048003135a) (w 0xe19f8c0f0406 0xc123804703dd 0x1c9c39f8ac90406 0xf140d28c0f077a)) (q (w 0x21a2001c2d90eae 0x33544d64005803e 0x8e2e48cda8013 0x2432012c35713ad) (w 0x10e4c280278002 0x11e4c78001077d 0x183a09bc05d12dd 0x21c20c9c619055e)))) (q (q (q (w 0x167400086310d3a 0x30618980c08353 0x75607389b1060d 0x1234245832f07c1) (w 0xf4a0ecc6410922 0x171454241e387ae 0x79e16e8cb883cb 0x110a0f7c3a30f05)) (q (w 0x2bc1ec41ff9386 0x85e22d8e6e815f 0x225a113c669190d 0xa6c172422f9666) (w 0x91613a82e48467 0x12da123c1ab03f5 0x28ac3b885bb0b96 0x84c02886670626))) (q (q (w 0x1e343fd87890402 0xe045a4829e84cb 0x1fec132813106de 0x9d610882e50f1a) (w 0x2d247088d29131d 0xecc17e836f0702 0x2ccc4364283838e 0xa6e5758946850f)) (q (w 0x197c14fccfb043d 0xa6c15ac16d055f 0x2f9a15cc3571302 0x26bc19289470c86) (w 0x1e3c4c08b990e7e 0x160409582b90f26 0x3bc0b681450cbe 0x74409842b986ae))))))) (q (q (q (q (q (q (w 0xa6c3c9873f16c2 0x22ac10582b901de 0x7464c089110256 0x99613285551455) (w 0x260214dc12b10d9 0xffc3fd878d15c2 0x4c44a3898d09d6 0xae609b80e913d6)) (q (w 0x15341f785850181 0x65414c898105ca 0xc6c0988947026e 0x222c15c8145038e) (w 0x2d82060c13701d2 0x1e3439f87fb04ca 0x199c27a84a50f26 0x26041f7898d038f))) (q (q (w 0x12fc074892f1086 0x99609b80c1128e 0xa0c17281a10345 0x1e3c3c689af0ff6) (w 0xfbc4c684f5094a 0x3044a384bf01d2 0x26041328131026e 0xa1a060c29b11c6)) (q (w 0x304023891104ce 0x3063108280808f 0x251a02cc05905b5 0xdcc1724265884e) (w 0xa1e1ba82e48507 0xb9214cc30305c9 0xbfc172429b8602 0xa9615282e48573)))) (q (q (q (w 0xb9210dc27f0435 0xbf417242a18542 0x9de13b82e48583 0xb92041c08305c9) (w 0x1f417242c585e6 0x1fe03f82e480fb 0xb92169ca8305c9 0x2ea417242d98812)) (q (w 0xbbe21782e485b7 0xb9211bc23705c9 0xa4417242f388aa 0x7e60fc82e48523) (w 0xb9214ac27f0529 0xca4172421d843a 0xbfe18682e485fb 0xb9200cc01905c9))) (q (q (w 0xadc17240938126 0xb961c082e4856f 0x24320cbc27f032d 0x9c43e64005800a) (w 0x36ea009c01b0026 0xc2200dcb1319ce 0x144b5427187ee 0x4e00e8012800b)) (q (w 0x223a00ec0471155 0x2af40d0827500d6 0x1e4c3c7873f135e 0x13c2a6894b15c2) (w 0x26140748b290dee 0x344438884b126e 0x12c25c805d09d6 0xd2c095830b0792))))) (q (q (q (q (w 0x314438404f877e 0x26144a5805d06f6 0xd2c03241a1915e 0x226c12a4275873a) (w 0x40c19981dd016a 0xe741a589e30d2e 0x186c04d84590162 0x2f1c6db8a4b0bfe)) (q (w 0x9d41a581110712 0x1341a5809b9906 0xefc02781a104ea 0x2be1ab80ae809f) (w 0x1a7402681650cbd 0x26c34e80d08163 0x26e1a580b10d3a 0x1c603880550501))) (q (q (w 0x2c642f801f127d 0x2d6437801f12e1 0x26b2068c0e11c35 0x37c3ab873f08ca) (w 0x13ac1ff81c51002 0x4460fe82d08207 0x15341058a490419 0x1dc405e836082cb)) (q (w 0x138c1dc85530b4e 0x268c1a983a309de 0x2cc6228c0f14b2 0x26943a087510ff6) (w 0x199c18980510e6a 0x23e34e808e817b 0x120d0c69d0a75 0x2c40fec5b517d6)))) (q (q (q (w 0x21940478071016a 0x182c04d83bf04ce 0x21c241838e84ab 0x1a7428f85210026) (w 0x954305809b077e 0x6a2009c1a10bf2 0x1eb4298846b04aa 0xbe409883ff0ffe)) (q (w 0x12ec28585210026 0x1c443284eb0162 0x26c1df8267016a 0x2cc08840138c16) (w 0x111c0348004810f 0x6a423585390552 0x26b4043829b03fa 0x1d5c39f87ad0166))) (q (q (w 0x20043ff80f10e82 0xc4c1ff81c50fea 0x204404781310cce 0x2d42758bcb10b6) (w 0x12c05880710976 0x26c1df826710ca 0x4c24f81070c16 0xacc00240138d3a)) (q (w 0x1c40588107080a 0x7c428885b1022 0x26c1df80b50026 0x82c00240698c16) (w 0x1a446d80131146 0x2f44d640878136 0x7cc37b84308167 0xa0c0028079000e)))))) (q (q (q (q (q (w 0x7ec44180b30262 0x17c2c6800b010e 0x228c0db80450982 0x219446d8833123e) (w 0x2d4047801300d2 0x182c04d83bf0162 0x1f92003c47300e2 0xc4c028866709d6)) (q (w 0x19cc26784248017 0x1fec0ba8c0f188a 0x26942dd87410ea2 0x8a421f82a30e6a) (w 0xc4c105833f041a 0x2644030866702ca 0x15342c3884b126e 0x1aac1df80430002))) (q (q (w 0x4e003860b018a 0x25ca022c4eb12e5 0xec2034c00715c6 0xcfc0348a99008a) (w 0x1c3058e111322 0x2614062820b0b0e 0x8aa022c061000e 0xb240c68423052a)) (q (w 0x4141c480af0122 0x2d8c53481dd0212 0xe4435583570126 0xefc00981310476) (w 0x4e30580450002 0xefc0008b33115d 0x10dc00980070c16 0x13435580248027)))) (q (q (q (w 0xac46a640138026 0x252c1058a92804b 0x2a5c0c488af01a6 0x26444b98061098e) (w 0xefc021800106a2 0x4e003860b0026 0x4e00981730189 0xbaa022c4dd110d)) (q (w 0x172034c0070026 0x182c03483bf06f6 0x4c437894900c2 0x1e6009886e80e3) (w 0x20b42da89bd0801 0x218a043c60b0f16 0x1cfc4e783210c8a 0xb0c04387bd0f76))) (q (q (w 0x252447280e9032a 0x22b42ce804b0616 0x1a41df86ab0026 0x17403c80710c16) (w 0x1c63058069077e 0x260a03cc203048d 0xf0c030407180e2 0xefc355810f056e)) (q (w 0x2aa043c60b00d2 0x1a41df810f050e 0xc4c25a408f8c16 0x48c04781310b9a) (w 0x250c030880b00e2 0x197c026801310be 0xefc35581510792 0x1b7a048c60b00d2))))) (q (q (q (q (w 0x11841fc822304da 0x123424581a70336 0x1c244e781d907ee 0x4c41f082d7159e) (w 0x1cf439d85bb0b96 0xc9c36482b7010e 0x24443f84f503e2 0x784074820b0712)) (q (w 0x12bc030880b01fe 0x13402a854d0966 0x197c4a1889d0b02 0x1aac0a881370792) (w 0x217c3058069077e 0x198448b882b0026 0x24603880071296 0x27c23f828f03dd))) (q (q (w 0x191431b819b02b6 0x2fbc071808b0902 0x1e343d68137097a 0x1ffc3a089f50e16) (w 0x2d2c3fa88010ff6 0x26e27881ab1056 0x27c23f80d90291 0x315c080815b0a1e)) (q (w 0x22c6fe8d7f0902 0x1eb409b84bd01c6 0x1fec3ff870b0f1a 0x6ac33086731002) (w 0x202a045c09b09e2 0x26e009885f0096 0xc4c04d8e6500d5 0x21fc091813100c2)))) (q (q (q (w 0x1a41df86ab0116 0x244009885f0c16 0x250c003894b00e2 0x22bc1bd80608117) (w 0x13c03040918b3a 0x1a41df80710d56 0xefc35580850c16 0x4dc048860b00d2)) (q (w 0x4c0038871130a 0x22c3058069077e 0xf843228d9a809f 0x15341f782110b9a) (w 0x71c098409181d2 0x43c04782e510e6 0x3a444c88170122 0xefc1f7806106f6))) (q (q (w 0x12fc038860b00d2 0x1342ce85810116 0x169c1be8a9e8123 0x10e420e874107b2) (w 0x122c3b287350332 0x2ca43958b3f0946 0xd0c09884f50a06 0x184172888701d2)) (q (w 0x1aac0878087011e 0x13c3058069077e 0x249c2c084bf00e2 0x167404888a700be) (w 0x4bc137409b8116 0x5dc11283a3037e 0x49400a824d00b2 0x1cec56789cf0d96))))))))) (q (q (q (q (q (q (q (q (w 0x2ddc0d68abd0e7a 0x26c03080e90686 0x229c41d892700be 0x16042ce804d0122) (w 0x22c25f807100d2 0x26bc1c18e4a80bf 0x17343c9878f0e7e 0x265472540918422)) (q (w 0x24443186450c82 0x17341f780e90422 0x1aac02f80848123 0x1743058069077e) (w 0x1763058069077e 0x3a45ab81c50089 0x229c275804b00c2 0xefc3558013026e))) (q (q (w 0x22c260860b00d2 0x116027807100ba 0x11409b82ed00c1 0x1c43058069077e) (w 0x1e3473b404580ba 0x4dc07484eb15c2 0x182c03483bf00c2 0x114027805d0116)) (q (w 0x109c428404580e2 0x13c330808b01ba 0x4dc42d881100e2 0x182c03483bf10d2) (w 0x2dca025c0450026 0x1ef439f8087011e 0x2144030820b105a 0x54432f804d0792)))) (q (q (q (w 0x21a435581370096 0x4c3058069077e 0x65a02ec08b008a 0x213c091811905ee) (w 0x173410a8a2b09be 0x20b43db87fb00ba 0x1840f0820b0712 0x13402a854d095e)) (q (w 0x5441e4865f10a2 0x11409b88690096 0x1c4045804f0cc2 0x182c03483bf0d56) (w 0xd2c1df40458026 0x4c003860b05d6 0x376422e4007808a 0xb62009cb2b0a1a))) (q (q (w 0x163c44e404581f6 0x1362af87850097 0x170437f87b90f09 0x221c01b8882809f) (w 0x223443f80071116 0x21e4243888e80bb 0x222c02e814500f6 0xb04172405f800e)) (q (w 0x22340ed806080d3 0x1a402f887f0a9a 0x222c03d887900ba 0x213a02fc887000e) (w 0x220c0b6888d0122 0x17c05d865f00c2 0x1740a2887f00d2 0x1c445807b10f2))))) (q (q (q (q (w 0x30432f405d910e 0x99c42780fd02da 0x17443d8001111e 0x222c01b888c80bb) (w 0x174441887f000e 0x4447405d910e 0xd54427887b04ce 0x223202ec05d06b2)) (q (w 0x21cc003888b05f6 0x220a02fc87b00ba 0x213c1a5887b003e 0xd0c020407186a2) (w 0x220c372887e80f7 0x1743f7888f0cc2 0x216003888b110e 0xdc2208cfb02c1))) (q (q (w 0x174003888b10fe 0x1a8433d83b300e2 0x17c042839d1106 0x26b40984087910e) (w 0x1ef44df873f03be 0x144474854d0f66 0x21fa045c6a10b22 0x26bc2b2888307de)) (q (w 0x164409889ad0e76 0x21c42783430b82 0x17443988870fde 0x192047c0071116) (w 0x23c0408033019a 0x213c1a1839d0116 0x17c04286a1010e 0x1c44588870fde)))) (q (q (q (w 0x184038805d10e6 0xe41c94033911a 0x2b41e083df1ade 0x1761d187a48073) (w 0x252a02fc5950a11 0x28cc4a54065806e 0x20608c803280e3 0x45a042c9a103fd)) (q (w 0x25cc043c4f501de 0x26142c8820b0b82 0x1c4c788e71322 0xb742e4805e8117) (w 0x263c038898480bf 0x1cc42934071800e 0x19e429588010b66 0x86426f81810412))) (q (q (w 0x11ac038816d18aa 0x1f640f381e50bc6 0x26142588591037a 0x172416e820312e6) (w 0x239c4c88007131e 0x263a038c915039e 0x25cc4c2800700ca 0xa1c1a582fd18aa)) (q (w 0xcc4c8891500e2 0xd0c020898480cb 0x263c4c8806510e2 0x19604588e7000e) (w 0x47a038c007131d 0x239c0328071067e 0xe64e1803880cb 0x8a032c0651309)))))) (q (q (q (q (q (w 0x1042011c3130cce 0x252c0ca85c101d2 0x239c0a2898512e6 0x194003801d115e) (w 0x1c4175891480e3 0x1312038c9910226 0x72409d813500da 0x1c409c88708117)) (q (w 0x2612038c065115e 0x252c4c88973006e 0x1c40328007003a 0x6d46cc812880cb) (w 0x1a61aa806880e3 0xca047c2870065 0x4345b0409b89e2 0x17042c8820b052e))) (q (q (w 0x37ac003825d06ae 0x228c4b580650002 0x184003825d0256 0x73c04d85348157) (w 0x2d741be83d10332 0xfb406582cf0e2e 0x30946cf805f0236 0x27d43db87770f5a)) (q (w 0x1fd43fd87fd0ffe 0x11d42c8820b00a2 0x25ac04682cb127e 0x247c4198357000e) (w 0x4c404dc8a300c2 0x9740008deb0156 0x9740958065000e 0x1b444b540ab800e)))) (q (q (q (w 0x1c4b788db0176 0x2a9c3fd87b70136 0x1c4b780930b92 0x448483570cbe) (w 0x82c08687e68137 0xd5c003896b011a 0x26c09880011212 0x2b605588db00ca)) (q (w 0x228c05d803112d5 0x197c04d8131015a 0x44b7890906ae 0x26e055800700ca) (w 0x1c08984791221 0x1c67d40ab8002 0x87c11d83570cbe 0x26c0a283570cbe))) (q (q (w 0x4c40ed8068815b 0x24fc4b580310a9a 0x19405588a30176 0x1840a283570cbe) (w 0x448480ad0136 0x26e4b884c700ca 0x1542f48baf1435 0x26044a1847500ca)) (q (w 0x2d240dd8a148157 0x270c3b387ad167a 0x1f643ed87e1080e 0xf3430b875f0e1e) (w 0x286c287850d0e2e 0x171c2dc806100a2 0x11d427586610002 0x337c33740ad8976))))) (q (q (q (q (w 0x11d42758661015a 0x9f43068028815b 0x1ffc4fa87670f5a 0x171c33087f50ff6) (w 0x2b43fe85ed0eee 0x44c4538e3d1726 0x144493883b09d6 0x26042dc89430976)) (q (w 0xa6030812b000e 0x2ac01486511ab1 0x250c02884750976 0x19433080611302) (w 0x26c4c184eb000e 0x13d404740298086 0x270c3388b930b92 0x309c24d880707b6))) (q (q (w 0x1984257850b03c2 0xd5c0a2865f19f6 0x1c02a890d1442 0x260c014809b0002) (w 0x51406b40ab80ca 0x10c055802906ae 0xa626380071302 0x197c003812b19f5)) (q (w 0x244c1ab816d028a 0x197c10f80650002 0x44898357028a 0x2d8a021c06502da) (w 0xcc09883710172 0x7a4043882b005e 0x1b940a2865f0b02 0x1edc1c68e170cc2)))) (q (q (q (w 0x171410882cb0ff6 0x1b940b680011206 0x26c03082110cc2 0xd4401480650086) (w 0x1045798cbc8087 0x1edc09c88970416 0x18400082cb0ff6 0x19404d80290b82)) (q (w 0x7a440b80ce8157 0x13d4043829d0416 0x16042e0800101de 0x1ae0358032815b) (w 0x5b432f809b015a 0x1ddc3fd87b70f1a 0x27d40bf8c330ffa 0x268c3fa874100a2))) (q (q (w 0xc4c03280290b82 0x2b60a280930262 0x4c405680310175 0x2ac0a2865f0126) (w 0x5b4014806106a2 0x4ac48940318086 0x19400080310087 0xd5c0a2865f053e)) (q (w 0x1c0b680311226 0x2e3a018c0650002 0x12ec23a840f0806 0xa2c3b2859107de) (w 0x211c49988ad1292 0xc404d802900c2 0x2ac00080428157 0x43408b404380ca))))))) (q (q (q (q (q (q (w 0xd5c44e85910416 0x448184c70b82 0x26c01b84eb00c2 0x19401880290086) (w 0xab430840319666 0x2ae1ab80928087 0x11c1ab84c7055d 0xc403280011222)) (q (w 0x99400e40ad800e 0x26343308843125e 0x2a1c003809b0052 0x1940008031015a) (w 0x19044e782aa8053 0xfbc19283e10e7a 0x26e0cc8b128063 0x2272056c0070039))) (q (q (w 0x22b445388a3006e 0xbc41df40af803a 0x1941f382808167 0x941de40b98002) (w 0x20043a787310006 0xb8427586791b7e 0x21b2001c2030b92 0x16f42af4025800e)) (q (w 0x2d448940bd8a9e 0x3160038e308183 0x33e2e48ba5154d 0x1d206cc1710065) (w 0x8fc14240dd8db2 0x9ac18c8c5b03da 0x3622071c2070aa2 0x60c03240fb81c2)))) (q (q (q (w 0x199c1898c368203 0xbec4b8410780a2 0x184202896f005a 0xecc089800704ce) (w 0xb64b5800100ca 0x25c40e58b331145 0x25bc016886512d6 0xb61d98061000e)) (q (w 0x1d3a084c1951145 0x21619f817d010a 0x172086c2830065 0x122c24985130372) (w 0x43e003892e80bb 0x210a088c18f00c9 0x1c4a34119800e 0x47e00389808237))) (q (q (w 0xe200fc01f0059 0x17400540399342 0x1acc1de81eb06fe 0x2408180f10552) (w 0x1d043338313038a 0x20043ab87f5020e 0x12ec5e884750a62 0x32bc0d287fb0f1a)) (q (w 0x13ac1ff87ff0f5a 0x51c38083408017 0x2c1db835f09a6 0x32bc2988bd1034a) (w 0x199c18984750976 0x1e343fa874109d6 0xffc3ff87ad0ff6 0x17601689088017))))) (q (q (q (q (w 0x172023c007008d 0x104c01440f1826e 0x1de04c80768053 0x7207dc34301f5) (w 0x122c2644103927a 0x22e1a6808a8247 0xa3200bc313002d 0x4ac10e41258626)) (q (w 0x4de2c58178825f 0x192054c27d0151 0xe9c03241398d42 0x51e1ce80648277) (w 0x1920a4c39700c9 0xeb4032415b875e 0x5961cf806482c3 0x1920b8c3a100c9))) (q (q (w 0xea403241738756 0x3f607e806482eb 0x1920bbc1d700c9 0x1a5403241798d32) (w 0x19634b806482fb 0xca0a6c14d0065 0x52c019415f82be 0x58e0b180328297)) (q (w 0xca0a7c14f0065 0xdc401940f381e6 0x60e0e780328303 0xca0c4c1cd0065) (w 0x3d4019418d83a6 0x20e041803281eb 0xca03fc07f0065 0x704019418f8386)))) (q (q (q (w 0x5ae0b58032832f 0xca0b4c1690065 0x55c0a9403382ce 0x55e080827882a7) (w 0x59e19a84a900c9 0x315432f8621095d 0x6861a781510202 0xefc0d080371225)) (q (w 0xa4a0d0c903121a 0x12fc07489130cc2 0x240c48683bf0342 0x8bc42c41a1919e) (w 0x233a0d0c23b0342 0x6960d088971cba 0x21640b680d708d2 0x33ec0ce40d7834a))) (q (q (w 0x69442c816d000e 0x102a06bc1a101ae 0x244c1058c550cc2 0x225c1df88cf01ae) (w 0x243448980b30342 0x640a7836a8167 0x5f200cc10d04ee 0x178c2f480d78276)) (q (w 0x54e0a9836c833b 0x68627884750321 0x6961058a951b3d 0x5f2059c0b300b9) (w 0x51c03241a7828e 0x5c40b280948353 0x6b61088b7882cb 0x1cfc0dbc7b711d9)))))) (q (q (q (q (q (w 0x6da0dcc8010ff6 0x68c47d41b7934a 0xd1411641bb8626 0x44c1a241bf8226) (w 0x70426383308383 0x6fe0df83490256 0x114c22580350549 0x8f40a9403580fa)) (q (w 0x1ddc02f894280fb 0xb14037405f8ffa 0x252037c3d307aa 0xbbc0f14153831a) (w 0x70617f818f031a 0x1ba041c0830f45 0x69a037c2ff0676 0x2f4c4a141c38bc6))) (q (q (w 0x7260a4817c838f 0xf5c04b821705e9 0xbca0e5c3b306fa 0x1d3a0e6c08f0102) (w 0x2e20e7cc630072 0x1b407a80f303f2 0x2541a8816d0116 0x229c19f81ce80db)) (q (w 0xdf40ad816100da 0x1c4c089271076 0x237c00f88691306 0x7c434802d0576) (w 0x1b60e6890d0002 0x1b407e8145004d 0x3640a6808280db 0x96a041c10d02d6)))) (q (q (q (w 0x5c4177408b8582 0xd5c1ed80b987aa 0x56e09c808f0306 0x21a4255833d0381) (w 0x23c46f813902b6 0x24344c1806d12d6 0x16d40fb830e82c3 0x23c0c182f282d7)) (q (w 0x5c4196886882e3 0x5844b5890d11be 0x1c4c0898300da 0x28613b80a082e3) (w 0x250a0e0c18305b1 0x34c11380970852 0xcd409a837d07ae 0x131c0bf8c330216))) (q (q (w 0x1fec3a089f50f1a 0x23d41898a590fea 0x20ec0c183570382 0x25ac27588df00a2) (w 0x1c4c0898300da 0xb6c01a80a08217 0xcc0a7814d04b2 0x8da019c07f01b2)) (q (w 0x23c01ac3910696 0x8cc0b582a080ff 0x254122836902be 0xf2c1e7818d031e) (w 0x15c0e2813100fe 0x5c40858869057a 0x23c46f80071302 0x5844b584eb121a))))) (q (q (q (q (w 0xca03fc98300da 0x73c04a88a70572 0x20ec1be817302ea 0x237c0368983124e) (w 0xce086807f005a 0xfa050c10d06cd 0xb4c1b280950522 0x9643d1844f0896)) (q (w 0x53c0a6814b02c6 0x21a401980830142 0x1fc0038981003e 0xce00c810d00da) (w 0xcc07a80f30f45 0x1fc00f88690032 0x2e00589428033 0x20ec016801911ea))) (q (q (w 0x237c03f806d1306 0xb4a00cc0071302 0x6240cb8095021a 0x1fc00f88690032) (w 0x1b441d800a8033 0x237c003898100fe 0x25ac4c1801911ea 0x21a2005c07f0002)) (q (w 0x229c00f80199666 0x1fc00588df067e 0xfa40fa82848017 0x229c5bb821b05ba) (w 0xb64c185c911be 0xb2019c62102ad 0xd5c22085810256 0x3d407987a30016)))) (q (q (q (w 0x6041ea402d921a 0xfe0408d870292 0x1b64c18b69154d 0x1f640ae85e301ad) (w 0x8c01c858111ea 0x5b41a889810cbe 0x249c41d800701fa 0x2c5bb88a71306)) (q (w 0x25ac46f801f10d2 0x4445684039921a 0xb4007813502d2 0x2046c383b302da) (w 0xd2c01f80071302 0x3c0e38868801f 0xa2433b807309be 0x2694365872f0ff6))) (q (q (w 0x23d43338ac90e76 0x26045b4803f05ba 0x229c4c180070696 0xe400588df16ee) (w 0x165998004801f 0x5dc032402d801e 0x51c1a383d90936 0xb401ccd870102)) (q (w 0x4e41ea400f801e 0xc05981830302 0x4ec00383511302 0xbb4004886911ea) (w 0x229c007898309d6 0x25ac00588df16ee 0x260c25580188007 0xe001800f11be)))))))) (q (q (q (q (q (q (w 0xb3c47a8667163d 0x260c00683d90302 0xc4b54009868e 0x93a007c0270007) (w 0x8c15e88f50302 0x1c0a28981019e 0xc00588df1306 0x237c5bb800f0102)) (q (w 0x17c036400f8016 0x260c00180071302 0x3e007800b114e 0x25ac0c08c3f11e9) (w 0x2004434800d0e7e 0x1b4040812b028a 0x2c0008007121a 0x36007800311be))) (q (q (w 0x4ac43484ab12d5 0x237c4c18001121a 0xe006800f0006 0x360a38141034d) (w 0x197c0068137043d 0x260c19e814502da 0xcfc486834310d2 0xc46f80071302)) (q (w 0x3552006c00b114e 0x2da44b5800d00be 0x2c45380071302 0x389c00c400d9306) (w 0x340018039001f 0xb3c5848bdc8033 0x16243fa824313ea 0x250c0ca8b6900da)))) (q (q (q (w 0x2040038047028a 0x643308001121a 0xc19e89830016 0x3c0014019801a) (w 0x1ea404d400f801a 0x16242758db30012 0x25ac15e84c108ea 0x4e44a18b69032a)) (q (w 0x51c4348007008e 0x260c46f800f0256 0x2600c800d0016 0x4ac4348057008d) (w 0x24005c001121a 0xe001800d0032 0x444082807d0199 0x19419a833302ee))) (q (q (w 0x7141be88f502fa 0x25ac27a80ef039e 0xd440b689810cbe 0x249c41d800701fa) (w 0x21a419f89830006 0x229c48688df003e 0x3627a88748013 0x3e6c381010351)) (q (w 0x3c00240098012 0x51415a40098012 0x44868349000e 0x344b540198012) (w 0xd0c001898311be 0x229c4a1801910d2 0x4004400d91be 0x12bc4038c288033))))) (q (q (q (q (w 0x15425f82df02a2 0x11c0a2819512d6 0x250c4c180090cc2 0x2434095886901c2) (w 0xc46f800d0032 0x3606588f48013 0x243441d8085023d 0x260c0018009114e)) (q (w 0x144a00cc92711be 0x14e4298879f033e 0x2abc3d4848d1a4a 0x199c16f80c9164a) (w 0x25ac47a80ef0976 0x4e4493883b0156 0x250c23a81910032 0x260c00184f111be))) (q (q (w 0x1c4c088a7018a 0xd0c00d40198012 0x6443481ab01c2 0x2427888df1286) (w 0x260445389830006 0x2f846934019800e 0x9f40d783eb0482 0x542528b5704ae)) (q (w 0x20ec4b580ef0976 0x229c2788051124e 0x1e343fa89f50cc2 0x1eb43fe87770ff6) (w 0x2400c8b490ffe 0x2604001898311be 0x1400ac943000e 0x1ea45898942800b)))) (q (q (q (w 0x4ac43481ab01a2 0x2427888df008e 0x1400a89830006 0x6e59980148033) (w 0x270c1e98a590019 0x51c5b487a90582 0x6ac4a183bb1626 0x11c09c801b10d2)) (q (w 0x1400c833d000e 0x260c001800909e2 0x2c00c4003802a 0xe00480150006) (w 0x3f40038351055d 0x12c00e400582da 0x92004c003018a 0x2cc030801f05f6))) (q (q (w 0x2cc05a8003000a 0x7c428400b800a 0x16002800b112e 0x107a005c33f00c1) (w 0x1f440318089014a 0xcc32f400d8da6 0x1407e8151069e 0x1646a1844c800b)) (q (w 0x13941fb889d07e2 0x97c36580e90122 0x17340d6843d017a 0x8444ee873b135e) (w 0x228c690893e802b 0x1b2c0048103002a 0x277439d89af071a 0x5600185cd0422)))))) (q (q (q (w 0x40c00a86430099 0x26bc00185cd0422 0xc1088abd0e76 0x21a00ac343000e) (w 0x6610585910b82 0x6e00c81d10049 0x46a002c00f0009 0xbec08c810f0566)) (q (w 0xdf41a28338801f 0x1d441248dbd0442 0x49c39d89a50d96 0x26342c882e70052) (w 0x3c060800706a2 0x17400280030416 0x2ba007c0610166 0x8e002801d800e))) (q (w 0x74059800b001e 0x7c059400b800a 0x1c4c6400b8016 0xdc59980b0801f) (w 0xc005800500ba 0x18ec59140278166 0xa633c8aab0ff6 0x9e0058027008d))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,100),(2,1032288),(3,241),(4,16107503721),(5,12886278270),(6,35810893623244741595004480414500346161965190684676),(7,1015920),(8,38388006967746293204951081),(9,519972560624373212526102610897701255118854),(10,415985635267935937580453036057),(11,34155954888288460069052461),(12,37783101282028115233939485),(13,4868087820414735426837498336354328),(14,11275083816),(15,532505),(16,104465954054246),(17,11275321384),(18,10201464856),(19,12885934205),(20,309517654655852345189890433092),(23,2576175538829464432596203228962822),(24,2109620689267213677712329436069908),(26,869298094726185004),(29,37782916828106973314981929),(30,129359674893746038485884964),(32,4612194980714376503337),(33,111225344864161882050125871),(34,869297542688194604),(36,13208400238713586335751),(39,37783433377473436647235620),(40,974901),(43,572019281593049113),(44,732891937394493123879929847825),(48,52),(50,140752388079742),(51,14020088513050138386517),(52,869297543761887276),(53,140750440726556),(55,9445602263833814761516),(56,500942169379653601970413830110303632916497),(59,1207009233309114377),(60,29319144589005041095122969),(61,4612194980714175078425),(67,309517654655852341339250524189),(69,7121298999746523037740),(70,131949784834132),(71,106115556016156),(73,9445602263284059414572),(81,45943793340336625767063576),(83,8782738951750948502671774907006993),(84,533626229108552894575460383807830131146758),(85,1153027620029538348),(86,917544),(87,131952670416936),(89,1572928),(91,2150123604822501335320604474130436),(92,633883637721715637969776263212),(93,15637749862),(95,11342766182),(97,38388006927212796845662253),(98,860201),(99,477895937888417728480060022808),(101,106115557187628),(106,85837127659278206108901395),(110,14499483130901624365060),(113,8377516670289532498559053301358627),(114,732891939054749636707565772808),(115,107598567364772951415496749),(118,314474552637028745773414981673),(120,917588),(123,12953542806),(124,263409273004556988532299159350387844598478189591920646),(125,11363433064927097757721),(129,131948911960089),(131,1860055370077528117),(132,140744334147624),(135,917571),(138,519997982211214556927826553360643860406292),(139,309517654655852345187541221396),(140,917511),(141,917576),(142,1603340847951945795),(145,12544222869320035377220),(146,37783101282013821784203305),(149,12953395353),(150,101165808427156),(151,869297542688202796),(152,1523770),(153,309519165702428380784952156185),(156,17248559230),(162,17248559200),(163,12953575550),(164,106115691405438),(169,869290396399943708),(170,4739062180264293245549874890880678384057319428),(173,869278849178107932),(178,106115691053182),(179,1153040814370652286),(182,14563876960),(183,309514329408669446731498463249),(188,1153052361390276734),(189,6510321736),(191,115464000900497403604779039),(192,106115557187612),(193,106113677860892),(194,12819325052),(198,106113677795356),(201,13577312604388730732591),(202,17181253734),(205,85837127659277656353087508),(206,1153024316528255079),(208,309519165813108838629602828317),(209,106115422822502),(210,267426484283500698190626570281),(216,32519671564290554878401720823532250727829821587462),(217,89464680070537568997154854),(219,127243427479589532243238948),(220,115154169283443240496177188),(221,7121204388965478998067),(222,15385147564608570368041),(223,869278850386722918),(225,140750441398383),(228,1153052359444095102),(229,157163362725891518237399724932567389076622725044936518876809854982),(232,72541194385014197410242589),(234,279804977391716499256636776493),(244,128099950329896),(258,732894659248524229666949767173),(263,38387564200851426981093421),(271,15637618790),(275,14093884494345543704638),(280,7010609527556261871719),(282,30529029805961730265759748),(284,96768365985894),(291,29319144589002841736323097),(296,124828379849053817872900197),(297,34155954888288459867660308),(303,107598382910851808959569965),(304,279807698323495990643430916169),(312,487303126885849986572636982142785829486598),(317,693275741697817796392014520342),(325,8458014897930269614547881758629894),(327,115464000900497403604779055),(331,11400650846886532259876),(332,106114751537196),(334,7221379655909810011544118534676500),(335,131957033074841),(339,37783101282034713645785113),(351,131403519107230),(352,106114751733804),(355,4612154448317730168877),(357,1711437685778686053),(358,314474552489270128004347174937),(362,2292174755704602402217194485432326),(363,20771662138204466030724841440358580244),(364,869297543158374444),(369,111225344855152483302219793),(387,11363649245406799765549),(391,309517654397525850770360270873),(398,8539174250230955512685298392178741),(406,38388006967742993596325913),(443,14020088508101597437981),(445,3726625148993387438105),(457,1783483732595408962),(461,1765436344710070278),(479,12885819456),(483,37782916828106973314981924),(486,1769972933713297474),(498,108205096607172241304387685),(515,21878325319),(525,881503981245039526144649830436),(530,262470491963644309505084358662),(548,158471136067117589551607054342),(552,126035128867289459990429732),(555,31060344261868003356240127267890467952089834397702),(559,207182077077110800),(560,262470491963644302907209203716),(561,277330608654923735874344075280),(574,12396644407632368042000),(580,9445813948409464553575),(587,500914421684394363039394277599433283846150),(593,37782916774040688042352660),(614,14093884494345342296155),(725,2695449),(757,500914421643819640010762882085025894088710),(789,309521886043776930734474993684),(869,3481897),(871,3547417),(872,13134590743870720876589),(881,309054892253195809515466024032834398810279675540062212),(882,37783433377473435775082532),(883,459406197741830160),(884,129661795582611912733114394),(901,3547421),(915,3547433),(916,3219755),(920,3547437),(927,3547445),(928,3383611),(949,3514697),(952,15237560108916392214578),(955,3481969),(966,3449173),(982,3514721),(987,3449189),(1002,20937592543552548705730212672303054852),(1011,4612172439626294001684),(1017,279807698323486981245152862244),(1041,37783101313563760603562032),(1046,13134545706773861965860),(1070,14647012061241271173124),(1118,12953542695),(1140,107599010140683813456879657),(1152,68173277896725),(1176,415961757322706005379592093700),(1233,208915598770235),(1237,3416405),(1239,3481957),(1242,9924645567924050903044),(1244,14056905430107817541668),(1247,3383655),(1255,3514709),(1274,3383679),(1282,1153049062452764825),(1283,37782916796574630708224025),(1301,14020088513050138288157),(1302,85838345315523856779345932),(1303,3416421),(1307,37783433354926297895436300),(1319,15975132598552018321428),(1324,208915598639163),(1329,106115221471290),(1332,106115422945430),(1335,102816686661801),(1361,37783433251347905049411613),(1363,208915733127276),(1383,3514649),(1423,37783433377477285340905520),(1429,14093884494344469831742),(1430,68175425511449),(1433,1384601),(1435,37782916828106975730884644),(1444,1711437685778554909),(1452,14351864145614343290884),(1456,1387141124380196884),(1457,12953542822),(1475,2109509264084285687177835008262164),(1501,34897455101275552323147618288940118525485949198342),(1509,3394597273062768812051),(1514,693275741697817789794676277265),(1515,2576128492272046993798200480104454),(1519,684609272277508120),(1520,2576145827663652890332513010057222),(1532,12433402761948549922820),(1542,10330573028832560971783),(1547,693275741697817784297118154772),(1548,257522056795314166893839196185),(1551,14093884494344469569567),(1552,111225861386506195044180016),(1553,12544222869320035377172),(1554,13134590746069945851940),(1557,1211524377943007266),(1558,14563639392),(1561,14093884494345543311407),(1574,106389641527148872540528717),(1620,12986944727638819987479),(1621,13134563722822712401961),(1627,37782510914145868839198745),(1633,309521886043776930733535469588),(1636,37783433377475084706750505),(1644,12953567382),(1648,37783433377478385121165392),(1650,37783433336941040000933929),(1652,38388006967750141965828144),(1655,1049406888602738713),(1656,37480869827131057157414937),(1667,2190750330402161762012256058769428),(1675,92367298666521),(1676,558486489525461017),(1706,1711436585126076501),(1716,37783433377473435439538224),(1738,37782916774040687840886804),(1741,267426182052122370021991555097),(1747,108203214755541699262816303),(1748,1032469801304868079467978063892),(1751,7221379650771543236786418746949652),(1765,102763269914690654201880605),(1772,14093884496544902397999),(1775,37783433323401100503883788),(1803,4686036006804967432228),(1812,107599010140684363212816420),(1820,4612235519711247114276),(1826,12987512183940916576288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296213 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9c0058b3310dd 0x228a005c0b3003e 0x1409588ad1aaa 0x1edc3fd85c50016) (w 0x18405680030da2 0x12ec2e68028803f 0x3c44c684eb07de 0x161c013c11b000e)) (q (w 0x25246aa893e8053 0xce0e18612805b 0x1f6c09c802d08ea 0x1b4416e87b70ff6) (w 0x7c2c380290b8a 0x2c002800300c2 0xf4c0c582be803f 0x6040e4806507aa))) (q (q (w 0x240443740298292 0xa409889a304a6 0x171436887b70ff6 0x18409c8355015a) (w 0x2d8c0ce83e4805b 0x21bc07082530262 0x1edc4df87fb06ee 0x2b42c186d10f66)) (q (w 0x2c002802d0272 0xc0308051003e 0x5240c08230805b 0x268c1e38131067a) (w 0x1edc3fd88ad06ee 0x2b42e285830da2 0x8440058005005a 0xb1a016c00300c2)))) (q (q (q (w 0x1c436898d0686 0x268c0148130806f 0xe609c886f0696 0x5c0d988bd0261) (w 0x1c9c3fd80390686 0x171436887bd0f6e 0x21ba00bc587006e 0x1cfc3fd80fb06ee)) (q (w 0xdc36887bd0f6e 0x1840168587002e 0x7c00580050006 0xf6c0c68164802f) (w 0xd2c005401f87a6 0x2c09c8194805b 0x1f5201cc023002e 0x374006403f8aa2))) (q (q (w 0xa240728cab0132 0xfd41fb86cb135e 0x69439d87db0e5a 0x84418381d5036e) (w 0x362c882dd0b8a 0xc7423a87db0065 0x25c44a4800d0976 0xb742e283130226)) (q (w 0x1d406f89b4801b 0x11ec238882b127e 0xf8c2a8802b08ea 0x1f9c6728a37163e) (w 0x171416e800d0cce 0xa40048131004e 0x14003813906ae 0x18410880170016))))) (q (q (q (q (w 0x3601c823b0006 0x9e00180c5006d 0x1641348c2b00e9 0xa1420d81b3040a) (w 0x1b2c4d780e30512 0x6dc39a873b0e5a 0x8444378343060e 0xce2c882dd0b8a)) (q (w 0x49458f834317bd 0xb742c880330cce 0xe400680270b8a 0xc002801700c2) (w 0x4c41a58028801b 0x360058139001a 0x5e00381d101e1 0xa64b881a1127d))) (q (q (w 0x13b40778d071291 0x242e280290036 0xecc0028113002e 0x8ec00182110016) (w 0x1e44a44009800e 0x8440dc837710de 0x208a014c5910b8a 0xd0c43784f117be)) (q (w 0x171416e85910052 0xe40068009004e 0x26002800300c2 0x2a006c12b1145) (w 0x1aa013c00902b6 0x2400580298272 0x1cf44e78dca8067 0x22b4105803796c2)))) (q (q (q (w 0x4e405581310256 0x59a01cc8e501de 0x4e41aa865f028e 0x2c68b886f19de) (w 0x25c401c897110de 0x14001803311ca 0x2e201cc0090016 0x2142023c01f0306)) (q (w 0x2142025c35706aa 0x23c023801f0582 0x24005804b0272 0x11e138855c803f) (w 0x8e005812b0045 0x13609881390125 0x8c02ac0a30049 0x8e01c80050006))) (q (q (w 0xd7c04b813f0891 0x1661d9837d02ca 0xf640bc81991c89 0x64c30785e300b2) (w 0x24fc2c784751ad2 0x1ddc3fa87411066 0x19e43ff87ad0ffa 0x1427880030b82)) (q (w 0x199c00580090582 0x3ac01f40598072 0x17046ca8c250abe 0xfe2e08d9501b6) (w 0x2c189813900b1 0x228c004800b009a 0x8c005804b015a 0x7c030802310ca)))))) (q (q (q (q (q (w 0x2c1d98016803f 0xfa011c061004e 0x24fc23a8ce10326 0x4e4049883311e2) (w 0x474474855f0c76 0x11443fd87d90f6e 0x16442e080190cf2 0x1401384f10046)) (q (w 0x82c01c80090016 0x2192011c00300c2 0x8c01280290032 0x240058061005a) (w 0x7e00f80030072 0x8e10582470235 0x156466180211145 0x1122010c5c10b06))) (q (q (w 0x15342f58da7013a 0x281c03b8120804f 0x197c66c84b901fe 0x2d6436b802703d2) (w 0x26fc15381ab0766 0x1ddc40086cf0fea 0x13c42e086790ffa 0x50c10982010042)) (q (w 0x41c5b080d50336 0x5643fa80510cce 0x3840d5870b145a 0x170433c88010e7e) (w 0x32c1b3402189e2 0x51c41580210262 0x1c2c0ac813d0272 0x170415386791002)))) (q (q (q (w 0x3840d584f1015a 0x2401680230043 0xe400280030016 0xd0c020801f0066) (w 0xc019802d0042 0xe4004800b000a 0x92002c061003e 0x3b408d40098206)) (q (w 0x1222005c0050006 0x541a5802502da 0x2c0a280070476 0xefc03080ad001e) (w 0x281200fc0050002 0x87c010c14502da 0x2c00f8015004a 0x8ec0028001077e))) (q (q (w 0x3c4030800f015a 0x1c00b80088017 0x2c03080050002 0xfb44dc86768013) (w 0x31341e6400b89ee 0x101c373875f0a1e 0x5610886e4801f 0x5e001858f1291)) (q (w 0x103c09182e3001d 0x1dac4e787ad0fb6 0x1eec3db85ed0bce 0xfbc07387f30976) (w 0x8442e2893312e2 0x1423a820f002e 0x1844a480030012 0x12fc3228030801f))))) (q (q (q (q (w 0x6544378d9b01d2 0x25c445689490256 0x8442e2800f028a 0x2cc03080170006) (w 0x7e00480050002 0x24fc095832d018d 0x3402b88648047 0x8c2c78015058e)) (q (w 0x2cc3058003015e 0x2400286610002 0x2272011c061003e 0x540844027832a) (w 0x5141088e39004e 0x18400f86610046 0x405980030012 0xa7c0104015800a))) (q (q (w 0x182c4a48d1910de 0x3c00a823b0012 0x18400280010166 0x1ca424c80a8801f) (w 0xbc139893f02f6 0x20ac5eb828504be 0x201c2f687310f6e 0x10ec04f84750f52)) (q (w 0xa5c19288010ff6 0x377c66481bd19d2 0xf8c2a78551154e 0x18402880c30c86) (w 0x164416e82070b8a 0x3c3308003002a 0x2fe200fc009000a 0x20ac0aa847d01be)))) (q (q (q (w 0xbc1108a628047 0x39c20688330496 0xac3db825f0046 0x1ff421d809f0e3e) (w 0x6f414b83250ff6 0x15445538ddf1992 0x30c19e864307c6 0xb7410385c5058e)) (q (w 0xc00786610b22 0x2cc00f80150012 0x2603080050002 0x1092007cb330039) (w 0x115c6d74015899a 0x7639f89ab145e 0x7e074880f100e 0x8e09485ab082d))) (q (q (w 0x29a4045818702a5 0xa6098818514de 0x8e02d81b50045 0x7c60f8c330029) (w 0x14400280030626 0x16dc0118029097a 0xfbc23a82610b86 0x2cc1aa808f1292)) (q (w 0x211c2f480030b06 0x1402b84bd1266 0x24030886f01d2 0xc4b8886f19e2) (w 0x140568001001e 0x1db400e8764802b 0x2fc131401d81d2 0x11d400e841700a6))))))) (q (q (q (q (q (q (w 0x15c4a4801707de 0x25c443781bb097a 0x5405d88471266 0xb04056835500c2) (w 0x405980090006 0x56456800f000a 0x1ea4403811501f1 0x19840b78da90dee)) (q (w 0x1a0a00bc4bd09d6 0x1c45f081b10086 0x122c2468c0d022a 0x1ddc2ac83dd07ea) (w 0x18ac4fa86cf0f6e 0x1fec3fe830f1986 0x15c07487f51002 0x19840638067097a))) (q (q (w 0x14400185c1000a 0x338200fc93f003b 0x170400286610bd2 0x8e23a80030b1e) (w 0x4c40fb81b91345 0x163c01181a30472 0x744328057003e 0xb0405680610b82)) (q (w 0x405980090006 0x7600a800f000a 0x24c411382ad1841 0x123408a807108c2) (w 0x8042ac83f50916 0x27d436787770426 0x1ff41878cc30c56 0x3a402887f51002)))) (q (q (q (w 0x18403384bd00ae 0x205c45188510b82 0x198400e80ad1132 0x14001800f002a) (w 0x7600080b2801f 0x2a00fc14500d5 0x4ac456400b8b96 0xa61a5806e8047)) (q (w 0xae6778c2d0cbd 0x21bc4568355028a 0xb600280010166 0x3bc25185c10159) (w 0xc01684f500c2 0xb4596886e805b 0xdec08d402f8262 0xbc0308019004a))) (q (q (w 0x660018131005a 0x6406581450051 0x1400080b30012 0x1400080b3003e) (w 0x153402340198012 0x11842f38bba804b 0x27d43b88315062e 0x1edc3ed87b300a2)) (q (w 0xc2c880050abe 0xb600d806a8053 0x18400381130006 0x2a8c035402f828a) (w 0x2ac09883130cda 0x1400080b3028a 0xc6004801900c2 0x14000801f0165))))) (q (q (q (q (w 0x8ec14f40338012 0x40598021000e 0x8c00c8039800a 0x405980190062) (w 0xbc0594019800a 0xbe00480050002 0x1534024802505ad 0x21c14e820103d2)) (q (w 0x1edc01980ef09ea 0x1fec4df81070f1a 0x2b42e082cb0fea 0x16040288003005e) (w 0x4c4189866d0042 0x405981450156 0x860048061000a 0x2cc01080390045))) (q (q (w 0xb2010c0050002 0x1c00c80030686 0x1400080b3028a 0x9a011c00900c2) (w 0x1e343db829d04a2 0x13d451587f50ff6 0x2b42e0801f01de 0xcf400186610046)) (q (w 0x405981450032 0x8e0048061000a 0x8c437802b003d 0x6419e81450042) (w 0x1400080b30012 0x2cc01c800c8033 0x7e00c80050002 0x2194030807b0005)))) (q (q (q (w 0x7e00c80f1003e 0x5fc24b85e90329 0x1d044fa8777051e 0xc4c4d187f50ffa) (w 0x1a449f88f10b1e 0xc046801f1146 0x51407880071066 0x14400280010166)) (q (w 0x25c400c800900c2 0x7e00780198032 0xc2e583f51985 0x8600c80050cc2) (w 0x2d8406983570259 0x13ac52c88010e7e 0x2cc16c81310032 0x18410580050002))) (q (q (w 0x60c001801f0012 0x15400280010166 0x6400280010036 0xc00f8061000e) (w 0x14e40cc80348037 0x5c6ec850d08c6 0x16ec06587a9100e 0x36a408781190042)) (q (w 0xdec0b7830f0262 0x12f409980e90686 0x144105801b196e 0x13ac00f80b300c2) (w 0x6400480030cc2 0x109200bc0050002 0x307c5ea8c23184a 0x307c0e5401b9866)))))) (q (q (q (q (q (w 0x1ea44038b2b1866 0x25241e8828b06fa 0x5400181bf0532 0x23c00c806100a2) (w 0x4c449988470696 0x5c437818305b2 0x2400280010166 0x20b412887b28043)) (q (w 0x54030820b1292 0x19b41a580190006 0x21bc0c182d90262 0x2400080b3002e) (w 0x12ec4a44023800a 0x5c00c80230042 0x29c08a80128043 0x36a43c986f7100e))) (q (q (w 0x14433584e11846 0xd2c00185910416 0x1400080b3108e 0x841a180e9097a) (w 0x6400b801500c2 0xb545678c168027 0x21741918b870e7a 0x293a011c3430726)) (q (w 0x309401487bd0c8a 0x8c2a786690b6e 0x29a411080ff0026 0xd2c105813116c6) (w 0x40598933108e 0xfd41a180e9000a 0x16440308c1907ee 0x8425e8017002a)))) (q (q (q (w 0x6a009c0030032 0x27d456789cf135e 0xc8c39a873d0e76 0x30641fa80130626) (w 0x8425e80e90686 0x82c02888471266 0xc2c8800500c2 0x4e00c8017002a)) (q (w 0x4c200dc12f0089 0x2cc437801b006e 0x5410580050002 0x3bc0018019002e) (w 0x6e00480610026 0x1446198bcb08bd 0x3dc09840218686 0x9ec07f8ca90042))) (q (q (w 0x1bdc3d4880717aa 0x6c25e83431b52 0x2cc00984ed01de 0x18410580050002) (w 0xc00c8017002a 0x600b8007131a 0xe6c1f68b2b0799 0xf4460f8e2906fa)) (q (w 0xb3c17489f50f6e 0x1fd43fd854f0bda 0x2a9c0278ce1163e 0x82c2c984750b82) (w 0x18449f80f100a2 0x25c433080031066 0x44788019000a 0x340c18349008a))))) (q (q (q (w 0x24047800110ca 0x18400880f08027 0x44b880050006 0x360098001001a) (w 0x36006800110c9 0xea008c0c5003d 0x3c403085c100ae 0x6400280010006)) (q (w 0x25c400f800d0022 0x74000891f0002 0xd0c166400d800a 0x82c0068019000a) (w 0x2dc37440118006 0x4c400582350dc6 0x11449f80eb01b6 0x45c320854f0aa2))) (q (q (w 0x13c59b87f510ca 0x2d24008808d007a 0x74006866109e2 0x164400280071066) (w 0x64007820b01e2 0x403080510006 0x1e00089710012 0x82c0028e1701e1)) (w 0x40308019001e 0x44b880070006 0x1123e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  intro h30 h64 h91 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,Z873,(R (R (R Z1762 u100 100) u106 106) u114 114),Z2853⟩,⟨⟨Z289,Z3969,Z289,Z289⟩,Z1080,Z2051,(R Z3232 u64 64)⟩,⟨⟨Z494,Z4066,Z494,Z494⟩,Z1221,(R (R Z2376 u106 106) u126 126),Z3443⟩,⟨⟨(R u7 Z722 7),(R Z4154 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1556,Z2647,Z3692⟩⟩,⟨⟨⟨Z35,(R Z3904 u90 90),Z35,Z35⟩,Z917,(R u101 Z1890 101),Z2894⟩,⟨⟨(R u7 Z339 7),Z3989,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,(R Z2141 u58 58),(R u124 Z3297 124)⟩,⟨⟨Z568,(R Z4086 u106 106),Z568,Z568⟩,(R (R Z1311 u30 30) u58 58),(R u107 Z2427 107),Z3510⟩,⟨Z764,Z1589,Z2700,Z3754⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z981,(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z392 1),Z4010,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1167 71),Z2241,Z3325⟩,⟨⟨Z605,(R Z4107 u100 100),Z605,Z605⟩,Z1406,Z2482,Z3589⟩,⟨Z785,(R (R Z1630 u30 30) u64 64),Z2764,Z3786⟩⟩,⟨⟨⟨Z162,Z3949,Z162,Z162⟩,Z1020,(R u37 (R u7 Z1974 7) 37),(R u57 Z3106 57)⟩,⟨⟨Z452,(R Z4029 u90 90),Z452,Z452⟩,Z1197,Z2330,Z3384⟩,⟨⟨Z682,(R Z4128 u126 126),Z682,Z682⟩,(R Z1472 u30 30),(R Z2565 u58 58),Z3651⟩,⟨Z806,(R u37 (R u1 Z1677 1) 37),(R (R Z2805 u114 114) u126 126),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,Z878,(R Z1814 u100 100),Z2858⟩,⟨⟨(R u7 Z305 7),Z3975,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1102 u30 30),(R Z2059 u100 100),(R Z3236 u64 64)⟩,⟨⟨(R u91 Z525 91),(R Z4070 u106 106),(R u91 Z525 91),(R u91 Z525 91)⟩,Z1225,(R (R Z2381 u106 106) u126 126),Z3456⟩,⟨⟨(R u71 Z739 71),(R Z4160 u126 126),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1568,Z2653,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3912,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z943 u27 27),(R u101 Z1896 101),Z2907⟩,⟨⟨(R u7 Z343 7),Z3994,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),(R u107 Z2203 107),(R u124 Z3307 124)⟩,⟨⟨Z572,(R Z4092 u114 114),Z572,Z572⟩,(R u91 Z1372 91),Z2437,Z3519⟩,⟨Z770,Z1594,(R u37 Z2712 37),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3936 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,(R u101 Z1932 101),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z404 1),(R Z4015 u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u71 Z1174 71),(R u124 Z2268 124),Z3333⟩,⟨⟨(R Z625 u5 5),(R (R Z4112 u100 100) u126 126),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u91 Z1426 91),Z2486,Z3611⟩,⟨Z791,Z1641,Z2768,Z3792⟩⟩,⟨⟨⟨Z179,(R Z3954 u114 114),Z179,Z179⟩,Z1025,(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57)⟩,⟨⟨Z456,Z4050,Z456,Z456⟩,Z1201,Z2340,Z3395⟩,⟨⟨Z700,(R Z4133 u106 106),Z700,Z700⟩,(R Z1497 u125 125),Z2600,Z3656⟩,⟨(R u1 Z817 1),Z1712,Z2811,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1840,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z321 71),Z3980,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1107,Z2119,Z3257⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4075,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,Z1233,(R Z2404 u43 43),Z3477⟩,⟨⟨(R u71 Z746 71),(R Z4167 u126 126),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u91 Z1580 91),Z2660,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z952 91),(R u101 (R Z1904 u69 69) 101),Z2911⟩,⟨⟨(R u71 Z362 71),(R Z3999 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1143 7),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z3314 u126 126)⟩,⟨⟨Z590,Z4096,Z590,Z590⟩,(R u91 (R Z1388 u89 89) 91),(R Z2456 u64 64),Z3534⟩,⟨Z774,Z1603,(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z996,(R u101 Z1937 101),(R u124 (R u122 Z3091 122) 124)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4020 u90 90),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1184,(R u37 Z2285 37),Z3351⟩,⟨⟨Z637,Z4118,Z637,Z637⟩,(R u124 (R u91 Z1430 91) 124),(R u57 Z2497 57),Z3616⟩,⟨Z797,Z1653,Z2773,Z3820⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3959,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1046 u5 5),Z2025,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z460,(R Z4056 u106 106),Z460,Z460⟩,Z1209,Z2345,Z3428⟩,⟨⟨Z704,(R (R Z4138 u106 106) u126 126),Z704,Z704⟩,Z1529,Z2619,Z3663⟩,⟨(R u65 Z843 65),Z1727,Z2824,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u37 Z1874 37),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z335 7),Z3985,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1120,Z2132,(R Z3262 u123 123)⟩,⟨⟨Z560,(R Z4080 u100 100),Z560,Z560⟩,(R u57 Z1253 57),(R u107 Z2414 107),Z3501⟩,⟨Z758,(R u91 Z1584 91),Z2680,Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3926,(R u65 Z67 65),(R u65 Z67 65)⟩,Z966,(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),(R Z4005 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),Z2223,Z3321⟩,⟨⟨Z597,Z4102,Z597,Z597⟩,(R (R u91 Z1392 91) u123 123),(R Z2461 u64 64),Z3566⟩,⟨Z778,Z1614,Z2755,Z3780⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,Z1003,Z1958,(R u124 Z3095 124)⟩,⟨⟨Z444,(R Z4024 u90 90),Z444,Z444⟩,Z1193,(R u101 Z2311 101),Z3373⟩,⟨⟨(R Z675 u30 30),Z4122,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u124 Z1440 124),Z2557,Z3620⟩,⟨Z801,Z1657,Z2795,Z3827⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3964,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1058,Z2030,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4061,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1215,Z2351,Z3434⟩,⟨⟨(R u7 Z713 7),Z4149,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1551 u90 90) u126 126),(R (R Z2641 u113 113) u123 123),Z3670⟩,⟨Z866,Z1734,Z2834,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,Z875,Z1765,Z2855⟩,⟨⟨Z290,(R Z3971 u106 106),Z290,Z290⟩,(R Z1097 u30 30),Z2053,(R Z3233 u64 64)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4067 u100 100),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1222,(R (R Z2378 u106 106) u126 126),Z3445⟩,⟨⟨(R u7 Z723 7),(R (R Z4156 u114 114) u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1557,Z2648,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,(R u101 Z1891 101),Z2897⟩,⟨⟨(R u7 Z340 7),(R Z3990 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1127,(R Z2142 u58 58),Z3298⟩,⟨⟨Z569,Z4089,Z569,Z569⟩,(R Z1312 u58 58),Z2432,Z3512⟩,⟨Z765,(R u91 Z1590 91),(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z982,(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z395 1),(R Z4011 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1169 71),(R u124 (R u107 Z2255 107) 124),Z3326⟩,⟨⟨Z609,(R (R Z4108 u100 100) u114 114),Z609,Z609⟩,Z1408,Z2483,Z3596⟩,⟨Z787,(R Z1631 u64 64),Z2765,Z3787⟩⟩,⟨⟨⟨Z163,Z3950,Z163,Z163⟩,Z1021,(R u101 (R u71 Z1988 71) 101),(R u57 Z3110 57)⟩,⟨⟨Z453,(R Z4030 u90 90),Z453,Z453⟩,Z1198,Z2332,Z3385⟩,⟨⟨Z687,(R Z4129 u126 126),Z687,Z687⟩,Z1487,(R Z2566 u58 58),Z3652⟩,⟨Z809,(R u37 (R u1 Z1678 1) 37),Z2806,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z879,Z1829,Z2859⟩,⟨⟨(R u7 Z314 7),Z3976,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1103,(R u57 Z2070 57),Z3237⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4072,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z1226,Z2382,Z3458⟩,⟨⟨(R u71 Z740 71),Z4161,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1569,Z2654,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3915 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z945 91),(R u101 Z1898 101),Z2908⟩,⟨⟨(R u7 Z344 7),Z3995,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R u107 Z2205 107),(R u124 Z3308 124)⟩,⟨⟨Z577,Z4093,Z577,Z577⟩,(R u91 Z1373 91),Z2439,Z3524⟩,⟨Z771,Z1595,(R u37 Z2716 37),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,(R u101 Z1933 101),(R (R (R Z3024 u27 27) u43 43) u60 60)⟩,⟨⟨(R u1 Z405 1),Z4016,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1175 71),Z2276,Z3335⟩,⟨⟨Z628,(R Z4113 u100 100),Z628,Z628⟩,(R u124 (R u91 Z1427 91) 124),Z2487,Z3613⟩,⟨Z794,Z1642,Z2770,Z3801⟩⟩,⟨⟨⟨Z181,Z3955,Z181,Z181⟩,Z1028,Z2011,(R u57 Z3117 57)⟩,⟨⟨Z457,Z4052,Z457,Z457⟩,Z1202,Z2341,Z3424⟩,⟨⟨Z701,(R (R Z4134 u106 106) u114 114),Z701,Z701⟩,(R (R Z1498 u89 89) u125 125),Z2615,Z3658⟩,⟨(R u1 Z821 1),Z1723,Z2813,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z884,Z1842,Z2882⟩,⟨⟨(R u71 Z330 71),(R Z3981 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,Z2124,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z546,(R Z4077 u126 126),Z546,Z546⟩,(R u57 Z1242 57),(R Z2408 u43 43),Z3483⟩,⟨(R u71 Z748 71),Z1581,Z2663,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3921 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z954 91),Z1905,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z365 71),Z4001,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1145 7),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3317⟩,⟨⟨Z593,(R Z4099 u126 126),Z593,Z593⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2458 u64 64),Z3545⟩,⟨Z775,Z1606,(R (R Z2748 u113 113) u125 125),Z3775⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z999,(R u101 Z1939 101),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z440,(R Z4021 u90 90),Z440,Z440⟩,Z1187,(R u37 Z2291 37),Z3352⟩,⟨⟨(R Z647 u69 69),Z4119,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1437,(R u57 Z2499 57),Z3617⟩,⟨Z798,Z1654,Z2776,Z3823⟩⟩,⟨⟨⟨Z247,Z3960,Z247,Z247⟩,(R Z1049 u5 5),Z2027,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z467,Z4058,Z467,Z467⟩,Z1210,Z2346,Z3430⟩,⟨⟨Z705,(R Z4139 u106 106),Z705,Z705⟩,Z1534,Z2626,Z3665⟩,⟨(R u65 Z849 65),Z1728,Z2829,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z912 u90 90) u114 114),(R u37 Z1875 37),Z2886⟩,⟨⟨(R u7 Z336 7),Z3986,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1123,Z2135,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z563,Z4082,Z563,Z563⟩,Z1291,(R u107 Z2415 107),Z3505⟩,⟨Z759,(R u91 Z1585 91),(R u124 Z2682 124),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3927 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u37 Z1909 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),Z4006,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2234,Z3322⟩,⟨⟨Z598,(R Z4103 u100 100),Z598,Z598⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2468,Z3568⟩,⟨Z779,Z1623,Z2758,Z3782⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,Z1015,(R u37 (R u7 Z1962 7) 37),(R u124 Z3096 124)⟩,⟨⟨Z446,(R (R Z4025 u90 90) u106 106),Z446,Z446⟩,Z1194,(R u101 Z2317 101),Z3375⟩,⟨⟨(R Z678 u30 30),Z4123,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1447,Z2560,Z3632⟩,⟨Z802,Z1658,(R (R Z2800 u114 114) u126 126),Z3828⟩⟩,⟨⟨⟨Z284,Z3965,Z284,Z284⟩,(R Z1072 u69 69),Z2031,Z3211⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4063 u126 126),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1217,Z2353,Z3436⟩,⟨⟨(R u7 Z714 7),(R Z4151 u126 126),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1552 u90 90) u126 126),(R (R Z2642 u113 113) u123 123),Z3677⟩,⟨Z868,Z1735,Z2837,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,Z876,(R Z1787 u43 43),Z2856⟩,⟨⟨Z293,Z3973,Z293,Z293⟩,(R Z1098 u30 30),Z2057,(R Z3234 u64 64)⟩,⟨⟨(R u91 Z522 91),Z4068,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1223,(R Z2379 u126 126),Z3446⟩,⟨⟨(R u7 Z725 7),(R Z4157 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1562,Z2650,Z3701⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,(R u101 Z1892 101),Z2904⟩,⟨⟨(R u7 Z341 7),Z3992,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,(R Z2143 u58 58),Z3299⟩,⟨⟨Z570,Z4090,Z570,Z570⟩,(R (R Z1313 u30 30) u58 58),Z2435,Z3514⟩,⟨Z768,(R u91 Z1591 91),(R u37 Z2706 37),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z984,(R u37 Z1915 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z401 1),Z4012,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1171 71),(R u107 Z2256 107),Z3327⟩,⟨⟨(R Z620 u5 5),(R Z4109 u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1411,Z2484,Z3608⟩,⟨Z788,(R (R Z1632 u30 30) u64 64),Z2766,Z3789⟩⟩,⟨⟨⟨Z164,(R Z3951 u106 106),Z164,Z164⟩,Z1022,(R u101 (R u71 Z1997 71) 101),(R u57 Z3111 57)⟩,⟨⟨Z454,(R (R Z4032 u90 90) u126 126),Z454,Z454⟩,Z1199,Z2335,Z3386⟩,⟨⟨Z697,Z4130,Z697,Z697⟩,(R (R Z1495 u89 89) u125 125),(R Z2567 u58 58),Z3653⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),Z2807,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,Z880,Z1831,Z2862⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3978 u126 126),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1105,(R u57 Z2074 57),Z3246⟩,⟨⟨(R u91 Z531 91),(R Z4073 u114 114),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1227,Z2385,Z3469⟩,⟨⟨(R u71 Z742 71),(R Z4163 u126 126),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1574 u27 27),Z2657,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3916 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,Z947,(R u101 Z1899 101),Z2909⟩,⟨⟨Z360,(R Z3997 u126 126),Z360,Z360⟩,(R u7 Z1137 7),(R u107 Z2214 107),(R u124 Z3309 124)⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,(R u91 Z1375 91),Z2442,Z3530⟩,⟨Z772,(R u91 Z1597 91),Z2722,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z994,(R u101 Z1934 101),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨(R u65 Z415 65),(R Z4018 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1177,(R u37 Z2278 37),Z3337⟩,⟨⟨Z631,(R Z4114 u106 106),Z631,Z631⟩,(R u91 Z1428 91),(R u57 Z2490 57),Z3614⟩,⟨Z795,Z1651,Z2771,Z3811⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,Z1034,Z2022,(R u57 Z3118 57)⟩,⟨⟨Z458,(R Z4053 u100 100),Z458,Z458⟩,Z1203,Z2342,Z3425⟩,⟨⟨Z702,(R Z4135 u106 106),Z702,Z702⟩,(R (R Z1499 u89 89) u125 125),Z2616,Z3660⟩,⟨Z833,Z1724,Z2815,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z887,Z1843,(R Z2883 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3983,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,Z2126,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z557,Z4078,Z557,Z557⟩,(R u57 Z1244 57),(R u107 Z2409 107),Z3488⟩,⟨(R u71 Z749 71),Z1582,Z2666,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3922 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z958 91),(R u37 Z1906 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z366 71),Z4002,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),(R (R u107 Z2221 107) u123 123),Z3318⟩,⟨⟨Z595,(R Z4100 u126 126),Z595,Z595⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2459 u64 64),Z3563⟩,⟨Z776,Z1611,Z2753,Z3776⟩⟩,⟨⟨⟨Z155,(R Z3942 u90 90),Z155,Z155⟩,Z1000,(R u101 Z1940 101),(R u124 (R u122 Z3093 122) 124)⟩,⟨⟨Z441,(R (R Z4022 u90 90) u100 100),Z441,Z441⟩,Z1189,Z2299,Z3353⟩,⟨⟨(R Z651 u69 69),(R Z4120 u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u124 Z1438 124),Z2548,Z3618⟩,⟨Z799,Z1655,Z2778,Z3824⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1051,Z2028,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z477,(R Z4059 u114 114),Z477,Z477⟩,Z1212,Z2348,Z3432⟩,⟨⟨(R u7 Z707 7),(R Z4147 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1540,Z2627,Z3666⟩,⟨(R (R Z859 u89 89) u113 113),Z1729,Z2832,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z914 u90 90) u114 114),(R u37 (R Z1888 u5 5) 37),Z2887⟩,⟨⟨(R u7 Z337 7),(R Z3987 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1124,(R Z2138 u58 58),(R u124 Z3295 124)⟩,⟨⟨Z564,Z4084,Z564,Z564⟩,Z1302,Z2418,Z3508⟩,⟨Z761,(R u91 Z1586 91),(R u124 Z2691 124),Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3928 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z976,(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),Z4007,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2236,Z3323⟩,⟨⟨Z599,(R Z4104 u100 100),Z599,Z599⟩,Z1394,Z2470,Z3569⟩,⟨Z780,(R (R Z1628 u30 30) u64 64),Z2760,Z3783⟩⟩,⟨⟨⟨Z160,Z3947,Z160,Z160⟩,Z1017,(R u37 (R u7 Z1971 7) 37),(R u124 Z3098 124)⟩,⟨⟨Z447,(R Z4027 u90 90),Z447,Z447⟩,Z1195,(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨⟨Z679,Z4124,Z679,Z679⟩,(R Z1469 u30 30),(R Z2562 u58 58),Z3635⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),(R (R Z2801 u114 114) u126 126),Z3829⟩⟩,⟨⟨⟨Z285,Z3966,Z285,Z285⟩,(R Z1075 u69 69),Z2033,Z3230⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4064,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1219,Z2359,Z3437⟩,⟨⟨(R u7 Z719 7),Z4152,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1553,(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨Z869,Z1737,Z2839,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,Z877,(R Z1791 u43 43),Z2857⟩,⟨⟨(R u7 Z304 7),(R Z3974 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1100 u30 30),(R Z2058 u100 100),(R Z3235 u64 64)⟩,⟨⟨(R u107 Z523 107),Z4069,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1224,(R (R Z2380 u106 106) u126 126),Z3452⟩,⟨⟨(R u71 Z736 71),Z4158,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,Z2651,Z3703⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z938 u27 27),(R u101 Z1895 101),Z2906⟩,⟨⟨(R u7 Z342 7),(R Z3993 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,(R u107 Z2201 107),Z3300⟩,⟨⟨Z571,(R Z4091 u114 114),Z571,Z571⟩,(R (R Z1314 u30 30) u58 58),Z2436,Z3515⟩,⟨Z769,(R u91 Z1592 91),(R u37 Z2710 37),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3935 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z991,Z1931,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z402 1),Z4013,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1172 71),(R u124 (R u107 Z2259 107) 124),Z3328⟩,⟨⟨(R Z621 u5 5),(R Z4110 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u91 Z1425 91),Z2485,Z3610⟩,⟨Z790,Z1636,Z2767,Z3791⟩⟩,⟨⟨⟨Z178,Z3953,Z178,Z178⟩,Z1023,(R u101 (R u71 Z1999 71) 101),(R u57 Z3112 57)⟩,⟨⟨Z455,(R Z4033 u90 90),Z455,Z455⟩,Z1200,Z2339,Z3390⟩,⟨⟨Z699,Z4131,Z699,Z699⟩,(R (R Z1496 u89 89) u125 125),Z2594,Z3654⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),Z2808,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,Z881,Z1839,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z320 71),Z3979,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1106,(R Z2086 u43 43),Z3247⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4074,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,Z1228,Z2392,Z3470⟩,⟨⟨(R u71 Z745 71),Z4164,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1579 u27 27),Z2659,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3918,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z948 91),(R u101 Z1901 101),Z2910⟩,⟨⟨(R u71 Z361 71),Z3998,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3310⟩,⟨⟨Z586,Z4095,Z586,Z586⟩,(R u91 Z1384 91),Z2444,Z3531⟩,⟨Z773,(R u91 Z1598 91),(R u101 Z2729 101),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z995,(R u101 Z1936 101),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R u65 Z424 65),(R Z4019 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,(R u37 Z2281 37),Z3339⟩,⟨⟨Z635,(R Z4115 u106 106),Z635,Z635⟩,(R u124 (R u91 Z1429 91) 124),(R u57 Z2493 57),Z3615⟩,⟨Z796,Z1652,Z2772,Z3816⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3958 u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1044 u5 5),Z2023,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1205,Z2343,Z3427⟩,⟨⟨Z703,(R Z4136 u106 106),Z703,Z703⟩,Z1528,Z2618,Z3661⟩,⟨(R u65 Z840 65),Z1726,Z2817,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,Z1844,(R Z2884 u64 64)⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,Z1115,Z2130,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z558,(R Z4079 u100 100),Z558,Z558⟩,(R u57 Z1245 57),Z2411,Z3500⟩,⟨(R u71 Z751 71),Z1583,(R u124 Z2678 124),Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3925,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z961 91),(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z367 71),Z4003,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3319⟩,⟨⟨Z596,Z4101,Z596,Z596⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2460 u64 64),Z3564⟩,⟨Z777,Z1612,Z2754,Z3778⟩⟩,⟨⟨⟨Z156,Z3944,Z156,Z156⟩,Z1002,Z1957,(R u124 (R u122 Z3094 122) 124)⟩,⟨⟨Z443,(R Z4023 u90 90),Z443,Z443⟩,Z1191,(R u101 Z2304 101),Z3372⟩,⟨⟨Z652,(R Z4121 u114 114),Z652,Z652⟩,(R u124 Z1439 124),Z2551,Z3619⟩,⟨Z800,Z1656,Z2783,Z3826⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3962 u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1054,Z2029,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4060,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1213,Z2349,Z3433⟩,⟨⟨(R u7 Z710 7),Z4148,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1548 u90 90) u126 126),Z2630,Z3668⟩,⟨Z864,Z1732,Z2833,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3903 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z916 u90 90) u114 114),(R u101 Z1889 101),Z2892⟩,⟨⟨(R u7 Z338 7),Z3988,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1125,(R Z2140 u58 58),(R u124 Z3296 124)⟩,⟨⟨Z567,(R Z4085 u106 106),Z567,Z567⟩,(R (R Z1310 u30 30) u58 58),(R u107 Z2420 107),Z3509⟩,⟨Z762,Z1588,(R (R Z2696 u100 100) u114 114),Z3753⟩⟩,⟨⟨⟨Z87,Z3929,Z87,Z87⟩,Z977,(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z386,(R Z4008 u106 106),Z386,Z386⟩,(R u71 Z1165 71),Z2238,Z3324⟩,⟨⟨Z602,(R (R Z4105 u100 100) u106 106),Z602,Z602⟩,Z1405,Z2479,Z3570⟩,⟨Z782,(R (R Z1629 u30 30) u64 64),Z2762,Z3784⟩⟩,⟨⟨⟨Z161,(R Z3948 u100 100),Z161,Z161⟩,Z1018,(R u37 (R u7 Z1973 7) 37),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z450,(R (R Z4028 u90 90) u114 114),Z450,Z450⟩,Z1196,Z2329,Z3382⟩,⟨⟨Z680,Z4125,Z680,Z680⟩,(R Z1470 u30 30),(R Z2563 u58 58),Z3644⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R (R Z2804 u114 114) u126 126),Z3830⟩⟩,⟨⟨⟨Z287,(R Z3968 u100 100),Z287,Z287⟩,Z1076,Z2034,Z3231⟩,⟨⟨Z493,Z4065,Z493,Z493⟩,Z1220,Z2370,Z3439⟩,⟨⟨(R u7 Z720 7),(R Z4153 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1555,(R Z2645 u123 123),Z3691⟩,⟨Z871,(R (R (R Z1759 u100 100) u106 106) u114 114),Z2841,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
