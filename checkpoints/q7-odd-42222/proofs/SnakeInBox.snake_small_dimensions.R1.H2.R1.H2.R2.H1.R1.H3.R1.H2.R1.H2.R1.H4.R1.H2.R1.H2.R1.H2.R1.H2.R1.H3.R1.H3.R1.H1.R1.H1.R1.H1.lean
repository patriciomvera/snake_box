import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2462735 : Store4 := (node (node (node (node (node (lf 286725) (lf 3959840803) (lf 139103322218653) (lf 8658067569)) (node (lf 115459056910483) (lf 55531042021381) (lf 13134568226422340206660) (lf 3162411)) (node (lf 4228112407) (lf 14832738445) (lf 68727060930661) (lf 3359067)) (node (lf 1333122667527847944) (lf 972895731106496662) (lf 958563) (lf 1409068))) (node (node (lf 1122313) (lf 94905178115550791936065562) (lf 12913288357382577635358) (lf 3293443)) (node (lf 2214780949) (lf 179226167279687) (lf 108203214782563847118569510) (lf 3326269)) (node (lf 6509830175) (lf 132506252353741) (lf 139104396091597) (lf 3375461)) (node (lf 129205167055019) (lf 119311441764553) (lf 8389566565) (lf 1867876))) (node (node (lf 95118293049477) (lf 1564735) (lf 106390194929469984315408416) (lf 3326223)) (node (lf 102815008792731) (lf 128106595147973) (lf 62129454243913) (lf 3162439)) (node (lf 123156108116112) (lf 14430134419) (lf 69826438291503) (lf 3375473)) (node (lf 3288719399) (lf 14967070875) (lf 114852675792889672658419804) (lf 3288719399))) (node (node (lf 5435957257) (lf 4228358177) (lf 7181475939) (lf 3326235)) (node (lf 85837127663781805736280084) (lf 1679437) (lf 7315742763) (lf 3211601)) (node (lf 15369347205) (lf 120960776315090) (lf 111225898279995991998988336) (lf 3416479)) (node (lf 16040583343) (lf 68725718556749) (lf 115457138711704186097745982) (lf 16040583343)))) (node (node (node (lf 1335429) (lf 1564823) (lf 139103053652125) (lf 141304359002337)) (node (lf 5704491029) (lf 125907840344261) (lf 15638241507) (lf 3375405)) (node (lf 10805829783) (lf 53331750395977) (lf 68727060930605) (lf 3244383)) (node (lf 32438747504683) (lf 53332287348821) (lf 974947) (lf 1638472))) (node (node (lf 598025) (lf 12550750362) (lf 140202833862815) (lf 3482023)) (node (lf 5972959241) (lf 14362935495) (lf 131407143526599) (lf 3309887)) (node (lf 2214830097) (lf 123709085524113) (lf 139104127590573) (lf 3506533)) (node (lf 1053944579064422562) (lf 119311374647496) (lf 8523800663) (lf 1966192))) (node (node (lf 385041) (lf 8523341871) (lf 141302345490593) (lf 3211543)) (node (lf 120409073885339) (lf 8560262142083443769540) (lf 7584161893) (lf 3408201)) (node (lf 10699552943005631823907) (lf 46734814781461) (lf 140203907735783) (lf 3482023)) (node (lf 4228243499) (lf 53332555817045) (lf 114852565098911132447113276) (lf 4228243499))) (node (node (lf 11879456909) (lf 1441185969645944864) (lf 7181459491) (lf 3522845)) (node (lf 121506572230797) (lf 5436448781) (lf 16040960235) (lf 3375445)) (node (lf 3154436131) (lf 1761367) (lf 141303419363565) (lf 3539325)) (node (lf 7583703087) (lf 105181121531399715726917660) (lf 140754603065566) (lf 7583703087)))) (node (node (node (lf 872488965) (lf 1531963) (lf 69825498701915) (lf 141304291786976)) (node (lf 5838659603) (lf 125908377247941) (lf 15906676933) (lf 3522861)) (node (lf 12819095707) (lf 53331750363153) (lf 68726792233005) (lf 3342687)) (node (lf 58827831894059) (lf 6510288983) (lf 1007699) (lf 123159664394326))) (node (node (lf 24740957921293) (lf 33539064438813) (lf 1008928926708973726) (lf 3195149)) (node (lf 1261056276323008520) (lf 40136939708425) (lf 1071984270166999206) (lf 3408193)) (node (lf 6509830161) (lf 5839167571) (lf 1957999) (lf 3424615)) (node (lf 11068532865974057410602) (lf 6376104027) (lf 8389615707) (lf 11068532865974057410602))) (node (node (lf 1433759) (lf 11732696719070832476190) (lf 9445746397716005191888) (lf 3375385)) (node (lf 981871590655615122) (lf 8560262142083443753096) (lf 128108608659657) (lf 3539273)) (node (lf 11476983971) (lf 102762089264516544363790356) (lf 1080995317913796782) (lf 3391859)) (node (lf 7449600047) (lf 51133398294557) (lf 17181941980) (lf 7449600047))) (node (node (lf 7674638256168252833928) (lf 1441222253663879200) (lf 15772475619) (lf 3309863)) (node (lf 120957017759898) (lf 7315628109) (lf 16040943787) (lf 3490133)) (node (lf 15503515811) (lf 103367511432038939215151174) (lf 141303419363505) (lf 3441023)) (node (lf 7583703085) (lf 139103053766869) (lf 140203706269886) (lf 7583703085)))) (node (node (node (lf 13221568645) (lf 34638576050203) (lf 69825364451415) (lf 3195139)) (node (lf 10671546515) (lf 1026932878649892996) (lf 108203214782563847118798918) (lf 3227955)) (node (lf 1318945) (lf 12396644407632368042000) (lf 139104127639781) (lf 3473761)) (node (lf 102816082665643) (lf 5973385289) (lf 679987) (lf 125359358771296))) (node (node (lf 9887797121270329483268) (lf 8389107757) (lf 53332690051153) (lf 3211535)) (node (lf 50031738724379) (lf 99135754527523827993837576) (lf 1908841) (lf 3522881)) (node (lf 123705863938193) (lf 14430150867) (lf 62129856897071) (lf 3211631)) (node (lf 15906218125) (lf 14967087323) (lf 8523833403) (lf 15906218125))) (node (node (lf 3288473613) (lf 140200551866543) (lf 9445746397715736690848) (lf 3522841)) (node (lf 33537319477269) (lf 1794253) (lf 128108541542600) (lf 3260747)) (node (lf 15369347235) (lf 102762974726248130400518164) (lf 62129722695761) (lf 3187075)) (node (lf 12819226795) (lf 53332555767837) (lf 69826438225983) (lf 12819226795))) (node (node (lf 3422740499) (lf 55531042054213) (lf 1876069) (lf 3424553)) (node (lf 4228128799) (lf 14832738501) (lf 62129722712165) (lf 3424599)) (node (lf 7046832137) (lf 122610110881943) (lf 9445818464106941382832) (lf 1277980)) (node (lf 132503030849709) (lf 139103322218709) (lf 8658083965) (lf 132503030849709))))) (node (node (node (node (lf 286739) (lf 3959840787) (lf 139103053717709) (lf 8658067553)) (node (lf 1946329107) (lf 11953868503918762827780) (lf 13134604255219359170628) (lf 3195179)) (node (lf 6375596055) (lf 15906480269) (lf 62129722662989) (lf 3391835)) (node (lf 162734700625928) (lf 999917878962077846) (lf 958547) (lf 139649520484396))) (node (node (lf 73733) (lf 94905178124557991190806554) (lf 123710025195735) (lf 3326211)) (node (lf 1543675913) (lf 179227241021511) (lf 108203214782563297027211302) (lf 3211583)) (node (lf 2214830097) (lf 123709085556881) (lf 139104396091565) (lf 3391845)) (node (lf 129205167022243) (lf 123709622509769) (lf 8389566549) (lf 139653278580836))) (node (node (lf 112711552966797) (lf 4228341807) (lf 123710025212121) (lf 3457297)) (node (lf 120407194837147) (lf 128107668906183) (lf 7584161895) (lf 3227975)) (node (lf 1335331) (lf 14698569875) (lf 13503521126143666995246) (lf 3408241)) (node (lf 4228259887) (lf 14698569883) (lf 114852675792889672658419772) (lf 4228259887))) (node (node (lf 5436219409) (lf 8657559613) (lf 6778806307) (lf 3375389)) (node (lf 85837127663781805736280076) (lf 5436448837) (lf 7449960547) (lf 3244369)) (node (lf 1876101) (lf 118761551708356) (lf 111225898279995991730552880) (lf 3441021)) (node (lf 1450033) (lf 51132995575837) (lf 115457138711701987074490430) (lf 1450033)))) (node (node (node (lf 1335443) (lf 1368215) (lf 8265136760400524181660) (lf 141304358904033)) (node (lf 5704425477) (lf 112713432342661) (lf 130307497681093) (lf 3391789)) (node (lf 12819112095) (lf 62128917192781) (lf 68726792429645) (lf 3277151)) (node (lf 32438613270563) (lf 48934106603593) (lf 974931) (lf 117661971955796))) (node (node (lf 110510650499205) (lf 4094124077) (lf 140202699612375) (lf 3514795)) (node (lf 1261025489326342152) (lf 15436677319) (lf 131407143526567) (lf 3326271)) (node (lf 53328528777233) (lf 132505178546321) (lf 139104127393965) (lf 3539301)) (node (lf 1417261) (lf 123159866687688) (lf 7986798679) (lf 138554572243056))) (node (node (lf 148437157003280) (lf 8523341855) (lf 141302345474265) (lf 3227927)) (node (lf 102815008776339) (lf 7969930299079227113608) (lf 7047258185) (lf 3424585)) (node (lf 1368227) (lf 51133264076821) (lf 132507192058031) (lf 3506545)) (node (lf 7449468971) (lf 68725987057755) (lf 114852675792886373586534460) (lf 7449468971))) (node (node (lf 10805715081) (lf 1441222253663977520) (lf 15504023779) (lf 3359011)) (node (lf 121506840682637) (lf 6241755205) (lf 15906726115) (lf 3391829)) (node (lf 6912532515) (lf 52232641470487) (lf 132507192107217) (lf 3359103)) (node (lf 401453) (lf 123709890978005) (lf 140754603065534) (lf 401453)))) (node (node (node (lf 1409392645) (lf 34638710399003) (lf 69825498701911) (lf 141304157569248)) (node (lf 5838725143) (lf 117111747289221) (lf 1062977070778040516) (lf 3359023)) (node (lf 14966579355) (lf 62127843385361) (lf 132507057873125) (lf 3375457)) (node (lf 58827831861283) (lf 5973401673) (lf 1007667) (lf 125358687682646))) (node (node (lf 24740957888517) (lf 68723570860077) (lf 1144037465621479582) (lf 3244301)) (node (lf 1269787) (lf 57729796874311) (lf 1044962122311188646) (lf 3440961)) (node (lf 794657) (lf 6107603027) (lf 62129856929895) (lf 3506535)) (node (lf 11068532859376786292748) (lf 8255168603) (lf 8389615675) (lf 11068532859376786292748))) (node (node (lf 11678236816) (lf 12819325103) (lf 8302034753247350751392) (lf 3408153)) (node (lf 981886983952629915) (lf 876621) (lf 132506789404873) (lf 3162443)) (node (lf 15235080355) (lf 102762974726248130400632852) (lf 1144046262788374702) (lf 3424627)) (node (lf 91277957943850287122169894) (lf 68725718605853) (lf 16980476124) (lf 91277957943850287122169894))) (node (node (lf 1204243) (lf 1441222253529661472) (lf 15504007331) (lf 3326247)) (node (lf 990879889489084556) (lf 7315496973) (lf 15772442795) (lf 3539285)) (node (lf 15503581351) (lf 103367511432038939215151126) (lf 9445818464107210014928) (lf 3506559)) (node (lf 401425) (lf 121510733455517) (lf 2105473) (lf 401425)))) (node (node (node (lf 1155205) (lf 94905178124558541550665770) (lf 69825364418591) (lf 3227907)) (node (lf 14429642899) (lf 1026937276964839556) (lf 108203214782563847118798886) (lf 3359035)) (node (lf 2214846493) (lf 12396716465226405969936) (lf 139104127639725) (lf 3490145)) (node (lf 102815948431523) (lf 6510288969) (lf 111830139851395718072385586) (lf 1835104))) (node (node (lf 9887797121271134789636) (lf 8389107741) (lf 106390194929471084095537184) (lf 3244303)) (node (lf 10404368998033204142098) (lf 99135754527527676485877768) (lf 62129454243941) (lf 3547567)) (node (lf 88521290514576) (lf 14698586323) (lf 69826572574767) (lf 3285391)) (node (lf 1062946280693907596) (lf 14832853203) (lf 8255266875) (lf 1062946280693907596))) (node (node (lf 5435957261) (lf 17114325167) (lf 9445746396616225063072) (lf 3195163)) (node (lf 51129237020685) (lf 1925325) (lf 131957033566408) (lf 3293515)) (node (lf 1876131) (lf 121510599237843) (lf 111225898279995991999184976) (lf 3219847)) (node (lf 16040452267) (lf 68725987057741) (lf 115457138711704186634747998) (lf 16040452267))) (node (node (lf 82814444134824463330082835) (lf 55530236715013) (lf 59930430971973) (lf 3457321)) (node (lf 2080595991) (lf 15906480325) (lf 68727060930667) (lf 3490135)) (node (lf 162730942447624) (lf 122609976533143) (lf 9445818463007429755056) (lf 117659287601196)) (node (lf 132503030833297) (lf 123709890928797) (lf 8658083953) (lf 132503030833297))))) (node (node (node (node (lf 141839281831940) (lf 1378133375235407890) (lf 121510330736797) (lf 8657969249)) (node (lf 5704425491) (lf 11953940561512800755716) (lf 13134604257418382426180) (lf 3244331)) (node (lf 6375858207) (lf 8707854109071898083468) (lf 62129722662957) (lf 3277149)) (node (lf 1400875) (lf 999917328870719638) (lf 958515) (lf 117660227125306))) (node (node (lf 139273) (lf 12752216234) (lf 140202833862875) (lf 3350935)) (node (lf 2214780937) (lf 179227241136199) (lf 128108608643239) (lf 3244351)) (node (lf 270365) (lf 132505178579089) (lf 132507057627309) (lf 3424613)) (node (lf 837765199746654370) (lf 123709622493385) (lf 7852564565) (lf 131956831289446))) (node (node (lf 918828891648401540) (lf 4228341791) (lf 141302345490653) (lf 3358995)) (node (lf 102814874558611) (lf 119311039013061) (lf 7047274569) (lf 3342663)) (node (lf 2886000675) (lf 981902380739747986) (lf 132507192090855) (lf 3441009)) (node (lf 7449485359) (lf 999920078253867162) (lf 114852675792889672658288700) (lf 7449485359))) (node (node (lf 82209907429036952849055752) (lf 4228259873) (lf 7181492323) (lf 3391773)) (node (lf 85837127663781805736230924) (lf 6241787981) (lf 7449960491) (lf 3260753)) (node (lf 125355869618308) (lf 120960574963908) (lf 111225898279994892218925104) (lf 3473789)) (node (lf 3288719405) (lf 68725718556701) (lf 141304358756543) (lf 3288719405)))) (node (node (node (lf 10872832132) (lf 12819161239) (lf 1826911) (lf 141304224686305)) (node (lf 1237015) (lf 125908377215173) (lf 15906676963) (lf 3440941)) (node (lf 14966595743) (lf 53331750395921) (lf 68726792429613) (lf 3293535)) (node (lf 58827831877675) (lf 5973401685) (lf 974899) (lf 123159530176596))) (node (node (lf 9664798852) (lf 4094124061) (lf 140202699612319) (lf 3547567)) (node (lf 1261056276323024916) (lf 15436792007) (lf 131407143297191) (lf 3350935)) (node (lf 6509830173) (lf 132506252353681) (lf 8855504637150434525356) (lf 3359079)) (node (lf 59926672416781) (lf 123159866671304) (lf 8523849851) (lf 2064508))) (node (node (lf 1302673) (lf 69823216705583) (lf 123709622460577) (lf 3277079)) (node (lf 120409073868947) (lf 8560226109437932765320) (lf 7584161865) (lf 3457353)) (node (lf 1400995) (lf 51132995510293) (lf 140203907735727) (lf 3539313)) (node (lf 4228243495) (lf 53332555816989) (lf 140754468831452) (lf 4228243495))) (node (node (lf 11879587985) (lf 1441222253663977504) (lf 15772459235) (lf 3211559)) (node (lf 87971467575436) (lf 7315497029) (lf 15906726059) (lf 3424597)) (node (lf 6912598055) (lf 47834326425623) (lf 141303419363561) (lf 3383707)) (node (lf 3288702993) (lf 139103322218715) (lf 140754602934462) (lf 3288702993)))) (node (node (node (lf 4630618117) (lf 67624193466427) (lf 53332690001951) (lf 3162371)) (node (lf 47830836371475) (lf 125908377182341) (lf 1892455) (lf 3457327)) (node (lf 14966579351) (lf 62128917192721) (lf 139104396091627) (lf 3408225)) (node (lf 10994736874783114616866) (lf 53332287332425) (lf 811091) (lf 1753174))) (node (node (lf 42334217805837) (lf 68723570860061) (lf 1144037465621446814) (lf 3326221)) (node (lf 32437673631771) (lf 44535120437257) (lf 1071984270166769830) (lf 3473729)) (node (lf 6509830161) (lf 5704933395) (lf 69826572574827) (lf 3539303)) (node (lf 11068532865974057410572) (lf 6376087579) (lf 8523833451) (lf 11068532865974057410572))) (node (node (lf 1187857) (lf 12819325087) (lf 9445746397716005191840) (lf 3424537)) (node (lf 981886983952621714) (lf 876635) (lf 132506789388489) (lf 3195211)) (node (lf 15235113123) (lf 102762974708232082422267924) (lf 1974385) (lf 3252619)) (node (lf 12819243183) (lf 53332555767885) (lf 2089087) (lf 12819243183))) (node (node (lf 1543675923) (lf 1613893) (lf 15772442787) (lf 3375401)) (node (lf 120956816408716) (lf 14832771277) (lf 1071986469458690218) (lf 3359063)) (node (lf 126455515504802) (lf 103367511405016791359471638) (lf 8892402629997261095088) (lf 3539327)) (node (lf 925745) (lf 139103053766813) (lf 70927023841393) (lf 925745)))) (node (node (node (lf 13221601413) (lf 94905178124558541550665754) (lf 12913153249393756520478) (lf 3252619)) (node (lf 14429708439) (lf 1630279) (lf 108202919607636519910162470) (lf 3440955)) (node (lf 2214846493) (lf 12396716473473078755344) (lf 139104396091621) (lf 3514795)) (node (lf 129205167038635) (lf 12691792317210438565960) (lf 1859795) (lf 126459138850916))) (node (node (lf 95118293082253) (lf 68723570745373) (lf 106390194929471084095471648) (lf 3260687)) (node (lf 10404369013426501148690) (lf 99135754527527676485861384) (lf 57731273498697) (lf 3178821)) (node (lf 123156108132508) (lf 14295916691) (lf 69826438324327) (lf 3309935)) (node (lf 1433647) (lf 14832853147) (lf 2072701) (lf 1433647))) (node (node (lf 2214731785) (lf 17114325151) (lf 1859683) (lf 3244315)) (node (lf 51131384569877) (lf 1925339) (lf 1925227) (lf 3342667)) (node (lf 1417349) (lf 121510599237829) (lf 111225898279995991999184944) (lf 3375485)) (node (lf 12819226791) (lf 53332555702301) (lf 115457138711704186634747966) (lf 12819226791))) (node (node (lf 10403111059) (lf 55531042086981) (lf 107598678076773038304280644) (lf 3506473)) (node (lf 4228112411) (lf 13758931085) (lf 68726792478821) (lf 3539287)) (node (lf 162734700625958) (lf 999917878962176198) (lf 974965) (lf 123156845821996)) (node (lf 131953275027628) (lf 139103322218701) (lf 8658083937) (lf 131953275027628))))) (node (node (node (node (lf 1204357) (lf 1564839) (lf 139103053717661) (lf 141304359002353)) (node (lf 1946329093) (lf 117111747322053) (lf 13134604257418583777348) (lf 3309867)) (node (lf 10805829787) (lf 1712209) (lf 68727060930637) (lf 3211615)) (node (lf 25841543503907) (lf 1777753) (lf 1007735) (lf 1523770))) (node (node (lf 4899086345) (lf 12752216218) (lf 140202833862871) (lf 3449251)) (node (lf 2214764553) (lf 127008023060679) (lf 131407277777063) (lf 3277119)) (node (lf 6509830173) (lf 132506252353737) (lf 139104127590605) (lf 3457381)) (node (lf 1053937981860438178) (lf 123159866687700) (lf 8523800679) (lf 1884262))) (node (node (lf 253969) (lf 8523341883) (lf 123710025179297) (lf 3490067)) (node (lf 120407060603027) (lf 128107668906181) (lf 62129454227529) (lf 3375433)) (node (lf 3422871587) (lf 1744981) (lf 140203907735787) (lf 3457393)) (node (lf 3154468903) (lf 1810525) (lf 114852675792889672121417788) (lf 3154468903))) (node (node (lf 10805715085) (lf 8657559585) (lf 6913024035) (lf 3440925)) (node (lf 121506840682651) (lf 7315529805) (lf 109412288176133265261609002) (lf 3342673)) (node (lf 1368103) (lf 120960776315076) (lf 132507192107241) (lf 3506557)) (node (lf 401455) (lf 68725718491165) (lf 140203773386943) (lf 401455)))) (node (node (node (lf 1089541) (lf 12752044182) (lf 53332690034775) (lf 141304291885280)) (node (lf 2080563219) (lf 117111478853765) (lf 15369789637) (lf 3457325)) (node (lf 10671579287) (lf 62128917192777) (lf 59930162339885) (lf 3318163)) (node (lf 32438747488291) (lf 53332287348809) (lf 1007715) (lf 1736788))) (node (node (lf 1155085) (lf 8389107771) (lf 140202699579551) (lf 3178765)) (node (lf 1261056276323024904) (lf 1646665) (lf 1071984270166999238) (lf 3375425)) (node (lf 270353) (lf 1728595) (lf 9298240007368015970476) (lf 3408231)) (node (lf 11068316686594672508940) (lf 1794139) (lf 8389615723) (lf 2080894))) (node (node (lf 1433745) (lf 69823216705567) (lf 141302345441441) (lf 3326231)) (node (lf 837756402579759250) (lf 8560262142083443769480) (lf 132506789404901) (lf 3490121)) (node (lf 1859747) (lf 102762974726248130400632900) (lf 140203773485287) (lf 3359091)) (node (lf 7449468967) (lf 68725718605909) (lf 17181941996) (lf 7449468967))) (node (node (lf 14027071633) (lf 11806492702015303843872) (lf 15369789603) (lf 3227943)) (node (lf 990879889489084556) (lf 5167947789) (lf 16040943843) (lf 3473749)) (node (lf 1324114368627269666) (lf 52232641372183) (lf 141303419363537) (lf 3408255)) (node (lf 7583703085) (lf 123709890977949) (lf 1153061708313116862) (lf 7583703085)))) (node (node (node (lf 1122437) (lf 34638576115739) (lf 69825498701855) (lf 3187075)) (node (lf 1252047977422446610) (lf 954875284611965060) (lf 61029808136231) (lf 3195187)) (node (lf 14966841503) (lf 12396716473473078755400) (lf 132507057873069) (lf 3440993)) (node (lf 10994736881380318601250) (lf 6510288981) (lf 811059) (lf 138552827412566))) (node (node (lf 9887797112474236461060) (lf 4094009373) (lf 1843297) (lf 3162383)) (node (lf 32437539397651) (lf 99135754527527676485877828) (lf 1071983720075411622) (lf 3506497)) (node (lf 123705863954589) (lf 6107619411) (lf 69826572574823) (lf 3539307)) (node (lf 15906218155) (lf 104576584825608357357961242) (lf 8523833435) (lf 15906218155))) (node (node (lf 1140957193) (lf 17114325179) (lf 9445746397716005126304) (lf 3473689)) (node (lf 1286173) (lf 181426532859980) (lf 131957033582820) (lf 3244363)) (node (lf 1417379) (lf 102762974726246480931749908) (lf 62129856946257) (lf 3449251)) (node (lf 11745452199) (lf 68725987057749) (lf 69826975096895) (lf 11745452199))) (node (node (lf 1812127763) (lf 55530505183301) (lf 1053968771944571042) (lf 3408169)) (node (lf 120957017759884) (lf 15906513101) (lf 1941613) (lf 3408215)) (node (lf 3288653833) (lf 103367511432038939215052822) (lf 9445818464107209818288) (lf 117658213859356)) (node (lf 7583703057) (lf 123709890928845) (lf 70927023841377) (lf 7583703057)))) (node (node (node (lf 1613957) (lf 94905178124558541550600218) (lf 12913288357932669026334) (lf 3285391)) (node (lf 117658348609682) (lf 56630687899719) (lf 108203214755541699262988326) (lf 3277117)) (node (lf 270367) (lf 132505178579145) (lf 132507057823949) (lf 3539297)) (node (lf 102816082649251) (lf 123709622509781) (lf 1851602) (lf 131956697071716))) (node (node (lf 112710479126669) (lf 11658900734477227884572) (lf 106390194929471083827036192) (lf 3293455)) (node (lf 87421711769747) (lf 119310502125765) (lf 7047274597) (lf 3227973)) (node (lf 123156108132496) (lf 14698602707) (lf 69826438324271) (lf 3342703)) (node (lf 3288719403) (lf 14967070931) (lf 68726792364093) (lf 3288719403))) (node (node (lf 3288473609) (lf 4228358193) (lf 6913040483) (lf 3277083)) (node (lf 85837127537679366701088780) (lf 15705260236) (lf 7449976939) (lf 3178833)) (node (lf 1876141) (lf 990910679573217476) (lf 111225344864161882050265136) (lf 3391869)) (node (lf 16040452263) (lf 68725987057693) (lf 115457138711704186634616894) (lf 16040452263))) (node (node (lf 14161240211) (lf 55530505150469) (lf 13134604257418583777378) (lf 3522857)) (node (lf 6375596059) (lf 15906611405) (lf 68726792478765) (lf 3227993)) (node (lf 162734700544008) (lf 999917878962176150) (lf 1007733) (lf 131952938975276)) (node (lf 131953275011216) (lf 123709890863261) (lf 70926889525345) (lf 131953275011216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ea3d8c28d06bd 0x11023d9c3cd081e 0xb7a1eec30b07ba 0xd623dac3f50812) (w 0x321a8c3510b06 0x4dc0294359829a 0x16cc2e147b78272 0x1eee1fc85cc8f73)) (q (w 0xb5c30d87550dad 0xff416f47bd800a 0x1baa3e0c3ed0f7f 0x1f1635887c38ec2) (w 0x1f1e1f8840305bd 0x1c9a35cc62d0d71 0x187430d47c98e92 0x18cc30ec0050c37))) (q (q (w 0x3940708039016e 0x18643ad86388f97 0x2d43e6c0050096 0x3940708033016e) (w 0x1f463ab86b28f9f 0x5923e9c14f08ed 0x1cb23eac0070016 0xcb422b47d78eda)) (q (w 0x1f6e3b0875e8fb3 0x9b42e287dd8d62 0x1f863b086b08fbf 0x1f7a3f1c7dd04d9) (w 0x5340d447df8266 0x18ac37847e58376 0x1bc63e283528c57 0x19023e2c3df0875)))) (q (q (q (w 0x1b14312c04b0c4a 0x1f9e3a7859a8c83 0x1d723f4c3e50b89 0x166c2e2874f0eda) (w 0x1fae3b086528e9f 0x1aba3f6c33906f9 0x13dc2e747ef8eda 0x1dc43ab86f88fe3)) (q (w 0x1fd619c837e8fe7 0x1fde0ad81630019 0x10ea3fcc12504e5 0x1d5c3b847fb8826) (w 0x1db43b547fd8e62 0xf64096843a8fff 0x1cc63ab87309003 0x17743b5c7ef0ed5))) (q (q (w 0x200e3ff87408fdf 0x1c52402c7db0e85 0x10ec3af88078ec2 0x1c6e38e871a8ebf) (w 0x202e21d88098d6e 0xd82406c7dd04e5 0x101c2e8480f87f2 0x204e1fd83609023)) (q (w 0x1b5240ac27506c5 0x12c16b86390eb6 0x206629c8533102f 0x1c4a40dc76d0e81) (w 0x1fbc135481d8ffe 0x1c923f7c57f0afa 0x207e34687258eae 0x1992410c33d0101))))) (q (q (q (q (w 0x1d6c34148238fc2 0x1f863f087228d07 0x1a2a403c8070dd5 0x2096358868b8ec2) (w 0x196e324875b0cb5 0x1c5a413c33106a9 0xcec1b046278c4e 0x20ae29185ce9053)) (q (w 0x14340da881f090d 0x1c8e3b08722903f 0x1d24347482d8e86 0x18b4334468f8eca) (w 0x75408580528cd3 0x1c9c3a486ee83ab 0x20c63a48764905f 0x1a3e0da868f0b85))) (q (q (w 0x20ce37687570ccd 0x1712256c4ad0be1 0x14342e148358b22 0xa9c1c048378b5a) (w 0x20ee2a485ea9073 0x124a332c7610cc9 0x206c396483d88d6 0x206e3ff875c8e5b)) (q (w 0x177a41fc59d06c1 0xce41b048418826 0x109c2f64843880e 0x892423c609108b) (w 0x1b5416b484984a6 0x213606288209097 0x124a427c2a70709 0x1a340d94851851a)))) (q (q (q (w 0x21260cc884890a7 0x21560608255044d 0x1bb242bc5930b89 0x21663b186ed8eae) (w 0x216e2c685930bbd 0x178242ec5b90435 0x10ca2f0c5e30b0e 0x11f22f1c1130782)) (q (w 0x9c242fc4df09c6 0x50202ec05f00ba 0x12ca09ec13d009a 0x76c11241418b3a) (w 0x786274855303c2 0x15922a9c5ad0b85 0x1862430c1f7062a 0x1b4c16b48638eb6))) (q (q (w 0x1d6435e46178c2e 0x124a432c2850da6 0xdf2433c51308da 0x12ba434c423067e) (w 0xb7a435c54508e2 0xcec1b2486d8522 0xa46148835e90df 0x94431e873b0d4d)) (q (w 0x1db437a48718096 0x21be1f8886e8deb 0xdc36987590c5d 0x1b4e185831505ae) (w 0x180c099880d0b85 0x20de2d0883690e7 0x21d623f858f0b85 0x12ca43bc7dd04d5)))))) (q (q (q (q (q (w 0x21e623582a709a2 0x21ee266830f0575 0x21f62e4858f08fd 0x35243fc7d10ca9) (w 0x187c36c4881821e 0x8ac135461f85ae 0x220e18180f68db3 0xe64442c0290161)) (q (w 0x22160938884910f 0x209a444c27906a1 0xe54444488b84f2 0x120c2ca83549113) (w 0x117c282847e911b 0x220603e8880911f 0x22461cb81330159 0x224e13c84c7090d))) (q (q (w 0x19da44ac45f08f9 0x1fac37548978e46 0x1fae092826c8dd7 0x1faa36bc6d705ad) (w 0xc3c2204899845a 0x1f463e886789137 0x110244ec18304e2 0x224442489f9012)) (q (w 0x19e63ab8678910b 0x18da450c7d10305 0x228e02586df0eb2 0x1262314c6290cf5) (w 0x229614f867b88be 0x196231cc6390095 0xbec1b2462d8c5a 0x19563ab86548cb3)))) (q (q (q (w 0x229e2d085010b85 0x1102393c8310e4d 0xa7c24f4831824e 0x170c40285649153) (w 0x22b60b5849e9157 0x172442cc85906a5 0x9e444a48af8b46 0x22c62c88352912b)) (q (w 0x22ce2d183d706a5 0x119623284670f79 0x9e41aa882f08f9 0x11fa233c3310716) (w 0x164c2cb85c90e4e 0x1c5c22045938b42 0x22de11787b8916b 0xfec45cc3a506cd))) (q (q (w 0xce41d083609177 0x22fe27b85d2917b 0x2306057887f04e5 0x215a461c167041d) (w 0x1b7416b48578b0a 0x23161ef85c48dbb 0xce41d548c78b66 0x1be2464c36506ce)) (q (w 0x12ba313c43b0c4e 0x1d5435f46f98a92 0x1d6430a80048d7f 0x16b42fb85de8c2b) (w 0x23363b185c09197 0x233e19b840f06e1 0x1be2468c4f1034d 0x15242f446f988d6))))) (q (q (q (q (w 0x2356187856491a7 0xd3a1bac33106e9 0x14a46bc5c50b22 0xb2246cc25b04ba) (w 0xdca17ac2f905ea 0x13a416f48db811a 0x15e42bd82ff11bb 0x237e19883528af3)) (q (w 0xd262ca83490905 0x15da470c2a706f9 0x177a471c5470a2e 0x14942bb48e58b5a) (w 0x23a61de822691cf 0xb5a31ec73b0c79 0xa9c1c1486590ca 0x23b62d685c491d7))) (q (q (w 0xd3a477c54f0bd5 0x106440b48f18692 0x151c2f548f38836 0x23de0ce822491eb) (w 0x1712007c00f0c39 0x109c2f8485990b2 0x23ee1dc85ec91f3 0x150c36a875b0e71)) (q (w 0x186c32e46d585ae 0x89230dc0bb000a 0x7e4029419b8336 0x1db43f341f983f6) (w 0xc9c1d184508e73 0x12b410747e7884e 0x75603681d4895b 0x12ba34dc76d0d35)))) (q (q (q (w 0x186400248fd899e 0x1443186488c33 0x18f631e804a90c7 0x234247fc2a7095d) (w 0x95c2f848d183b6 0x218630288609203 0xd22449c5a51125 0x169423343498b06)) (q (w 0xe561ca888488cf 0x223240fc5a1103d 0x8c43e748858b4a 0x188e31180048463) (w 0x12a002c6210009 0x18dc02546218c76 0x12e31f804a8c6f 0x1ea032c64300c9))) (q (q (w 0x191403d463b8c8e 0x526335814880f7 0x74a31fc69503a5 0x1a5c10241d38d26) (w 0x81634c82048c87 0xeda16bc6db05ad 0x1c041db46458e06 0x139e39b84e6876f)) (q (w 0x166a323c7510b35 0x1db403d459b8ea6 0x5263b6814880f7 0xeda0e9c76d03a5) (w 0x1d2436643b78eda 0x1a4e3a487468cd7 0x18fa032c74900c9 0x1c74367463f8e92))))))) (q (q (q (q (q (q (w 0x1a5e38e86fa8d2b 0x191231dc71d0c75 0x1d8432346458ec2 0x1a663ab86ca8c8f) (w 0x1a422cdc7570b35 0x1aec33f46918d76 0x1aee3ac86c08cff 0x18da340c7590d01)) (q (w 0x1d6c31846378eb2 0x18663ad86188c63 0x190a360c75b1095 0x1d5436146438eb6) (w 0x192e3aa864a8d87 0x1bfa337c7550cdd 0x1d5410246cb8eaa 0x1b3639d86e4840b))) (q (q (w 0x12367c70f0e19 0x1c3c02540058e1e 0xb5e38782d68097 0x193a31ac6ad0c69) (w 0x1ab4330464f8d5a 0x19ce35686728cc3 0x1aaa350c6ad0d41 0x1ab431146ab8d5a)) (q (w 0x1ab6066800c8c47 0x1ce236dc4630e71 0x95c11246e588c2 0x1bfe35682268df7) (w 0x167a32cc2ff0cb1 0x314113470188da 0x116c2f284528e07 0x1c3e31287108e1b)))) (q (q (q (w 0x1c761ef812d01c1 0x223a39bc1f10ac9 0x1904152473b8b4a 0x159433c87448e8f) (w 0x1d4632a88b48e93 0x103421d4753861e 0x1d5e29582de8eab 0x1d66014839b10f5)) (q (w 0xf641cb87530729 0x7ac36c4753824e 0xaf41a684408db3 0xa4266830f110e) (w 0x16741be475b872e 0x1d6e099875a8ec3 0x1600286870329 0xd4a343c30b102d))) (q (q (w 0xc40da476d866a 0x8c0bf47cf83da 0x21ee063800c9097 0x3dc078804105be) (w 0x2236295851b02ae 0x223e01484cd0305 0x240e01281310161 0x24162088417102d)) (q (w 0xa8a483c14f0b3d 0x1772151c6210d86 0x2102484c5a70a6e 0x1dac48448418b52) (w 0x242e2dc824704d6 0x24361e483d50db9 0x1fce2ed87f306e1 0x1acc34c86550eb5))))) (q (q (q (q (w 0x24223adc6b70e36 0xf641a9490f8b72 0x1d2a488c3970112 0x10cc1be474b8e36) (w 0x20b42ae4913813a 0x245637a8650905b 0x9c248bc71b0875 0x24660fa81330eb6)) (q (w 0x210248dc4e90aa1 0x222248ec5b9048e 0xf641ca86530f86 0x185c36f43958112) (w 0x92c310491f8636 0x1ffc2f049218492 0x244c1c049238d5e 0x244e35f86328703))) (q (q (w 0x23e05b808f0c75 0x18ee0b3808d041d 0x1e6a492c2471131 0x24a63d789278c12) (w 0x1b6413982470266 0x24c312492b8456 0xd4056892d8dba 0x1de409280890f9e)) (q (w 0xf0c3ca80f3071a 0x3ce1d7802f067e 0x634079848d0b3d 0x6d40d882df0312) (w 0x8ac27b85270a32 0x1acc32a86b10d16 0x3ce2e981f51256 0x1e02246c5190ba5)))) (q (q (q (w 0x1e1c3c7815f01e6 0x223644685d281e7 0x12c2401c8030ab9 0x11fc0be845d02ce) (w 0x2cc20683c4925f 0x2444070843b065e 0x24c6044839707b2 0x94049827d102d)) (q (w 0xe3405880ad06aa 0x1694197833f0f2a 0x117423f4933875e 0x14d429d89330b3e) (w 0x24c43cd86090f5e 0x146c295855d05be 0x13242d285d309ee 0x1c8c3e186650112))) (q (q (w 0x1a4c35986550d62 0x9cc35b871b0d6a 0x24ce0fa822d024a 0x1de249ac5a90f29) (w 0x1e1c3c7888d1266 0x23a446c0f30f42 0x186402580370106 0x5bc33686710c62)) (q (w 0x165c2ca845f0502 0xba402d818b0312 0x11fc243817d0aca 0x19e434981b50362) (w 0x1ad435b868b0e46 0x24ac28286b10d66 0x132444687810456 0x7d407987a10b4a)))))) (q (q (q (q (q (w 0x174a047c7870f1e 0xbc07b40f38a46 0x24c40da8779111b 0x14843d082df0b4a) (w 0x1e6c27b851d0a2a 0x592498c5d30c1a 0x1c6c49849338036 0x1adc332868b0f86)) (q (w 0x7ac115892b0d62 0x1e6c09980f30f02 0x1e3c04787a90c1a 0x177a047c5d10f0e) (w 0x13e42ae424f849e 0x118423f492b8a6a 0xa9c25b44f989f2 0x14dc2d385da9263))) (q (q (w 0x24e6337816e926f 0x7d4099875b04e5 0x23e04787ac8eb7 0x1b02487c247121d) (w 0x24ee27c848704fa 0x16e4126853b0bb9 0x16e420b824e849b 0xd541758284849f)) (q (w 0x1af430c833506a6 0x25a49ec6370c72 0xec41a9486390c6 0x40c056493f8666) (w 0x14a42e94941823e 0x79c121826a9287 0x47c122826c928b 0x187c38283e8928f)))) (q (q (q (w 0xd4c175835487d3 0x80436d828485d7 0x1b7430b86230d7a 0x7a40e6817c8db7) (w 0xb94171835083d3 0x25261e4843a8e0b 0xfa24a5c2470db1 0xfa649f835305d6)) (q (w 0x2536116812d04d9 0x2c2095c12b0881 0x24824a7c025025e 0x90446149518c3a) (w 0x254e19384569187 0x2c24aac52705bd 0x115a091c0250246 0x7b40c144578642))) (q (q (w 0x255e28e85cc83db 0xc624acc13304d9 0x140c36048a39146 0x602281c4f91276) (w 0x5bc0c0493b8c76 0x13940ca495b804a 0x257e011818292bb 0x2ba4b0c2010e71)) (q (w 0xcfc2cf493b9276 0x2596231847e92c7 0x17024b3c6df0631 0x8724b4c3e10a0e) (w 0x182c3d1496b81f6 0x9ca4b6c79f0f32 0x17724b7c1f3025e 0x153c2f849718a7e))))) (q (q (q (q (w 0x1f0c140888492e7 0x5c425849758e46 0x25e6269897788e6 0x9aa341c6830c71) (w 0x18724bdc1e70492 0x17a24bec6d708c6 0x71436a497f8a8e 0x16cc11a87e89303)) (q (w 0x73c0e2817c9307 0x80c19a8646930b 0x80423186468407 0x261e01e80f68c8f) (w 0xd3a4c4c1eb10e5 0xd424c5c7630dda 0x21ca4c6c7630dda 0x263e2d9822f03ea))) (q (q (w 0x1f7e2d183d70fbd 0x1d8a459c3971165 0xc2c40c49918d32 0x15942ae8819862a) (w 0x2d408d80e09327 0x237e1c688de8237 0x17023fcc1f50ff1 0x168c1cb83d7131a)) (q (w 0x209e1c68826931b 0x265604d83411071 0xccc1e7898b0b89 0x49444349978b46) (w 0x198436e49998112 0x86c10e84e10176 0xd3a4cdc21d00ee 0x11fa4cec47d0b2a)))) (q (q (q (w 0x14044c7499f8a1a 0x104c2ed498f8b42 0x1d942e149a18b52 0x268e4cf850d0f92) (w 0x15cc22e85310931 0xaec13a83070926 0x131414f85ab0572 0x269e3498564934b)) (q (w 0x26a62a988050ab9 0x172a4d5c06901ed 0x16741b149ad901a 0x182c12b88f4935f) (w 0x7ec19288e691eb 0x24c04887cc91cf 0x8c04380b08f9b 0x26c619382d0810f))) (q (q (w 0xa824d9c1df0aa1 0x162c48846418c82 0x12640b68640936b 0x18c431c46418936) (w 0x38407280fd0072 0x157e18c855e936f 0x19ac24c8557056d 0x209c37486ef0fae)) (q (w 0xe642d5829f08ce 0xade13c85a508be 0x69a233c5fd12b1 0x121a4acc1d702a2) (w 0x9e42658889105e 0x77c2f5482f8b4a 0x1a4c35a41dd83ba 0x9be13785651373)))))))) (q (q (q (q (q (q (q (w 0xe24ddc12104d9 0x12442e940138026 0x228413949bd86ca 0x255628c89549143) (w 0x5660ac81610019 0x1c620b0c1f5111d 0x1acc134466b8cd6 0x270619c859e937f)) (q (w 0x24561b989150159 0x4941a986eb0159 0x1cac33f888e8dd7 0xdc42c889a09387) (w 0x1ccc39886970ee2 0x1c8c24146978932 0x174237bc6f7138b 0x271e2e785150f8e))) (q (q (w 0xd4a4e4c13304e1 0x43421849cb8f86 0x273e282855c939b 0x274618784cd0ac5) (w 0x1bda4e9c29f0931 0x210237bc4bd08be 0x1bd43ff83730b22 0xe442fe84670d5e)) (q (w 0x275e2ca848493ab 0xd82343c3150d0d 0x11c42cf49d987e2 0x27762db881693b7) (w 0xdc24efc33906bd 0x16d44ee49e18662 0x201e403834e93bb 0x278e31b862f006d)))) (q (q (q (w 0x2796484858f0931 0x83a4f3c30f087d 0x8e413549e982e2 0x27b60ae800c93d7) (w 0x22962d485371149 0x12ec2d385370cf5 0x24243fe84a08cf7 0x128629b824902da)) (q (w 0x1f124e5c9cb0e29 0x21fc0574127824e 0x13f440b49ef84da 0x232e3ff88ca93e3) (w 0x205a3afc75f0b89 0x170a4f9c53b0a6a 0xdca4fac4fb0b5e 0x92c40b49f78126))) (q (q (w 0x77c2f749f98492 0x105420788168bdf 0x7cc09a827293f7 0xbc41e586d693fb) (w 0x17124ffc5c50b86 0x280e1e58a018b62 0x205a502c7db0ced 0x22c30c4a07879e)) (q (w 0x200c2ee4a09810a 0x177c40e843a9007 0x2bc31687749417 0x10ea506c1331082) (w 0x4cc507c39707ae 0x284e3b584669423 0x22ca50ac53d102d 0x1f0c1eb8603106a))))) (q (q (q (q (w 0x1c2c21048358fb6 0x4cc30182729167 0x16bc27f85c2942f 0x206e40d85dc9433) (w 0x17a2061c0c30789 0x1be250dc4270c16 0x1aec36f46f9899e 0x151423888fe8d77)) (q (w 0x102429085d291ff 0x287e267883c943b 0x188241dc6071075 0x1af4141466f8cde) (w 0xf4c50046158c2a 0x25f6230897c9403 0x28861e684110875 0xd561aa859508f9))) (q (q (w 0x288e2d784fd0b85 0x2c2512c8b10b81 0xb7a513c0290736 0x242a514c5210a2a) (w 0xe7c407490b8bf6 0x16543f9480f8672 0xe3c20986970b1e 0x22121c7c29f0b52)) (q (w 0x231234bc7c30e46 0xf7c3af47f38b5a 0x6600c829a910b 0x1882462c4250bd9) (w 0x27a0c8c6d70322 0x4cc5134a2b821e 0x28be2fe8840945b 0x1e461cb838d0f21)))) (q (q (q (w 0x1e443c683910f15 0x1e362d189828f17 0x11fa3c8c9cb0875 0x236a4c1c45f0976) (w 0x7640d348db881a 0xa6e17d829a83b3 0x20da42cc5a310b1 0xf9442c49cb8472)) (q (w 0x23442f84a318112 0x4b41ec87909467 0x9242a085dc8f23 0x20142e04a358b4e) (w 0x201628083d70aba 0x154a515c07d1455 0x1cb42ae4a378a12 0x172c2bf85c68e5b))) (q (q (w 0xd8417c82988b8f 0x1c9c2e345cb86c6 0xd8413a83c708fa 0xfcc16f4a3986c6) (w 0x1f6c46b4a3b880a 0x169444a48d78f86 0x1bb4392899c912b 0x9ba4cec5c90ec6)) (q (w 0x9be3028133061e 0x17aa51ec3450b3d 0x9ec3de4a3f84ae 0x288c4ff427b84ee) (w 0x117c4544a418b42 0x31407a48a9897a 0xd0404d83849487 0xe14161837e948b)))))) (q (q (q (q (q (w 0x1bfc0ec82288587 0x334005800705ba 0xdec1bc82ca83b3 0x1e3c19c879486f3) (w 0x1bfe43f80ac86f7 0x173a523c5ff0b8d 0xa341b14a498a36 0x29360ce82289497)) (q (w 0x5f2375c3e50dd5 0x88a527c4c303ea 0x1d5a528c5b30316 0x147450f47578a36) (w 0x23fe26988fe943f 0x2472487c5fb121d 0x12f444a491d8bfa 0x288e2d08a22912b))) (q (q (w 0x25a238ec23b0e39 0x16c44cb49698b46 0x267e2d0899e932f 0x2292508c6031421) (w 0x8d446348a58976 0x231e1008a50846b 0x24623adc6050eb5 0x130415b49198c0a)) (q (w 0x20d62d18834856f 0x26a246bc5a311ad 0x16844d145f58bea 0x1f7e30187de9347) (w 0xd524d4c5a31449 0x169428143558b4a 0x7a626481e88a07 0x12824eac41313a9)))) (q (q (q (w 0x168c4ce44a18b4e 0x20162ff8804933b 0x28e2375c5a30dd5 0x13c0ff4a258b42) (w 0x16a44ea41fd83fa 0x12862fd84a083ff 0x1baa402c5a51009 0xfc42e646eb8112)) (q (w 0x26be4d7849293ab 0x13d251cc0c90789 0x15160ce85170a8a 0x2946292851705bd) (w 0x294e2d2872b0905 0xd8252ac4cb0305 0x225c4494a579476 0x225e0ab89ec9127))) (q (q (w 0x1c324dfc679137d 0x205a386c3fb074a 0x154c2e2850b0796 0x1aba4f6c5ad1446) (w 0x25a465c4671196 0x25a52cc63d0c9a 0x14c44984a5b80ea 0x297627682249263)) (q (w 0x26a252fc0c9044d 0x2ba4d4c7c30fb6 0x176a530c131004a 0x1a3a531c5df03a2) (w 0x6ea532c5a10a1a 0x10042e84a678086 0x20b629b882c94d3 0x25d23b6c0850ed9))))) (q (q (q (q (w 0x182c3d449758116 0x170a535c7af0f36 0x1742536c57d0b0e 0x1e92537c5cf05fe) (w 0x1e7a3d2c4bf0992 0x1e763d2879d0986 0x1eb23cfc5ad1081 0x1e963d087a90a02)) (q (w 0x248230bc61712cd 0xb0425b48419272 0x12dc15383448583 0xd524b3c4e90b3e) (w 0x260a1aac7c30e46 0x404056482d905a 0x27ac3ee88369307 0x1f742a94a718472))) (q (q (w 0x29d60ba820e94e7 0x285a106c20d096d 0x8240404a7783d6 0x12da53cc0c50e06) (w 0x8e44d147618ec2 0xdde046837694f7 0x1d2e2b2874b13cd 0x58c53ec33d0019)) (q (w 0x5ba540c15b14ff 0x36421d466f8cde 0xf1c45f40d981ba 0x2a0e11d87f881bb) (w 0x171a542c2e5102d 0x171a543c50707ce 0x14242fa4a898a0e 0x1fc42ae45f583e2)))) (q (q (q (w 0x2a2e00f82988fe3 0x20fa095c3150255 0xe843f683810772 0x29e21c0c59d054e) (w 0x3cc3d44a798682 0x25a079c7ad0f02 0xb9421f4a8d8c96 0x101c3d642e58876)) (q (w 0xd9a547c78f0ef2 0x21e43d04a91851a 0x21e63d387950f12 0x178c2198117044d) (w 0xe042cf411785ba 0x1e541bd878f0f12 0x196c04b43818f4e 0xb7a219c0770176))) (q (q (w 0x17441fe83ed1492 0x2a4e264847e8cb7 0x2a562c4857d0a0a 0x151254bc33f1471) (w 0xee416f454588e2 0x134c15387ed05ea 0x196c3c042f591fe 0x2a6e235859e9533)) (q (w 0xd9a54ec8e905bd 0x178c1bf42938526 0x3dc1de80d4953f 0x18141394aa181da) (w 0x24e43194aa38266 0x24e60f88aa28c67 0x14a44dc6051135 0x17ac2178aa58a9a))))))) (q (q (q (q (q (q (w 0xd9a553c8d90bda 0xfb416f4aa9851e 0x2ab647182de9557 0xa4a557c5491435) (w 0x151c16f4293880a 0xff429385cc9563 0x2ad613a883c9567 0x277e1cf886d13bd)) (q (w 0x4fa55bc3410b3d 0x3c407a810900ce 0x2aee12b820e9573 0xd9255ec6070ba1) (w 0x1e9a15fc361057e 0x10ca55fc7950b56 0x153c16f443381f6 0x2b0e30087a89583))) (q (q (w 0xa0a562c8c505bd 0x262c47649139226 0x2b263148180958f 0x230e13588c302f5) (w 0x2ad24e8c1f513a1 0x10c42f84ab589ee 0x2b3640482729597 0x21b2567c4dd13f5)) (q (w 0x5c42594ad18e02 0x2b4e1fb82de8967 0x64256ac28f06c5 0x2dc05c80b50c3a) (w 0x161c2c6821d0436 0x147c28982de816b 0x2946528878095af 0x17c256cc1a90375)))) (q (q (q (w 0xf1c21d4adb8856 0x2b7e23984b695bb 0x202570c03f01ed 0x24d43d74ae3818a) (w 0x5c00f82cc926b 0x12ce23984b295cb 0x22d637683071169 0xd0404d8a9f0101)) (q (w 0x1f7c2eb875e953f 0x161c2be839707ae 0x266a573c1330c06 0x178c522496b92d6) (w 0x266e1a0809b0102 0xcfc574ca290ba5 0x5cc129820e95d7 0x25343b5891c95db))) (q (q (w 0x298c36a85da929b 0x25ec3e8898494c7 0x1c9c24347d18daa 0x287c00f829695df) (w 0x486090843a852f 0x1c8c3e188f11111 0x148c308488984f2 0x9c2478c5d10ba6)) (q (w 0x287e310892103ce 0x1b020f4c1e910e1 0xf2621d82e50792 0x2bc608e81290c41) (w 0x652579c1f31241 0x118412181958d06 0x1a6c39c821d0442 0x4b411d88848443))))) (q (q (q (q (w 0x8940eb81748d07 0x44407641d7841e 0xfd407848859542 0x83c0a8822495eb) (w 0x184257bc1d702a3 0x2be62e985d10a3a 0x1e8237bc2790ded 0x169437b4afb8b4a)) (q (w 0x28d429e89048def 0x1e8257ec5fd0bba 0x166c34e4aff88be 0x1a760a5800c8b37) (w 0x1de24a4c4111291 0x12fc4cf4b018476 0x2bcc1394b0388be 0x2bc64bd8af104da))) (q (q (w 0x20021e1c3c30689 0x29743da43898712 0x222a579c5d10b9e 0x1b2415c488b8b4a) (w 0x172c00f8362960b 0x2c1e0af87808b97 0xd045714b0983d6 0x2bee57d878e95c7)) (q (w 0x12d2585c2810905 0x2c3e2988b0d82ce 0x27aa57ac0c915e9 0x13143c449eb83d6) (w 0x27ca589c7a71623 0xd3a58ac5ad12d2 0x7414c45bf8b7e 0x8ec3f188ec803b)))) (q (q (q (w 0x9aa58cc5a3162f 0x9c258dc1eb046e 0x110258ec1f30252 0x2b8c3fb4b1f80c2) (w 0x2c8644b878095c7 0x1340224b238472 0x2c965148610808b 0x37a1c4c4130711)) (q (w 0xb7a593c44100b6 0x9c2526c0c5149a 0x248e0fa85371246 0x201a088c11101a1) (w 0x201e505843b0b22 0x17842ef85b713e5 0x27cc4ee85dc9653 0x17f41ef8b169657))) (q (q (w 0xc343124b17825a 0x1a1c2a186d50e7e 0x25362fe894c861b 0x2cb6096823b04d9) (w 0x44611281110451 0x121a4f6c5a113d9 0x9b2240c4810b02 0x1102243c12d046e)) (q (w 0x4d609a827100c6 0x1cda090c4170241 0x2cbe2638505061e 0x1c9437689d7069d) (w 0x2762598c76313af 0x1ffc4f249d98676 0xd8a4f2c5370fae 0x216a599c28d1502)))))) (q (q (q (q (q (w 0x1c7c2204b35882e 0x2ce629585d2966f 0x105c4f94b3b8812 0xf541858440967b) (w 0x2cfe29d863e8617 0x174453788e90815 0x2d0601180b091d3 0x104c41382e50509)) (q (w 0xe5c49e8003012e 0xa161f28b188007 0x24f62ee8b3d0bbd 0x4fa293c5270ba5) (w 0x3d407b832b020e 0x69a195c01b15ca 0x28ac4ed89e915da 0x7ac4db4aed868a))) (q (q (w 0x25ec4b7801505de 0x3941a8827304da 0x195433287c30d66 0x2a5a59ec0890ca6) (w 0x2bf43d34a9787ea 0x17742988575099e 0x2c2413844cf8bfa 0x2c125a1c5fd0266)) (q (w 0x2bec3d082791112 0x1e0429185750972 0x78c1cb8afd0e8e 0x79c183841303d6) (w 0x14c4184802903e6 0x1d1e2dc85fd0bba 0x2c40578085012d 0x2d0c3a387750c5a)))) (q (q (q (w 0x192c20983970052 0x9c40f981e70c42 0x28223a3c5fd0266 0x18ac24f835102d6) (w 0x120439087290fae 0xe5c3d084bf08be 0x2bec4eb87a08c57 0x18ac18685dd0ee2)) (q (w 0xb4c17182e71612 0x16e43a3831b0542 0x1b0c34f86df047e 0x18f431b86390826) (w 0x48421d84410c42 0x25242aa80d70b7a 0x79c0f58467072e 0x17f4099827103e6))) (q (q (w 0x1e5454f8896861b 0x1d1e47887808c57 0x7ac1868889878e 0xc3609985fd04e2) (w 0x1e84582c1eb14a9 0x287444b82970f02 0xe0c1bf82ab0682 0xabc20684130f2a)) (q (w 0x1e842658a52852f 0xf1c1a6858f15f2 0x23414b843b0bbe 0xa451683ad015e) (w 0x4cc2fe8397055e 0x18dc2da8970852f 0xc6c37086df0d82 0x58c53c800c8707))))) (q (q (q (q (w 0x8ac3c3897182b6 0x2d0e17482e7036a 0x59c43c816b10c5 0x2984045808502f6) (w 0x2d0c1c18903004a 0x25242aa8479160e 0x19e414b86b10d16 0x1ae435787ff0caa)) (q (w 0x104c3ca84410242 0xe5c2fe81330876 0x275a23cc30d0d66 0x213a431c2e305ce) (w 0x59c3d382a70282 0x5ec04684b9097e 0xe0c0128a610306 0x11e457d87a110c6))) (q (q (w 0xa5c3c489490aaa 0x1abc3ff86550cf2 0x103422081210d72 0x4cc21d84130f2a) (w 0xc3435983970bfa 0x2bec43187a08283 0x7ac0f98b070706 0x155409084410282)) (q (w 0x4cc2fe83971292 0x1acc32a8679052e 0xc3435c86af0ffe 0x16d41e486e08283) (w 0xf2621f85df0636 0x17740c681cb1209 0x2cc2dc822b043e 0x1e0454b83c50f0e)))) (q (q (q (w 0x2bac2e988f11452 0xf2420684130f2a 0x12121e4c5550bfa 0x2141a6897d117e) (w 0x1e841e489030116 0xf1c1ea8af915f6 0x195433c82970282 0x1ae434d87ff0e46)) (q (w 0xc3435786b10d66 0x17f409983971292 0x8fc35086dc8283 0xa5e2dc85b50b6e) (w 0x24142e984dd0f69 0x35c2de82971416 0xa5e3c085230bfa 0xfd452681590f41))) (q (q (w 0x201c2e9878704fa 0xb842ef857f0b72 0xd2425f854282b3 0x16e41a8834f0bba) (w 0x2bec3d0823f04fa 0x12c583869f0e7a 0xb4c0ac84170c7a 0x35c1cb85bd052e)) (q (w 0x148c2fe81330aaa 0xf1c47841598f02 0x79c0f9878102b2 0x1c8c233827103d6) (w 0x1c543ff86b90f86 0x17f40a087130e3e 0x2a5c57441418266 0x174452487b482b3))))))))) (q (q (q (q (q (q (q (q (w 0xdc0c381b2852f 0x13dc04586350c46 0x1db42e783530dba 0x24f42bf85910b6a) (w 0x48422083151656 0x1a2c35787ff03e2 0xc2c4a486b10f86 0xe5c09986b70e36)) (q (w 0xf1c2e841b38bfa 0x17f413881b3061b 0x1e040f880d70266 0x50430887a9052e) (w 0x6ce15a83828283 0xe544ee84cf0f41 0x15541c181e303ce 0x252413887810a46))) (q (q (w 0xc1c09a81211002 0x4cc1ec85fd0882 0x163c2514349872e 0x28d415081c50382) (w 0x197c3d386c30c7a 0x1dc05e884f0cba 0x19a405680df011a 0x1bcc1dd87d70c5a)) (q (w 0x1c1420587890dd2 0xd24170830905d2 0x110409a840d0f2a 0x252440083890242) (w 0x9c41ec8089072e 0x1de42fe89250266 0x7162bf88b0817b 0x138c57d847f0f41)))) (q (q (q (w 0x2bf44c0815f09be 0x10442fe85dd0aaa 0xd360af87a08693 0x282c0bc834904fa) (w 0x2c41a8805d038a 0x1c5431687c30e46 0x9c447880bd0e3e 0x22409983970bfa)) (q (w 0x1e040a0877907b2 0x18438281b280bb 0x2c44a481210882 0x1f0c32a871b06a2) (w 0x17435886b30d6e 0x22409983970bfa 0x15540a0877907b2 0x1b7c0f3863680bb))) (q (q (w 0x4d438282b50636 0x2c41a881210882 0x18b43e1871b04e2 0x1dd43b787730d72) (w 0xe5c2fe855500ba 0x1de41ec80890266 0x7d4138405d8282 0x4d609985fd017b)) (q (w 0xc2c2ee806113e5 0x2c44a481210882 0x1f0c32a871b038a 0x4d435886b30d6e) (w 0x22409983970bfa 0x1ea40a0877907b2 0x1ae405e406180ba 0x1743d480610eea))))) (q (q (q (q (w 0xe0a02ec1330bfa 0xbbc01882b5127a 0x2c44a481210882 0x1c6c0728351038a) (w 0x1ffc33287c30caa 0x1abc35886b30d6e 0x17f402e8237090e 0xf640448133072e)) (q (w 0xd3202ec1410ef2 0xe406f4061872a 0x2cdc3168669010e 0x18dc373862f0636) (w 0x1c5c59340bd8c4a 0x48c32986550cca 0x18442aa8061017a 0x1de41708a6f0112))) (q (q (w 0x2cc1de87b50816 0x1e0447b822711e2 0x91c12083970f0e 0x4cc02e82490496) (w 0x1c52030c8890bfa 0x277421d83330c8a 0x214a05ec905102e 0x37e43182e905ce)) (q (w 0x143c22089d70e2d 0x2f406fc0df04fa 0xb7c57d87a109ba 0x18440068a1d02c6) (w 0x50c57987030192 0xe5c0448a090ef2 0x8940c282270166 0x208c07041358c72)))) (q (q (q (w 0x1e820a0c23704e6 0x340b18afb01be 0xb7c26e81a3017a 0x1c0c0648611143a) (w 0x4d40a0877915e6 0x2cc09983970bfa 0x2f61128185044e 0x14c50e81a105bd)) (q (w 0x2bcc42a80c90c22 0x2240a040df844a 0x2f402a80df0ef2 0x1e1c11380b303d6) (w 0x92412582470482 0x1842fe813300ba 0x2f600889e280c3 0x2bcc2e980c91649))) (q (q (w 0xf643c38779044e 0x91c1208061078e 0x227c138405d80ba 0x2c2030c1f7062a) (w 0x1adc32a871b163e 0x1c3c20e40c98d66 0x17602e879a81bf 0x149a09ac6ff04e1)) (q (w 0x6140d841b38812 0x10444b4893c856b 0x282c03087ff0fb6 0x16b41eb86af0d62) (w 0xe5c0fa87ad1392 0x1eb2030c5fd0266 0x5e44b242e98b5a 0x1d8c3168725015e)))))) (q (q (q (q (q (w 0x24120bcc5c10ed2 0x5e41a4c4df0a16 0x282404b8b090f42 0x4cc1cb85fd010a) (w 0xf5c20b81e703e6 0xe0c22041798b46 0x26a4417827d0e2a 0x105c2088397131a)) (q (w 0x1e841a483d70bbe 0x177451781791612 0x105c31e864d0c72 0x27240f381f30bbe) (w 0x1a7c11f85fd0266 0xba42ef84170c7a 0x27240f381f308ce 0x1e820bcc2110bfa))) (q (q (w 0x110458482e713e2 0xf5c2d185c10242 0x1c6c4a482e90f5a 0x5e43b787730fb6) (w 0x79c0f98133072e 0x1e1a090c5fd1392 0x119c09087ad045e 0x5ac311412180c2)) (q (w 0x257c4c2817d0a86 0x1b740f184b90e7a 0xb9c2bb857305ae 0x14c426f84f7060e) (w 0x17742e0876d0882 0x1ea42d683d70b46 0x19e438d89490f5a 0x1adc3ff87c30fb6)))) (q (q (q (w 0x48435786b10d66 0x1842fe8133072e 0xf6458c87ac80c3 0x1862fe813300c2) (w 0x1eb42d682390fbd 0x18602e860f00c2 0x1d9c2ec871b1421 0x140426485c1100a)) (q (w 0x168c1eb85ad0bfa 0x142c43188cc8243 0x2cc42e041798b46 0x205c18d84fd04f2) (w 0x16b44a4844102f2 0x189437385a307ae 0x9043818b2282f3 0x8fe12387870ef2))) (q (q (w 0x285c4fe81f502f1 0x1da43b386b90e36 0x57c3d0823f11da 0x1eb41eb85a30f02) (w 0x4cc1cb82490496 0x5e4001423f8bfa 0x266444886bf0c96 0x2bc44fe87f9010e)) (q (w 0x1ac432987150dda 0x8ec3f988350ec6 0x8fc04487ad0b46 0x4cc1cb82490496) (w 0x203447640038bfa 0x1eb41eb85a30472 0xc09985fd03d6 0xdfa001c05d00c2))))) (q (q (q (q (w 0x2d0202ec3410136 0xd1c00140618116 0x5e63cd80038baa 0x20402183431499) (w 0x8fe0628ab91486 0x11fa16bc12f0c71 0x20b2174c45f097e 0x17121a4c5a50a0a)) (q (w 0x16fc44a4383879e 0x168c11d87e88713 0xeee11c8a36872b 0x1d8c39288950f41) (w 0x28a21dec5a30b86 0xf262e885cf07da 0x262c1ca43d58c1a 0x2bba205c5a307ca))) (q (q (w 0x32208c9cb0a1a 0x7c44e7414f829e 0xcc41c5840a882f 0x11e61fe85cc8817) (w 0x1eaa251ca2905be 0x202267c5f90bf6 0x3da05fc099017e 0x1f741ca44df87fe)) (q (w 0x16fe11d87f90a4f 0xd222fac2390be9 0x117c53d43498986 0xa1609282848c5f) (w 0x9e09780271181 0x19161f783ff1499 0x193601280291145 0x60232ec3190ac1)))) (q (q (q (w 0x1914078465f8052 0x1c143264645818a 0x602053c0a9014e 0x259445580a71082) (w 0x19fc12582490992 0x25bc3b187250dda 0x170c3b486b904e6 0x14040fa85ad0b46)) (q (w 0x186419a83568153 0x18e41f0827d1412 0x25942b280250c9a 0x1c94349895f0302) (w 0x1d8c3b2867f0dda 0xcd626485a30ed2 0x282402580250155 0x5bc046866d0ce2))) (q (q (w 0x1c940b38965041e 0x1da43b183350c5a 0x5820b7c4c90b46 0x19bc0c043359126) (w 0x159408f812f014e 0x1c94349827112ca 0x1d9435c867f0dda 0x5e421b87690ec6)) (q (w 0xc62336c4c903ea 0x1b0433986e112b6 0x5e421b83350dba 0x17041e789690a6a) (w 0x16b4401853b0cda 0x1c8c4b286b30cf2 0x1a4c2b285a30d62 0x19c60fa84c90d6a))))))) (q (q (q (q (q (q (w 0x19b458a83cf0b81 0x9c429d811f025e 0x2cf44cc466d9006 0x24ba339c12507ca) (w 0x7d420b85050a62 0x1acc33c86b10e46 0x1a7e26486b50d26 0x9e40b086970ced)) (q (w 0x19ca34bc4c90732 0x2a12339c3990bf2 0x25ec15e88ed1446 0x1b1c3ae896f128e) (w 0x1a8601485f90d5e 0x1b243e187230711 0x168c198829f0572 0x19fc0c1438984f2))) (q (q (w 0x190c0a3817e8dff 0x19fc4b7897b0c72 0xdbc47241478d72 0x190e36887750572) (w 0x1a1410f81cb12b9 0x154a30dc61d0c36 0x1bcc3b48827156a 0x21fc49246858b46)) (q (w 0x1f5408847059332 0x24243fe88a48e2f 0x1dce1c5888a8edf 0x185a16bc11f05ad) (w 0x15742ad827d03ee 0x13ac23b41f788fa 0x494044813488fb 0x168c0fa882c8ab7)))) (q (q (q (w 0x12543ce87a10a02 0x75c51582268c2f 0xf8428585c083af 0x185c3d447ab8b46) (w 0x23b230bc4cf0f5a 0x1fa62d1896f140e 0x168c26185f5160d 0x185c3d687a90a6e)) (q (w 0x185e11c8b068beb 0xf1c0218a431645 0x5bc47b85c105be 0x8e41308a5f0f02) (w 0x92412580a90f0e 0x7d42d18241048e 0x2a62d685bf0ef2 0x132405486710cd9))) (q (q (w 0x5e421b87a10f4a 0x7d42d685a3099e 0x170638187f682df 0x1de412082470f0e) (w 0x2c1a336c5ad0b7e 0xeec583467193d6 0x19b433886b10fb6 0x18ec05746718b46)) (q (w 0x133c338816e8c77 0x5be3d687a90bea 0x8e40f888770775 0xb7c02084de8777) (w 0x6640ce800d0f6e 0x55c52f82250e06 0x250449f8816899f 0x49404480ac89bf))))) (q (q (q (q (w 0x158c17383188beb 0x134415446718aba 0x7617e801c8fe7 0x1e7a17ec6091565) (w 0x17e44e5479f8bee 0x200e2d588a88ffb 0x2c2a402c60513a1 0x91c4a645a58b4a)) (q (w 0x208e3018b2c900f 0x29c2250c4c30941 0x180c341482d8bf2 0x2f602b80bc8d07) (w 0xa12417c5a713c9 0x168443a42858bf2 0x32609880c890a7 0x2832098c4bd0711))) (q (q (w 0xb744b343898722 0xbd61d082f490c7 0xe22098c38b0261 0x11c443143898bfa) (w 0x17de2fb89ec8717 0x218e1e883e31655 0x7664aa81d90fed 0x2cc071483d907a)) (q (w 0x6142e98229078e 0xc43e781af09ee 0x2adc3fb40318252 0x2a2114c46b0253) (w 0x17ec3d087a50242 0x15540b787ad0b4e 0x17ec3d6866d03ea 0x48653c88968153)))) (q (q (q (w 0x2a41dd866d8f02 0x1de42ea89350afa 0x17ec2c387ad0b7e 0x1e92054c55502de) (w 0x1f6c53685bf82be 0xeec13587810d62 0x2a43c38247045e 0x1eb42be85fb03ea)) (q (w 0x174a054c55502de 0x225c0db80cd0f7e 0x1e841a4878111ee 0x17ec066c225044e) (w 0x2a4120817903ea 0x137c1518370836f 0xeee198894f05d6 0xb7a0dbc1b70f4d))) (q (q (w 0x100452f81b3091a 0x8dc35c87f88f7f 0x14a42ae87810e9a 0x1e02294c1f509ee) (w 0x222616f887591ee 0xf1c1fe83ed0282 0x49429480890ba6 0x14dc26187bf0ef2)) (q (w 0x2a40fa85fb0f4e 0x2cc0bc81b70283 0x2c820dbc241044e 0x26c3d387a10692) (w 0x6dc3c347bf95ee 0xc4c4a841b7848e 0x1dcc15e8463010a 0x1f0c4ba869514a6)))))) (q (q (q (q (q (w 0x60433b867d0cfe 0xe340fa802904f2 0x19fc0be47738992 0x195c0128ac89117) (w 0x24ac1e883bb102e 0x1bf43a682eb06a6 0xe340fa85fb0de6 0x222c04484c90662)) (q (w 0x2bb21ddc4c903ea 0x8943818a5f099e 0x1dcc1dd4657844e 0x92c1a38afb0f42) (w 0x1bf60db84950492 0x1de203fc07f0785 0x5e43ca86570dfa 0x11ac515820f02ce))) (q (q (w 0x904113807f0b3e 0x1a5a1e1c1b7068e 0x44c47546978112 0x265443480d1013a) (w 0x1a5c3c482a70746 0x3204ec7a101ae 0x12dc1658473002e 0xcd43c482a70746)) (q (w 0x2cec17b82fb12b2 0x13dc52e81e105be 0x1c0c2008a5f0ba6 0x15543d0809d0ef2) (w 0x2761148225044e 0x5e405485d50786 0x91c3c381b70482 0x2cc0a080cc81a3)))) (q (q (q (w 0x5e40fa85fb044e 0x20ba066c0a90f4e 0x4d449186af06de 0x17ec092808904e2) (w 0x6de1c684c303ea 0xbde3bc89870f01 0x1e841e1caf512a9 0x1edc2e982f70692)) (q (w 0x14c0db87790802 0x1e54066825504a6 0x3440bc81f50bf6 0x502066c0a90f4e) (w 0x17ec3df82270166 0x1aec338414183ea 0x1ad441786930542 0x49434b82710d5e))) (q (q (w 0x130c29b81f50bf6 0x10043db8986836f 0xd243c081b70ef2 0x10dc0fa85fb0f42) (w 0x1fda0dbc0550152 0x1034225834980ba 0x14a449185cf0ba6 0x130c29b85fb024a)) (q (w 0x25542118a968897 0x1de420085d30847 0x94c02981b70896 0x3341b4814104aa) (w 0x1e9c06881790152 0x100408c808e819b 0x8b435c877904e2 0x1e1c487890b0eea))))) (q (q (q (q (w 0x17ec1a387a7019a 0x5e40fa80a90b7a 0x2cfc1dd40cd81a2 0x1e8435a80930d2e) (w 0x11ac138813515f6 0x167c092808902ce 0x1fc0c28779041e 0x89c11286571456)) (q (w 0x5e40fa85fb068e 0xe34066849501a2 0x13dc0fb41418f2a 0xf442e9853b12fa) (w 0x132449583c710c6 0x2bec3d088df05d6 0x5e421b80a9068e 0x4d404980910662))) (q (q (w 0x1f0c35787ff0112 0x1ad434986b10e46 0x1acc32a80871332 0x4942fd81f504e2) (w 0x14ec43141b7871a 0x9d441383510fde 0x13443c0883d046e 0x26643c481b702be)) (q (w 0x24c3ff87c30caa 0x4d435786b10d66 0x17ec092808904e2 0x6de1c680a903ea) (w 0xfc03f89db0a59 0x15541a380f701e2 0xbdc1e181ab0ba6 0x1de420087b70ba6)))) (q (q (q (w 0x94c0298055036e 0x5e43ca814104aa 0x50605480cd01a2 0x14ac4ac8adf034d) (w 0x6de0f084ed05be 0x23ac23884f10419 0x174c1fe844505be 0x21a408881b70b9e)) (q (w 0x1e2415383a3132a 0x9c435986551332 0x6de12980d7024a 0x20e4145802b06f1) (w 0x1674239800d05be 0x114c43484b70716 0xca415383a3132a 0xcd421187a08057))) (q (q (w 0x784103802b0f12 0x10043db85d309ee 0x94c02981b70ef2 0x504015c09d04aa) (w 0x17ec2aa85d5068e 0x3440bc81f50152 0xbbc0724141819a 0x106443189f306a2)) (q (w 0x9342ef85dd0246 0x1ffc33287c30caa 0x1abc35886b30126 0x22641168089026a) (w 0x16e40fa85fb024a 0x941514135871a 0xe341ba80af0052 0x13240518182836f)))))))) (q (q (q (q (q (q (q (w 0xd1c57d87a107d2 0x1fcc25840a38f86 0x6dc051846b096e 0x177420d85310a6a) (w 0x1ffc32a86790bbe 0x1abc35886b30dea 0x1edc13881bd02e6 0x1de4200808f0232)) (q (w 0x1e541c68331026a 0x2a42de85fb068e 0x12540bc843703ea 0x12da051c7870b72) (w 0x23ac1be859d0416 0x177c2ee840d0a62 0x1e243ff82a70746 0x17ec44c87050d5e))) (q (q (w 0x28c3c385b902f2 0x4d606880cd0282 0x6de15383a30ec1 0x14c40db888f0f11) (w 0x19e42ef85dd081a 0x5cc35786b30ffe 0x23c08c87b704e2 0x28c09a87790802)) (q (w 0x3340a087870b72 0x2a42de85fb068e 0x28e068817903ea 0x2743088af311d1) (w 0xd1c12082470f0e 0x175449a80a90aaa 0x27605185a70f4e 0x7d42aa83470055)))) (q (q (q (w 0x1e8454a8b208057 0x1c8c1d189950fee 0x226438286b10f12 0x27401587870ef2) (w 0x2a449a85a70f4e 0x33605185d50bf6 0x113c224805d112d 0x223c43c40d18cb6)) (q (w 0x19e40688781152a 0x5cc35886b30e46 0x23c08c87b704e2 0xd1c01580cd0802) (w 0x7d405485bd0bf6 0x1e9c2ea89350b52 0xae04e80a30b4e 0x2a543d0899b0fed))) (q (q (w 0x24443bc82970f02 0x1ac415387c30e46 0x184448c89c90f12 0x1e9c04e802b0f36) (w 0x15f42c585a7126a 0x17ec2aa85d50146 0xaaa015c1f50152 0x1dc52c409d8746)) (q (w 0x2bfc24c40a381f6 0x225a054c4b909aa 0xcc42cd40cd8c8a 0x1394271841d10ba) (w 0x17742ef854305aa 0x5b42a081d281a3 0x12fc31741358312 0x120c39385c48283))))) (q (q (q (q (w 0x5ce2d084bf08be 0x29320dbc1eb1059 0x6f611f840507e6 0x141458d87e10901) (w 0x28a43dd41d38992 0x6520fbc9d90c1a 0x23ca0cac1eb03e6 0x24dc27d85070626)) (q (w 0x1d043b8855d0ac6 0x14dc2d687d70e62 0x83612488408417 0x7ac2bd85230f01) (w 0x7c006429783c6 0xbde54d82aa85ab 0x2b4a189c60d12ad 0x14344c4433587d6))) (q (q (w 0xdc21bcc5a10472 0x27e219bc3b1066e 0xdc65118a010a16 0x5ce2d6881502e5) (w 0x194c3ed83710b85 0x27bc46080af03e6 0x4942d085ad0bf2 0x140453987f886e3)) (q (w 0x1a0a1bec5a10bf2 0x28142a9438b8826 0x16842fc850102c2 0xe2e2d6838a8777) (w 0x7d4250820b0cf5 0xa7c25f85ad0bf2 0x10fc33582ba8417 0x233c1e586268787)))) (q (q (q (w 0x205c049838887d3 0xc2418883e913f2 0xe3c29e85410786 0x16b42fc84bf053e) (w 0xe4420981330b52 0xc3c3a543898052 0x108e265850103ea 0x277a222c1eb1141)) (q (w 0x112619c88690e02 0x104c4d0881d024d 0xc4450a444b8b5a 0xfa41e1838f0612) (w 0xc46209829f098a 0x1ce21f4c51f0925 0x24436386d1028e 0x1bdc1ba82b90126))) (q (q (w 0x17e422f829f0262 0xa426585a10b5a 0x4c619882790726 0xffc0218a43112d) (w 0x332250ca5f05be 0x1284258c2530f6e 0x1e0409887a70a8a 0x9e420584110ef2)) (q (w 0x16842d685f902de 0x1e5426582110f5a 0x83a098c5d5126a 0x12640b385d906ee) (w 0x117c37a87d71006 0xc720b7c241053e 0x24ea18ec6370dbe 0x9dc18e81f3025e)))))) (q (q (q (q (q (w 0x19d436382b90576 0xa4265816f0ca2 0x92c120829f0726 0x82c2ea89350492) (w 0x3343bc416f8f2a 0x3363c08119024a 0x1ae4048827b0c85 0x132c2fc826d13de)) (q (w 0xd9213dc3930052 0xcf45218377803a 0x8ec3bc83fb1646 0x4c43c780cd04f6) (w 0x200c0b585ad0282 0x132c3eb84990a7a 0x239420c845f053e 0x17e42ea89350ffe))) (q (q (w 0x1eb43d0843702de 0xc72098c7950f12 0x24c0f3840b83e6 0x9dc06680af04e2) (w 0x1abc36382b90576 0xa7c0b781310ca2 0x16b42fc820b0282 0xa426584370f5a)) (q (w 0x1e243d087950726 0x23b419b89f88263 0xaec36487db1446 0x92c2d085f9063a) (w 0x26442e1416f8492 0x168413b850b0572 0x9cc0fa816e8417 0xa41c9820b12de)))) (q (q (q (w 0xcde2fc85ad0996 0x24ec15d85010815 0x195433c86990aa6 0xcdc35886b30fb6) (w 0x16842d685f90416 0x9041c980290996 0x1de219bc2490496 0x8ec205c781099e)) (q (w 0xeec0b744e38472 0x17e419b820b025e 0xa426584370b5a 0x1e541c985d5126a) (w 0x288a0b7c24109c6 0x1ce42a181470ed2 0xdbc1b684630bb6 0x16b42fc80910f9a))) (q (q (w 0x12c39e87ff0b42 0x1de20a3c2490496 0x1b9219bc7810942 0x176c0008543040a) (w 0x2441b7836d028e 0x1e0447b833706e2 0x248402581eb0e7a 0x16b42fc896f04e6)) (q (w 0x92412582110b42 0x63ff824109c6 0x298c025ca01066d 0x1e04285836f11ee) (w 0x20dc5118553015e 0x1ac435987db0caa 0x16842d685f90002 0x63ff824109c6))))) (q (q (q (q (w 0x3343fe8a0514a9 0x5ba0a3c02904ca 0xa426586f50002 0x1e541c985d5126a) (w 0x51c12084e30776 0x23dc02589f88003 0x288c2a987810a16 0x1abc3ae896f106e)) (q (w 0x16842fc84e30002 0x1f42000c7a10482 0xdbc3ed820b1446 0x9b44f783bb0d62) (w 0x17741c980290996 0x24d447284190b5a 0x12e3ca85f90baa 0x8ec27184b10ef1))) (q (q (w 0x1dac025416f8f02 0x17e4066816f04da 0x1e840988001036e 0xd82000c7890f5a) (w 0xdec1cf804b866a 0x23dc19b86730f1e 0x17e43c481410f02 0x1eb427183690b5a)) (q (w 0x19cc208840a8263 0x132c2d085f904f2 0x1514025420589c6 0x51c3d484450f02) (w 0x1e3c1bd839f0776 0x138c09887a7040a 0x1e8426587ad0bf2 0x41b487890052)))) (q (q (q (w 0x4843bc404b8482 0x4860db8781050a 0x4c647683c706c1 0x17e413686b10fb6) (w 0xdec1cf80cd02de 0xda42d081210f1e 0x1eb402581b70002 0x290c00640018f42)) (q (w 0x23dc52f82de8097 0x190c081841c8243 0xb5c13689ef0d72 0x142c27e86c10e0e) (w 0x169c1de8a3511ca 0x265c01484cb0b5a 0x51e1cc85f904f2 0x9b44f786b90c85))) (q (q (w 0x81611782470bf2 0x1f6c4bd885f0fd1 0x1b4436486b90e46 0x4642298307057a) (w 0x106c1e383e1040a 0x23942ee8ac7081a 0x1e5449a83a90662 0xa412385ad0baa)) (q (w 0x265c35087ff068e 0x132c13c85a10bf2 0x1e241cc87ad045e 0x1e410087bc840b) (w 0x25d410e87ab1446 0x27bc35884330fb6 0x187a03cc22f04da 0x18f4152853f0416))))))) (q (q (q (q (q (q (w 0x1074384870b0d86 0x82e2d688e50bba 0x2b1c05983c701e1 0x82c2c6858b043a) (w 0x1e408c811f025e 0x1ffc0a3820506d2 0x1de44cb86a10d36 0x17e41cc870504f2)) (q (w 0x8bc21b85a10b5a 0x1eb43c480290996 0x43c382470f42 0xdac323827a80f3) (w 0x239451188ed0762 0x1abc35887ff0fb6 0x16b42fc826d13de 0xa411782470b42))) (q (q (w 0xcf41bb41478726 0x1de41fd889701ee 0x51a102c119024a 0x51e2ea8795126a) (w 0x51c19c839f06c1 0x1ac43ed88ed078e 0x1e43c7820504da 0x1e2411785a10bf2)) (q (w 0x1e843d681b70f02 0x60008787048e 0x106c042808b0c35 0x23942ee8827106e) (w 0x1ffc3e187db0c8e 0x16b435786b10d36 0x12a03cc3310b42 0x55c20280430526)))) (q (q (q (w 0xfcc21a8a388087 0x48416f82550676 0x1e3c3d485450086 0x5e421187a70ef2) (w 0xeac20983890716 0x17e42ea8795126a 0x1e241cd81330b42 0x1e6c2d683790f02)) (q (w 0x12e3d687a10002 0x18b45168a5b015d 0x287c2fb864b0ed2 0xe6c09985f913fa) (w 0x82e124824b0052 0x19e42fb81f31275 0x1ac435987db0caa 0x132c1cd81330416))) (q (q (w 0x92412582410052 0x1de453c8b228417 0xda4105823b04f7 0x16b41bc866c8417) (w 0x82c2d08b170ef2 0x43cd87890096 0x25a025c7ad0f42 0x1d4105c96b166a)) (q (w 0x28b4325850b0796 0x1954520855311da 0x1acc34d87ff0fb6 0x27bc1b486af0d62) (w 0x8bc0a38b1708ce 0x17e40258787048e 0x1eb43d085a10b5a 0x43cd839b0266))))) (q (q (q (q (w 0x482000c7890052 0xccc42c40438086 0x17043bc404b879e 0x427186730243) (w 0x1e243c787ad0482 0xc30b8ae6828f 0x1eb43c781470f36 0x5140d741478002)) (q (w 0x36c36e862302f6 0x23b450c8a010a22 0x59c0bd40db8aa6 0x2343598679041e) (w 0x17e409288c104e6 0xe4c12080290f5a 0xa960f587890f2a 0xe7c19c82f70891))) (q (q (w 0xaf43808334857b 0x1de415282bd8672 0x1e043d684e30b82 0xa96000824102be) (w 0x14c43d4846b11f9 0xc444d089e70f4e 0x1e5449a82a90826 0xbde2d687890baa)) (q (w 0xce449d8a9b1625 0x195433c871b05ee 0x1abc35986b70ffe 0x1e6c099839b142e) (w 0x1e040f582a50472 0xa43d685f902be 0x92412582410f12 0x114a0a3c1470002)))) (q (q (q (w 0x94c02987b7065a 0x10341e385c104aa 0x1ffc3ed88e511da 0x8e44f586af0d62) (w 0x1ea42d185f9160e 0x5e414287790056 0x42ea89350752 0xa963d681470f1e)) (q (w 0xa4460808d15c5 0x73c0bd42f78732 0x47c16b841d0bc2 0xf3c360870705ee) (w 0x154c4768a1905e2 0x1acc3ff87db0cf2 0x27ac3ef86af0d62 0x17e4583823903d6))) (q (q (w 0x1de42d180290b5a 0x1e3c1528369050a 0x51c00087ad0f12 0x12e45868b12854b) (w 0x1b7217bc18302f6 0xbda188c51109fe 0x1ffc33c85dd0a62 0x27ac17bc6af0d66)) (q (w 0x1eb42d685f903d6 0xaa42ea89350052 0xcde0008b070f12 0xf7c51083110b8d) (w 0x25c1cf864f0f36 0x2394206810306fe 0x23403a80db0afa 0xa404389ef0162)))))) (q (q (q (w 0x7ac19c83690f12 0x1f6c34586af0ffe 0x1acc33c86550d62 0x17e44f586b70e36) (w 0x1de206dc1250f5a 0x1e6c1cd80db12e2 0x1eb430b8337057a 0x458387890002)) (q (w 0x188a0a3c147054a 0xe644438061010a 0x7ac17b894a854b 0x91c3c480290bf2) (w 0x1eb42d681470f0e 0x175449a82a9160e 0x10cc46342bd8002 0x8bc01489ef054a))) (w 0x2a58732 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138553767559295),(1,1008876143438995541),(2,32038231518424479794610180),(7,218261983870994),(9,9887797121270665052173),(12,1026937276964839561),(14,125357748953229),(19,38688873183420867839967249),(21,8523751509),(24,6085426107509272666331549702266897),(33,7969952811029311627421),(34,918828892655034500),(37,316950433490335737471323045908),(46,122060287959187),(48,1261056279879876613),(50,128451320029296518781566984),(60,240212410527974684534274361877480362969347784578654236),(61,124824616366432827151122451),(63,117661972979867),(67,1261056276323082245),(71,8117522257818525106300),(78,1035951623917723847),(81,387334858533429264),(83,841828244070040647423020482569),(84,886437914506052084987870371910),(90,52174612629486409095711725292586401796),(94,2804112281281264459785),(95,115459392512147),(97,8191345281055679832221),(100,97021019827456608210944017),(102,123707607842849),(104,1287488034600107532391664355612237051743517425518253642572622616444958),(108,871548476862227118709805391893),(109,41875043112712542818033145201941651485),(110,16979435613),(111,29017724957496353558347792),(121,120954601472044),(136,981887534513750162),(139,1144043513002582203),(141,85837127663796649277497364),(144,125906833596444),(145,1261056276121681937),(147,106390195055573523063570461),(148,15369781463),(149,871548477452536442068228349969),(152,7707850503867654148899253156479036),(154,1022576859644805406342852763693),(158,15033704604),(160,4722929499900188860461),(163,138551888404607),(164,15237451985138181521443),(167,15234908292),(168,104466155331734),(172,76473450421188901289287837),(176,19865149513),(183,1013412728884666412),(185,35893476559411813186326476290590998588),(188,123153826103381),(200,119686976898087566174306320),(202,3910930445299819495454),(205,104466155413667),(217,139103590523037),(219,572025878931292205),(222,8265100714558457356435),(226,12544339963460102823956),(233,38689795646729741870145565),(234,12819243169),(235,1035945574791602338),(236,1139541013222088876),(238,140754602549415),(240,1144046262788399291),(244,732898588589682042418516705296),(246,1333122667326349320),(251,1139543211977146581),(252,132503030833310),(254,16107577516),(255,4685909891718998097942),(257,1032478869355459468289701797907),(258,8412728724639125446689),(261,157161455007965302384080581135770335625486431568975719140142800914),(262,4685932396521451700240),(272,309054435489329930121154516824058735109352444733374480),(276,15504023767),(280,47189459978138878384724701075998933008),(282,114852675792886372848066589),(287,8265132239755848949907),(294,115457138711701987275530287),(295,115457138711701986201788447),(311,279807093712985193746696470576),(317,968376732610961436),(322,572025877857550365),(328,8449599696438547857613),(329,972894631258988677),(331,9445872508951737270321),(333,1067478470241067140),(337,3763460089245669244944),(338,306078819962100910402130805027605546320395045009883164),(346,11068816619139666149421),(347,34155954888303855178162196),(350,138552828035199),(351,990909030104375495),(352,71939683490264556773089446),(353,8597182655677521797270),(362,13221773458),(363,26307051553),(370,106390194929471083827011616),(372,1603345246266908773),(373,102762974708232082422341652),(378,8892371096552391483593),(382,1148557008570163405),(389,871548477452536439869004161056),(390,17181941853),(392,1837537374759501869),(393,1139543212245655772),(398,33853465088905123471802384),(405,596757224898223188447618900101),(410,128657961754837),(420,125908981317847),(422,1417316),(424,12544200349672429617172),(426,1032474637598514423531754258452),(428,11476811908),(442,103367511405016791560798230),(444,563017030409396269),(445,14160674900),(446,4686036006804832878621),(448,9371954851841848279112),(449,940873120095352198416634126396),(453,38388006981253792680042525),(455,316951037510582242059179712585),(458,14020102025499227365405),(475,124826092304153396034289690),(481,21269757543346214365297005674597974024),(484,140754468872417),(490,16980517089),(494,871548477452536439868466921501),(500,8892375604550803497156),(517,1013414382312718364),(523,111225898279995991730724909),(537,405371247342608407),(546,4722834890219260739592),(549,316951038064011582569091620893),(555,77380144799411771899748512),(562,3800475185030400983044),(563,1441221706256990268),(572,1153060608667295949),(574,1067479570826682530),(576,1603340847951945796),(579,11806492721256891523101),(582,139103993372892),(593,9445872508951871627482),(598,9408879931164940812438),(600,1013414932069589149),(601,127558852591779),(615,1013414382313775261),(623,462830544345350768392898594802642979029008),(625,1013414382313381949),(627,130568490019389275818967082),(636,13134604260167564197989),(641,118790096367881736891875413),(659,11843386224801500274717),(674,1085496718316232877),(681,114852675801898521180602428),(685,38688873237465162880098326),(687,500951473975629049350865408352281589841936),(700,77380144830936419401334960),(713,37782916828106975730958387),(722,13134550210374361849861),(735,138554572644461),(736,125906833596573),(739,14020102025498287898684),(741,1026939476592181448),(752,14093889002892771967038),(753,139653010940059),(759,9445881505702812704935),(762,1261056279879852054),(778,25390246441303525124358148),(779,15368953917),(780,216056316706820),(782,218255339962372),(783,220459195646028),(784,217706389553168),(785,224852409729028),(786,224853215133712),(788,3481897),(789,1144037465151348822),(790,3547417),(792,3219725),(793,1211524377943007266),(794,3350797),(795,213858098855952),(796,215507366297616),(797,10331032413587678429192),(799,128452426897000134244384806),(800,59485346408086460724119711791028879376),(805,3252503),(806,3542139695506580029449),(810,3449113),(812,130306423800013),(814,500951474279872621650486660753044017643536),(815,1333122669205651494),(816,3350811),(818,3416349),(820,3547421),(823,3763342978062366261264),(828,3449129),(831,3547433),(832,3186987),(833,37783433390982036238041117),(834,588046482337063061096866367805206143926292),(835,34156065550755547924774942),(837,3416365),(839,2596457951153752788627011716620300),(840,3547437),(841,3481969),(842,3514697),(844,3449161),(845,3383611),(846,11208376452),(847,794827631441724071562745520173),(853,3350847),(854,986391133604241540),(860,3547457),(863,3252549),(864,216061149134924),(865,3252551),(869,3252569),(870,3285329),(871,3318111),(873,279806488991789448598548226052),(874,33854018603831622046941230),(875,217710416576588),(876,1441222253663969325),(877,37726371519693595086924356438105571789191977779204),(878,224307486343244),(885,4612082381929343852566),(886,3449173),(888,97020577083078641820778516),(890,3383639),(892,1148550411634647238),(893,17114292394),(895,238051247128584),(896,15772459218),(897,104466155282579),(898,4722938486756464877597),(902,631417429972147097726130323613),(903,192967377928208),(907,8412697185146203619484),(909,3514721),(910,10478313637148706947092),(913,3416421),(914,3449189),(918,108505815185863076356096048),(923,111225898279994892218925101),(924,124826092412252981700476978),(925,107598567378293647781568557),(931,1144053408607207468),(932,89767464981835224367890480),(935,21270183535852147602661353454072987698),(936,84931761631310316464373792),(937,4722875442959556878365),(938,106393699950458326626271264),(939,139104127500461),(940,1477242806694649926),(941,508960089911664700),(943,21270183535851542438757256940415844384),(950,12544308438262711230483),(951,2596462902913799227188213524799550),(965,123159665344601),(966,14020102025496744124445),(968,2596435660676447532393141599707156),(974,131956832239721),(975,14093884498192760496190),(978,138554573095021),(981,114852675792889671651598413),(984,8449599696438547857609),(985,871548476862213607912668135453),(986,139103926198429),(987,123706736386205),(988,114852675792886373586272315),(990,3911115109376611991556),(992,139103926231261),(993,3416405),(994,871548477895258300936769241117),(995,139103926198485),(996,3481957),(997,3166831054731258442075770483596567635896172548),(998,3209940653101562331140),(999,11068532865973855952913),(1001,128658297356515),(1002,15302230163),(1003,3383655),(1004,77380144799411771899379857),(1005,3416445),(1006,3121473),(1007,4612235510913945813052),(1009,1715941830933577760),(1010,71335257271255916770336908),(1011,77380661380305079072645321),(1012,517282369436120764919480811982313367126046),(1013,1441222253663977501),(1014,999917878962200774),(1016,911201249501124242772062961712),(1018,999917878962200726),(1019,1876114),(1020,1441222257086529565),(1021,871548477969045276132096270368),(1023,3383679),(1024,106390194929471083827077149),(1026,1657386792662081609),(1027,572010484828954653),(1028,2892097),(1029,97021019827457707991564320),(1030,1715941830799261728),(1031,139103322169557),(1032,140754468642973),(1033,1013428677710069917),(1035,3911115109377417396240),(1036,34156250045221731679477790),(1037,115154907256800529341071422),(1039,309516445619203629735884464140),(1040,117108324352147),(1041,1441220606745362461),(1042,2629933),(1043,12544308435513730695188),(1044,120960977666261),(1045,140754468872365),(1048,106390194929469984315408413),(1049,2793757),(1050,15385147560759206051860),(1051,114852675801898520173576237),(1053,1148557009375518910),(1055,124809335472341),(1057,1139529467410686109),(1058,1153061707440644286),(1059,1148557008301646014),(1060,12550791341),(1061,162734700544005),(1062,959369535504433299),(1063,8523395679382683590806),(1064,8707908163813708046537),(1065,940942028977764203123557834812),(1066,12550660253),(1067,14020102025497213894707),(1068,2596457951152867254853227287904276),(1069,14093889002891697963059),(1070,94905362591999278646181930),(1072,13577312604388730871825),(1074,32040223973968167777640452),(1075,1085496718383685828),(1076,1013430327178879174),(1077,1085496718383702214),(1078,1053968221517553861),(1079,139102919499972),(1080,4648863265240255807504),(1081,37783433390988083753091120),(1082,129205368479788),(1083,1715941830933577776),(1085,986377389373350020),(1086,7708197100478817945883887130083388),(1087,2629913),(1088,119859250946199),(1089,1067474071724490909),(1090,7047493993659207139468),(1092,981896881705017388),(1094,120957017759757),(1095,162735304810544),(1099,1417362),(1101,106389641527147773028802592),(1102,4722834891318973693960),(1104,4722834890219462066184),(1106,108203546837467422882717769),(1107,114852675792889672457035836),(1109,21270183535851543029116124290437578800),(1110,108203214755541699262988323),(1111,2535603290470436162648534027829268),(1113,14757962764753532796958),(1114,103068637437684032528384032),(1115,14020102025498824900667),(1116,1013430876733251780),(1117,1013427027637207197),(1118,120960709206217),(1119,16980344941),(1120,38688873124867474540642312),(1121,96724986717272286907727880),(1122,1153061707440677054),(1123,94905288805022433112514586),(1124,1008927277105873092),(1125,38388006990260992337231932),(1128,131403183644834),(1129,1153061708514517214),(1130,911162558709718157058575507504),(1131,1032480683002335215376782622780),(1132,17114325136),(1133,103371385505016089722675282),(1134,131407546106060),(1135,12544308438262644121620),(1136,8523395679932775022793),(1137,77380661380310575825158317),(1138,115457138711705835902058558),(1139,9445818464105129156753),(1142,114852675801898521180471356),(1143,1153061708111863998),(1144,1144053408607207597),(1145,38387305910397901178519568),(1146,1148550411903049915),(1147,129205368479917),(1148,1148548761964437694),(1149,1153061707172241598),(1151,1085496718316462281),(1152,140203706269883),(1154,38387305919409498479771664),(1155,1720483),(1158,1837526928593756245),(1159,1720444884228038715),(1160,12544308441011288948765),(1161,9924726655810712150020),(1162,292182262275129503884385632276),(1163,129662016957052695708631072),(1164,508960089911664702),(1165,1080995318115123374),(1166,1720444883154165819),(1167,33853834064321745101848592),(1170,1441222258026045469),(1171,141304359002208),(1172,141304223744096),(1173,911162559226249510770317238320),(1174,32039855025575892959289360),(1176,8523413693780588806255),(1177,125355869618317),(1178,17047404663),(1180,1441214009675579437),(1181,732945135074549317535120228360),(1185,139103590645933),(1186,1441222253529751599),(1187,1441222253529751583),(1189,1441222258026045485),(1191,153937533632529),(1193,77380144799411771899715744),(1194,139104127590618),(1195,1153060609002873052),(1196,128654404575399),(1199,162734700625925),(1200,1022575349041176426090307477539),(1201,15168397527),(1202,13134604257418583777315),(1206,9482653343878499565664),(1207,175930450870289),(1209,1148547113099706558),(1210,15385052987366256058373),(1211,130857454854307),(1212,1085498367583789219),(1213,1441222258026053679),(1215,1153061708514549982),(1217,10330573032681321521172),(1218,162735170846767),(1219,990887036516016273),(1223,563012082607071291),(1225,61147084234342491280401618561539637278),(1226,1040450275608436883),(1229,1144037465084444819),(1230,20771662155537440301522509057554415676),(1231,13134644787616005505069),(1233,316950433490394291414176858157),(1234,3992279883542566323808570193092847555458965512),(1235,128453091209503357958488112),(1237,990889235539271825),(1238,316950433269051371977819160608),(1239,8707908163813036957892),(1240,72846340934460285912645768),(1241,1080995317913796775),(1242,12544321962256336855069),(1243,3166831054731319291781066349023288816226664452),(1244,3023169),(1245,11806492721256891645983),(1246,1139536614571811026),(1247,1337603178216423456),(1248,15168364757),(1249,196270409457712),(1250,15385107032211924467780),(1251,140754468872405),(1254,1008928926708973729),(1257,886400735498763035597200875593),(1258,1153060608667246805),(1260,139102919524565),(1261,15772475602),(1264,103367511432038939215175750),(1267,871548477452536443167740338208),(1268,127006345027734),(1269,1441222257891852333),(1271,38688873133881270865149960),(1274,114852675792886373922201660),(1275,103367511432038939215151135),(1277,32040113316027771239383056),(1278,1441222256012787729),(1279,8032775076166156840081529150119996),(1280,114852675792886372445421597),(1281,114852675792886372848328764),(1284,216059739389973),(1285,21270224100671354205007912149505785888),(1287,106390195055573523063545888),(1288,1585335794821480533),(1289,1724948482781331516),(1291,1441220606745346096),(1292,114852675792886373519163437),(1293,1148550412104376535),(1294,139104395829405),(1296,871548477969045275582340005917),(1297,14020102025498220863548),(1298,35893476559411813112462939351843356732),(1299,1261061226876895252),(1300,139104396091610),(1301,14362566807),(1302,153938138046484),(1304,316950433490322225022972166173),(1305,9408839381174296338594),(1306,14093889002893577347119),(1308,8191345281055680061597),(1309,128657693253789),(1310,1017933376916193426),(1311,140754603065531),(1314,122060220711059),(1315,114852565058374337016070204),(1316,140754468823213),(1317,1031443076219551945),(1318,8043699253277296402579),(1319,162735305056294),(1320,132507057733676),(1321,15938455309578213695556),(1322,1333121019938209800),(1323,1053961074356404381),(1324,3173047162755119988752),(1326,130307900031163),(1327,120409275457693),(1328,1261061227883446289),(1330,316950433490380758071950811148),(1331,8707786537483153784989),(1332,140754468741277),(1333,141295700803680),(1334,14020102025499026227260),(1335,17181941965),(1338,1035932379578122390),(1339,1441220606745346093),(1342,117112149655684),(1343,125908377297058),(1344,15369674963),(1345,1441222257892270109),(1347,114852675792884722238455837),(1348,114852675792884723245228092),(1349,125358017413317),(1350,1787976333079535634),(1351,121504357056540),(1352,1031445275444158665),(1353,13134604260167631282274),(1354,1603346895869878317),(1355,9335052420825262547101),(1356,140754468741164),(1358,1053963822531330235),(1359,1144037465151692947),(1360,6862909458232288362636),(1361,1441214009675579440),(1362,1148550412170936464),(1363,1153061708514386064),(1364,990910679573143685),(1365,1139539363686490316),(1366,633902378027427675967910707373),(1367,1148550411634614487),(1368,1148550412171428044),(1373,140200283259030),(1374,140204713058524),(1375,15436791927),(1376,1148549312122929356),(1377,16107184253),(1378,9445881512302231519422),(1381,77077802659537873295360158),(1382,1589841041232887840),(1383,71027970998599562123657232),(1384,1031444175731179717),(1386,972894631594893445),(1387,132507057823962),(1388,584378427566128470182600130700),(1389,1148548761561784510),(1390,106393626163482031922282528),(1392,990904628702060689),(1394,1044949476249747589),(1395,4686036010103099531324),(1400,14611262528635990933533),(1401,1153060605579976861),(1403,126456589410454),(1404,1144053408942784732),(1405,15302557813),(1408,10470006845),(1409,1603350193733673005),(1410,1333121019938185224),(1411,1876012),(1412,1876017),(1415,1044962120431427623),(1416,13422633063),(1419,4686036008453831901213),(1422,1441222253663723537),(1424,1196076),(1425,9798918205),(1428,63473233261631437804523814570516791312),(1431,111225898279991043458408493),(1433,125908578640073),(1436,139102986543277),(1437,139101979648157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462735,get4 s2462735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10740c4885b0435 0x1c1c152811f05ae 0xbc41e786dd0d82 0x19542a988ed1432) (w 0x1acc34d87ff0fb6 0x168c4a586af0d62 0x8bc3ef85f90e0a 0xda458385ad048e)) (q (w 0x43c4878f057a 0xa963d681470f0e 0xce43d685f90261 0x239420683488263) (w 0x36c1c381310afa 0xaf411782470002 0x1f6c35787ff054a 0x1e1c2fc894b0d62))) (q (q (w 0x82a06dc7ad028e 0xf2c4f780750c96 0x1e6c0998a2d13fe 0xf1c1b08387073e) (w 0x28642a988ed05e2 0x8bc12380290b5a 0x1ffc34d833906d2 0x195435887db0d5e)) (q (w 0x4c62fc894b0d66 0x27bc013813301bd 0xe6c409879a804f 0x3fc0c48027070e) (w 0x87442e83b50866 0x4c42be858511ca 0x1a6c3ff80db0ef2 0x17e40f5894b0d5e)))) (q (q (q (w 0x91c3c480290b5a 0x1eb40a38787045e 0xa9415e833906d2 0x2952000c001160e) (w 0x2472013c1eb137e 0x8ac01340db9426 0x37e2fd876e804f 0xac0bc83d50f51)) (q (w 0x1cb207fc0010f1e 0x2a2a098c8a50a6e 0x16740a3c3650cb2 0x7d409887a7095e) (w 0x1ea426d85f309ee 0xf542e885d303c2 0x1e2426582a90f2a 0x24d407f83f90f42))) (q (q (w 0x602098c0010baa 0x1ffc33c85dd161e 0x1e020c0c6af0d66 0x60436c8271040a) (w 0x17ec0fa80df0f4e 0xaa43ca87a909b6 0x1e843c484cb0052 0x91c2ea893501fe)) (q (w 0xf5409887870b72 0x19fc0b040df8002 0x4cc3c489e70e3e 0xf1c48b41318bfa) (w 0x28a40bf85d30cfa 0x28ac107816713b2 0x17f40148241044e 0xe4c20981310f52))))) (q (q (q (q (w 0x409987950f12 0x7860f5889c8303 0x15d447b825503f1 0xe3c1e18531060e) (w 0xe4c3d384d9053e 0x1e843c484cb0052 0x148c3e385450826 0x6040f0878101e6)) (q (w 0x1e8426580290b7a 0x4c43d485fd0756 0x175449a80ff0826 0x4cc3ca87890726) (w 0x4c606f879b0002 0x201c0138a8f0e8d 0x16f40988787048e 0x1e2401487a10f2a))) (q (q (w 0x175449a80ff068e 0x37c3cd81330002 0x250c0ec85d281bf 0x1ea4015878f07f2) (w 0x3fe00080df07aa 0x1e0411b81eb04e5 0x1c7c35c824111ee 0x4cc20985fd0876)) (q (w 0x4c42438b068263 0x2a3c21d871f0d72 0x1e3c57c83c70f8e 0xc09985fd0826) (w 0x42de80ff0f36 0x1e541c985d5126a 0x58207fc0df0f12 0x7c413586b30cf2)))) (q (q (q (w 0x1e1c12387890456 0xf543d485fb01fe 0x60606f8b070002 0x201c0ecca8f15f1) (w 0x16f40c0879b0006 0x175449a87950002 0xe07f878701be 0x1e3a06dc24701b5)) (q (w 0xa401340df901e 0x1ea401580de804f 0x37e001800107aa 0x192410d82010c31) (w 0x3fe52c80970312 0x60c0c0c1eb0f01 0x294c33f8a9f112e 0x62601484cb04f2))) (q (q (w 0x624102c2290f41 0x5e42c485a70f4e 0x1e242ea878f075a 0x18420c4c0df0006) (w 0x89c57985e302b2 0x9043c38779151e 0x11140f0822b046e 0xaac4cd41e18b7a)) (q (w 0x173c08886110a8a 0x1f1c203851b033a 0x93a105c8f107e2 0x2cc52c821d0b1a) (w 0x227404081c103e6 0x289c041889702fe 0x1a6c3ff86550cf2 0x27bc35786b3011a)))))) (q (q (q (q (q (w 0xe6c1b4822d124a 0x1e1c2dc82470672 0x132c0f087810416 0x17f43c48029068e) (w 0x37c0c4879b0266 0x5fe2ea80010006 0x1e040bf8a8f11e1 0x17543d084cb03c2)) (q (w 0x17f409980010b7a 0x1e2401480df0f36 0x5fe0018189068e 0xce457c87010f8d) (w 0xd1c2de81d88383 0x6240e0817e83b3 0x37c00180010baa 0xe14184828003))) (q (q (w 0x2b7206fc5ad114d 0x14dc20b417f881a 0x70614382de8313 0x78655188250361) (w 0xdd404680a51185 0x19fc4b782730546 0x1d743b486f50d72 0x102c0f58141106e)) (q (w 0x9243c384e31462 0xabc12082470496 0xe342d685f90002 0x175449a87950662) (w 0x1e04258840a8417 0x1eac3f442298ef2 0x1b6a125c5ad0bf2 0x23943d58a230832)))) (q (q (q (w 0x1f6c4ba820314a6 0x1abc35886b90ffe 0xcc41c685a30b5a 0x2822127c45f097e) (w 0x168c42c874f0402 0x288c29e881a84ab 0x9541e783e10dba 0x25ec4a386250c72)) (q (w 0xabc22f824f12de 0xe342d685f90002 0x175449a87950662 0x18741408826849f) (w 0x34404880a10402 0x1bd43ff86ed06ea 0x2861c6875d0ec6 0x2843d58a230fd1))) (q (q (w 0x188415187110e7e 0x25ec13689470c4a 0x17e400082af12de 0x1e542d1802b0b5a) (w 0x2612050c5d5126a 0x106403c86d508f6 0x17743d585531446 0x1ffc3ed867911ca)) (q (w 0x28435786b10d66 0xac2d685f9049e 0x24d414287950b46 0x8a43c3822f0baa) (w 0x82c21b8285036e 0xa2c00c40798f5a 0x12cc16482cf001a 0x66153899509a6))))) (q (q (q (q (w 0xa840558177093d 0x2bc407086c30146 0x18b4334896f04e6 0x1d743b487d70d72) (w 0x4941ca808907ca 0xabc25f81410816 0x138c2d685f90002 0x643d3845f0b4e)) (q (w 0x90412382490f0e 0xac3d483270f42 0x41d183690f1e 0x6541da821e8143) (w 0x239429e816b083a 0x1f5c3ff8641093e 0x169c2d685f90d36 0x1b141508711045e))) (q (q (w 0x34600082af0c4a 0x3443ae8a230495 0x25bc4bd826b128e 0x8bc25f845f0bf2) (w 0x187415088ac81a3 0x288c1e786d70d86 0x80c2d287ab11da 0x1ac43eb87230fb6)) (q (w 0x1e1c11780d10d5e 0xabc0db84bf0452 0x168c2d685f90002 0x169c142845f086e) (w 0xc9c3d080190f4e 0xda43c7802b0f52 0x1e405080010746 0x1e63c787a10f5a)))) (q (q (q (w 0x1e1c341827b0ebd 0x16b42fc82470bae 0xf5c1cb81330b46 0x5e42ea89350f36) (w 0x2b9c58b827a8143 0x3462ea89350b46 0x3443c3822f15cd 0x1e43cd81790142)) (q (w 0x9ca03cc78f0f5a 0xe543b486b91612 0x185c2e08779024a 0x90412387870143) (w 0x1fda068c5ad0bf2 0x23b41e380f1018a 0x1edc4f586b10fb6 0x17e4050822904a6))) (q (q (w 0x1de430b85a30b5a 0x1e9a050c0d1050a 0x1a144a784df026a 0x401587a909aa) (w 0x19543e186b903d6 0x23b41f08a190d66 0x168c30b86b10fb6 0x24d44728795071a)) (q (w 0x27ac35787ff0baa 0x231c31141358bf2 0x4d4042808b0176 0x1e5449a88e50836) (w 0x1ffc34d82850baa 0x154c18886610d5e 0x1ac43ed88ed079e 0x17e42d1861713d6))))))) (q (q (q (q (q (q (w 0x10342d388e48177 0x1fdc4ca805d0f4e 0x1abc3ff80bb0746 0x34400085f913d6) (w 0x1e3c58380a10f0e 0x5e2050c7ad00f2 0x185c050879b15ce 0x1e63d6878f00f2)) (q (w 0x4943bc83fb01ed 0x2994139802f0232 0x1e42d6823903d6 0x8e441b87690d72) (w 0x225a050c7ad0bf2 0x3461b080bb867a 0x91c3c388f7066a 0x4d600083a50482))) (q (q (w 0x1f6c47683c701a1 0x5bc066826d0d62 0x168400083a50bf2 0x2843c081350f5a) (w 0x21dc06f40cd80f2 0x238206fc5f903ea 0x10343d3816f86f6 0x17842d385a9126a)) (q (w 0xa0cac5d50bba 0xabc22f84bf12be 0x1c8c03c83470002 0x1b5c35f86b30cf2) (w 0x23b41f38a231402 0x8bc49286b10fb6 0x6de3d685f90b42 0x3405b8201001d)))) (q (q (q (w 0xd8410f821b067a 0x1e9c36a89790396 0x3e36b85310f52 0x7cc479839d010d) (w 0x28d40db88e50006 0x3c2d3845f097e 0xf9c36b86bf0d96 0x23b45008a23078e)) (q (w 0x1c8c3ed8655032a 0x1ac4359869b0ffe 0xabc09289250d5e 0x10dc1a385ad0bf2) (w 0x37c2d08001074a 0x4d40668787045e 0x1eb403c80a10f02 0x1de405d88128007))) (q (q (w 0x1e400083a50006 0xe3d080a10f02 0x14242e383c71521 0x1e41d28b32801f) (w 0xde2001c0030002 0xc3cd87ad0b5a 0xf1c11f87868143 0x16b42fc875f01b6)) (q (w 0xe2c3bc84130266 0x2ee001879b0f5a 0x2ec11781bd0f0d 0x1de40508781112e) (w 0x41d087950716 0xc3cd87ad0b42 0xe2a05dc079070e 0xbd43d340cd8722))))) (q (q (q (q (w 0x1ea40b980d101bf 0x3343ca837b06fa 0x1e1c021877907be 0x17e40008241048e) (w 0x1684001879b068e 0x1e0405d80790f5a 0x2a7c3ca40d18142 0x1abc3ff88970f3e)) (q (w 0x1e6c2ea80d108ce 0x1e0405d87ad0006 0x213444b40d18142 0x1e1c3bc80430412) (w 0x1e04068822f0476 0x2ec03c87ad0142 0x1ab416f40438f42 0x58c410846d063e))) (q (q (w 0x1fdc0ad84930ae6 0x13dc28487a909aa 0x1f6c1b985c7011a 0x1c4c38a85310dea) (w 0x3343e2844b0b06 0x4cc30785f907be 0x10c14687ad0c2e 0x104c2ea8935070e)) (q (w 0x1e400083a10f2a 0x1e0409080030f36 0x904123878702be 0x24d420988cb0086) (w 0x42ea83a10f2a 0x1eb430b80030f36 0x26ba050c0790086 0x1de41ef85c709ee)))) (q (q (q (w 0x3c3d484d50b82 0x7ac50b86b10fb6 0x91c3c3815f0f02 0xc3cd85f90482) (w 0x28414687ad0c2e 0x3e00080790086 0x1ffc3cf837b06c5 0x28400784670d5e)) (q (w 0x185c001879b068e 0x4021828d0f5a 0x2243c8400380f2 0x1de43da8158801f) (w 0x175c3d388ff001e 0xe9c2f1858b0b4e 0xf54113879b02f2 0x175412082470f0e))) (q (q (w 0x1e3c01587a90002 0x5e2021c003070e 0x1f0c1ea879b136a 0xc092826d0d62) (w 0x3203cc02b0f52 0x1ed44cd80a18656 0xa9c47f84b30177 0xe9c2d387a709a6)) (q (w 0x1e43bc83d502f2 0xc00085d50086 0x2bec3c7802b0f52 0x1e652288968087) (w 0x8dc0078781081a 0x1de2066c3d50f36 0x23fc25980cd0176 0x169c3d384d3054e)))))) (q (q (q (q (q (w 0xf540bc83a70b16 0xc00085d50086 0x1e3c57d802b0f52 0xf240014043870e) (w 0x17cc3c7802b0f52 0x10e02185fd0f36 0xac3d483d50005 0x24d400c87a68177)) (q (w 0x1e3a00cc5d50b4e 0x22d41a940bb8176 0xe5c1ec858b0032 0x2ec3cd81790bfa) (w 0x1ea400081250112 0x10c57d878f0056 0x12cc3da80a08033 0x134c4ca82a711fe))) (q (q (w 0x5e42d389350f4e 0x175400c877907aa 0xac3d480030002 0x291200cc0430f1e) (w 0x1e9c20687f7054e 0x162c2d38935001e 0x5e42fe83970afa 0x642ea80bb0f36)) (q (w 0xc4a007c0010f1e 0xa9c4cd40438802 0x169c49a87a70fee 0x3c3bc804302f2) (w 0x1ea400c80030baa 0x3e000878f0056 0x1ac40c2868b0361 0x7c428287f9044a)))) (q (q (q (w 0x4d43c38781046e 0x17ec0078241048e 0x2284171864c8033 0x1a4c25c856503a6) (w 0x1414092826d0d6a 0x10e0b787948057 0xac4bb8aa90019 0x167c021833d0836)) (q (w 0x1e9c298840d107e 0x93448781950bbe 0xfe421b83470b72 0x4001800f074a) (w 0x6413886af0ffe 0xae11b81250bf6 0x6141af833b0e2d 0x35c0e981b104ea))) (q (q (w 0x1e8428282370356 0x20fc1bd859e8087 0x10c3c3802b0b52 0x3c1d283f9068e) (w 0x1ac434580010006 0x17ec3d0801904e2 0x20a416f4019824a 0x1e042e9851b0a56)) (q (w 0x3c1d283f90032 0x660fa80010006 0xe9400c81f70f51 0x66001800f0002) (w 0x18541c0809503fd 0xd4482820d1652 0x15740c481cb028a 0x2a540be895f1256))))) (q (q (q (q (w 0x1f3c0f081b50902 0x1a2c39186790d26 0x1acc35a84c90ffe 0x141449c86af0d62) (w 0xd1c00082af046e 0x17540fa85fd001e 0x1f1a015c79b0f52 0xac3c085d11492)) (q (w 0xc00785d50c22 0x6c427285da8057 0x174c36084f70b6a 0x10ec18d83c70dc2) (w 0xc421f8a2105ca 0x1ffc332868b0e36 0x9cc35786b10d6e 0x104c403878703d6))) (q (q (w 0xe1c1d08795126a 0x3c00082af0baa 0x15542fe81250006 0x2b540064031846e) (w 0x174c4148a288087 0x2861c887fa812b 0x10a05dc28f0019 0xdec2cf8475153e)) (q (w 0xf1c3e380a10f2a 0x9cc35b871b012a 0x175411b803103d6 0xc00783470002) (w 0xac3cd85fd024a 0xdcc176892c8063 0x2c744c2847f0906 0x15fc2c885b70bc2)))) (q (q (q (w 0x19fc391845f097e 0x282c37a87ff0d72 0x1c4c38f87150f4e 0x28426e85450262) (w 0x1e1c07983c70f8e 0x1e5449a8413100e 0x42ea83870742 0x17f4092800f0b7a)) (q (w 0x10e00187810aaa 0x282c38a857f1389 0x9d41c884130142 0xcf402e83630f2a) (w 0x9042d3845f097e 0x67447b87a70222 0x1e6c2ea8545022e 0x36c31540958f02))) (q (q (w 0x1f1c04a8787045a 0x10c47883c707e2 0x175401580310f02 0x49406b8003001e) (w 0x1e8400c879b0bfa 0x1e9c16089768033 0x1c9427487450312 0x120429687810296)) (q (w 0xa3c44b800d0992 0x17cc27b8275050e 0x1ea445d883f067a 0xf5440985d10ba6) (w 0x6454787790f42 0x3c1d285bd068e 0x10d2015c0010006 0xcec4ec8a390742)))))))) (q (q (q (q (q (q (q (w 0x21542e986111452 0xe8442140319022 0x1e1c11580db0f2a 0x2a3c00085d50062) (w 0xc2de800f068e 0x643bc802b0f36 0x64547802b0e8e 0x3c1a385bd0baa)) (q (w 0xfe445c40198006 0x175457c402b851a 0xc00780190056 0xdec38040318002) (w 0xc41e387c70142 0x7ac13986b70e36 0xd1c2ea81d9046e 0xac3cd85fd0266))) (q (q (w 0x4001800f0032 0xc4a000c019160e 0x7e40dd400387da 0x662d88382801f) (w 0x62015c3e11511 0x182c42240198b46 0x1e0c3be877f0ef6 0x25b442287988063)) (q (w 0xc40af87930f46 0x60c15983168063 0x2784032861f13ea 0xf5c1f0803b083e) (w 0x10e36680190b46 0x235c2d782ed0c3d 0x642d185c50b8e 0xd343c040958fb6)))) (q (q (q (w 0x156418b84cb0143 0xec53680650306 0x2541eb83e10086 0x18c436686cf012e) (w 0x1a8c35386a90c96 0x84446082510d4a 0x7cc012808b010a 0x1f6c35786f50d6a)) (q (w 0x25bc35986790d62 0x142c018403b8002 0x1b0435140318056 0x171c2d7803104a2) (w 0xe5c1c6834b0b8a 0x1ac43ed80190076 0x168c120800112de 0x410888710422))) (q (q (w 0xee205879a8063 0x6442b81490f79 0x6140bb82ed0087 0x16bc46b8225015e) (w 0x1c4c2d1875f0b1e 0xf5c2e3871f0c5a 0xe5c50787150fb6 0x283c38f86b904e6)) (q (w 0xc408081050076 0xc612080850116 0x1964a7887f12dd 0x12e02582eb102d) (w 0xc4108806510e1 0xe5c01d40658002 0x283a032c24100ca 0xec045c8350e2a))))) (q (q (q (q (w 0x9040188065020a 0x163c2d780428063 0x17143b685c705ce 0xe5c1eb844100c2) (w 0x1f6c3e185a30076 0x1acc35b86550e36 0x72413986af0d62 0x90401881cd0386)) (q (w 0x38405982268063 0xd5a032c3e50cca 0x1ec376804305da 0x199c0bb8023030a) (w 0x38405582250cc6 0x7cc43880fd0202 0x171c2c785910b5e 0xf942d1839510ae))) (q (q (w 0x19435882730ca6 0x90401880890422 0x16443840438002 0x19a407080e501fa) (w 0x1ac413980430ed2 0x224120800100ca 0x10e108803107ca 0x9ca02cc08900c9)) (q (w 0x16435880430386 0x7ac018c2410062 0x25408288b28087 0x1661cb83d7141e) (w 0x18d40308037035d 0x256422879480f7 0x1e6c3d780ab94d6 0x402c82410002)))) (q (q (q (w 0x1f6c00c86b70e36 0x16602182730d62 0x94203dc07b0db9 0x1ec3558049008e) (w 0x90411281850dba 0x14444d640478422 0x11a03dc5a307c2 0x1acc32a868b0002)) (q (w 0x1ac43ed8a190032 0x10c03d85a304e6 0x11e02c838d0062 0x1663cd88f90f29) (w 0x904066c2b50449 0x9cc358868b01a3 0xc402180470a12 0xd5c1cc8864808f))) (q (q (w 0xe540198591038a 0x1f0c3ed80e50032 0x1ac428684ff0cca 0x10c139807b135a) (w 0xf9404480310b46 0x74432e4031808e 0x1a440d840338092 0x133401940438ed2)) (q (w 0x6c434587430aba 0x286401586c10dc2 0x2ac28480430032 0x168c120879b0f5e) (w 0x84443881c903a2 0xdcc052817a8057 0x1a3420f86f50cf2 0x1b0406887070d12)))))) (q (q (q (q (q (w 0x286453685c707c2 0xcc42d180430032 0x21c40e481cd071a 0x17043d040198422) (w 0x90400c850d0ef2 0x47c09280010056 0xc41328133025e 0x4cc09282410076)) (q (w 0x8e43c040198062 0x1c0c44b402b8032 0x8ec3bc82410056 0xffc57040198032) (w 0xb7c3db80530057 0xce0cf81a30063 0x1e6c01988d10bd5 0x89c060822514be))) (q (q (w 0xcc0d5803a8067 0x237a019c24101ae 0xf9405580e11066 0x168c3bc879b0112) (w 0x401982270166 0x180430185f30482 0x43d7826704c6 0x151c01840198032)) (q (w 0x8143d340318a9a 0xce2ae84c30992 0xee1b480590a62 0x6340c58a090095) (w 0xb5c0d885b30b46 0x1bb43b48691025e 0x16cc11785c30ec6 0x1a4c01940438b46)))) (q (q (q (w 0x14240f885c30eca 0xda402c80ab0a62 0xc12019c781086e 0x5043d0851f0512) (w 0xffc01f845b0752 0x1edc16f80530642 0x15342a384290f4e 0x17b42f588c50a92)) (q (w 0x11e21b8a6b0f52 0x7c42e180431019 0xcc41c680470a12 0xd1c3c080330f2a) (w 0x16cc11785a30002 0x231421480308067 0x29ac3d485ed0bd6 0x13241a64031886e))) (q (q (w 0x15542de85be8087 0x22ac05386fe808f 0x1ae413987630dda 0x7d42d185c30ed2) (w 0xcc01880470086 0x16cc1178001086e 0x26402940338f0e 0x10401e820f001a)) (q (w 0x18740a187e502ea 0x18453b86210f02 0x15242a6854713fa 0x184c3b685690ae2) (w 0x17c435c862d0dda 0x10343b487630bda 0xe5c1eb875f0b8a 0x16f4019879b0266))))) (q (q (q (q (w 0x1e1c2d9822f0b46 0x10dc3fc80aa8067 0x108402d870e8083 0x1e6c1cb808b0882) (w 0x38446f80b90082 0x19a4376871b01ca 0x1da43b187670d72 0x494044878d07ca)) (q (w 0x168c00080330ef2 0x90c1208787045e 0x6600c8787048a 0x1edc1ff803f01dd) (w 0x23451586eb0ef2 0x54c51e403380a6 0xcc10781750016 0x15242a6854705be))) (q (q (w 0x17ac198838d0852 0x211446280ab0bda 0x41a3879b0f52 0x642f986030c02) (w 0x6600087af0482 0x17b42f584291549 0x14943c040338c16 0x78c0f58577007f)) (q (w 0x14940fc8a668083 0x1260fc8576808f 0x12e16f82e1102d 0xa8a02cc0f91305) (w 0x278402982b100aa 0x2a7202dc40d0852 0x17ac2e88a6f0a8e 0x643d6407b8c0e)))) (q (q (q (w 0x1e1c120807b0117 0x2661ec80e080f7 0x2aaa03dc07b0f51 0x173c2e8822509da) (w 0x2963cb860914de 0x29442286090f59 0x1e82053c0190482 0x1fdc3c081e10a0a)) (q (w 0x8940c28703112e 0x262055c1f50482 0x199405587790112 0x2cc0fa8aa30d62) (w 0x1e6c055c241044e 0x344099879a81a3 0x2a8203dc07b014e 0x1ec3c340a7827e))) (q (q (w 0x3462158a9680f7 0x1e2a06dc8470f35 0x3be3d680db014a 0x3ce2158a290b9d) (w 0x3e63d486070bda 0x17b4206830d0875 0x446264817c81fb 0x6cc16f846d0251)) (q (w 0x45c08887a0822f 0xcfc42789b2822f 0x45c16e842b15b6 0x45e2aa820f02ce) (w 0x18743c0818b035d 0x21405e8621112e 0x26c05688c114c2 0x1a2c06b8117011a))))))) (q (q (q (q (q (q (w 0x1c6c18586790d62 0x4cc03086050d6e 0x1acc32a875b0f12 0x211c3cd81f51546) (w 0x38409180a2810b 0x1de404483d90bea 0x1acc3328655010a 0x1e6c55181330d62)) (q (w 0x21642380f903ea 0x2af42f588fb1561 0x21207cc607143a 0x1ec12082450486) (w 0x1824534407b8116 0x1ee03d8794810b 0x1eb406dc0db0f29 0x64120807b072e))) (q (q (w 0x45e0058a3c80f7 0x47e09280891229 0x54c2cf83bf0689 0x4860ee81750016) (w 0x1ea4303883b0bda 0x103408f4129841e 0x3e42f68abf0ef2 0xcc41b486071076)) (q (w 0x4a404687a9071a 0x47e1b48241068e 0x30421888971465 0x894113870314be) (w 0x4a6112859f02aa 0x17442e784e90f69 0x29bc46e85ce825f 0x45e08b81748263)))) (q (q (q (w 0x17ac09ac8c50261 0x2a8c40480fc8283 0x4bc3bc81250c0a 0x4d43cd41538bd6) (w 0x7d41c685eb02a6 0x23a09ac11f0482 0x10ec0868855078e 0x2aa0a9c40d0862)) (q (w 0x2bec34f40ab8266 0x6cc25387810f42 0x155416f85511676 0x153c08b415983be) (w 0x17c40ef815909de 0x1adc38d879b02a6 0x4fc03380f4822f 0x139a0a9c3c1085a))) (q (q (w 0x1f342dd84690326 0x14c42b083150d0e 0x23c27b81530be2 0x45c1d783f50ba6) (w 0xda43cd813303ea 0x83c35a86930d72 0x522047c787011a 0x8c410b82190b02)) (q (w 0x2644888123136e 0x23c3bc808907b2 0x18405587870486 0x234080820f02ce) (w 0x199435783310032 0x1acc32a86b10f86 0x2a8c35b871b0616 0x17cc099838d03ea))))) (q (q (q (q (w 0x47c09a86090f36 0x10ea047c3470482 0x4061e387b5159e 0xd3457d84c912c9) (w 0x13dc0da87811286 0x18e450481010ba6 0x1e1c1218245017a 0x23043bc80ab14c2)) (q (w 0xc2c04785f5015a 0x1a2c39186550e36 0x2a8c35886b30d6e 0x17cc304879b0266) (w 0xd1c08f81f5026a 0x2cec16f408f871a 0x76c2cf8155034e 0x89452f807f09e2))) (q (q (w 0x23ec09840ab844e 0x83a05ec5eb0ba2 0x22a08bc5ed0242 0x167a03dc07b011e) (w 0x8b43c2408f88ee 0x211c53480a50eee 0x37422040a58c12 0x174a06ec31510c2)) (q (w 0x6843da82df1106 0x1e8208fc13f00a6 0x269a090c4c90fee 0x10ec0388719060e) (w 0x29742e983c701ce 0x69c00d80170a0a 0xd643c081fd0f42 0x41444b87f7029a)))) (q (q (q (w 0x4840278225044e 0x90438180f90f52 0x19e43a28416802f 0x1fdc3c0817d0f42) (w 0x21c40e881cd112e 0x47c02a8121002e 0x1c0c11280f90f52 0x1e6c42a824114be)) (q (w 0x294130825f04c6 0x1ec000808b0032 0x2ac56540178482 0x5c1cb80ee8157) (w 0x1e1c1208019068e 0x174c38d817e802f 0x13bc275867d0be2 0x31c0b382df02fa))) (q (q (w 0x26c2cf8081041e 0x2cec02188970682 0x1e6c3d48781072e 0x90407c80ef8f2a) (w 0x97c13180170456 0x1ec04580a504c2 0x1d4200bc2410032 0x1e207cc123062a)) (q (w 0x10342f88551054e 0x7a43d040799002 0x18b433f815f00b2 0x1e2407c80790e3e) (w 0x1e043a988f71092 0x8dc04483d90f0e 0x1de43d48397045a 0x984131879b0f2a)))))) (q (q (q (q (q (w 0x2f43038019014a 0x1ec04582410002 0xfd45144017802e 0x6630385d10b9e) (w 0xd1c113807f0251 0x22c042801706d2 0xc5422040a58482 0x3d205ec3c70202)) (q (w 0x3e644b81b9018e 0x4062e9851b05be 0x2cec1c6830b017a 0x140c4fd83b6823f) (w 0xcc41a7834d04fa 0x57c57d4121871a 0xd1c26e890d0242 0x3e42e941218086))) (q (q (w 0x189409082df0f6a 0x1c8c49d80250c72 0x1c54316867f0f86 0x10c08f87130e3e) (w 0x90c12287811676 0x1e1c10982150456 0x1e6c00c87a9014a 0xe34130825f04c6)) (q (w 0x1ec0428241002e 0x297c05540a58116 0x2a62055c2270182 0x1de43cd82370c12) (w 0x17c420687908183 0x2bdc23584ab15f6 0x28ac03f8abb0b3e 0x8b40448787044e)))) (q (q (q (w 0xcc41b483470ef2 0x90405280c1071a 0x22c00b807b04c6 0x1ee1cb80da802f) (w 0x22e1fe852b0b99 0x38407280570145 0x49431686690bea 0x43d740578112)) (q (w 0x2c200bc0170147 0x15e044862d00ae 0x296092808901c1 0x17d206dc32f0de1) (w 0x20d43cd40f98caa 0xffc22b411f8f5a 0x4862f4854705be 0x1e92091c3970f35))) (q (q (w 0x1152094c509160e 0x17b209ac9530752 0xfbc090414984ae 0x170a090c7b70fb2) (w 0x1ac43ed81538252 0x4843d481f504d6 0x1e1c12d88d90b66 0x109c3bc8149012a)) (q (w 0x4a401d41498f2a 0x16cc0a9403b84ae 0x1f6c349803b0f0e 0x7d413586b10d6a) (w 0x10dc0a48a6b0c16 0x1e542d180170002 0x53446889008077 0x2844381840d112e))))) (q (q (q (q (w 0x1e1c38d86fb04ae 0x1f7c13685b30d6e 0x4a600b879b0266 0x2bdc2cf847112b1) (w 0x89c515807f041e 0x1fe37d8257099e 0x2820a4c5550061 0x1f6c2e188a70a12)) (q (w 0x1ea40fa826b0d62 0x1e02050c5a3002e 0x27ac0f18041155a 0x26ac2bb404184d6) (w 0x170c2e284f7078e 0x179c02086b10fb6 0x1edc090832d084a 0x168c0a4825b11b2))) (q (q (w 0x28430587870b66 0xda403f87870b66 0x41a381290076 0x211201dc779002e) (w 0x48446c40418be6 0x1e54213804104b6 0x180c3cd85f30ef2 0xc2020c6010f52)) (q (w 0x144c0b240318002 0x1c00581a509ea 0x592050c59f068a 0x15dc0348885000e) (w 0x28423684eb08ea 0x7e447140698ef2 0x179c01582df00d2 0x1edc090832d084a)))) (q (q (q (w 0xc412e825b11b2 0x1ea4020836900fe 0x17cc30186010f36 0x1eb41a387790076) (w 0xc63f185c28057 0x13d41a2800b0349 0xee289846d0b3e 0xca034c4c30e75)) (q (w 0x182c3f3403391b2 0x28609c88d880ff 0x45e2f688db022d 0xac3048a690ef1) (w 0x181440589388243 0x1e6c3d487810266 0x146c2f4840d0246 0xfd416f81310a2a))) (q (q (w 0x17442e78a6f078e 0x14cc36981b48253 0x52626185650aba 0x54e2cf83430fed) (w 0xebc0a487a708d6 0x17cc2e988bf12aa 0x52630387a90f36 0x1b4c3de8187035d)) (q (w 0xd043ca80bd081e 0x11b42cf87f700e6 0x1ed4220843b09ba 0xc2c0308149078e) (w 0x1ea42f981230f36 0xda0a4cb070c0e 0x6d44b289850c66 0x14140348111082e))))))))) (q (q (q (q (q (q (q (w 0x2cec08041558992 0x1ef41d9821e8203 0x2cc0b6816b000a 0x26c4ed80810f4e) (w 0x1ef20acc4dd0682 0x2f4207816982d2 0x29343c381590f2a 0x1db426e889702fa)) (q (w 0xf1c1fa87b50876 0x5543c08b3b0202 0x2bec3d084c901ba 0x1c6c030830b0292) (w 0x1c8c32a86790d26 0x1adc34d868b0f86 0x1abc35886b30d6a 0x1ea409981f504da))) (q (q (w 0x17cc30381230f36 0x48400b83470252 0x9b2015c7790056 0x2423e40dd8a4e) (w 0xdfa090c48b0536 0x148423c409d813a 0x15c0f282688253 0x1e041a886f30d72)) (q (w 0x5c18287e504ea 0x26720a4c089024a 0x147c3d08279097a 0x754033814909ee) (w 0xf9403f87d90f12 0x96c213897f06d2 0x2a9c1968aaf0f4e 0x211412b87870b66)))) (q (q (q (w 0x1f940c041498f5a 0x2a340c8415583c6 0x5661a9876d0666 0x86c08d85f50f86) (w 0x1acc34d86650caa 0x22400b86af0d62 0x5be2d983e50b46 0x5ce1c282c30555)) (q (w 0xc040b7815504d1 0x49400b814905fe 0x109c4bf83690056 0x1e1c553805504b6) (w 0xb843d6884504ae 0x79400887ca8293 0x15c13480b101ca 0x1bcc35c862d0cd2))) (q (q (w 0x5242cc820106a6 0x224092801705c2 0xac3d683e50b46 0x1e1c553805506d2) (w 0x33a0a4c84504ae 0x1fc1e282ab148a 0x1fe19f8aaf084e 0x39404680f90ccd)) (q (w 0x5542bd802f02e6 0xf94044812503c6 0x39417985c881f3 0x1ac40b786650fb6) (w 0xf942d18089024a 0x3e43d6416f8b66 0x15c0df821a81f3 0x17243ae87690d36))))) (q (q (q (q (w 0x5bc13480f909ee 0xf942d18125002e 0x1e1c2d9805506d2 0x2741c240578f5a) (w 0x15c2cc86eb011a 0xac0a482df067e 0x2abc213897f0f5a 0xcb4422825704b6)) (q (w 0x13f40254057954e 0x2942e481e70172 0x19a43ed82690236 0x2a439a872f0d72) (w 0xb2c26a829d0f42 0x5c16c82f90af2 0xf942d18089024a 0x13543e9409d8b66))) (q (q (w 0x4844d840a98af6 0xb7c4b180a90ace 0x1e240ea806b013a 0xe1c1cc845908a2) (w 0x154196878700ae 0x2a9c12b85310f4e 0xd1c4228a1b155e 0x109c4bf87ad0056)) (q (w 0x2e40e3804a813b 0x127408d85c909c2 0x19943ed821b043a 0x1abc358869b0fae) (w 0x12e414e815504d2 0xbfc17c85790596 0x224092801705b2 0x1e9c3d683e50b46)))) (q (q (q (w 0x8241bf404b8f0e 0x19c02582df067e 0x11443c481d500d6 0xcb41c3839908b2) (w 0x96c12b853100aa 0x286c5578aa700ae 0x109c4bf802b108a 0x2742c485870b1a)) (q (w 0xd1c12b81168097 0x1ba437a8331071a 0x2242d1879511be 0x2afc01587ad07ca) (w 0x1f2a02bc7a90096 0x11940d687390402 0x1e1c2d980b9115e 0x24437482e100ae))) (q (q (w 0x17c05283310dd6 0x4400b86b904d2 0x3941c6862d0162 0x1e5446f86f30cd2) (w 0x1eb41f280890b46 0x12c55f802b024a 0x2b1202bc7a70f52 0x258204ec8f504ae)) (q (w 0x6b417987cb08ca 0x1e1c2d980b9115e 0x2afc3d38057013a 0xcc437580910dd2) (w 0x1ae4134805f014a 0x18b40588011002e 0x1bcc33480e5071a 0x1ea4025879511be)))))) (q (q (q (q (q (w 0x1eb41f280890b46 0x22ba02bc02b024a 0xcb42d9857709ee 0x17ac12b88d90f0e) (w 0xe3419880570a92 0x1bcc35c826903c6 0x1ea4025879511be 0x1eb41f280890b46)) (q (w 0x12e00b802b024a 0x97425183ed00fd 0x274213884712fe 0x1f2417440578252) (w 0xb3413a88270dde 0x15ac03584510752 0x17a446c84f70ace 0x173409a8afb0f42))) (q (q (w 0xfb40018425118a 0xab43d38795068e 0x2bec46f400380ae 0x9a435887c30076) (w 0xf1c2bb81e303f2 0x151c027804d065a 0x28a425180330b9a 0x2240928017068e)) (q (w 0x15c3ca8129013a 0xa01dc02b01ae 0x12c01d842511a6 0xac04480d70f52) (w 0x291425489628007 0xee19f83c5019e 0x1e1c46f82570129 0x37435885b30f86)))) (q (q (q (w 0x168c1f2860104da 0x22409280170f5a 0x9a406d859e8097 0x4c202bc78103e2) (w 0x96c02fc55105ba 0x155421388470bd2 0x1fe01580030096 0xac00181410095)) (q (w 0x1ac43918068812b 0x1e843c081f104d2 0x49400b82fd0116 0x1e9c01580030096) (w 0x1b84349855e80d3 0x205c36086b50a72 0x7c41e883e304d2 0x12ec15b878100ae))) (q (q (w 0x1e8426e851b09d6 0x255416f809315f6 0xd1c2068425122a 0xac0448125002e) (w 0x236402a8331086e 0x246c2f4405789ee 0x15542e6806900ae 0x1e9c01580030096)) (q (w 0x96c03f8abf0f2a 0x63c40b4057812a 0x161417787bd0436 0xd4405b80b9002a) (w 0x29407288df038a 0x1a6c33287c30236 0x7d413486af0d62 0xff41f682df09ba))))) (q (q (q (q (w 0x1e1c02a8057078e 0x1e5404a825711b2 0x224092801700fe 0x15e01580030096) (w 0x96c213805f0bd1 0x15c1c6807b0f2a 0xac001804b0aaa 0x131c13c835480af)) (q (w 0xe8c13487890d62 0x1e843c0845103e2 0x109c17e808b0646 0xb7a02fc5cd09ee) (w 0x95c12e805f0076 0x17a42a7884711b2 0x17a42a787c1084e 0x1744025403b884e))) (q (q (w 0x16a02fc02b0006 0x86c17787bd031e 0x2e4008857d0b0a 0xd4c0e283510162) (w 0x195405280e50236 0x1a6c37a86650f86 0x1abc35886b300e6 0x7d44ed8269068a)) (q (w 0x17a412d82570f0e 0xb7c26e854f11de 0x17c1e383fd07da 0xd1c01d87950662) (w 0x22409280d7002e 0x125401580030096 0xff4560403b80ae 0x109c43484510bd2)))) (q (q (q (w 0x1e5446c82a70652 0xe641c6807b0f12 0x12c02b803b070e 0x208a001c02b0006) (w 0x5c3d6811f0d62 0x1ea201dc79b0112 0xac001803b01e6 0xc2e7803a8097)) (q (w 0x159c14b40578056 0x12c2f480570ad6 0xac001803b0f52 0x1e1c12b82268097) (w 0x1924318803901fe 0x1dc1778015012e 0xd442fa80b301f6 0x195404c80e5038a))) (q (q (w 0x1acc34d86650f86 0x12c13486af0d62 0x5c1b48aa700aa 0xf640918089024a) (w 0x1ea401580030f36 0x15c29181808073 0xc3d4802b0076 0x2bec28e85ce8097)) (q (w 0x9a435887c311be 0xd1c01c87950096 0xf640448125002e 0xac001803b0f36) (w 0x10c3f840398f52 0x17a4038853103fa 0x84206830711b2 0x110401781f501fa))))))) (q (q (q (q (q (q (w 0x1c6c07280b11002 0x1adc33286550d26 0x9b435886b30d6a 0xec01c85550c0a) (w 0x49400b879b07b2 0xc09e81230112 0x167a001c02b01ae 0x182c08f403988fa)) (q (w 0x95c032403b8c0e 0x18243d6878d0f0e 0x49413686b10fb6 0x12e04480170be6) (w 0x126c0ba81430169 0x89c0b381df0f0e 0x293a02bc20f0be2 0x7f40d587cb02d6))) (q (q (w 0x95c46c878700e2 0x130c4c9855700ae 0x1f5c34d87a708ca 0x1a4c35986790d5e) (w 0x4401780210d6a 0x9b4358866501ca 0x15e3d481f5060e 0x17c425684a70599)) (q (w 0x56410d405b841e 0x1f2c57d820111be 0x1c40fe81ab02be 0x16c12b88d90f0e) (w 0x1e24183827500ae 0x2cc1da802f0022 0x226c2208351038a 0x40c010840d01ca)))) (q (q (q (w 0x32404c808d00ee 0x2c440083dd07b2 0x48c09e879b0bea 0x195438d87a90096) (w 0x1a6c33287c30076 0x1abc35886b30d6e 0x35c00b834704da 0xac2f98089024a)) (q (w 0x14044d640038006 0x400187ae8023 0x2c8c12b87028007 0x8bc3c3823b0ef2) (w 0xee3d680030057 0x17c2025c6071055 0x1d542f44057885e 0x17e2e8812f078e))) (q (q (w 0x59c2ae845d1261 0x444264847f0f4e 0x22fc57d87a105d2 0x1bea032c4090366) (w 0x2402034c5d309da 0x10ec20686fb09e2 0x19416f8069078e 0x1c8c48c8789068e)) (q (w 0x1ad434986790d62 0x9c435986b70e36 0x1ea4302801703ea 0x1e6c09981230032) (w 0x19601d80d1010a 0x16342c380050445 0x1e9c24c816d02d6 0x276c14e80b30aae))))) (q (q (q (q (w 0xe140408a930882 0x11741e387b50bca 0x40427c80ef0412 0xd0457d87a10b3e) (w 0x225c0af817d00e6 0x1e1c11587810086 0xd1c1b4805f00ca 0x1c8c35787d70d36)) (q (w 0x195403086790d62 0x9c435b871b0d66 0x1ea4302801703ea 0x48c3cd81330032) (w 0x1601d8003010a 0x5a202fc2570155 0x1374207817d00e6 0x1ed405e843b112e))) (q (q (w 0x1e040218101078e 0x1e5402f87870456 0x1c6c030830b000a 0x1acc35b86550cf2) (w 0x4cc0fa860504e2 0x643cd81230f52 0xc00b8347010a 0x181403c40058076)) (q (w 0x95c47b88490f52 0x54402d81d68033 0x103418382570032 0x200422082750042) (w 0x195438d83510162 0x1ac435986b70f86 0x156c1388789011a 0xf640fa89190c0a)))) (q (q (q (w 0x12c06087a9072e 0x22411b87870f02 0x143bc8125045a 0xe01d8003002e) (w 0x1607a806701e1 0x30a00bc6130bd5 0xc3d74019885a 0x1f7452340038002)) (q (w 0xfa2010c5091272 0xcec16f403b90da 0xce41cf88128087 0x17e194870c8097) (w 0x18619e833b01a9 0xb6414c848f0b3d 0x10c416e808e80cb 0x167c27785f080d3))) (q (q (w 0x1c641082df0412 0x21ec0024077801a 0x6616f8019027e 0x276c1b2801f050e) (w 0x295a03cc9db1476 0x1e64ed80790756 0xe620380390ba5 0x4fc3d4806d0ae9)) (q (w 0x1e843c380bf131e 0x1bec00687ad0f36 0x6423e84ef09e6 0xb1c143801f0b3e) (w 0xe41b08365058a 0x2fc006407b80f2 0x1de034807680ff 0x39c03c801f00fe)))))) (q (q (q (q (q (w 0x1da040c40507e6 0xfcc0738079009a 0x29d203bc07b080a 0x216028825d0212) (w 0x2c8c3c085b31345 0x11743d687a10f0e 0x25fc55d859f0be6 0xb7c04f84b909ae)) (q (w 0x1dc03882cd02ba 0x39c1f984050102 0x1a401c82ad00f6 0x13c0ba806f00d6) (w 0xe603c8085027e 0xe601c83ab0b95 0x1e843c380270f01 0xa4c56040278f12))) (q (q (w 0x434042800d0be2 0x1a619d833d04ba 0x1de103897302e9 0x90408c815d004d) (w 0x464013407984ae 0x32013c2570482 0x82446480e71042 0x1edc013815700f2)) (q (w 0x2b640b2402784b6 0x3d406a800b03aa 0xb6416d840505f6 0x1e4013801d0532) (w 0x9e12e825b04ae 0x22ec1b183a10071 0x1eb42d9837880f3 0x1e6c3d087870f02)))) (q (q (q (w 0x206084809e80f7 0x101c43780d501e9 0x95c46c806700f6 0x1fdc44b88bb0216) (w 0xcec4e684ac8113 0x1fdc04489e900f2 0x22604088bb055a 0x16e037806b00b5)) (q (w 0x135c2f8856d0bd9 0xee41b2405b80b6 0xb3402d84310676 0x22ec09f806b00de) (w 0xf1202dc0890102 0x184a045c33b07e6 0x23620384051562 0x21416680090059))) (q (q (w 0x1342a4856f0ada 0x52c0dc8932810b 0x21430985d301ea 0x17c42f6808d0112) (w 0x41c086820f0116 0x17b2042c8bb0212 0x16a044c5f1011a 0x134c156405b810a)) (q (w 0x1ac03782d10596 0x101c07580a70c26 0xe2035c8bb06ce 0x12042c35b120e) (w 0x2141b2800580c2 0x97412b806b027e 0xcf403c406b9176 0x3a035c06b0016))))) (q (q (q (q (w 0x1c038816501d2 0x167c27984eb0016 0x10141f982df067a 0x10c42f48613001f) (w 0xfec20383630742 0xfcc16f859f09de 0x1c619e8365080a 0x1ea203cc3fb0755)) (q (w 0x1e6c3d2802b04de 0x1e743d682410f12 0x5940dd81e303f6 0x1e404d882101d2) (w 0x167c27584f300e2 0xfcc20282df13b6 0xd941b1840707f6 0x1c005833d11b2))) (q (q (w 0x15d400b407184ba 0x2a84036806f004e 0x13ac27784f30df6 0x6c4ed859f09b2) (w 0xfcc1fd840705be 0xe84003804d080a 0x5e00f833906c6 0x5c46c8057014d)) (q (w 0x167c27784f30df6 0x6c00383fb0672 0x5e20283f305be 0x35444281130be1) (w 0x13bc27980ed0df6 0xfcc1fd859f0072 0x44c03b820e80af 0x215403480ed1102)))) (q (q (w 0x222028c05104ba 0x1ea034c3f307f6 0x144218806904ae 0x6c00b805706b6) (w 0x101c003815d05be 0x14620283f307f6 0x167c30984ef0bd1 0xfec203833d001e)) (w 0x3e20283f305be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,85),(2,66498779342141791438872721),(7,631418336998611755414794248339),(8,2596457949340253347233021297033248),(9,9887797121270665052173),(11,77077433711143950887395461),(12,42373889004155084208168555815896326276),(14,125357748953229),(16,4612194978517769224237),(19,77077433675106906054860957),(21,17113784381),(24,316950433490448338455580082208),(25,140203907621008),(28,5172579017296832155776864774004893),(29,596757829656321447083443396813),(31,132507057627180),(32,1148488831868780572),(33,128657156366540),(34,918828892655034500),(35,8892253976570780434589),(36,77380144857966262831390878),(37,123709488275613),(40,77077433711142847953215621),(44,1261056278403473428),(45,42373767284936545560176674302722285714),(46,122060287959187),(47,631417429972115567029100191889),(48,959382731590189211),(50,986403780538441860),(52,9408839398219478188189),(53,42706621943604696897694003065760522397),(56,77077433675104707031572627),(61,1135032465456840876),(63,945844992861249668),(64,117658549936274),(67,1261056276323082245),(80,1148541612856713373),(81,254),(93,959377234770280594),(95,115459392512147),(102,90676447076077705705685037),(108,871548476862227118709805391893),(111,8892326057257448579174),(136,1333127618887024678),(141,85837127663796649277497364),(147,106390195055573523063570461),(149,871548477452536442068228349969),(163,8744783632613942902984),(167,15234908292),(169,15369781467),(176,19865149513),(205,104466155413667),(217,139103590523037),(224,1053962173867958469),(246,1333122667326349320),(252,132503030833310),(272,309054435489329930121154516824058735109352444733374480),(282,114852675792886372848066589),(328,8449599696438547857613),(351,990909030104375495),(362,13221773458),(398,33853465088905123471802384),(444,563017030409396269),(445,14160674900),(494,871548477452536439868466921501),(523,111225898279995991730724909),(574,1067479570826682530),(576,1603340847951945796),(582,139103993372892),(713,37782916828106975730958387),(739,14020102025498287898684),(741,1026939476592181448),(759,9445881505702812704935),(778,25390246441303525124358148),(779,15368953917),(780,216056316706820),(782,218255339962372),(784,217706389553168),(785,224852409729028),(786,224853215133712),(788,3481897),(790,3547417),(792,3219725),(795,213858098855952),(796,215507366297616),(797,10331032413587678429192),(799,128452426897000134244384806),(810,3449113),(812,130306423800013),(815,1333122669205651494),(818,3416349),(820,3547421),(823,3763342978062366261264),(828,3449129),(831,3547433),(832,3186987),(837,3416365),(839,2596457951153752788627011716620300),(841,3481969),(842,3514697),(844,3449161),(845,3383611),(846,11208376452),(854,986391133604241540),(860,3547457),(863,3252549),(864,216061149134924),(875,217710416576588),(878,224307486343244),(890,3383639),(892,1148550411634647238),(893,17114292394),(896,15772459218),(897,104466155282579),(909,3514721),(910,10478313637148706947092),(913,3416421),(914,3449189),(923,111225898279994892218925101),(932,89767464981835224367890480),(939,139104127500461),(940,1477242806694649926),(974,131956832239721),(978,138554573095021),(984,8449599696438547857609),(985,871548476862213607912668135453),(988,114852675792886373586272315),(990,3911115109376611991556),(995,139103926198485),(996,3481957),(999,11068532865973855952913),(1001,128658297356515),(1002,15302230163),(1003,3383655),(1005,3416445),(1006,3121473),(1013,1441222253663977501),(1014,999917878962200774),(1018,999917878962200726),(1019,1876114),(1020,1441222257086529565),(1026,1657386792662081609),(1033,1013428677710069917),(1035,3911115109377417396240),(1036,34156250045221731679477790),(1039,309516445619203629735884464140),(1040,117108324352147),(1044,120960977666261),(1048,106390194929469984315408413),(1055,124809335472341),(1061,162734700544005),(1064,8707908163813708046537),(1065,940942028977764203123557834812),(1072,13577312604388730871825),(1075,1085496718383685828),(1077,1085496718383702214),(1078,1053968221517553861),(1079,139102919499972),(1080,4648863265240255807504),(1081,37783433390988083753091120),(1082,129205368479788),(1086,7708197100478817945883887130083388),(1092,981896881705017388),(1094,120957017759757),(1095,162735304810544),(1099,1417362),(1101,106389641527147773028802592),(1104,4722834890219462066184),(1115,14020102025498824900667),(1117,1013427027637207197),(1118,120960709206217),(1124,1008927277105873092),(1130,911162558709718157058575507504),(1132,17114325136),(1139,9445818464105129156753),(1155,1720483),(1161,9924726655810712150020),(1167,33853834064321745101848592),(1171,141304359002208),(1172,141304223744096),(1180,1441214009675579437),(1186,1441222253529751599),(1187,1441222253529751583),(1195,1153060609002873052),(1196,128654404575399),(1199,162734700625925),(1202,13134604257418583777315),(1207,175930450870289),(1212,1085498367583789219),(1219,990887036516016273),(1223,563012082607071291),(1225,61147084234342491280401618561539637278),(1231,13134644787616005505069),(1234,3992279883542566323808570193092847555458965512),(1238,316950433269051371977819160608),(1244,3023169),(1245,11806492721256891645983),(1246,1139536614571811026),(1248,15168364757),(1249,196270409457712),(1251,140754468872405),(1257,886400735498763035597200875593),(1258,1153060608667246805),(1261,15772475602),(1269,1441222257891852333),(1275,103367511432038939215151135),(1277,32040113316027771239383056),(1281,114852675792886372848328764),(1291,1441220606745346096),(1298,35893476559411813112462939351843356732),(1299,1261061226876895252),(1300,139104396091610),(1301,14362566807),(1309,128657693253789),(1311,140754603065531),(1317,1031443076219551945),(1320,132507057733676),(1324,3173047162755119988752),(1326,130307900031163),(1333,141295700803680),(1339,1441220606745346093),(1342,117112149655684),(1343,125908377297058),(1344,15369674963),(1345,1441222257892270109),(1347,114852675792884722238455837),(1352,1031445275444158665),(1361,1441214009675579440),(1373,140200283259030),(1374,140204713058524),(1375,15436791927),(1377,16107184253),(1382,1589841041232887840),(1384,1031444175731179717),(1387,132507057823962),(1394,1044949476249747589),(1408,10470006845),(1409,1603350193733673005),(1410,1333121019938185224),(1411,1876012),(1416,13422633063),(1424,1196076),(1431,111225898279991043458408493),(1436,139102986543277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ea028c0510019 0x101c007805102ae 0xfec218806904ae 0x2a04380400f87e6) (w 0xfcc20282df001e 0x83c00d869c801f 0x44c08a80ed1042 0x3c12e8069021a)) (q (w 0x1c0400b800c801f 0xce448383f305be 0x289200bc405001e 0x1eb43d2802b0082) (w 0x17ac038835d0f42 0x6ec0fc86130f3a 0x117427584ef09e6 0x20842cf816501d2))) (q (q (w 0xb7c04d89db0e02 0x241c00b8007017e 0x35c00783690672 0x10141f983fb080e) (w 0x13bc46c85f0800f 0x225a007c43105be 0xf42cf800f018e 0xe403f80f101ee)) (q (w 0x53a007c00702ae 0x95c2cf8703003e 0x83a00bc00706ca 0x113c22380530bde) (w 0x3dc5158139004e 0x204c00e807f01ea 0x12c0038a7d06ca 0xa54032886c807b)))) (q (q (q (w 0x29fc1b28701051a 0x10c4de4041800e 0x3da021c1b3091a 0x241c00f81b90032) (w 0xb6419d886f0a5a 0x174430485d3157a 0x16a00cc0070086 0x232407b805180d6)) (q (w 0xbec1818339067a 0x174430485d30cb2 0xb7a02bc0070086 0x6c02240198032) (w 0x11607880f700c2 0x174430480511191 0x11419e83390086 0x13ac2cf84ed0df6))) (q (q (w 0x15c2e980190a36 0x1446c4051800e 0x5940a5820f04ba 0x1140408051003e) (w 0x167c37d8339067a 0x6428d84eb09da 0x1c2e9804300ae 0x83c050807a800b)) (q (w 0x225c16a814b1576 0x17b200cc0050102 0x4e4227804391b2 0xcf41b08039088e) (w 0x2e00380190016 0x11c16d804f0351 0x57403f8299027e 0x1ea41bc878102ae))))) (q (q (q (q (w 0xe843c3898f0b66 0x12c1b080170f36 0x1eb4003800b0672 0x3da005c0050f42) (w 0xce41b083a1003a 0xde43c04019800e 0xa3c14385b3001e 0xd8400b83ab0f0e)) (q (w 0x1e6c3d087ad000e 0x1c8c242400f800a 0xde453b858f0d62 0x2c8400bc5a10a1a) (w 0x1e6c00c800f067a 0x143d087ad0056 0x17c107400f84ea 0x594515801d0296))) (q (q (w 0x12c07880f7003e 0x2c0038987001e 0x7d4446881e8033 0xe941b0401f8992) (w 0x57416a803d067a 0x1ea400f878102ae 0x2c00780190066 0x1eb4015800704ea)) (q (w 0x352005c0050f42 0x52c55d820f04ba 0x3dc515801b001a 0x9c2f6400f81e2) (w 0xd9c45d8447089e 0xce419e833b001e 0x66003800b06ca 0x232403d825700b5)))) (q (q (q (w 0xcec19c800f0032 0x2c1b2833d112e 0x102002c005000e 0x167a002c00502b6) (w 0x14344294007867a 0x3e265899e8017 0x9ca00cc1ef0221 0x1b8a00fc12d046e)) (q (w 0x8f42e340278d7e 0x131432f402b8a12 0xe62a48a3e8067 0x143c0da82ef0901) (w 0xf7c2ff802a807b 0x1c8c3ed887c8083 0x1f6c391800a808b 0x11e43782de8017))) (q (q (w 0x12e1b286590531 0x2142027c5090e6d 0x181c2e6405189aa 0x16e0fa8aa280af) (w 0x17e3028acd1135 0xaaa015c7dd0055 0x12541564061892a 0x1a623587a680cb)) (q (w 0x1f4a035c49508ed 0x12943d3406d892a 0x1de2a487a680e3 0x1e9a03cc4b50f4d) (w 0x134c3d3407b896e 0x20626887a680ff 0x1e9a042c49509b1 0x152c3d3408988e6)))))) (q (q (q (q (q (w 0x2360b887a68117 0x1e9a047c9790f4d 0x125455f40958df2 0x2664ed87a6812f) (w 0x1e9a04ec49508f9 0xe43d3409f90d6 0x91408e826c8073 0x29603b85e88143)) (q (w 0x29e33b87231605 0xb8c14180270631 0xc241ed8440804f 0x10ec03189fa8153) (w 0x146442840638882 0x2c61d2879a8157 0x1e6a05ac60d0f35 0x110c3cd40bd87f2))) (q (q (w 0x306200879a817f 0x1e6a061c1390f35 0x182c3cd40c987f6 0x3461fe879a819f) (w 0x1e6a06ac3f70f35 0x109c3cd40db8642 0x396212879a81bb 0x1e6a073c3270f35)) (q (w 0x11343cd40e9865a 0x3b61cf879a81d7 0x1e6a077c3eb0f35 0x4dc3cd40f187da) (w 0x3e622d879a81e7 0x1e6a07dc4510f35 0x10dc21840fd88aa 0x40621b83aa81ff)))) (q (q (q (w 0x29da081c605165d 0x8b405041078472 0x8611c80208143 0x5a01dc2d90075) (w 0x168402240178472 0x42605e85d0808b 0x1be07e806f01f5 0x206040806910a1)) (q (w 0x36e06d80d501f5 0x42e14186bf0dad 0x11e14680ab008d 0x2ae05b808301c1) (w 0x38619d80ef0f61 0x26ea088c23b0fd5 0x7444384117848a 0x47e11987b8823b))) (q (q (w 0x1592090c0e50149 0x1a4c3e48481004e 0x48e05e85cc804f 0x15ca094c5ff11a9) (w 0x39c07c412f81ce 0xcf405d40f98162 0x3fe1dc80fe8177 0x4c62cb858f0439)) (q (w 0x1ea09ac2d506cd 0x43c1e2407b8552 0x2ee05d8366821f 0x26004846f0095) (w 0x2404e848b06c9 0x167c05e89270246 0x12e24b88048013 0x1b5a04eca2b041d))))) (q (q (q (q (w 0x38205ec5af0b62 0xf7c41840e18162 0x4de3a4888e8247 0x224046808f00f5) (w 0x22607687ec80f7 0x23636e81430c45 0x23e1ef812d1359 0x17a053c0a71609)) (q (w 0x17e1cd813303ea 0x37e1d080df107d 0x1e02096c40300ad 0x6643c0413991ce) (w 0x4fe01281ec827b 0x1e020a0c15d0f01 0x145c3c0414382ae 0x52e28d87808293))) (q (q (w 0x14ba0a7c1b90f01 0x7e43c041518356 0x55e0d5895882ab 0x1e020acc19b0f01) (w 0x6ac3ea415d8eae 0x59659c878082bf 0xb52024c0490f01 0x50453e41678286)) (q (w 0x24c13b831c82d3 0x50c53e85ca8127 0x2ec1b0416d8282 0x5be2d084828177) (w 0x462d081f50021 0xd940b4c14302d1 0x5ce26289d282e3 0x4b64ea812d05bd)))) (q (q (q (w 0x18e401a818d0d81 0x6d40d882450486 0x24404180ac806b 0xb8c207810a8123) (w 0x65a056c4410876 0x18dc04183cd0236 0x1af430a810b0d02 0xa0c0e7814509ca)) (q (w 0x6420b81b10f9e 0x40c4af803d0902 0x8dc00184c90a0a 0x1ac4391868b0cca) (w 0x1ad434986b30cf2 0x660f78605003e 0x1de200fc9b90251 0xe8452541038192))) (q (q (w 0x14542e7410b8672 0xcec004411b816a 0x148416f878f0162 0x2605a80a50236) (w 0x2d4004812d0f1d 0x15a004c0030236 0x3945148009017e 0x1bc02140098012)) (q (w 0x2d451480e501e2 0x3c402b40098012 0x46c16f40438012 0x34402b40438086) (w 0x2605180090086 0x15ec2bb80850115 0x15540008a6a8087 0x22e06a829080af))))))) (q (q (q (q (q (q (w 0x2963d484cd0f11 0x2d63c484cb0f41 0x270205fc391024d 0x2a042cf40d181be) (w 0x3c651d877881bf 0x1da07bc0f70ef1 0x3a4024857b010a 0x1ea402687af14d6)) (q (w 0x29ac0908a50809b 0xd82042c7af0f52 0xd4134411b82d2 0x114359812507a6) (w 0x19dc33c87790d16 0xa43c78b05000a 0x7ac00087af0006 0x1e1a01ac2390a1a))) (q (q (w 0x17cc56180350072 0x1de4345800b0f9e 0x29c58280050cee 0x1ebc00180290f1e) (w 0x1611c850d0002 0x22a005c0dd0f5d 0x219c16f803b0b3a 0x384058828d09aa)) (q (w 0xe606787ae806b 0x289c057807514b1 0x36402c403b8052 0x1c040a84045820a) (w 0x2c1c53e8659008e 0x56c03481630102 0x12e43d480a50986 0x247c02a802c808f)))) (q (q (q (w 0xc1c2078ae5059a 0x110421d84ff0a22 0x1adc3ed871b0b8e 0x41c11c86030d62) (w 0xf1c3e387ad0266 0x1e540328365070e 0x42c01a828d1496 0x1a423684c51622)) (q (w 0x2c1c2aa84b90b3a 0x54c56b402d808e 0x2704154405180a2 0xb40288b11012a) (w 0x592016c0a3008e 0x257c01340478806 0x7d402d84c902c2 0xb7a013c96f0c52))) (q (q (w 0x3943d7405181de 0x16606a82de80ab 0xf1c0648b010b8d 0x1d63008a8280cb) (w 0x1fe2040c5ab02e5 0x8ec0474095846e 0x463008010811f 0x1fd201dc39b0075)) (q (w 0x181c3d740a38742 0x29e12b87ae814b 0x1eba064c5e70f5d 0x151c3d7407780ee) (w 0x3662a687ae819f 0x1eba06ec25d0f5d 0x9643d740e584b6 0x48621687ae820b))))) (q (q (q (q (w 0x1eba093c5eb0f5d 0x17a43d741298bda 0x5162f887ae825b 0x1de2062c0c50ef1) (w 0x101c3bc40c7818e 0x306060877882a3 0x1de2061c0c30ef1 0x3d43bc40f381e6)) (q (w 0x34e06b80d281eb 0x12206bc0d70275 0x29c09340498292 0x52607788288277) (w 0x54e14f83930571 0xdfa03fc07f025d 0x4be19c80ed0016 0x4b2087c115021d))) (q (q (w 0x3bc3c740398072 0x13a417f82df0006 0x45600083b90072 0xc09281030f1d) (w 0x7ac093824104d2 0x16cc2e487690d72 0x15c27b83c70f0e 0x168417f82df09d2)) (q (w 0x8e40008ad70f42 0x243d6811514a2 0xb7c27480010276 0x2617f8057022a) (w 0x4b2044c00b0111 0x39409341158016 0x56e001878e8277 0x46a00ec01d01ed)))) (q (q (q (w 0x118424241618206 0x5960a888bc82c7 0x24e209ec13d0449 0x3d200fc1f1003e) (w 0x41409e40f5818e 0x14c0aa8042827b 0x5ce4a3803a8087 0x7209bc30f026d)) (q (w 0x58408181710162 0x5860538874803b 0x30649480c10ba1 0x7d424089c30f11) (w 0x1e9405882750992 0x40c08d81710f52 0x5d63d080030f1e 0x3cc06181470085))) (q (q (w 0x740b480b101d6 0x1e3c02b81030236 0x76060800302ea 0x1e1c112824113d5) (w 0x1a2c2d9814d0d62 0x6c0da868f001a 0x7ac07b802f02be 0x8e43d0850d0b42)) (q (w 0x1ae401387a88037 0x168408f87690eca 0x332013c2390a1a 0x14c35881050d16) (w 0x46407980c304e6 0x7ac01387870036 0x40c11c87a10a1a 0x74001878f1586)))))) (q (q (q (q (q (w 0x14c06c813a8037 0x9e07c80f30186 0x1e8405a80050f11 0x1e3c0818027000b) (w 0x7400d80570006 0xb7a00dc0c10f5a 0x45200ec0490272 0x1bc06b4027819e)) (q (w 0xb7c077810f01fa 0xce407680db004e 0xc12005c00b025e 0x33c16f81c1007e) (w 0x35c02a8067003a 0x9e07c80e7021a 0x1ac439187db10a5 0x1324280860100ea))) (q (q (w 0x134029402f8476 0x49c06e80e502aa 0x1ea4042807700fe 0x3541b3403f94d6) (w 0x2c40a482df0382 0x10e3ca80810f12 0xa41c9863b0065 0x15402c80268093)) (q (w 0x1243c48129004f 0x10c39a862d0cfe 0x4940938531019e 0x29ac3d4800b0f2a) (w 0x7402a8038809b 0x39406e805301d2 0x36c02880fa803b 0x2043c480b10073)))) (q (q (q (w 0x7429880cf0192 0x14c35780e90fae 0x90406e80e504d2 0x2c3ca8125009a) (w 0x49a026ca6b0f52 0x24c15d401d803a 0xe4c14f8153015e 0x9c01c40518052)) (q (w 0x142013c0b101ce 0x1cd4399862d0d2a 0x13404081e703e6 0x33c01384bf0f12) (w 0xfc22f801d0a62 0x1e843d4800b0f2a 0x29ac00d812502b6 0x57c0048134803b))) (q (q (w 0x1ec00280b100fe 0x2c11d801d00ee 0x1e840178a6b0f52 0x10a002c15b0036) (w 0x9040938531019e 0x1cac3eb86b904d2 0x1422f8b030e42 0x740f587a90016)) (q (w 0x1e84017812514d6 0x1600d823b02b6 0x263d689290211 0x167a002c00502b6) (w 0x314113400b88ba 0x19bc425401b814e 0x259423f861d08be 0x914310867f0e4a))))) (q (q (q (q (w 0x79c0f987690ec6 0x168443988b70062 0x16cc11786030266 0x1ae43168172803b) (w 0x1a6c09840278266 0x91413a86af02de 0x205c1e38171022e 0x1cac3b48a030b8a)) (q (w 0x26c41080b3004e 0x4040f381f306d2 0xabc014816d1142 0x8bc30181330b42) (w 0x7428584fd0b66 0x1e52013c7a100e6 0xe1c1c8840d00ba 0x1b9c18d8441087a))) (q (q (w 0x251c4a2896f0c4a 0x1da43b386b90e36 0x8bc30181330b8a 0x25bc31c402f8b66) (w 0x1cac35c8947128a 0x1b0413a800b02de 0xbc1e383cb06ca 0x7427e850b004e)) (q (w 0x1cc0b486030b42 0x1e84002898f1642 0xe440564027845e 0x344242879504fe) (w 0xc01782d30016 0x1c944c787a90266 0x22dc3b3871b0ec6 0x58a005c5a10c06)))) (q (q (q (w 0xf2c1b286dd04ea 0x189400583c707b6 0x7cc3b182450e4a 0x21cc45b803103ce) (w 0x8bc30181330b42 0x4840aa400b8b66 0x15d416f8207028a 0xa1c162809f00f2)) (q (w 0xf1c08d8365057e 0x2c27b850b005e 0x2d425f84cb00ee 0x263c3d480270972) (w 0x5a4590801b0f0e 0x1e3c3d085a1000a 0x54141400b8006 0x2f40da800f0d7e))) (q (q (w 0x1ac41ed868b0e46 0x41c00b858f135a 0xde40f5850d0472 0xc3d085a10016) (w 0x2e00286030266 0x14c19280710ae9 0x2944444820f02aa 0x1ab403e80cb00ee)) (q (w 0x564113800d00d6 0x5a405381610b3e 0x2592006c13d0282 0x20c031861909fa) (w 0x2a4513803b010e 0xf7c2d084cb0736 0x2dc110400f8c72 0x742c985890b2a)))))))) (q (q (q (q (q (q (w 0x1d742d983df08fe 0x1ae4050823b12de 0x1d8c39289650ed2 0x562d08603046a) (w 0x2e407180130e39 0xf7c27e850b102e 0x8d43b486690476 0x18e431885a10c06)) (q (w 0x103405f87948027 0x12fc03b814501a2 0x3c3c48013002a 0x25bc05089450482) (w 0x1c9438d8111142e 0x1d8c3b386b90c5a 0x343c382350ed2 0x4430185a10f52))) (q (q (w 0xf7c09987a10476 0x36001878f000a 0x340f5850d011d 0x1e842d086030016) (w 0x244c01b400b800a 0x1c8c0da8481007a 0x1ac401280230d16 0x1eb2006c05b1142)) (q (w 0x2943d4400b8016 0x59c07a82de801f 0x5c42e9814b029e 0x4b2008c04702a2) (w 0x4e3e380ff019e 0x563e381690131 0x218411680450239 0x1d1413982710aba)))) (q (q (q (w 0x1c9435c862d0e36 0x9d4240872b0e52 0x542e984f702e2 0xc3c786050266) (w 0x90c0c7863e802f 0x10544fd816b1032 0x4ac21d84410f7a 0x2ac04387b307ba)) (q (w 0x1adc33286550e36 0x1fe435886b30d6a 0x13740b08787045a 0x181409983c70f8e) (w 0x1aa00dc39103ea 0x57419d859f0286 0x5c00d85d30296 0x1e8426480050722))) (q (q (w 0x1e3c005801103ea 0xe1c41f401b8006 0xc3c78015002e 0x28c08980d2802b) (w 0x17c04d87891042 0x5843c3822d1642 0x5e1e383f10f8e 0x5c2e9814b00d9)) (q (w 0xdec3ca859f002a 0x2c00280110036 0x1e8426480030f1e 0x55c04e401183ea) (w 0x29c52e8225044e 0x4cc001800c802b 0x141426481f5026e 0x543c3400d8c0a))))) (q (q (q (q (w 0x1e240b2800d0456 0xc3c781510ba6 0x141426481f5026e 0x1e8400880190c0a) (w 0x49a002c0050016 0x1f1c00980cf01ba 0x3c4e387a8801b 0x2c001878f000a)) (q (w 0xf7c11d85c68007 0x400140058c06 0x37a005cb070007 0xa007c00300d2) (w 0x11b40014011851a 0x5624480028027 0xa00bc4910005 0x1c04001401989aa))) (q (q (w 0x764ab80028037 0xa011c9a50005 0x185c00140258fee 0xbe5688002804f) (w 0xa018cad70005 0x219c00140379522 0xee54080028073 0xa01ec0e10005)) (q (w 0xb4001403f8216 0xd601a8002805b 0x2282001c08b0005 0x3c0ad4043824a) (w 0x2c40818036801f 0x11e07783c4808b 0x174c01d801706c9 0x4fc48f401782a2)))) (q (q (q (w 0x3c41b2404d855e 0x76052801c80a3 0x19fc13482410091 0x12600786b90c5a) (w 0xce4001801b05bd 0x1e2401f87948007 0x142029c39b0722 0x4400c80390076)) (q (w 0x7ac01488a080a3 0x2c0288789098a 0x1eb430180270266 0x27da028c00f002e) (w 0x13c4c9832f0872 0xf2c37a869306ca 0x8435786b5078e 0x25c3ca802d020e))) (q (q (w 0x7c43018011007e 0x2c02887a90a12 0x8600780170f5a 0x9c28484c1003d) (w 0x843d687a90f12 0x3c005801700a2 0x13fc288804c802f 0x1c6c00281230f66)) (q (w 0x1acc35b87db0cf2 0x1eb430181070d62 0xb401d83650f8e 0x6401c803f0f2a) (w 0x5c099800b0aaa 0x6c3e340058022 0x1043d6803b06ca 0x1ea449c86b10fb6)))))) (q (q (q (q (w 0x5c11b8011000a 0x180c45040058016 0x2c0f582370266 0x270400640118052) (w 0x29400e87c70026 0x12c3ac400d8002 0x19e434c86930066 0x1ea449c86b30d6a)) (q (w 0x7ac00887ad001a 0x8dc0028789098a 0x14c007800b002e 0xf4c046400582b6) (w 0x171c04385330176 0x2442ae8065150e 0xb43ed86550d26 0x1ac435986b50f2a))) (q (q (w 0x25400181eb0a12 0x2c43d48ac3024a 0x1401a8045007a 0x36007800b0472) (w 0x15402380c70049 0x4600280010676 0x4401d802f06c9 0xd92008c0050206)) (q (w 0x4e002833b01de 0x8c0128015000d 0x54c13a80130062 0x49402486d10e6a) (w 0x29ac3d482390022 0xa400581eb005a 0x1403080890f2a 0x3c000800d0f12)))) (q (q (w 0xa40218010800f 0x2c30081f10472 0x343c480070982 0xf1c0154007801e) (w 0xdc3d48ac3012a 0xe4c3c48035008a 0x524001800b0f2a 0xe0028007070e)) (w 0x1400180010011 0x2b6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h74 h84 h90 h91 h94 h122 h123 h124 h125
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2462735 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1253 57),Z2371,(R u32 Z3279 32)⟩,⟨(R (R Z436 u74 74) u89 89),Z1732,(R Z2564 u18 18),Z3517⟩,⟨(R u7 Z722 7),(R u101 Z1940 101),Z2764,Z3733⟩,⟨(R (R u20 Z995 20) u28 28),(R Z2220 u123 123),(R u57 Z2916 57),(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z141,Z1472,(R Z2408 u39 39),Z3325⟩,⟨(R u12 Z547 12),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2619,Z3604⟩,⟨(R u32 Z768 32),Z2051,Z2793,Z3775⟩,⟨Z1064,Z2251,(R u57 Z2951 57),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨Z290,Z1553,Z2461,Z3390⟩,⟨Z628,Z1847,Z2653,Z3642⟩,⟨(R (R Z810 u76 76) u96 96),(R u121 Z2106 121),Z2824,Z3826⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),Z3179,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u32 Z1609 32),(R u57 Z2493 57),Z3449⟩,⟨Z675,Z1905,(R u37 Z2710 37),Z3690⟩,⟨(R u82 Z909 82),(R (R Z2166 u74 74) u122 122),Z2883,Z3875⟩,⟨(R u71 Z1175 71),Z2346,Z3235,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 (R u91 Z1373 91) 92),Z2375,Z3293⟩,⟨(R u12 Z453 12),Z1750,(R u82 Z2571 82),Z3527⟩,⟨(R u71 Z736 71),Z2022,Z2768,Z3753⟩,⟨Z1025,Z2224,(R u57 Z2920 57),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2418,Z3335⟩,⟨(R u12 Z564 12),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2632,Z3611⟩,⟨(R u32 Z772 32),Z2055,Z2797,Z3782⟩,⟨(R Z1075 u69 69),(R (R Z2273 u76 76) u124 124),(R u57 Z3011 57),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),(R u32 Z1562 32),Z2471,Z3424⟩,⟨Z635,Z1865,(R u20 Z2660 20),Z3653⟩,⟨(R Z833 u18 18),Z2126,Z2837,Z3830⟩,⟨(R u7 Z1143 7),Z2330,Z3183,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z363 71),(R u32 (R Z1627 u28 28) 32),(R u57 Z2506 57),Z3458⟩,⟨Z687,(R u37 Z1909 37),(R u101 Z2729 101),Z3707⟩,⟨(R u20 Z918 20),Z2170,Z2887,Z3879⟩,⟨(R u20 Z1189 20),Z2353,(R (R Z3258 u123 123) u125 125),(R u20 Z1189 20)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1447,Z2385,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u12 Z497 12),Z1755,(R u82 Z2586 82),Z3534⟩,⟨(R u71 Z745 71),Z2029,Z2773,Z3757⟩,⟨Z1038,(R u12 Z2230 12),(R u57 Z2924 57),Z4140⟩⟩,⟨⟨Z261,Z1508,(R Z2430 u103 103),Z3373⟩,⟨(R (R u12 Z572 12) u28 28),Z1822,(R Z2642 u123 123),Z3615⟩,⟨(R u12 Z776 12),(R u57 Z2067 57),Z2806,Z3787⟩,⟨(R Z1098 u18 18),(R u37 Z2278 37),(R u57 Z3111 57),(R Z1098 u18 18)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1579 u27 27),Z2482,Z3432⟩,⟨(R Z647 u69 69),Z1870,Z2676,Z3660⟩,⟨(R u65 Z849 65),Z2139,(R Z2855 u103 103),Z3835⟩,⟨(R u7 Z1149 7),Z2336,(R (R (R Z3207 u94 94) u122 122) u125 125),(R u7 Z1149 7)⟩⟩,⟨⟨Z386,(R u32 (R Z1631 u28 28) 32),(R u121 Z2525 121),Z3505⟩,⟨(R (R Z701 u74 74) u94 94),(R u37 Z1913 37),(R u101 Z2742 101),Z3713⟩,⟨(R u91 Z958 91),Z2191,Z2894,Z3883⟩,⟨(R u32 Z1197 32),Z2361,(R (R Z3263 u123 123) u125 125),(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1461,Z2394,Z3319⟩,⟨(R u91 Z531 91),(R Z1761 u97 97),Z2615,Z3557⟩,⟨Z758,(R Z2033 u39 39),Z2784,Z3761⟩,⟨Z1051,(R u12 Z2238 12),(R u57 Z2928 57),Z4147⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1515 32),Z2437,Z3384⟩,⟨Z609,Z1842,Z2647,Z3619⟩,⟨Z799,(R u121 Z2093 121),Z2813,Z3820⟩,⟨(R u82 Z1121 82),(R u101 Z2304 101),(R u57 Z3118 57),(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z337 7),Z1594,Z2486,Z3439⟩,⟨Z664,(R u101 Z1891 101),(R (R Z2697 u84 84) u124 124),Z3666⟩,⟨(R u82 Z897 82),Z2143,Z2871,Z3866⟩,⟨(R u71 Z1169 71),Z2342,Z3231,(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z401 1),Z1726,Z2541,Z3510⟩,⟨(R u7 Z713 7),(R u101 Z1936 101),Z2754,Z3719⟩,⟨(R u20 Z989 20),Z2203,Z2910,(R (R Z3977 u60 60) u124 124)⟩,⟨Z1212,Z2367,(R u32 Z3268 32),Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1254 57),Z2372,(R u32 Z3280 32)⟩,⟨(R u12 Z441 12),(R Z1734 u33 33),(R Z2565 u18 18),Z3519⟩,⟨(R u7 Z723 7),(R u101 Z1941 101),Z2765,Z3735⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R Z2221 u123 123),(R u57 Z2917 57),Z4016⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z1473,Z2409,Z3327⟩,⟨(R u12 Z548 12),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2620,Z3608⟩,⟨(R u12 Z769 12),Z2052,Z2794,Z3776⟩,⟨Z1067,Z2254,(R u57 Z2952 57),Z4157⟩⟩,⟨⟨Z293,(R u32 Z1555 32),Z2462,Z3395⟩,⟨Z629,Z1852,(R u20 Z2654 20),Z3645⟩,⟨Z811,(R u121 Z2109 121),(R Z2829 u39 39),Z3827⟩,⟨(R u7 Z1137 7),(R u101 Z2320 101),Z3180,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z344 7),(R u32 Z1610 32),(R u57 Z2497 57),Z3451⟩,⟨Z676,(R u37 Z1906 37),(R u37 Z2712 37),Z3691⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z2167 u74 74) u122 122),Z2884,Z3876⟩,⟨Z1182,Z2347,Z3236,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 (R u91 Z1375 91) 92),Z2377,Z3298⟩,⟨(R u12 Z455 12),Z1751,Z2573,Z3528⟩,⟨(R u71 Z739 71),Z2025,Z2770,Z3754⟩,⟨Z1028,Z2225,(R u57 Z2921 57),Z4132⟩⟩,⟨⟨Z180,(R u32 Z1502 32),Z2420,Z3337⟩,⟨(R (R u12 Z567 12) u28 28),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2633,Z3612⟩,⟨Z773,Z2056,Z2799,Z3783⟩,⟨Z1076,(R (R Z2274 u76 76) u124 124),(R u57 Z3013 57),Z4163⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 Z1563 32),Z2473,Z3425⟩,⟨Z637,Z1866,(R u20 Z2663 20),Z3654⟩,⟨(R u82 (R u65 Z840 65) 82),Z2130,Z2839,Z3831⟩,⟨(R u7 Z1145 7),Z2332,Z3184,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u32 (R Z1628 u28 28) 32),(R u121 Z2516 121),Z3477⟩,⟨Z693,(R u37 Z1910 37),(R u101 Z2732 101),Z3708⟩,⟨(R u20 Z921 20),Z2183,Z2888,Z3880⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2356,(R (R Z3259 u123 123) u125 125),(R u32 (R u20 Z1193 20) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1450,Z2388,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u12 Z500 12),Z1756,(R Z2588 u122 122),Z3536⟩,⟨(R u71 Z746 71),Z2030,Z2780,Z3758⟩,⟨Z1041,(R u12 Z2232 12),(R u57 Z2925 57),Z4141⟩⟩,⟨⟨Z264,Z1509,(R Z2432 u103 103),Z3375⟩,⟨Z599,Z1824,(R Z2644 u123 123),Z3616⟩,⟨(R u32 (R u12 Z777 12) 32),(R u57 Z2070 57),Z2807,Z3791⟩,⟨(R Z1099 u18 18),(R u37 Z2290 37),(R u57 Z3112 57),(R Z1099 u18 18)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u91 Z1590 91),Z2483,Z3433⟩,⟨(R Z649 u69 69),(R u37 Z1876 37),Z2679,Z3661⟩,⟨(R u65 Z853 65),Z2140,(R Z2856 u103 103),Z3837⟩,⟨Z1151,Z2339,(R (R (R Z3209 u94 94) u122 122) u125 125),Z1151⟩⟩,⟨⟨Z387,(R u32 (R Z1632 u28 28) 32),(R u121 Z2529 121),Z3506⟩,⟨(R Z702 u94 94),(R u37 Z1915 37),(R u101 Z2745 101),Z3715⟩,⟨(R u91 Z961 91),Z2193,Z2906,Z3885⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2362,Z3264,(R u32 (R u20 Z1199 20) 32)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z1469,Z2401,Z3321⟩,⟨(R u91 Z535 91),(R Z1763 u97 97),Z2616,Z3589⟩,⟨(R u12 Z759 12),(R Z2034 u39 39),Z2788,Z3762⟩,⟨Z1054,(R u12 Z2241 12),(R u57 Z2929 57),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R Z272 u5 5),(R u32 Z1516 32),Z2458,Z3385⟩,⟨(R Z621 u5 5),Z1843,Z2648,Z3620⟩,⟨(R (R Z805 u76 76) u96 96),(R u121 Z2096 121),Z2815,Z3823⟩,⟨(R Z1126 u94 94),(R u101 Z2307 101),(R u57 Z3123 57),(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),(R u91 Z1597 91),Z2487,Z3443⟩,⟨Z670,(R u101 Z1892 101),(R (R Z2699 u84 84) u124 124),Z3668⟩,⟨(R u90 (R u82 Z899 82) 90),Z2144,Z2880,Z3868⟩,⟨(R u71 Z1171 71),Z2343,Z3232,(R u71 Z1171 71)⟩⟩,⟨⟨Z410,Z1728,Z2553,Z3512⟩,⟨(R u7 Z716 7),(R u101 Z1937 101),Z2755,Z3722⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),Z2214,Z2911,Z4009⟩,⟨Z1224,Z2368,(R u32 Z3273 32),Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1256 u26 26) u27 27),Z2373,(R u32 Z3284 32)⟩,⟨(R u12 Z444 12),(R Z1735 u33 33),(R Z2566 u18 18),Z3521⟩,⟨(R u7 Z725 7),Z1957,Z2766,Z3746⟩,⟨Z1023,(R Z2222 u123 123),(R u57 Z2918 57),Z4057⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2411,Z3328⟩,⟨(R u12 Z551 12),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2624,Z3609⟩,⟨(R u32 (R u12 Z770 12) 32),Z2053,Z2795,Z3778⟩,⟨(R Z1070 u69 69),Z2260,(R u57 Z2954 57),Z4158⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1556 32),Z2464,Z3401⟩,⟨Z631,Z1855,(R u20 Z2657 20),Z3651⟩,⟨(R u1 Z823 1),(R Z2112 u97 97),Z2833,Z3828⟩,⟨(R u7 Z1139 7),(R Z2325 u125 125),Z3181,(R u7 Z1139 7)⟩⟩,⟨⟨Z360,(R u32 Z1614 32),(R u57 Z2499 57),Z3452⟩,⟨Z678,(R u37 Z1907 37),(R u37 Z2716 37),Z3692⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z2168 u74 74) u122 122),Z2885,Z3877⟩,⟨(R u32 Z1184 32),Z2348,Z3247,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u91 Z1384 91),Z2382,Z3304⟩,⟨Z493,Z1752,(R u82 Z2574 82),Z3530⟩,⟨(R u71 Z740 71),Z2026,Z2771,Z3755⟩,⟨Z1032,(R u12 Z2227 12),(R u57 Z2922 57),Z4133⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u32 Z1503 32),Z2424,Z3339⟩,⟨(R (R u12 Z569 12) u28 28),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2639,Z3613⟩,⟨(R u32 Z774 32),Z2057,Z2802,Z3784⟩,⟨Z1092,(R (R Z2275 u76 76) u124 124),(R u57 Z3106 57),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z320 71),Z1568,Z2479,Z3427⟩,⟨Z644,Z1867,(R u20 Z2666 20),Z3656⟩,⟨(R u82 (R u65 Z843 65) 82),Z2135,Z2841,Z3832⟩,⟨(R u7 Z1146 7),Z2333,(R (R Z3205 u122 122) u125 125),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u32 (R Z1629 u28 28) 32),(R u121 Z2519 121),Z3500⟩,⟨(R (R Z699 u74 74) u94 94),(R u37 Z1911 37),(R u101 Z2736 101),Z3710⟩,⟨(R u20 Z924 20),Z2185,Z2890,Z3881⟩,⟨(R u20 Z1194 20),Z2358,(R (R Z3260 u123 123) u125 125),(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1451,Z2389,Z3317⟩,⟨Z506,Z1758,Z2594,Z3540⟩,⟨(R u71 Z749 71),Z2031,Z2781,Z3759⟩,⟨(R Z1046 u5 5),Z2234,(R u57 Z2926 57),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨Z267,Z1510,(R Z2433 u103 103),Z3380⟩,⟨Z602,Z1831,(R Z2645 u123 123),Z3617⟩,⟨(R u32 Z778 32),(R u57 Z2074 57),Z2808,Z3792⟩,⟨(R Z1102 u18 18),(R u37 Z2291 37),(R u57 Z3116 57),(R Z1102 u18 18)⟩⟩,⟨⟨Z334,(R u91 Z1591 91),Z2484,Z3434⟩,⟨(R Z651 u69 69),(R u37 Z1885 37),Z2685,Z3663⟩,⟨(R u65 Z856 65),Z2141,Z2859,Z3854⟩,⟨(R u71 Z1163 71),Z2340,Z3211,(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1712,(R u121 Z2532 121),Z3508⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 Z1933 101),(R Z2748 u125 125),Z3716⟩,⟨(R (R Z966 u67 67) u84 84),Z2194,Z2908,Z3886⟩,⟨(R u32 (R u20 Z1200 20) 32),Z2365,Z3266,(R u32 (R u20 Z1200 20) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1470,(R Z2404 u39 39),Z3322⟩,⟨(R u91 Z538 91),Z1765,Z2617,Z3593⟩,⟨(R u32 Z761 32),(R Z2035 u39 39),Z2790,Z3763⟩,⟨Z1058,(R Z2244 u60 60),(R u121 Z2942 121),Z4153⟩⟩,⟨⟨Z287,Z1520,Z2459,Z3386⟩,⟨(R Z625 u5 5),Z1844,Z2650,Z3632⟩,⟨(R (R Z807 u76 76) u96 96),(R u121 Z2100 121),Z2817,Z3824⟩,⟨Z1129,(R u101 Z2311 101),Z3158,Z1129⟩⟩,⟨⟨(R u7 Z339 7),(R u91 Z1598 91),Z2488,Z3445⟩,⟨Z671,(R u101 Z1901 101),Z2700,Z3670⟩,⟨(R u90 (R u82 Z907 82) 90),Z2154,Z2881,Z3873⟩,⟨(R u71 Z1172 71),Z2344,Z3233,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1729,Z2562,Z3514⟩,⟨(R u7 Z719 7),(R u101 Z1938 101),Z2758,Z3724⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z2217 u123 123),(R u57 Z2914 57),Z4010⟩,⟨(R (R Z1230 u84 84) u96 96),Z2369,(R u32 Z3274 32),(R (R Z1230 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 (R u91 Z1372 91) 92),Z2374,Z3292⟩,⟨(R u12 Z451 12),Z1749,(R Z2567 u18 18),Z3524⟩,⟨(R u71 Z733 71),Z2011,Z2767,Z3752⟩,⟨Z1024,Z2223,(R u57 Z2919 57),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2414,Z3333⟩,⟨(R u12 Z557 12),Z1799,Z2627,Z3610⟩,⟨(R u12 Z771 12),Z2054,Z2796,Z3780⟩,⟨(R Z1072 u69 69),(R (R Z2272 u76 76) u124 124),(R u57 Z3010 57),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),(R u32 Z1557 32),Z2468,Z3408⟩,⟨Z632,Z1858,Z2659,Z3652⟩,⟨(R u1 Z825 1),Z2117,Z2834,Z3829⟩,⟨(R u7 Z1141 7),Z2329,Z3182,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u32 Z1616 32),(R u57 Z2503 57),Z3454⟩,⟨Z682,(R u37 Z1908 37),Z2722,Z3696⟩,⟨Z917,(R (R Z2169 u74 74) u122 122),Z2886,Z3878⟩,⟨(R u32 (R u20 Z1187 20) 32),Z2349,Z3257,(R u32 (R u20 Z1187 20) 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2383,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u12 Z494 12),Z1753,(R u82 Z2577 82),Z3531⟩,⟨(R u71 Z742 71),Z2028,Z2772,Z3756⟩,⟨Z1034,Z2228,(R u57 Z2923 57),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z247,(R u32 Z1504 32),Z2427,Z3372⟩,⟨(R (R u12 Z571 12) u28 28),Z1818,(R Z2641 u123 123),Z3614⟩,⟨(R u32 (R u12 Z775 12) 32),Z2064,Z2803,Z3786⟩,⟨(R Z1097 u18 18),Z2276,(R u57 Z3110 57),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),Z1569,Z2480,Z3430⟩,⟨(R Z646 u69 69),Z1869,Z2674,Z3658⟩,⟨(R u82 (R u65 Z847 65) 82),Z2138,Z2843,Z3833⟩,⟨(R u7 Z1148 7),Z2335,(R (R (R Z3206 u94 94) u122 122) u125 125),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u32 Z1630 32),(R u121 Z2523 121),Z3501⟩,⟨(R Z700 u74 74),(R u37 Z1912 37),(R u101 Z2738 101),Z3712⟩,⟨(R (R Z943 u3 3) u27 27),Z2188,Z2893,Z3882⟩,⟨(R u20 Z1195 20),Z2359,(R Z3262 u123 123),(R u20 Z1195 20)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z1459,Z2392,Z3318⟩,⟨(R (R Z519 u3 3) u27 27),(R Z1760 u97 97),Z2613,Z3555⟩,⟨(R u71 Z751 71),(R Z2032 u39 39),Z2783,Z3760⟩,⟨(R Z1049 u5 5),(R u12 Z2236 12),(R u57 Z2927 57),Z4145⟩⟩,⟨⟨(R Z269 u5 5),(R u32 Z1514 32),Z2435,Z3382⟩,⟨Z605,Z1839,(R Z2646 u123 123),Z3618⟩,⟨Z788,(R u57 Z2076 57),Z2811,Z3809⟩,⟨(R u82 Z1109 82),Z2299,(R u57 Z3117 57),(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1592 91),Z2485,Z3436⟩,⟨Z652,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2695 u84 84) u124 124),Z3665⟩,⟨(R u90 (R u82 Z895 82) 90),Z2142,Z2862,Z3861⟩,⟨(R u71 Z1167 71),Z2341,Z3230,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1724,(R Z2537 u97 97),Z3509⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1934 101),Z2753,Z3718⟩,⟨(R u20 Z976 20),Z2195,Z2909,Z3972⟩,⟨(R u32 Z1202 32),Z2366,Z3267,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z1471,(R Z2406 u39 39),Z3324⟩,⟨(R (R Z541 u67 67) u76 76),Z1773,Z2618,Z3602⟩,⟨(R u32 (R u12 Z764 12) 32),Z2049,Z2791,Z3764⟩,⟨Z1060,Z2250,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4154⟩⟩,⟨⟨Z288,(R Z1525 u26 26),Z2460,Z3388⟩,⟨Z626,Z1846,(R u20 Z2651 20),Z3635⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 Z2102 121),Z2821,Z3825⟩,⟨(R u7 Z1132 7),(R u101 Z2313 101),Z3178,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u32 Z1608 32),(R u57 Z2490 57),Z3446⟩,⟨Z674,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2703 37),Z3689⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z2164 u122 122),Z2882,Z3874⟩,⟨(R u71 Z1174 71),Z2345,Z3234,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z431 65),Z1731,(R Z2563 u18 18),Z3515⟩,⟨(R u7 Z720 7),(R u101 Z1939 101),Z2762,Z3727⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R Z2219 u123 123),(R u57 Z2915 57),Z4013⟩,⟨(R (R Z1234 u84 84) u96 96),Z2370,Z3278,(R (R Z1234 u84 84) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
