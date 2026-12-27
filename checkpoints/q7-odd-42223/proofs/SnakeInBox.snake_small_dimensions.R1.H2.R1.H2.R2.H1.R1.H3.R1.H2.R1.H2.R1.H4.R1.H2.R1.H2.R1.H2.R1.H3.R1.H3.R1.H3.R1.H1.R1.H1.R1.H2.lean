import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s1453876 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 29140078338083) (lf 117111747322053) (lf 68726792478821)) (node (node (lf 3288604689) (lf 1638472) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307651596) (lf 12396716465226405969936) (lf 958547)) (node (lf 87421443301523) (lf 93089501971846011145191444) (lf 14832853147) (lf 141303352131776)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 123709622460577) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 15369347237) (lf 57729796874249) (lf 139104127639781)) (node (lf 3422740499) (lf 7449485359) (lf 1744981) (lf 8389615723)) (node (lf 88520954929301) (lf 12752044182) (lf 68725718556749) (lf 3547567)) (node (lf 10671579287) (lf 4362592303) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 13490004101) (lf 3375485) (lf 13490004101) (lf 13490004101)) (lf 15637815463) (lf 181426532859980) (lf 7584211051)) (node (lf 29138736029701) (lf 35737416605713) (lf 120960574849172) (lf 140754468831420)) (node (lf 50031738724379) (lf 1548349) (lf 123709890863261) (lf 3277079)) (node (lf 87046200935750735069642768) (lf 35738356228145) (lf 7449944163) (lf 3244363))) (node (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 14832738501) (lf 111225898279995991998988336)) (node (lf 117108257235077) (lf 132503030833297) (lf 53332287332377) (lf 8658067569)) (node (lf 51129237069845) (lf 68723839311901) (lf 14967062686) (lf 3178785)) (node (lf 123708011454609) (lf 141300197728417) (lf 16175145161) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 125907571875973) (lf 62129722662957)) (node (node (lf 9731940489) (lf 1867876) (lf 9731940489) (lf 9731940489)) (lf 130303739125901) (lf 132506252353737) (lf 1007667)) (node (lf 86871620378770) (lf 93091568025196665124454420) (lf 53332555817045) (lf 3227907)) (node (lf 2214846491) (lf 103915996946589) (lf 8302034753247350751392) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 99135754527527676485877768) (lf 132507057823949)) (node (lf 10403094675) (lf 11879702699) (lf 102762089264516544363790356) (lf 1007707)) (node (lf 119307817394327) (lf 94905178124558541550665770) (lf 105180088500219139439820828) (lf 3162383)) (node (lf 18144022470681) (lf 12953575611) (lf 107598678058756990325784612) (lf 3506497))) (node (node (node (lf 13490135177) (lf 3473789) (lf 13490135177) (lf 13490135177)) (lf 127555161342116) (lf 15705260236) (lf 909419)) (node (lf 46732801187861) (lf 11215908654132681342992) (lf 1540282755513466950) (lf 8658051183)) (node (lf 87421711769747) (lf 68723839311931) (lf 139103053717661) (lf 3424537)) (node (lf 106113677910169) (lf 35738222010417) (lf 1612349146718289958) (lf 3440973))) (node (node (node (lf 385055) (lf 131951865233436) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 14832738445) (lf 132507057856689)) (node (lf 117110136348821) (lf 8855301943827497320592) (lf 123709622493337) (lf 8657969217)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 106390194929471084095537184) (lf 3326245)) (node (lf 8265006124671624741008) (lf 1153027620231053472) (lf 7315742819) (lf 3359067)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 11611185315) (lf 954875284611965060) (lf 68726792429645)) (node (lf 14026940553) (lf 130304812884133) (lf 1008921229187940496) (lf 13651140117477859147826)) (node (lf 31337759301641) (lf 12617949348) (lf 51133398294557) (lf 3293443)) (node (lf 6375596059) (lf 7084401006900703232156) (lf 827491) (lf 3178809))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 40133852209157) (lf 40133852209157)) (lf 161631296610338) (lf 128106595131529) (lf 132507057627309)) (node (lf 29138736029715) (lf 12819226795) (lf 102762974726248130400518164) (lf 114852675792889672658419772)) (node (lf 972861642219094152) (lf 94905178124557991190806554) (lf 139103322218715) (lf 3293455)) (node (lf 35736342732825) (lf 12953575583) (lf 130307766132901) (lf 3227973))) (node (node (node (lf 24740957888517) (lf 3383707) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 7315529805) (lf 16040935598)) (node (lf 117108257235091) (lf 132503030849709) (lf 1540282755110715414) (lf 8255299679)) (node (lf 102815008776339) (lf 33539064438813) (lf 6510338139) (lf 3244315)) (node (lf 106113677893785) (lf 96718788228421268288241696) (lf 1908841) (lf 3375445))) (node (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (lf 1053944579064430763) (lf 53331750395977) (lf 9445818464107210014928)) (node (lf 7822230220957885309074) (lf 3959840803) (lf 123159866671256) (lf 70926084087873)) (node (lf 103914654638235) (lf 103916399665325) (lf 141302345490649) (lf 3309863)) (node (lf 6644080675) (lf 55530505183301) (lf 16040960235) (lf 3375457)))) (node (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 1646665) (lf 110016382146554406048989228)) (node (lf 7674638256168252833928) (lf 8707709976289488437388) (lf 6107603027) (lf 7852564565)) (node (lf 84628054252200188107210772) (lf 12819161239) (lf 53332555767837) (lf 3449251)) (node (lf 10805829787) (lf 9298023808193998979228) (lf 811043) (lf 3359035))) (node (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (lf 11879637157) (lf 1044949476249731208) (lf 139104127393965)) (node (lf 46732801122323) (lf 1450033) (lf 120960776315076) (lf 114852675792886373586534460)) (node (lf 17044376608787) (lf 104466222637210) (lf 123709890928845) (lf 3358995)) (node (lf 53330676293661) (lf 1581121) (lf 1062977070777794724) (lf 3457353))) (node (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994520702001000833058) (lf 100344827939109294114897932) (lf 62129856913457)) (node (lf 86321931657349) (lf 11879686289) (lf 5973385241) (lf 1720445434587758654)) (node (lf 981871590655615122) (lf 35738221977629) (lf 778331) (lf 3440925)) (node (lf 123708011454621) (lf 106115691421873) (lf 62129454227529) (lf 3490133))) (node (node (node (lf 3288473613) (lf 105565599039546) (lf 3288473613) (lf 3288473613)) (lf 59926403964941) (lf 53331750363153) (lf 9445818464106941382832)) (node (lf 1237015) (lf 31339638579221) (lf 6241869907) (lf 141303419248833)) (node (lf 103914386137229) (lf 139100906021037) (lf 123709890961569) (lf 3375405)) (node (lf 11476967587) (lf 55531042086981) (lf 1941613) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (lf 55528357404707) (lf 125907840344261) (lf 59930565189677)) (node (node (lf 5436088337) (lf 125358553464916) (lf 5436088337) (lf 5436088337)) (lf 90673421238057828838834188) (lf 12396716473473078755344) (lf 958515)) (node (lf 10268893331) (lf 93091568025198314593337380) (lf 14967070875) (lf 3162371)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 141302345441441) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (lf 12148056197) (lf 99135754527527676485877828) (lf 130307900350637)) (node (lf 3422773267) (lf 7449468971) (lf 46734814781461) (lf 8389615707)) (node (lf 84122774184073) (lf 35737953542169) (lf 51132995575837) (lf 3178761)) (node (lf 14966579351) (lf 4362592287) (lf 107598678076773038304280644) (lf 3375425))) (node (node (node (lf 10268844169) (lf 3391869) (lf 10268844169) (lf 10268844169)) (lf 15637733513) (lf 1794253) (lf 7584211051)) (node (lf 46730922074117) (lf 62126769446957) (lf 6376071239) (lf 140754468700348)) (node (lf 50031738707987) (lf 35738222026805) (lf 139103322218653) (lf 3326231)) (node (lf 88521357631641) (lf 35738356228129) (lf 7449944135) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 94568469331996) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 15906480325) (lf 111225898279995991730552880)) (node (lf 117110136316053) (lf 12953460881) (lf 48933972287513) (lf 8658067553)) (node (lf 18143888187405) (lf 33538661785629) (lf 1843297) (lf 3211553)) (node (lf 7084274890716363292816) (lf 869299194305052832) (lf 131957033566408) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 125908377247941) (lf 68727060930637)) (node (node (lf 10805715085) (lf 1966192) (lf 10805715085) (lf 10805715085)) (lf 103915728511141) (lf 123709085524113) (lf 811091)) (node (lf 1253401) (lf 93091568025198314593222676) (lf 68725987057755) (lf 3252619)) (node (lf 6375612447) (lf 139100905971885) (lf 9445746397716005126304) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 114912455598217) (lf 132507057823917)) (node (lf 10403111059) (lf 12819243183) (lf 102762974726248130400632852) (lf 1007675)) (node (lf 119307280507017) (lf 94905178124558541550665754) (lf 105181121531399715726983196) (lf 3211535)) (node (lf 35736342749213) (lf 106115691405487) (lf 107598678076771388835266596) (lf 3522881))) (node (node (node (lf 900803498022609028) (lf 3506557) (lf 900803498022609028) (lf 900803498022609028)) (lf 127554490237064) (lf 1679437) (lf 909359)) (node (lf 46732801122309) (lf 11216124826914795126800) (lf 1540282755513466902) (lf 8658051167)) (node (lf 102815008792731) (lf 33539064504365) (lf 139103053652125) (lf 3490073)) (node (lf 123705863954585) (lf 70922862469153) (lf 1612345847780524070) (lf 3178833))) (node (node (node (lf 148437157003280) (lf 1277980) (lf 148437157003280) (lf 148437157003280)) (lf 129205167055019) (lf 15906480269) (lf 141303419347153)) (node (lf 117110136283269) (lf 3959857203) (lf 119311307448473) (lf 8657838145)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 106390194929471084095471648) (lf 3211559)) (node (lf 1335331) (lf 1153027620096835744) (lf 7315742763) (lf 3195229)))) (node (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 12148056227) (lf 1026932878649892996) (lf 68726792429613)) (node (lf 11879587985) (lf 6936768500368374268044) (lf 1080978823225868432) (lf 8389566565)) (node (lf 31338296188949) (lf 12617949332) (lf 68725718605853) (lf 3326211)) (node (lf 4228112407) (lf 9298023808194401697964) (lf 7181475939) (lf 3211577))) (node (node (node (lf 40133852274697) (lf 3473779) (lf 40133852274697) (lf 40133852274697)) (lf 11745419427) (lf 128107668906121) (lf 139104127590605)) (node (lf 46730922074131) (lf 16040452267) (lf 121510599237829) (lf 114852675792889672658288700)) (node (lf 972865490711134344) (lf 105016045559979) (lf 139103053766869) (lf 3326223)) (node (lf 53328528777241) (lf 12819325103) (lf 128108474179749) (lf 3375433))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 6241755205) (lf 1974385)) (node (lf 99516339626131) (lf 12953460911) (lf 1777753) (lf 7449862207)) (node (lf 120407194820755) (lf 68723570860077) (lf 6510338139) (lf 3277083)) (node (lf 123705863938201) (lf 96718788228421268288176160) (lf 7584161893) (lf 3391829))) (node (node (node (lf 11678236816) (lf 116560312827956) (lf 11678236816) (lf 11678236816)) (lf 1053944578930204834) (lf 62127843418185) (lf 9445818464107210014896)) (node (lf 7822230218758660702340) (lf 3959840787) (lf 119311240331416) (lf 141304224686305)) (node (lf 103914386186389) (lf 103916399665309) (lf 141302345490593) (lf 3195179)) (node (lf 2886000675) (lf 55531042054213) (lf 15906726059) (lf 3408225)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3441003) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229436579) (lf 44535120453701) (lf 132507057873125)) (node (lf 1204243) (lf 3288719403) (lf 5704933395) (lf 7852564533)) (node (lf 84628054252196339615170568) (lf 1564839) (lf 68725987057741) (lf 3490053)) (node (lf 10805829783) (lf 1564735) (lf 1876069) (lf 3391803))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (lf 11208532105) (lf 1044953874296242312) (lf 9298240007368015970476)) (node (lf 15944596496389) (lf 35737416622125) (lf 990910679573102740) (lf 141304224653533)) (node (lf 32437673631771) (lf 855787295844155546) (lf 139103322218709) (lf 3391763)) (node (lf 35736342700049) (lf 35738356260921) (lf 127558718357668) (lf 3490121))) (node (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 14027432133) (lf 62129856716849)) (node (lf 99516339658901) (lf 16174686381) (lf 6510288969) (lf 1720445433782452286)) (node (lf 981886983952629915) (lf 68723839311925) (lf 778271) (lf 3490077)) (node (lf 106113677861009) (lf 106115691421857) (lf 132506789388489) (lf 3539285))) (node (node (node (lf 2214731785) (lf 1523770) (lf 2214731785) (lf 2214731785)) (lf 59926672416805) (lf 62127843385361) (lf 9445818463007429755056)) (node (lf 1677910035) (lf 29140480991253) (lf 6241869851) (lf 141304157569248)) (node (lf 121508719730837) (lf 139100906021021) (lf 141302345474257) (lf 3440941)) (node (lf 11476983971) (lf 55531042021381) (lf 62129722712165) (lf 3514795))))) (node (node (node (node (node (lf 141839281831940) (lf 3457381) (lf 141839281831940) (lf 141839281831940)) (lf 55528894275619) (lf 125908377215173) (lf 68726792478765)) (node (node (lf 5436219409) (lf 1736788) (lf 5436219409) (lf 5436219409)) (lf 90673421238059478307602444) (lf 132505178579145) (lf 1007715)) (node (lf 10671562903) (lf 93091568025198314593337364) (lf 122060556427418) (lf 3187075)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 141302345375905) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (lf 15369412773) (lf 99135164195684672269221896) (lf 139104127639725)) (node (lf 82814444134824463330082835) (lf 7449468967) (lf 51132995510293) (lf 8389615675)) (node (lf 119307280507029) (lf 171527639564312) (lf 68725718556701) (lf 3178765)) (node (lf 14966841503) (lf 4228341807) (lf 107598678076773038304280612) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (lf 11879620745) (lf 1925325) (lf 925807)) (node (lf 46732801155093) (lf 62125695672337) (lf 6376022039) (lf 1153060608667254972)) (node (lf 10404368998033204142098) (lf 35738222026797) (lf 139103053717709) (lf 3375385)) (node (lf 106113677910173) (lf 35738356162593) (lf 7449894983) (lf 3293515))) (node (node (node (lf 918828892453707908) (lf 102265050841116) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 13758931085) (lf 111225898279994892218925104)) (node (lf 99516339626117) (lf 16174817457) (lf 53332287234073) (lf 8658067521)) (node (lf 51129505521677) (lf 68723570810925) (lf 53332690018385) (lf 3359011)) (node (lf 8264866511433774596240) (lf 1153027620231151792) (lf 1925227) (lf 3490135)))) (node (node (node (node (lf 10872832132) (lf 3408231) (lf 10872832132) (lf 10872832132)) (lf 55528894275589) (lf 117111747289221) (lf 68727060930605)) (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 130304812916909) (lf 132505178546321) (lf 811059)) (node (lf 31337759301653) (lf 103915996881045) (lf 53332555816989) (lf 3260675)) (node (lf 2080595991) (lf 139100905971869) (lf 9445746397715736690848) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113556504708) (lf 128107668906181) (lf 139104396091597)) (node (lf 84672462880915) (lf 16040468655) (lf 102762974708232082422267924) (lf 2072701)) (node (lf 720660063086346376) (lf 94905178124558541550600218) (lf 105181121531399715726917660) (lf 3244303)) (node (lf 35736342749209) (lf 106115691405471) (lf 107598678076773038304034852) (lf 3547567))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (lf 127555161342088) (lf 5436448837) (lf 16108085482)) (node (lf 86321931657363) (lf 11879702701) (lf 1540279456575832086) (lf 8657952863)) (node (lf 102814874558611) (lf 33539064504349) (lf 8265136760400524181660) (lf 3522841)) (node (lf 123708011454623) (lf 96716463925156082222497824) (lf 1612349146718060582) (lf 3211601))) (node (node (node (lf 1302673) (lf 102266124582956) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 8707854109071898083468) (lf 141303419347121)) (node (lf 6641530511650192507012) (lf 3557187619) (lf 123709622395033) (lf 70926889525313)) (node (lf 85837127663780156267462668) (lf 106115557187741) (lf 106390194929471083827036192) (lf 3227943)) (node (lf 2617548835) (lf 1613893) (lf 7449960491) (lf 3277149)))) (node (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (lf 15369281699) (lf 1026937276964839556) (lf 59930162339885)) (node (lf 14027071633) (lf 8707709976289488486564) (lf 1080987069898653840) (lf 8389566549)) (node (lf 48932092846101) (lf 12148048020) (lf 53332555767885) (lf 3350935)) (node (lf 6375596055) (lf 9298023808194401632412) (lf 6778806307) (lf 3277113))) (node (node (node (lf 1188963496839159812) (lf 3506547) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1368227) (lf 1044953874766045380) (lf 139104127590573)) (node (lf 29139004465171) (lf 16040583343) (lf 121510599237781) (lf 114852675792889672121417788)) (node (lf 972865490711117960) (lf 105015911211163) (lf 121510733455517) (lf 3457297)) (node (lf 35736342732817) (lf 12819325087) (lf 129757943210180) (lf 3408201))) (node (node (node (lf 9887652997286160605188) (lf 3441023) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 32438613270563) (lf 7315497029) (lf 62129856946257)) (node (lf 117108525670547) (lf 16174686383) (lf 6510288981) (lf 1720445434587889758)) (node (lf 120409073901723) (lf 68723570860061) (lf 794719) (lf 3326235)) (node (lf 106113677893777) (lf 96718788228421268019740704) (lf 7047258185) (lf 3424597))) (node (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 62128917192781) (lf 8892402629997261095088)) (node (lf 7822230220957683957892) (lf 1482805) (lf 123159866572952) (lf 141304224686273)) (node (lf 121506572230805) (lf 139100906021045) (lf 123709890961617) (lf 3244331)) (node (lf 87650737709102135901454371) (lf 46734143692805) (lf 16040943787) (lf 3440993)))) (node (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (lf 12148121765) (lf 44535120453641) (lf 139104396091627)) (node (lf 1543675923) (lf 3288719399) (lf 745555) (lf 7852433461)) (node (lf 84628054252200188107210760) (lf 1564823) (lf 53332555702301) (lf 3514795)) (node (lf 12819112095) (lf 35738356244511) (lf 59930162520101) (lf 3440955))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (lf 15637733541) (lf 1044953874766045320) (lf 9298226494919463764140)) (node (lf 29139004497941) (lf 62125695688749) (lf 120960776315028) (lf 139104127525053)) (node (lf 32437539397651) (lf 103366643761306) (lf 123709890928797) (lf 3211543)) (node (lf 53330676293657) (lf 35738356260913) (lf 129757741613220) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318601250) (lf 14832771277) (lf 111225898279995991999184976)) (node (lf 117108525703317) (lf 106114751766673) (lf 6510288921) (lf 1720442135247568958)) (node (lf 1286173) (lf 35738221912093) (lf 123710025195679) (lf 3522845)) (node (lf 123705863905425) (lf 141300197744829) (lf 16175145189) (lf 3359063))) (node (node (node (lf 3288473609) (lf 1572928) (lf 3288473609) (lf 3288473609)) (lf 90671650296583557193433100) (lf 62128917192721) (lf 1007733)) (node (lf 2080579607) (lf 33538930286613) (lf 6376087579) (lf 141304157569216)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 123709890896033) (lf 3457325)) (node (lf 93469629776035) (lf 11953940561512800755716) (lf 68727060930667) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 117111478853765) (lf 68727060930661)) (node (node (lf 82209907429036952849055752) (lf 1835104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130304007577771) (lf 132506252353741) (lf 1007699)) (node (lf 10671546515) (lf 93091568007182266614972436) (lf 1810525) (lf 3195139)) (node (lf 1302559) (lf 139101174472861) (lf 9445746397716005191888) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 99135754527523827993837576) (lf 139104396091621)) (node (lf 10134659219) (lf 7449600047) (lf 102762974726248130400632900) (lf 1007723)) (node (lf 88520954929289) (lf 1531963) (lf 68725718491165) (lf 3195149)) (node (lf 1318945) (lf 4228341791) (lf 107598382910851810972958756) (lf 3440961))) (node (node (node (lf 13490069641) (lf 3441021) (lf 13490069641) (lf 13490069641)) (lf 96768164659336) (lf 1925339) (lf 7584210991)) (node (lf 29139004465157) (lf 62126769446929) (lf 6375923735) (lf 139104060407996)) (node (lf 10404369013426501148690) (lf 35738222026781) (lf 121510330736797) (lf 3408153)) (node (lf 123705863954589) (lf 70922862583841) (lf 1612349146718289990) (lf 3342667))) (node (node (node (lf 385041) (lf 105563585773596) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 15906611405) (lf 141303419347177)) (node (lf 117108525670533) (lf 16174686353) (lf 123709622493385) (lf 8657969249)) (node (lf 85835946946058649289785356) (lf 68723570810909) (lf 106390194929471084095537232) (lf 3178789)) (node (lf 8265006124671624773776) (lf 1153027620231151776) (lf 7449976939) (lf 3539287)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 10773348923200854310916) (lf 125908377182341) (lf 62129722466349)) (node (node (lf 11879456905) (lf 2064508) (lf 11879456905) (lf 11879456905)) (lf 103915460010125) (lf 132506252353681) (lf 679987)) (node (lf 31338296188951) (lf 103366241058964) (lf 68725718605909) (lf 3285391)) (node (lf 4228112411) (lf 139100905906333) (lf 9445746396616225063072) (lf 3522869))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 119310502109321) (lf 139104396091565)) (node (lf 1220629) (lf 11745452199) (lf 102762974726246480931749908) (lf 114852675792889672658419804)) (node (lf 972865490711134356) (lf 94905178115550791936065562) (lf 123709890978005) (lf 3260687)) (node (lf 53330676293663) (lf 12953575599) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (lf 127555161325704) (lf 6241787981) (lf 16108085422)) (node (lf 99516071190675) (lf 106114751783085) (lf 1540282755513368598) (lf 8657821759)) (node (lf 120409073885339) (lf 68723570860085) (lf 1826911) (lf 3195163)) (node (lf 88521223381137) (lf 96718788228421268288241712) (lf 1612349146315407398) (lf 3342673))) (node (node (node (lf 1433745) (lf 1409068) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 1712209) (lf 132507057660081)) (node (lf 7822122132367603810436) (lf 3557187603) (lf 123159866671304) (lf 70926889394241)) (node (lf 85837127663781805736230924) (lf 139101174472891) (lf 106390194929469984315408416) (lf 3260711)) (node (lf 2885984291) (lf 46734412161093) (lf 109412288176133265261609002) (lf 3318163)))) (node (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 598087) (lf 68726792233005)) (node (lf 14027202705) (lf 8707709974640019669132) (lf 696403) (lf 8389566517)) (node (lf 84628054144109948558278664) (lf 103366241058964) (lf 68725987057749) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 9298010295745849426076) (lf 876643) (lf 3309881))) (node (node (node (lf 1188989885118226436) (lf 3539315) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1433767) (lf 972891882211803272) (lf 130307497500845)) (node (lf 46731190509587) (lf 8781505959783715651750) (lf 119311307415701) (lf 114852565098911132447113276)) (node (lf 1269787) (lf 104466222637226) (lf 139103053766813) (lf 3490065)) (node (lf 53328528777233) (lf 864796144299262110) (lf 129757943210148) (lf 3424585))) (node (node (node (lf 9887797112474236461060) (lf 3473791) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831877675) (lf 7315628109) (lf 62129856946225)) (node (lf 117110136283283) (lf 12953460909) (lf 5973385289) (lf 1720445434587889726)) (node (lf 837756402579759250) (lf 35738221977645) (lf 6510338079) (lf 3391773)) (node (lf 123705863938193) (lf 96718788228420168508112928) (lf 7584161865) (lf 3473749))) (node (node (node (lf 2214731789) (lf 1474612) (lf 2214731789) (lf 2214731789)) (lf 1417261) (lf 62128917192777) (lf 9445818464107209818288)) (node (lf 7822230220957885309060) (lf 31339638579237) (lf 6376104027) (lf 141304224555201)) (node (lf 103914654638229) (lf 103916399599773) (lf 141302345474265) (lf 3309867)) (node (lf 11208532131) (lf 55530236715013) (lf 130857723322538) (lf 3473761)))) (node (node (node (node (lf 11074084997) (lf 3539307) (lf 11074084997) (lf 11074084997)) (lf 11611185285) (lf 44535120437257) (lf 132507057873069)) (node (lf 1812127763) (lf 4228259887) (lf 679955) (lf 1024123)) (node (lf 84628054252200188107194376) (lf 1368215) (lf 68725987057693) (lf 3522821)) (node (lf 14966595743) (lf 4362592315) (lf 55531981545509) (lf 3522875))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (lf 11879637129) (lf 876621) (lf 1957999)) (node (lf 46731190542357) (lf 62126769446959) (lf 118761551593620) (lf 140754468831452)) (node (lf 50029725442067) (lf 104466155389082) (lf 139103322218701) (lf 3227927)) (node (lf 53330676293649) (lf 70922862583869) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 95118293049477) (lf 1245208) (lf 95118293049477) (lf 95118293049477)) (lf 96218878664867) (lf 15906513101) (lf 111225898279995991999184944)) (node (lf 99516071190661) (lf 132504104607917) (lf 5973286937) (lf 2105473)) (node (lf 18143888236565) (lf 68723839311917) (lf 15034212510) (lf 3522847)) (node (lf 123708011454617) (lf 141300197744817) (lf 15638241481) (lf 3408215))) (node (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307651620) (lf 12396644407632368042000) (lf 958563)) (node (lf 1252017190694215698) (lf 31339638464533) (lf 104576584825608357357961242) (lf 141304157438144)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 141302345474209) (lf 3522861)) (node (lf 1351717) (lf 11953940565911115702276) (lf 62129722712109) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e2448c2c3079d 0x15442b44893880a 0x152c22448958a1a 0x1a0425848978a6e) (w 0x33c00644a98952 0x12c618883130446 0x3244cc1f90019 0x1ca44dc2130446)) (q (w 0x1e020e3c1d7038e 0x1e1a3c0c729107a 0x1a94358489d908a 0x1c6638c8788913f) (w 0x1f02450c53b0d7d 0x1422087091072 0x229642287d29147 0x229e29985450891))) (q (q (w 0x20123d5c7210f55 0x22ae3c588a99056 0x14384c70b0e11 0x1c1c41f872a8e17) (w 0x1e9a456c00500d6 0x24433d48af9076 0x22c62ee82e7049e 0x1ffc459c8511015)) (q (w 0x22de4228842916b 0xf4435988b98f4a 0x22f642287a49177 0x22ea45fc8b907a1) (w 0xbac18248bb837a 0x230e38e87d89183 0x16da462c719108d 0x12b2463c62b0456)))) (q (q (q (w 0x82418148c987da 0x17404c48cb86ca 0x233e28f8568919b 0x1cce03587150e65) (w 0x1c8a468c05d0531 0x1ac01b8729107a 0x234e4168690806f 0x1aca0eec1dd00e5)) (q (w 0x34425e48d58a4a 0x2366461878c91af 0x1acc41688511081 0x21143a348db8d22) (w 0x1c843c747878f0e 0x237642887a28f1f 0x21543f0c83b0fc1 0x23862a486c691bf))) (q (q (w 0x2152471c5550ad1 0x213a472c80f1076 0x23a63ff88e790a2 0x23ae28c81b90ad1) (w 0x213a407c83b101d 0x23b636b88dd91ba 0x2092477c0d70625 0x22dc41348f191ce)) (q (w 0x210c42287f291e7 0x1fec3fc48438ad2 0xf5a47ac7a90ff3 0x152436148f79172) (w 0x23ee29e84bc91f3 0x1104395883f0f7d 0x214441248fd80d6 0x240647387f091ff))))) (q (q (q (q (w 0x23741e949038daa 0x1dbe411876e920b 0x163a401c83b1005 0x13ac44249078912) (w 0x242e27688869213 0x1a42486c4890879 0x1412487c4970d32 0x20fc3b949118aba)) (q (w 0x245611082469227 0x245e27580d10261 0xc0448cc89d0f49 0x247631a86c09237) (w 0x1dea45ec8bd1001 0x33c189477b9076 0x1dee3bd8788923f 0x1cf4490c83f0e9d))) (q (q (w 0x249624b84ac9247 0x249e1b3851f02dd 0x10f421d845b0829 0x24ae31786c09253) (w 0x12c4496c2130621 0x20064228800925f 0xb4c0394827904e 0x1df6415877c9263)) (q (w 0x1c843ae49339092 0xb4c11b824c8ebb 0x24de1d78320926b 0xaae155819d00e5) (w 0xc8249cc7fb1095 0x8dc49b493b846a 0x201441587d6926f 0xeb61d68072927b)))) (q (q (q (w 0x91a49fc8ab0b51 0x10142dd4941846a 0x251641588489287 0x24ce14289330d61) (w 0x1aca4a3c4d31249 0x22d42e549498d4a 0x1a7c30986b09297 0x1a6c34e8882929b)) (q (w 0x253e1c583109107 0x254623184610d7d 0x254e10e82db049d 0x255616d862f0cf5) (w 0x19d24abc6270b6d 0x246418549598bf2 0x21143ab495b87ae 0x257610b894e8eaf))) (q (q (w 0x92a4afc6350b6d 0xac40394961842a 0x21cc34c88748563 0x1a7444248739106) (w 0x2364184487590ee 0x13b40e981329107 0x259611b807292c7 0x93a405c8ff1015)) (q (w 0x210247fc24d03ee 0x13b42c7496791ce 0xe3444749698912 0x1d624b5c695125e) (w 0xecc19047598e32 0x5cc19f496d846e 0xb340394173866e 0xac60ce82b092df)))))) (q (q (q (q (q (w 0x25c60cc8339067a 0xeb24b9c5550db1 0x1d640b343ab8756 0x110438a87c6875b) (w 0xed419c47158e86 0x98c19e47438296 0x25d610882468eb3 0x12b24bbc21103f9)) (q (w 0x246a38bc7170fa6 0x1f4e4ad83d70d06 0xcda38ec71d0eb5 0xdc419c475b8766) (w 0x1efe3df84409237 0x2b24adc6131265 0x191432e4979829a 0x126428784ae92f7))) (q (q (w 0x25fe20285b492fb 0x1ca3adc2610eb5 0x260e3ad89818e86 0x1b524c2c6890d65) (w 0x20ec3ea49878c92 0x1b624c4c8470fab 0x1aac194498b8d12 0x263e2c885c8931b)) (q (w 0x1a3c2564991845e 0x264e06284e3060a 0x2656213807f0845 0x211a4cbc4970995) (w 0x231435849999076 0x266e175834f0612 0xc0a4cec69f0d61 0x1b6a4cfc2eb0686)))) (q (q (q (w 0x11024d0c6450aaa 0x10ea382c7050f7a 0x12fa01fc03f080e 0xb5403947bd81c2) (w 0x213c428878485ab 0x268e0828072909f 0x1ca4d2c40b0891 0xda418849a78126)) (q (w 0x76c17183e89353 0x26b628081589357 0xea419c49af8152 0x1f7642887dc9363) (w 0x26ce34e80c50615 0x25324dac5330981 0x1a14358494d8d26 0x22e41e749b78b4a))) (q (q (w 0x7760e581dc9373 0x16ea457c8af0e91 0x1fec3a549bb8812 0x26fe0308298937b) (w 0x1c3e220870f0f85 0x178433d47c38fda 0x49e09382469383 0x24924e1c0c50959)) (q (w 0x17642d649c587e6 0x214441649c787e6 0x125c256890f0fa2 0x16442d1482d8b22) (w 0x27260d883d0921f 0x27223e0c7c10881 0x23d42b749c9868e 0x273611283109397))))) (q (q (q (q (w 0x109a4e7c2a904e1 0xc4a4e8c4c107da 0x22ac18449d381d2 0x27562c885c69157) (w 0x1e1c08f49d7882e 0x1cae395806a93b3 0x1d22390c7210e99 0x181c35847499076)) (q (w 0x24e43a5474d8d26 0x20164a288048e97 0xb243c0c78100d5 0xb7416780728593) (w 0x251620b85ca859f 0x199635888f30cc9 0x1adc4edc9890955 0x1a3c25549dd8d2a))) (q (q (w 0x243a4f0c30713bf 0xc8c185490f87e6 0x23061a788c093c7 0x12aa4f2c6870955) (w 0x228a4f3c6950a2e 0xc424f4c5970b32 0x24f42d149eb86e6 0x125c26b83f3095a)) (q (w 0x27be40285a493db 0x27c601084310095 0x1aca4a4c34f1291 0xc524f9c9e71312) (w 0x14124fac3210476 0x152425e49f78a66 0x270e34e89c293f3 0x27ee17583430609)))) (q (q (q (w 0xc124fec5f90d8d 0xc5a3c3c11f0f0e 0x1a0c4c2431786e2 0x1f1e3e38440930b) (w 0x1a944ffc51f0d65 0x280e46c84aa9403 0x22cc4204a05860a 0x282616b83e4940f)) (q (w 0x932505c62d0d7d 0x20e43d84a0d8092 0x20f438180048f63 0x1740e781848e07) (w 0x1a7c37186d8941f 0x284e42386ae9423 0x154624e85510991 0x2856175834f0611))) (q (q (w 0x93250bc3190499 0xa4a50cc2e7008e 0x16da50dc21104c6 0x17d41374a1d844e) (w 0x1a3c17c84ac943f 0x1e244cc86b29443 0x16d24ccc3050f13 0x125c2664a238bb6)) (q (w 0x1acc34384a6944b 0x1f6449c86b8944f 0x24e61b683388fb3 0xc12514c0430131) (w 0xb8c4984a2b815e 0xec41d780729263 0x28be0248132945b 0x1e22518c02701e9))))))) (q (q (q (q (q (q (w 0x119c2dc47898d3e 0x125c25545b988c2 0x28d630f86769467 0x233251bc69f0db1) (w 0x140419c48cd891a 0xb7c0ea88cc8a03 0x1cbe411872e85bf 0x2662466c69f0d65)) (q (w 0x266634b83670192 0x1d86394883d0ec1 0x106e2b3841b0991 0x9323b0c76100d5) (w 0x17e433b4a39845e 0x28ee36b86af0c7e 0x28f62ad855911f9 0x16fa51fc1590671))) (q (q (w 0x99419b4a418c56 0x4d2522c3771487 0x276c3594a478092 0x1acc462830a9493) (w 0x277e4ef83049497 0x1dcc0a2800304b5 0x1923a7c83f0e9e 0x28a409a84690046)) (q (w 0x122c2c447738086 0x143848750949b 0xb440394709828a 0x214446942d185c2) (w 0x24e04982aa91a7 0x1e7a155c8510f31 0x1e7e19587998f5a 0x21144294a4f909a)))) (q (q (q (w 0xe41234a518f36 0x1c1e383800494a7 0x1aa4ccc5251331 0x2794359472f8e5e) (w 0x263e322898e94ab 0x287a0bac175135d 0x1a544be42b38566 0xfe275803e92fb)) (q (w 0x2522460c6971181 0x178450c49498d2e 0x24e61d48938935f 0x232a50ac6971429) (w 0x1b9c4d048cb8d26 0x271e34c89c69343 0x242250cc6831441 0x1a5c4cd4947928e))) (q (q (w 0x27b634c89ec9337 0x20b24c9c69d1325 0x136c20d482d8d32 0x1c4e38980048837) (w 0x12386c70d0009 0x1c6c00d40058e22 0x6e38f801a8e23 0x1aa38dc72d00d5)) (q (w 0x1cc4035471f8e52 0x1ca639b808680d7 0x292043c735010d 0x1ce4052472d8e76) (w 0x65e3af8196814b 0x11020fac76503e9 0x1f2422c44418f8a 0x13fe3f484fe88b3))))) (q (q (q (q (w 0x17ba398c8190bdd 0x207c2f74735903a 0x1ce640b85ee8e6f 0x1a422f7c81b0bdd) (w 0x20c4348473b905e 0x1d9641b86908ebf 0x1a423e2c8350d21 0x214405246919066)) (q (w 0x7d642881f4814b 0x1ce227fc85109fd 0x20ac3dc473990a2 0x1f2641588108f73) (w 0x21a3f4c82b1051 0x20ac39a40879056 0x1eee3fd87ba8e6b 0x1c423f2c7fb0fc9))) (q (q (w 0x1fec39447118ff6 0x1e6e422879a8e53 0x1cc2396c8450e59 0x211439d4731908a) (w 0x1ede41d87b68e77 0x1dfa3afc83b0ebd 0x1eb400d477f8f5a 0x65e3d681968037)) (q (w 0x1c9a38fc83d0e3d 0x20fc3f54727907e 0x1c1e41f87068f5b 0x1cfa3dfc83f0f7d) (w 0x20e43b6473f9072 0x1c36411870c8edb 0x1aa002c7ef0009 0x1fbc220406b8fde)))) (q (q (q (w 0x1d563d087548883 0x1c4a3b4c7a10ed1 0x1a944cd47138f42 0x1fae1bb89828f43) (w 0x1d9c3e08611041d 0xcea3b3c7030e16 0x1fbe1d580730296 0x1fee08081510159)) (q (w 0x2442408c59511a5 0x2620aac1550a5e 0xed419d40398072 0x10cc25f433b8296) (w 0xbb4177870a902f 0x11424680989033 0x20760a683389037 0xea41b582d707c5))) (q (q (w 0x208e0218072903f 0x40c3fd812d12da 0x8d40fe482981a2 0x20be13182111057) (w 0x2342418c2d912dd 0x17f447e483386ee 0x1741494835857e 0x22bc08f483786ee)) (q (w 0xd1c1ae886c9073 0x16dc23184109077 0xd14432483d8b76 0x22b241dc83b10c6) (w 0x13f4384483f84a6 0x214631c8448908b 0x96a488c8e70dad 0x23f2002c0050eee)))))) (q (q (q (q (q (w 0x34c189496f88ea 0x266e30489c69307 0x271e34e80c50609 0x39607280d30019) (w 0x12aa50fc0250019 0x16640fa4a218936 0x18bc36241f584aa 0x61252cc38514af)) (q (w 0x16442e54a5b804a 0x297e32286d694bb 0x1aac1cf83cf11ba 0x298e46f84c894c3) (w 0x1aac52f4a658daa 0x29a6355897294cf 0x1d12413c8270cbd 0x1fe42b44a6b8fba))) (q (q (w 0x29be053810894db 0x29c6355839f12e5 0x29ce31986210891 0x16a253ac8a90b49) (w 0xe8c38d4a779012 0x24641e84a798742 0xb3a53dc9fb073e 0x29f61f583e70762)) (q (w 0x197a53fc6210d8d 0x191453388f191e2 0x288e2018a229503 0x2a0e24c85090955) (w 0x2a162fd85930b49 0x29f2543c6450da9 0xe7c5334a89870a 0x29ee1a18a7a9517)))) (q (q (q (w 0x2152546c69d018a 0x1f242e34a8f8ebe 0x191c36b4a9190ae 0x27ea549c6ab074a) (w 0x13dc2554a95818a 0x65408c4a978932 0x18d43634195835a 0x6b41ce83d09533)) (q (w 0x64383876a9537 0x1c3c3f6852c953b 0x12ac22984ac8a5b 0x11d428a856688a7) (w 0xbc440883fc88eb 0x1f1c38287130f5e 0x14b6229852c8e1f 0xf423d7ca970956))) (q (q (w 0x20461a387ed8372 0x271a54fc8190f81 0x12242c54aa185d6 0x2a9631386be9547) (w 0xf42553c46f0b11 0x1842364aa9837a 0x96e2f6825a88db 0x1c6a555c4530f8d)) (q (w 0x23445164aad8376 0x2ac63ee84cc955f 0x2ace290860b0d5d 0x14a255ac18d0655) (w 0x110441045298f86 0x2abc1f146198c32 0x1f042ca870a8f87 0x2abe32485c69043))))) (q (q (q (q (w 0x23520c4c1890655 0x1cea55bc6a506aa 0xf4255cc2f10b2a 0x320c4c39d0312) (w 0x126c256439d804e 0xb7616e88d09577 0x234642387d5094d 0x12a642387d50951)) (q (w 0x22ee34a85171175 0x2af609d81a902d1 0x249255fc4d91465 0x260c006492589b2) (w 0x159a431c8631583 0x234435949039206 0x1a5424c850f1587 0x5143aa87c6958b))) (q (q (w 0x1d56194832b0bd6 0x129a563c32b013e 0x2ada564c5a30d16 0x1a5405f85250952) (w 0x1ac4479865c8953 0x2b2e2aa86d48cbb 0x2b3645488490d61 0xc4411482171581)) (q (w 0xd84438886d10ca 0x8a61a0835b06be 0x21b64ce88f30cbd 0x1322479c8f70d71) (w 0x3ec45648f78d1e 0x9b40fe48ad81fa 0x127424f88a29583 0x2b460148412959f)))) (q (q (q (w 0x12f2569c4b9097a 0x264a56ac53d01ba 0xc424c9c89d114a 0x108a56bc21d06e2) (w 0x22cc3dc85c70caa 0x27b449287d10fae 0x1a642c884e3082e 0x1bac554465587e6)) (q (w 0xb5617382d493db 0x7ee15781fb04dd 0x1f4c1eb80111071 0x22e435840118182) (w 0x20e6161860d07a6 0x2fc29289db156d 0x236418249db8d2a 0x8a61a482289553))) (q (q (w 0x255a55bc1af07a1 0x84c00649578bba 0x2b6e3f2881295b3 0x273256ec1b30231) (w 0x29ac08c4adf8702 0x3ac0064a6b8996 0x234c3c24ae181ae 0x24f649e84a695c7)) (q (w 0x1324572c8a50fbd 0x1464573c4970956 0x75417183ea95d3 0x3c400380f695d7) (w 0x3de373897a81e3 0x13244bdc6871595 0x204c40787e510aa 0x202c2e34aed8b8e)))))))) (q (q (q (q (q (q (q (w 0x2bc645284aa95df 0x19ec33882ad0ca1 0x2bd645985c695e7 0x16aa57bc7ff0b22) (w 0x11f44b74af98d16 0x2bee20387bc92df 0x4c257ec5330979 0x2bfe07084bf0042)) (q (w 0x23f2580c68b0b8d 0x3e40994b038d52 0xe8415f83d4960b 0x2c2624b84c8960f) (w 0x15a581c6a71605 0x253a02bc71f0e4a 0x23d42b64725843a 0x25bc35386d691eb))) (q (q (w 0x1a142e3465b8cb6 0xb3c1f2494f94be 0x12bc2d086b6859f 0x1e3c3e888410612) (w 0x133a2d0c76511a6 0xd7c1e74b0b95b6 0x2c3e1be8310961b 0x275a588c3ed0b45)) (q (w 0x174c4c749d78c8a 0x174c32289d4931f 0x1cfe39f80fe93ab 0x2c4e3fc841b094d) (w 0x2c562eb84170851 0x267204ec09d01fd 0x281e30389d7140e 0x297c58bc8e50b99)))) (q (q (q (w 0x181c2ec86649633 0x2bc657887f28ccb 0x233a45ec8bd07a5 0x17cc13a4b1b8366) (w 0x87c02f82990526 0x74013824a84eb 0x2c7e3c78302963b 0x1aca590c8e71421)) (q (w 0x3144f348439086 0x145c4f94b23892e 0x190c47e49f3892e 0x10142df4b258c8e) (w 0x2ca635086b0964f 0x2cae15f883511fa 0x23f2594c5fd1651 0x2cbe1d08b2d8746))) (q (q (w 0x1564322841714c9 0x1b844ce4b31893a 0x2cd628384aa9667 0x280a59bc22f0b9d) (w 0x261435989c70d0e 0x1f544ef4a03818a 0x280c42688470f1e 0x28b41674a03818a)) (q (w 0xc12167c1d5038a 0x1c6c38388190162 0x30440c4b398e56 0x278a59dc9e30606) (w 0xc8c05e81b113b2 0x2cfe3e487d6967b 0x2c625a0c8b70fbd 0x1a8c3594b198c8a))))) (q (q (q (q (w 0x15445a086b29687 0x239c5654b418d46 0x2d1e06e84ba968b 0x2d2652f864511e1) (w 0x1c1a5a5c50f11f9 0x1b5a5a6c0b30186 0x3a447d48f191e2 0x1b644808568969f)) (q (w 0x138428b85689203 0xfd42564b51837a 0xb1c305883496a7 0x2d5646e89ec906b) (w 0x26725abc06f0095 0x69c1f44b59900a 0x6f437783d696b7 0x1a8430286b096bb))) (q (q (w 0x2d861008b3896bf 0x15b25b1c22f0495 0x1ca03dc07f00f6 0xb6c4df407f838a) (w 0x1fe0ea807e96cb 0x2d9e2a5862d0d8d 0xc125b4c2050e15 0x83440c8707016a)) (q (w 0x1bcc4aa4b6b840a 0xfb449f830a96db 0x2dbe25e84b9015e 0x2dc609a819b0261) (w 0x2d0a5b9c1050265 0x27bc4a64b438a26 0x2dd6081891693df 0x91a410c5931041)))) (q (q (q (w 0x1a2c2d14b77845e 0x18043584b79895a 0x139c48346a18d42 0x281634e8a04920f) (w 0xcaa5bdc0a90a09 0x18742244b7d86a2 0x6644d3462d8c5a 0x29863748a60934f)) (q (w 0x2bb4342868b14c9 0x2bb620b84db0aaa 0x1f9426486870da9 0x2dfe40788551026) (w 0x11ec4738a3d0db1 0x1ac4332884108e6 0x23c432186470d26 0x23c634f86070bb2))) (q (q (w 0x2e0611382150019 0x27fa5c1c32307a1 0x147c42149ff8d3e 0x924047824a970b) (w 0x2e1e2928abe811f 0x1c64461884714a9 0x63c07f4b898f1a 0x156427f84d1146e)) (q (w 0x63e47387dd0d3e 0x21b442083c11221 0x13fe34f8645133a 0x2446097801d0265) (w 0x1b525c5c26703f9 0x174c32280f70aca 0x21243f4884111ce 0x304018811e81ef)))))) (q (q (q (q (q (w 0x2e360d081088acb 0xe0443d839f10f9 0x1bac4b94b8f86ea 0x2e4e023824e9723) (w 0x2e562c885d30b91 0x1f9442a897b0995 0x19145ca8813101e 0x22cc5ca497b8aaa)) (q (w 0x25325cac6451082 0x6cc4214b97916e 0x17c43284b998a3e 0x1d2e3a581169737) (w 0x1f425cecb950d5d 0x1a7c5ce4b45968a 0x1a544f94b9d8c0e 0x2e7e2fc867a93e7))) (q (q (w 0x1692578caf10ad1 0x236a5d0c5910ba6 0x211c40185ab0946 0x181c5d044a38d5e) (w 0xea41f24ba38d26 0x2e9e30989dc974b 0x2ea625e80d70019 0x2c8c5d5cae5132d)) (q (w 0xc22591c4e10aaa 0xf8a5c4c69d1712 0x2ebe1b68bad80fe 0x2d663038b591745) (w 0x2afa5d8c37f0625 0x1f744528997021a 0x2ece2b487f10fe6 0x2eca524c6951491)))) (q (q (q (w 0x2ece26e86950a2e 0x279a5dac35f1299 0x2ecc089810f1756 0xdd419c49e7892e) (w 0x2fc2928a489757 0x14943ec84aa9767 0xc4a3ecc695017e 0x1a4c5ac4bb786e6)) (q (w 0x1a4c303886c96b3 0x279e2aa89e69773 0x2bc60dc851915e1 0x93a22fc45f0929) (w 0x9ba5ddc041044e 0x192c36b4bbd8c6a 0x7cc1184bbf8742 0x31428b8b889783))) (q (q (w 0x2e360558b8c9713 0x2f0e237802f0871 0x2e225e2c60d1339 0x6025c4c4e105d6) (w 0x1b8c4f34bc780ba 0x17d419f49e789ba 0x202e405865e9793 0x1ad635c867d0d69)) (q (w 0x93235cc0a70981 0x2e8a5e5c249003e 0xc52566c607159a 0x2f362d480af03fe) (w 0x2f3e124808f05d1 0x104a5e8c0d30629 0x118625f84bd08c2 0x289e45288b7144d))))) (q (q (q (q (w 0x2b22487c699121d 0x1adc42387d51006 0x8244558ba09593 0x1f944034bd38c12) (w 0x149405f89dc97ab 0x1f943e249dd892e 0x1a7c37186d48f8b 0x2e4434384c897af)) (q (w 0x1a642d44bd98aaa 0x16444a24bdb87e6 0x5340c149458baa 0x11e42b64bdd86ee) (w 0x2f863ee84c897bf 0x214a52ec5d514b9 0x259c5334b97972e 0x19143738aec97c7))) (q (q (w 0xb4c03f4be58bae 0x28225f3c3e507ce 0x18245d04a09870a 0x92a5f4c69b0412) (w 0x24d2047c08f0096 0x9225f5c06f0096 0x8dc1698beb003e 0x2bac5164beb926a)) (q (w 0x3540064aeb97ce 0x16d25f6c0e717cf 0x2fc62028bef8bbe 0x2f2c12482110019) (w 0x11c171824c97e7 0x2e344d84bf5945a 0xe6c43d832106de 0x2f5c36d86ab111e)))) (q (q (q (w 0x22cc47389910daa 0x2fe64fe865e97ef 0x223c4b78385053e 0x1b6c28386a70d52) (w 0x15a42b686d517ae 0x203c08780fd10aa 0x1fc4117899112f6 0x19142e98bf7104a)) (q (w 0x25be26e810b0dce 0x15242b481b310d5 0x22141c286c70a0e 0x2e8c24b85f9111e) (w 0xbac0ff875f1742 0x21ec42a82470d56 0x28b41d489a1008e 0x1fc42c8869b0736))) (q (q (w 0x2fa443784dd05ae 0x174c0858bf70ffe 0x2c425d1c6e70c8a 0x141c36384c10bf2) (w 0x69c0cd856914de 0x158c1f283e30df6 0x21ac58d888e9623 0x265a58dc383070a)) (q (w 0x1aac17584970f8a 0x26c4588887b110a 0x2e8c19080f9171a 0xb5c2c8869b0ca6) (w 0x2fa443784dd1636 0x174c5fb87f10ffe 0x25bc373810b0c8a 0x2fdc3ff8be910de))))))) (q (q (q (q (q (q (w 0x22042aa86450ba6 0xc8c43e86e70216 0x25be10f8a528f8b 0xa623e2cbe50f89) (w 0xb8c5c94a538c6a 0x2c6e5f288809623 0x223c1a586971339 0x17e431b863310de)) (q (w 0x2fde06289249747 0x16ec442887507da 0x2fda5fdc5df1286 0xfb4202888510ea) (w 0x15a4089830897ef 0x1ae426585070d02 0x8ec278832101f2 0x2e8c24a8439086a))) (q (q (w 0x158c0858a2d17de 0x21f42ef84dd05d6 0x85400681ff0646 0x884437834b044e) (w 0x130406a886a8227 0x240c2b685070366 0x10ec21c84f108de 0x345fb8113008e)) (q (w 0x1fe45fd8215044e 0x1e3c45288b70fca 0x2a1c42d885310b2 0x137458d85df0c8a) (w 0x194c08586ab0aaa 0x1f1444486e70ac6 0xdbc37d411390ee 0x10e404a83e307d2)))) (q (q (q (w 0x223a24ac2e3008e 0x141c1a0836f0d6a 0xc845c686b90672 0x17e422f84390476) (w 0x342ef83a912fe 0x10d2481c227042a 0x240c5f784f108be 0x22dc5fd8bf7092a)) (q (w 0x177c1d4810b114a 0x29fc5de86c688bf 0x24dc49d85690a0e 0xdbc07c810f066e) (w 0x2f5c343888f0996 0x1f7c3f98853150e 0x13742aa864508be 0x1b9c2b186531636))) (q (q (w 0x21f41d487c51112 0x21dc089887b0646 0x22cc58084cc8227 0xea443d445f8fba) (w 0x1f0e1c187c2892b 0x1f162eb841708bd 0xc0618086830615 0xc2e2c885d50b49)) (q (w 0x280a341c45b0925 0x1a74377851706b6 0x1a04182490389c2 0x1d1c3ee889d099a) (w 0x105c26f81190e8a 0xfdc10685a89603 0x14e42244ba38d36 0x22bc08c4bbd8a5e))))) (q (q (q (q (w 0x2fbe31286c0915f 0x16a25fbc8b314b9 0x88c18a4bfb85fe 0x2bc0984bfd81be) (w 0x109c25680f9005e 0x1f743dd88c3099a 0xfcc2d487ff100e 0x125c34c85910baa)) (q (w 0x12b2403c4d7082e 0xfcc2e58b3f967e 0x1a6424b841709ae 0xfb42de4bff8b22) (w 0x5340064c018bf2 0x1a9412a83309807 0x1fee06887fa980b 0x214252cc6f514b1))) (q (q (w 0x13a456a4c078c4a 0x25c6036897095ab 0x29c2545c6e91515 0xe0c16e4a718dd6) (w 0x18a63148a2285bb 0x243a511c5df1775 0x1a4c350490f8baa 0x25be16c896e8d43)) (q (w 0x2a520fac2f103e9 0x1a545594a958d3a 0x2b163518ac49567 0x2d92583c6e9160d) (w 0x1bbc5a84b658c62 0x275e2e989d696a3 0x2d621aac3551401 0xbc46024a018dc2)))) (q (q (q (w 0x1fbe1b687ee96b3 0x1952546c3231519 0x1aa459846558bae 0x2cf61ac8b3c9663) (w 0x27ca13ac00904e9 0x1a4c5ce49f389aa 0x289e34a8a26973b 0x2ee2566c6931599)) (q (w 0x1b844364bb98dc2 0x20e6376883890db 0x22ea008c3230021 0x1a5450148bb8dde) (w 0x199634986649407 0x2de2167c383059d 0x1a744f04b798d32 0x2b2634a8ac893c3))) (q (q (w 0x13fa07bc6e701ed 0x1a542d044ff8dc2 0x63e24e818e8b43 0x2caa251c6950945) (w 0x1b9c32d4b2b858e 0x1f2c32284808cb7 0x159c041844d0e3e 0xa9c4cb81930ad2)) (q (w 0x212c3fc841b12e6 0x155442387d5094e 0x2b2c26a87dd092e 0x1a7c359884111ce) (w 0x64e28b86950dc6 0x2e72153c3231529 0xd7c41c441b8dc2 0x25ee373897a9073)))))) (q (q (q (q (q (w 0x4b2376c6ed1655 0x53c2824a958086 0x2e762f9833e9657 0x2eda3b0c7610381) (w 0x135c5244bb781b6 0x2e0a5ddc525092e 0x142c47e48ed91da 0x1a844ce86b30c22)) (q (w 0x1a5c59d4c058d3e 0x2c843d14b3b86b6 0x18743604b2193da 0x302e2f983369813) (w 0x1ada606c14f0671 0x1a9434b8a15118a 0x304630d85b6981f 0xd943098209181d))) (q (q (w 0x278645289e0981f 0x602609c5e10921 0x81c40c4c15829e 0x30663228826982f) (w 0x12aa510c0b31441 0x53c3ac4c1b818a 0x31c40c475986ee 0x22dc4c28304983b)) (q (w 0x1b0a60fc697113a 0x1f4a610c6c108ce 0x1122611c0bd0362 0x1743f54c258c6e) (w 0x30963118c24984f 0x223a4b9c69f12e5 0x30a6444888b0c0e 0x217a50dc8311435)))) (q (q (q (w 0x1c0c3914c2b818a 0x309c10882968e07 0x223a14bc37704c6 0xa5e3ac8297180e) (w 0x211c34688030b49 0x301e42986d68eb3 0x1aca616c35b0325 0x1b941e744a5894a)) (q (w 0xd6c18087190f4e 0x22a442389b6985f 0xc3a4dbc78b0e32 0x1b944ce4c3181b6) (w 0x2e8660c8ba09867 0x98c613833b1435 0x22e44a6426386ee 0x209a19dc35f161a))) (q (q (w 0x209e3048be90ba6 0x1dec13f48b98586 0x286e16088fc8ef7 0x243a60cc35b1865) (w 0x252e2c884171296 0xc3a5d8c0e91761 0x8c14c4c27843a 0x10b42094c33843e)) (q (w 0x130425e85b30056 0xc5e11583168b67 0x1fb261ac3750625 0xdec36247ed86b2) (w 0x192430c4c378a86 0x30ee07c84ce9873 0x2bc261ec9890d5d 0x299a61fc4970aaa))))) (q (q (q (q (w 0x1a1c5434905920a 0x310e06d83129883 0xf8a60ecc1d0601 0x2e341904c4583a2) (w 0x27f628389fc971b 0x1ac2623c287066d 0x149c35a4c498c1a 0xe2462146b58c16)) (q (w 0x31364c988529897 0x91a627c4170991 0x18344364c518246 0x145c5014c538586) (w 0x315e321873498ab 0x29e2448c3571121 0xe346214c598eda 0x316e1bc86c69887))) (q (q (w 0x270a62ec34307a1 0x23e44354c5f87e6 0xd041ad8359111e 0x31761cf8c5c98c3) (w 0x21bc445862f0d8d 0x113c2b64c63911e 0x1524447444f8ad2 0x21ba632c88510d6)) (q (w 0x319e1a083571532 0x10da204c4090019 0x2fbc2244c698052 0x31ae361853f0a62) (w 0x9323c4c7890605 0x2b42636c091012e 0x2b4625c84bd12a2 0x31be25c80290979)))) (q (q (q (w 0x32638c37b11f1 0x12ea4bbc96f12ee 0x14042244c7387da 0x39c20684ba8a03) (w 0x10361038b6081cf 0x23d60de88f507a1 0x317a2f5c5eb0c31 0x1bc41eb4b6189c6)) (q (w 0xc82378c2c3037a 0x3e462fc22f0736 0x1e2c2fc8a7498eb 0x236646c8b6094eb) (w 0x1ab41ac8c6518cd 0x101e20384ba98ef 0x3b263cc5310891 0x26dc1814c7b814e))) (q (q (w 0x3084299844898fb 0x151c0734c218d86 0x102c31b85be81cf 0x31fe1c3886a8817) (w 0xce2640c5071291 0x22c0f44c8386f6 0x32160bf81830336 0xa4a643c9a50b75)) (q (w 0x1862149c33104a2 0xe1c575433188ae 0x21e41a688669913 0xd641a1886490cf) (w 0x2344466486590ce 0xd5c48e886e90cf 0x37443548798682 0x322e283851f097a))))))))) (q (q (q (q (q (q (q (q (w 0x21fa022c04500e5 0x79a43fc4d509b6 0x8d44b04c8d80de 0x112429784b892c3) (w 0x18de2de86370c46 0x325a3c549168d 0x25d40064c8f843e 0x324b7c96f05b2)) (q (w 0x4b44bac0d9019a 0xde43604c91839e 0x269629a89a49927 0x162264ac1cf00e5) (w 0x8420885b908b6 0x8844af445b8b7e 0x257e04b80728b73 0x21e61ad8879111d))) (q (q (w 0x7260ed81c900e5 0x12b401780af0259 0x38401e8134992f 0x326e1b3886a9933) (w 0x1ca64ec36d10f5 0x103c3de4c9f9356 0x108c4ca84828f7b 0x328e01485ba9943)) (q (w 0x91a652c0c915e1 0x265401a4ca7807a 0xbc0964ca9884e 0xc4c1ce83109957) (w 0x88c230439d925a 0x2ad45634cad862a 0x26643478a48956b 0x31f2563c0c90d3e)))) (q (q (q (w 0x40c4bc4c7d8d2e 0x157c595862c92f3 0x1c043a186c7195f 0x329247cc54911f2) (w 0x21dc4428875092e 0x147c34b8842994b 0x229c6314cb18d3e 0x23745384cb39486)) (q (w 0x2c4a408c811196b 0x214c42c88a50fca 0x24644cf4b13892e 0x32e60dc8cb0996f) (w 0x265a65dc69f1775 0x32f62aa8a6911be 0x36c65fc3410625 0x33c06f800c9983))) (q (q (w 0x33160d785689987 0x1b0c363862f0e01 0x307660e8302998f 0x2c22664c2ef01fd) (w 0xe8c55b4ccb8aaa 0x33361bc8a98956f 0x333e0d581b50e35 0x28ca0dbc1b717bd)) (q (w 0x2e12519c5190192 0x5fa5c2c1b906c2 0x21944384cd18a6e 0x189c2ed85b690cb) (w 0xc84157833690e3 0xb041eb42af8766 0x1b0c5b3870099a7 0x53c13688970892))))) (q (q (q (q (w 0x9b61bd8c83066e 0x1b1c36186270e01 0x335e3a080fe99ab 0x1ca39fc73f14f1) (w 0x23e42774cd9941e 0x22944ef48f986f6 0x31724efc69d113a 0x237643d8a7111ba)) (q (w 0x32e61ad86eb1971 0x1fe447e84710acd 0x2d0442581af037e 0x155437588cd1086) (w 0x2b8c4cf41af8d3e 0x159e2928ac688e3 0x165c324873b180d 0x2d0634c8888958f))) (q (q (w 0x16441f9893d0b51 0x301e01e800c927b 0x8d40064cdb825a 0x337e25084ee99bb) (w 0xc82670c4a110e9 0x164439d496592ca 0xbac538888910a6 0x93443d85df0d56)) (q (w 0x1cc18d809312da 0x1240e781c312ca 0x14dc53988888127 0xb0c36186c1104e) (w 0x26bc44587010c8a 0x20bc1da886f00e6 0x24ec11a896d06f6 0x339600c89e899c7)))) (q (q (q (w 0x251c5418453013e 0x229439d83090656 0x216c429878f0f32 0xbac1a18a71197a) (w 0xe6c671887b0d56 0x33406c800d1276 0x21ac049812d015e 0x21dc2aa8497194a)) (q (w 0x12425086eb09a6 0x2cba049cce119be 0x93a4a3c6a70d52 0xb5440d88ff143e) (w 0x251a40dc0490bc2 0x222c4d08a8708ea 0x155437580751036 0x91c44b8a5a88eb))) (q (q (w 0x99c154826b001a 0x1cc11b83b3066e 0x29c443d837b08ea 0x1f743f087f110aa) (w 0x1554652899710d6 0x40c08281250252 0x337c024809301f2 0x24e25086eb09a6)) (q (w 0x223a135c3610325 0x24e0498877185a 0x73e02181cf0259 0x73c4b6837b1301) (w 0x70c66d447581ba 0x206e0e7893b12ca 0x206a4a3c6490e29 0x2f7a4c0c39b12f2)))))) (q (q (q (q (q (w 0x6fe32488fd037e 0x6340a2892301fd 0xcac2678551013e 0x216c42c87990fca) (w 0xe7c53882eb0686 0x57423a887b0d56 0x6362aa84d30216 0x23f458186491595)) (q (w 0x1d743fe44758742 0x804103870a9247 0x4e416581610612 0x23f43e08783032e) (w 0xf4c353864b0882 0xd6436c898b0db6 0x11d209cc78f0f56 0x15a422781390746))) (q (q (w 0x1f743f88895036e 0x105c37584cf0fce 0x4e60dc855517ca 0x8c4000803513a1) (w 0x189c44440018b96 0x65e2e885d50cea 0x8c405782010611 0xb2c0cb85cb0002)) (q (w 0x1c143c187710e46 0x141c23780018882 0x15a42b6844f0572 0x1f243f883d3036e) (w 0x1f743d5878f0f72 0x18fc32587e70fc6 0x2f6434286a70d52 0x1bac36c898b0db6)))) (q (q (q (w 0x2f944458555082e 0x22220cbc3590372 0xc2452e81ff12ae 0x1f9c3f1878f0f92) (w 0x3fc050849f0992 0x255a050c417013a 0x3452e8889044e 0x1cc3f887fb1166)) (q (w 0x1d043978075036e 0x24ec190822f0142 0x65c1cd83a30742 0x105c375810b0272) (w 0xd645f2888b0aaa 0xa742e740a192da 0x1efc3978649032f 0x11d607f873d0e82))) (q (q (w 0x2bb42e785d11471 0x192400045cf882e 0x1cc02185cf0c7e 0xae423a8069030e) (w 0x2f9444584170216 0xf4c1d1873e8003 0x127c283846f0002 0x15b4227868f0d16)) (q (w 0x154426481b70ad2 0x1f943fc87c9099e 0x215c3d5878f0f76 0x25b4050885b10b2) (w 0x155420b86eb0216 0x11d2000c3590372 0x6dc09d809f0d16 0xf4c19584cf0992))))) (q (q (q (q (w 0x1e643f287f90f92 0x215c28e850d0f56 0xbac480885b10b2 0x1bac355839f14e2) (w 0xd640dc8555082e 0x113c59686d880d3 0x1fc442a8895036e 0x1f743f086490c96)) (q (w 0x19f434084c914ca 0x6e4034887b0002 0x134c085818d10d6 0x242444084170dd6) (w 0x21ea04fc8850aaa 0x15545388a111302 0xed403940a181ba 0x73c4b689791036))) (q (q (w 0xe7c55a418d81ba 0x115c347818d10f6 0x233426785510992 0x1e6445b87e5133a) (w 0x28442d885310b2 0x1a7c34b8cb910d6 0x27c37f888f18c2 0x220420b86eb09a6)) (q (w 0x27e44285551212 0x1b645df86491659 0x6dc227867d1596 0x1bac0dc8139112a) (w 0x1f8442a87dd0fe2 0x4e620b8555099e 0x115c28583a3037d 0x23345088bd7177e)))) (q (q (q (w 0x318434f8697133a 0x21ac47c86ff111e 0x2154538887b0272 0x1f743f088b70fe2) (w 0x27c07c84cf0fbe 0x242444084170aaa 0x1bac0498877110a 0x70c039409389a6)) (q (w 0xf406c81cf025a 0x1b6462f85ca813f 0x22cc26486870d16 0x24c43e41bf8fba) (w 0x70e1ba892e8127 0x223c05089671769 0x87443786eb1886 0x38c18a82251112))) (q (q (w 0x6be28f81ae88eb 0x1e643f288f716f9 0x29a4355885b10b2 0x223c1ba8b8f10f6) (w 0x192c23a886b035e 0x175409b8aed0c92 0x226c4378889015a 0xc541a0821d044a)) (q (w 0x155420b80e30626 0x1bac269888109de 0x33040c9888e835f 0x9ac44745519886) (w 0x239c538887b0386 0x154443588eb0fe2 0x134c0d789090aaa 0x11d444241af8dd6))))))) (q (q (q (q (q (q (w 0x2e3c44741c392d6 0x21544678b9104d7 0xc4c3ee87e10fe2 0x155420b80e30992) (w 0x70c43581b909de 0x19f437584d31102 0xc520e1c1af0d02 0x177c11289611986)) (q (w 0x242402486991112 0x6be04981af0386 0x40c092889b0629 0x24e43e8093035e) (w 0x8c20d7c8e7037d 0x221a0dfc7070ed6 0x1f9466540938126 0x70e538841710b2))) (q (q (w 0x11d60ce8c8d076d 0x172e34e80c915d1 0x275a2e7c6e51975 0x1a0624b83f3167e) (w 0x20bc12382cd076d 0x91a166c2350422 0x3172391c2111062 0x3294435473f996e)) (q (w 0x1eee042856c8ee3 0x219240dc3750621 0x225447e4865868e 0x246418048eb889e) (w 0x23e608180ac91ef 0x1b1a4bcc48d0879 0xdec2a48b470b5e 0x22744c583028b5f)))) (q (q (q (w 0xf443d187a511ce 0x136c20b8b0a9303 0x30ec0d74997928a 0x9942fb41af8fba) (w 0x11c617584709343 0x274611381030019 0x3354360853714e5 0x2c6c4454a1186f6)) (q (w 0x22140e1887a943f 0x33409841c39102 0x2a3c5384a398206 0x296e43d86ab05d6) (w 0x1dc644284d50ee1 0x32547c8ff0019 0x17844bc4ab581c2 0x324c3128c2092f3))) (q (q (w 0x3252574c86f06f2 0xabe3a18133055e 0x16d24fcc0dd13f1 0x2c6e50e8b0b8822) (w 0x335435d85dd16ce 0x2f941bd8a111116 0x21fc44488810386 0x102235dc09313f2)) (q (w 0x177c21d840992c2 0x12451c8a119112 0x331a35dc0930d76 0x1f4443784a70a0e) (w 0x125c0d7837b0412 0x105c0e183f3100e 0x220444285550baa 0x1bac049887710fe))))) (q (q (q (q (w 0x9320e1c59b10e6 0x225a596c5e105aa 0xdec36186c11816 0x2cfc5968700967f) (w 0x1d0c157831d063e 0x125c52d804906f6 0x70c43b88850b22 0x27e435d859b10e6)) (q (w 0x85412341c38126 0x10142ef843a855f 0x4c402181e68d77 0x3406888290ff6) (w 0x21ec07c8957042a 0x2f9403481391116 0x1fee435810b09b6 0x2204439c0490d75))) (q (q (w 0x15543b887bd0ff6 0x1bac04988771112 0xfc54747fb8386 0x201fc5e105aa) (w 0x1a409c887b01f2 0x22e2000c10b09b6 0x25e444580698c8a 0x67441781e710de)) (q (w 0x4cc006893b08ea 0x4e6024891715fe 0x21ba01fc049007d 0x2bec00687231172) (w 0xc7c01f888b0c8a 0x12409c8103020a 0x1a6c3b880011102 0x1fec43b886b0aaa)))) (q (q (q (w 0x21f437580930386 0x4e645b89488003 0x634429887b1916 0x30b444286eb0142) (w 0x63620b88808143 0x1f7409a84cf0092 0x23344218841034e 0x1a7c34b86eb1916)) (q (w 0x221406e855506b6 0x223c05080f9185a 0x222c07b8c188387 0x1aec01f8a111852) (w 0x70c26d88810092 0x1a5c0508103020a 0x223c61688850d3e 0x11bc2f0843c807f))) (q (q (w 0x2a1c2b580491116 0x136c47387f91102 0x147c65c88411096 0xfc43581b913fe) (w 0x1a7c34b86eb0aaa 0x24c43b888f06b6 0x132a000c87d0002 0x4443403f9882)) (q (w 0x8bc44d82468003 0xb5407c8103132e 0x4c2050cb710262 0x222a07bc0cf0206) (w 0x37c41e413197ca 0x70e11285dd062a 0x221423ac6991389 0x2840d780af0fa2)))))) (q (q (q (q (q (w 0x1bac4408555082e 0x2842ea88808143 0x287c0e1887f1112 0x2860498001110e) (w 0x239c2e48685150d 0x1354442456b9166 0x10ec20489288ee3 0x2bc578440981ee)) (q (w 0x21ac18a8699092e 0x226c44288890aa2 0x15463b885550dd6 0x2ff420485df01ee) (w 0x24c00080a1110e 0xc545fe8ad88143 0x3dc05087fb81c6 0x221a050c0010126))) (q (q (w 0x21fe02481c3143e 0x154643f8551110d 0xc4c0cc817103cd 0x33c08180ad025e) (w 0x10c00080930aa2 0x89423041718142 0x12401e80e3062a 0x24c050817103cf)) (q (w 0x1fea000c87d0002 0x12fa049c1e701ee 0x2212050c4610056 0x2043dd41719682) (w 0x145c589897283cf 0x53c66845518aaa 0xd8445f88cc8f77 0x58425347fb8d2a)))) (q (q (q (w 0x24a4015843a90ff 0x196c3c182ca8877 0x2812035c08500d6 0x237c36d40858936) (w 0x1e0e1c78a568cb7 0x27a22b5c6450ad5 0x1a5c44748b98196 0x20463758810917f)) (q (w 0x16b248bc6931809 0x1e222d3c5a70cfe 0xd741e845ad8d2e 0x191441341b98372) (w 0x1eee1bd87ba8f13 0x25e634e80b91575 0x1aa042c0b90109 0x1ae1ea856f0542))) (q (q (w 0x222a4e2c5571989 0x87461849f994be 0x21bc1af8192943f 0x287c43b4a5b911e) (w 0x2be42534a1f90d6 0x3072547c8030faa 0x2aee395871b16d6 0x2b6618a82251959)) (q (w 0x232e46588c51299 0x2872578c0c90ec1 0x28742084af98c42 0xc140c48af095ff) (w 0x1eac3c7879907a2 0x298442d82c7057e 0x1ba435583431516 0x239c4a74af18d3a))))) (q (q (q (q (w 0x2aea4a7c6451166 0x29444c64b138356 0x2e455489789683 0x1d440a34aa98d3a) (w 0xafc592865e968f 0x31455f4b678e56 0x1ae03586d696d7 0x2dac3ea87f511c5)) (q (w 0x1bac0de82f510ea 0x217c443888509c2 0xbbc0424b6b8002 0x2dc61fd89c2810b) (w 0x21ba5c8c37b198d 0x21ac1bd8357198e 0x21ec5b585070a32 0x221c37581bd151a))) (q (q (w 0x2f7e000885f110a 0x180c00780570505 0xcdc437800d04a2 0x207447e8b9104da) (w 0x27b403e839b0742 0x1df43d3811f156e 0x1e343c58719137a 0x31419189e30fa6)) (q (w 0xdec66a888909c2 0x6f4546887b10d6 0x21ba02bc8870dd6 0x2f7c02b82091722) (w 0x21ac1bd8cd51112 0x141c28c85150a12 0x1bac546887b16d6 0x217c4438885037a)))) (q (q (q (w 0x15e17a88750002 0x217c1918903111d 0x221402b8001110e 0x9b644e89e080af) (w 0xa0e2a586390d8d 0xb2a284c5571649 0x190c39842cb8f02 0x14dc60a45158f82)) (q (w 0x189413282948a6f 0x271c60b89b28aaf 0x1c2c2fc85148e63 0x1a3417682ef0d8e) (w 0x144429180150d12 0x59c4e389b30a0e 0x3143ab889d13be 0x1c643d388908a2b))) (q (q (w 0x1ba419182a7073e 0x2acc5948b4a8f03 0x1c640dd8847119a 0xc8c37489b30fa6) (w 0x240e1ad869f018a 0x307c182850f153d 0xb8441949e1913a 0x14943fd42e18fd6)) (q (w 0x22dc5af89e093db 0x286e5af8a1a953f 0x142636b85090db1 0x1b1a55bc05710f9) (w 0x442f4b4b8c66 0x2e463758c3e96d7 0x2a3a5efcab710ed 0x2222547c44d08a2)))))))) (q (q (q (q (q (q (q (w 0x260c1ce4c05844a 0x279260bcbdf182b 0x5c45c849e58cfa 0x21ac05f8311044a) (w 0x2dac2708bdf182e 0x305e392886e9723 0x30b661a80a90739 0xb1c23e89cb07a9)) (q (w 0x272e2aa890088fb 0x14645c7887b0d56 0x6f427086eb10d6 0x2e441ba838d16d6) (w 0x14b44f24b9197be 0x27965c888868a5b 0x2d2a457c8af07a9 0x2714035454b8a96))) (q (q (w 0xd7c45d406b8dd6 0x2a3c50949c58d3e 0x1aba509c6950c22 0x11f4303850912ce) (w 0x1bac34f89010aa6 0x239c45b8a3a88fb 0x142634f87a30f4a 0xa5413282610ca1)) (q (w 0x22dc35785f90cee 0xb6c284806b10a6 0x11bc509847d1116 0x24042a986950ade) (w 0x21bc37585170d3e 0x19cc4198c1280d7 0x17e461489bf0cee 0xf54357863f0572)))) (q (q (q (w 0x239c3d588b70dae 0x1ac3f887fd0fe6 0x98c07283171112 0x21bc43d886b043a) (w 0x22ec3fd83410692 0x223c34f85170d2a 0x1bac42f84e1037a 0x217c4e2888e80d7)) (q (w 0x98c072406b80d6 0x21bc56b887a88fb 0x9dc52d4509873e 0x1bfc43b806b0a12) (w 0x1ae0008ab713ca 0x1ac42f89e7111d 0x2562035c9e50002 0x22dc36b86af0c7e))) (q (q (w 0x1a7c3d187a511ce 0x154e315867a8a13 0x15be56b892d10c5 0x233465f80af157d) (w 0x1bac3f988a5116e 0x15ba357c5170d2a 0x32fc1148311004e 0x8a61a0835f06c2)) (q (w 0x15be1b8822b0621 0x1ae1dc84a100d5 0x1abe357855516a1 0x2daa37fc3410621) (w 0xe7c43d47f38772 0x21bc23e886a8ff7 0x1abe35787f288fb 0x21da419c0e510d5))))) (q (q (q (q (w 0xee42508ab70d5e 0x223c40d887a8d5f 0xe7c45dc1ff10c7 0x256603586af125b) (w 0xe3443585191395 0x223c43186ab0622 0x13840de81ff0dd6 0x1fcc4ac806b0d5e)) (q (w 0xee42508ab710ee 0x53464280ac80d7 0x86e10d85b68d5f 0x221a3f9c1bb0e55) (w 0x85c258495980d6 0x85e42f831110de 0xe7c43d837110dd 0x183427f4217842e))) (q (q (w 0x21a61dd886912cf 0x28c3e3859711b5 0x1ccc385849b027e 0x144029804f14f2) (w 0x330c0b7816903d6 0x1d741d183a1015e 0x1a7c29286b3109a 0xeec1e183150d2a)) (q (w 0x21a2051c85f042e 0x91c12582d50ba2 0x8d449d81050246 0xe6c06f80cf001a) (w 0xdcc051886a81bf 0x256a09fc39f10f6 0x1e54444872f009e 0xc945db886b044a)))) (q (q (q (w 0x4fc0ff82f510f6 0xf041d183a1073e 0x1a7c34a82170776 0x36c06f413f90be) (w 0x85c34a830f0146 0x247c44d885f027e 0x1732051c85f027e 0x135c20b8a2515b6)) (q (w 0x28c135831081b7 0xcdc054889881bf 0x30d41ba8bab004e 0xcda09fc85d10c2) (w 0x223a10bccc303f2 0x9ac43d8217186a 0xe7c1cd80df027e 0x191443640a38146))) (q (q (w 0x4fe2238a3e81bf 0x122c43585cf1101 0x3d416c805b1452 0x1ab425083b90732) (w 0x1494435405b815e 0x1cc5b984d31492 0x3406c801d00b6 0x8d424b80af0d3e)) (q (w 0x28ba02dc23703ba 0x173c524888109a6 0x40c066886b0a4a 0x1a7c11b81dd00b6) (w 0x257a02dc497015e 0x5ec0b9858f0552 0x20c416a83990dfa 0x4940908123048e)))))) (q (q (q (q (q (w 0xee402d8321020a 0x122c51440d98d5a 0x4fc02681fb05b2 0x5bc081833700e6) (w 0x1243ae813316e6 0x2924440884d09a6 0x21ac29285cf0d66 0x77424b869f0d2a)) (q (w 0x2bc11a8975046e 0x1bf404b858e827f 0xaa441882d505d2 0x48c19b8175048e) (w 0xce408281250242 0xee406c813f0642 0x1ca06cc87b0d5a 0x4b402180ad02a2))) (q (q (w 0x329c00641258206 0x40c43d882f1062 0x222a0a8c321020a 0xb542e8886f12ce) (w 0x1ca0bac2470496 0xf4021800d1716 0x40c082815102ea 0x4b2154c87b0642)) (q (w 0x3401e85cf863e 0x8d411b81dd024a 0x256406c82a9024b 0xe6c34a83bb0786) (w 0x28c42f839f10f6 0x173c02d813e81b3 0x256411b823b03ba 0x21ec1cd83bb0786)))) (q (q (q (w 0x364051885f073e 0x340fc817280b7 0xc2a07ac02701ea 0x22244a68613100a) (w 0x222a09fc88110de 0x10ec2f08889159a 0x87c113813f09da 0x5ce0ff869f003e)) (q (w 0x1241cc81d30269 0x7e409f833709da 0x5cc006882f042a 0x16c190810301ea) (w 0xee442f80d903fe 0xeec1cd89590942 0x1ab41cf80a310f6 0x174c5dc405b8d2a))) (q (q (w 0x31a400640d98c8a 0x4cc03980a70916 0x13b40248b73026a 0x17e42de439983ba) (w 0x12b4600865e8787 0x203445988a5104a 0x1a042eb85cd1112 0x105c26b84970c8a)) (q (w 0x20c62ea8bfe8b9f 0x22242e789571115 0x17cc58545cf9062 0x2a419f81fb088a) (w 0x8f401380f50442 0x2bc41888890b9e 0x220411784a110ea 0x256411a82370732))))) (q (q (q (q (w 0xf044ac888f024a 0x3d61cd839f10f6 0x23f2092c507154d 0x171c228847b0b2e) (w 0x175c59886630cbe 0x22222e7c4170c8a 0x12ac23a8507154a 0x1bcc59f886b0192)) (q (w 0x1f243f485cf1116 0x28943ef87e3114a 0x173e24b84d7082e 0x21ec4178c8f02a1) (w 0x222a0a8c3210206 0x5444378789165a 0x220427680491422 0x41443b888f0b9e))) (q (q (w 0x3d419080f90206 0x2564250885f10ea 0xf041d183a10736 0x16c1cf80a310f6) (w 0x1efc28786b280b7 0x214c30585fd116e 0x1a542eb8a5f09fe 0x1aac45d40a38d3e)) (q (w 0xb0c3048b491742 0x125c26b8c4e81eb 0x13fc1e48b488783 0x312c43543c98d3e) (w 0xd8446a45cf90de 0xd7c5e2485d8d2a 0x174c30383c890c3 0x217443085ce90d3)))) (q (q (q (w 0x1a5452f8853116e 0x243c44445cf8d3e 0x1a5435888471006 0x18442ac84409133) (w 0x28dc36b890f0c92 0x210442388e71006 0xe2450f48bb8d3e 0x2ed4435886f11ab)) (q (w 0xc943cb88bb10ba 0xbd442f805b1112 0x70c44548bb8d3e 0x128420c88bb0387) (w 0x22ee02d885f0b9e 0x124486c5e11219 0x222c4adc4ed123f 0x173c45d895f9102))) (q (q (w 0x173e42f805b12b2 0xe2c258c95d0961 0x8c44738bbe9177 0x11d441881eb0fa2) (w 0x257626b80af1986 0x14444598aaf0f7d 0x16a449e87ff0a46 0x105c4ae831503fe)) (q (w 0x12840b8849709ae 0x22241f985d50b22 0x17fc307844092bb 0x175c1618b311692) (w 0x1aac26b895d0386 0x21bc3b7837510f6 0x1e543cb892f10d6 0xc9462187250f26))))))) (q (q (q (q (q (q (w 0x217c02d84a1111e 0x1e4e20c85cf05ea 0x171a3cbc2c107a5 0x14c431646d18da2) (w 0xdd4360c6c30d82 0x259e37986ab10f6 0x174443d86091501 0x3dc20483751422)) (q (w 0x1245fe892f0586 0x22ec276886f12be 0x1e5a204c88f1102 0x10223cbc35d036a) (w 0x256425085cf0f26 0x2eea204c85f00b6 0x234442e45cf86c2 0x1123c9c6950a4a))) (q (q (w 0x7740978135020a 0xbdc416404589da 0x70217bc80705fe 0x1bb41e986630106) (w 0x2094420855b10ba 0x299430587630f46 0xf2459880a3129e 0x2862051c6450bae)) (q (w 0x210442388d30faa 0x28942ad8cc88383 0x125c3ee81af11a6 0xf243d98ca08793) (w 0x18443df873d0f9a 0xfcc44c8ac50c02 0x22242c888690baa 0x128443a805b0ac6)))) (q (q (q (w 0x134c43b835b0d3e 0x1d8e2048959082e 0x16c4ac85630145 0x28e20b84970d3e) (w 0x1cf4006809b01fd 0x1c562908714905b 0x704177898501fe 0x85441641c191a6)) (q (w 0xfbc2dd87bf02e6 0x20b6250887507da 0x265404e87170f69 0x125c3df8a3d0e7a) (w 0x2b0a38bc55b0ab2 0x192441687170a42 0x2efc36b85590ab6 0x1f7447381af144a))) (q (q (w 0x21d442f805b12b2 0x125c34f84a10812 0x33465547b5882e 0xfb400684270206) (w 0x16dc2da8173042a 0x306443585f903a6 0x1ed43d9884110ba 0x222c2ee84170d3e)) (q (w 0x134c4ac885f0146 0x102443a887706b6 0x702468c7630942 0x156c32485c1105a) (w 0xf0451286d70ab2 0x16c4ac87dd11ce 0x1284204887510be 0x105c24b835b0d3e))))) (q (q (q (q (w 0x5341c981848383 0x40c06680ad08ca 0x854110800d0822 0x74c2db85b502e6) (w 0x1acc43585f90a0e 0x704420885d1832 0x28c44585dd11a2 0x25641dc84d30ec6)) (q (w 0x128443a841910be 0x21dc1ad869f0d5a 0xfcc17b43938812 0xbc51c42f789ae) (w 0x8541f6800d084e 0x17e42db85b502e6 0x210442e8c1910d6 0x177420b87b50f66))) (q (q (w 0x222c34f82f71112 0x217c1c984d70146 0x21d443b835b12b2 0x4ba232c4a10812) (w 0x8540068103019a 0x17e40e985b702e6 0x210442e8c1910d6 0x22242ee84650382)) (q (w 0x135c051888b05ee 0x256434f835b0726 0x102443a887710be 0x2fec23a40a38942) (w 0x16d20b9c59107e6 0x319a0e0c5dd0c4e 0x2bca1c9c8790aee 0x28742088445090e)))) (q (q (q (w 0x1bcc232c6270382 0x17542eb88891116 0x6ba2e0c4190ba2 0x1b4634288b30da2) (w 0xbb43a0876f0461 0x234c1e48a5d177e 0x105c24b88b311ce 0x1ffc0b943c98b22)) (q (w 0x2bfa3b1c3c90fa2 0x177431381c112a2 0xf0c5b347b58de6 0xc2403381ff0787) (w 0x27a43b580b90462 0xfb41fa83ef0f7e 0x19e2cc85970d1a 0x12b44bc84731171))) (q (q (w 0x171c2e680670846 0x20942ad87c900cf 0x215c3c287b30fa2 0x297c598894f14ca) (w 0xe4c3da888b0c8a 0x106402d87631112 0x134c250887510ee 0x10244ac8417092e)) (q (w 0x83c3cb83c28ed7 0xc243d7800303fe 0x1cf43b4809d01fe 0xfd41f787bf0f8e) (w 0x325c213420f87da 0x3e44b681dd041e 0x2dfc3f2855b144a 0x222c32285c71026)))))) (q (q (q (q (q (w 0x5cc44483930f6a 0x1ecc3e887ff104a 0x1b4443d87850f46 0x1a1435386a90d56) (w 0x125c20b876b0d12 0x16c4ac856309a6 0x21d443b841910be 0xe4e44784a10812)) (q (w 0xbf617e8b3518cd 0x20942ad87c900ce 0x215c3c287b30fa2 0x297c598894f14ca) (w 0x22243da888b0c8a 0x106402d89590ec6 0x1284204887510ee 0x19e20b84d7092e))) (q (q (w 0x108c25381dd0249 0x289407c820f12da 0x2dfc3f2854f0ab6 0x222c32285c71026) (w 0x5cc44482fd0f6a 0x1ecc3e887ff104a 0x1b4443d87850f46 0x1a1435386a90d56)) (q (w 0x135c20b80670d12 0x223c2e08393092e 0x106443b88750146 0x16c4ac85630942) (w 0x222a033c40910be 0x40c508890d10d2 0x27e2051c04909da 0x2174420890d11ce)))) (q (q (q (w 0x1a7c051896310d6 0xe62051c04909da 0xc741da82cd12da 0x21bc175815110f6) (w 0x174c5f489910e76 0x191443b83b90b22 0x13b4024890d1116 0xe4436141259002)) (q (w 0x4cc2c2857d12da 0x28e42dc843d0732 0x28442ef800b0206 0x12427683b91112) (w 0x215c3e4812482e7 0x24344458a5f10a6 0xe62092c4ed0092 0x21bc1bc882f0eb6))) (q (q (w 0x494355887b00d2 0x125c486888b02e6 0x13b402480a3111e 0x19c43b888110ea) (w 0x217c02d89590942 0x10c09a405b8812 0x211c401890e80cf 0xba2051cbb50c26)) (q (w 0x21fc19541258916 0x168c5bc868d0d16 0x83e34f879282e7 0x4bc021810100e5) (w 0x228a080c1dd026a 0x171a166c05100a6 0x1f4411888b3054a 0x330c23a883103d6))))) (q (q (q (q (w 0x164426b8417015e 0x180c32485ee854b 0x1444401870504ae 0x7fc49e85a90a46) (w 0x16441f982a5062a 0x135c0e1888902e2 0x12844af84190b82 0x310c435888b12ce)) (q (w 0x1dbc24b88bb10de 0x21ec19287950f22 0x217c17a86c106ea 0x1b342e342a59116) (w 0x1f7445982fd8782 0x134c20b84750fa2 0x1f42192c59100b6 0x135c23a86c915ea))) (q (q (w 0x1704192841705ee 0xa9443b885f0942 0x1b7c37486e5111e 0xbde02d859112b2) (w 0x125c1e086cb0d21 0x16a43ff88a90fba 0xfcc17b82ff05f2 0x21dc25088750b82)) (q (w 0x1ba4372888f054a 0x16c2c889590dbe 0x22242ee8464854b 0x12844ad8881054a) (w 0x1b94447888b10be 0x256402d86df0dd2 0xa96112895680b7 0xbde42e839f17c5)))) (q (q (q (w 0x2de217cc9891249 0x1ac442387d51006 0xbfe34a860707e6 0x2232192cb1d011d) (w 0x22621c9c6e50dd2 0x222461488690776 0x223c34f86e50d2a 0xbdc43543998ca6)) (q (w 0x15bc1c482f790f6 0xc4427f860d10de 0x175c1cc82250452 0x1b9434a832310ee) (w 0xe6602d888f0d3e 0x174c43483bb09fd 0x1a544448c290dca 0xbda1ddc653111e))) (q (q (w 0x86c43780e50ade 0x1a7c37285f90c1a 0xdcc5c3886a8437 0x239c3ea8a8b10f6) (w 0x86c3588841108e 0x8a434f86e50d2a 0x89418a80af0622 0xeec2ef832310ee)) (w 0x16c44783991102 0x437 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033958553),(2,32038231518424479794610180),(8,2596366326361586457937370323034117),(13,130868728892618215167950853),(27,2656538328690782707716),(28,7674638256168252833925),(31,115465033922666384537092118),(34,1013420428755148948),(43,1008922877648969781),(45,46733606723608),(51,972865490711117969),(52,4722875445157237792813),(53,123151812567105),(61,106390194929471083826520073),(63,106114550341789),(66,27808540860932401333182483),(67,128451320029296518781566984),(71,8560190061397178253444),(73,118761551470745),(78,1252017190694215701),(79,783712657094131845),(80,8412688192242479046804),(81,38690238368596857486581805),(82,124824616366432827151122451),(108,563012082606768176),(109,4058752117311491325974),(111,37783212016548400826122288),(114,99516675235989),(115,972894631258988677),(120,954862087519273109),(122,30076379860107181799238622957361676333),(123,972877035583201416),(128,8302007706356590739603),(137,810710061843685401),(146,594279228645980206743346856108),(147,6494001601654664929431),(152,16106922057),(156,15385161086951720706101),(159,564561110551370627648386990116),(168,855779048097521722),(170,1013430326977323167),(184,15302557813),(185,2182528097081382433867332140755900727396506468460079308829),(186,28581769195461987918279136837510856761),(196,53175488824961706233567976411357397023),(198,1638471),(199,8377323499660220884590817867661330),(201,68725986992188),(202,693275137234948523123475161108),(203,13208364206615817494575),(215,15237587122817306656838),(219,871548476862227118710610698257),(220,792320314347832162433081122845),(223,207187025617633284),(224,139104396026052),(225,8449563658843287920752),(227,123706736386205),(228,106114550341785),(231,707149264204234897),(238,123706736386201),(243,106390194929471083826782225),(250,15237276342003666550819),(253,128654404575399),(263,316950432235930115561633619997),(267,57430913249739247784763541),(269,1134969234209120313),(276,99514191454269),(301,10994759392781251469346),(305,102815948365981),(309,103915996545087),(310,1032469801304868079467978063892),(314,56826376503412194704334981),(321,1139523418284466333),(329,427425893280732122700422724603726981906458),(331,842268249014116476),(338,139104396026037),(339,11363577191111498047513),(340,31572532185976537069169254380534710329),(341,3383611),(343,1031421082832494728),(344,105014837387408),(345,131403183644834),(356,2361403943108284235792),(357,4132291374184401190928),(358,32039854836401617724653581),(359,1153027619090079901),(360,132503030833310),(362,16174686366),(366,8707732492637753811089),(367,72845197092188885391384712),(368,8892393595856011690141),(380,14056941448457261096980),(382,886468436045637726882295783494),(383,174245343525688410133942157300823287627796),(384,11363464596172608667668),(389,13134604257418382221348),(395,1031427131153162388),(402,8560190061397178253461),(408,33853944816854227898548268),(413,316950432715455378489612828717),(426,114852675792886372848066589),(457,138554572283969),(462,12617949330),(469,106115691405456),(470,93391733318650081631698956),(480,188022797279305),(484,4605278128341517151976466521967296910157324312),(515,8117540287063193190533),(517,8560320691627646886052),(518,419247151069618309790499222616880334446608),(525,563012082607030310),(541,70126110225840184923299976),(544,222658218901580),(551,106390194929471083827011616),(553,102762974708232082422341652),(556,126941195970631135958433804),(557,321265106630472611427003724952807366983817),(559,15237506058023611187222),(560,8412688192242478907524),(566,71334740861516989100040349),(568,2474741203356326139298259531112484),(570,12544240882069075992596),(574,842272646120177692),(586,12953575482),(593,1427417854162338036340689111753177456894574613),(594,7707632599821125209425767154810901),(596,316950432235930107864447950873),(600,1139514071965868185),(640,8634071634176657293499),(644,53340161966051278317704281276914827326),(650,312059557667761262465512568800634204197565239360962585),(660,32040076413534074370097180),(662,3791295484243432176718360948802385194491543572),(667,76472638611309125105328268),(677,1139536613564973213),(680,316950433269001830184572756030),(681,77380144830940816776495277),(683,76473228907119484884852900),(690,693273021061321341265286209541),(691,316950432235930103466200309789),(693,15237587127765780119590),(695,125906632220845),(720,170161456236170985723697901083265981628436),(723,13134568226422339960868),(726,316950432383391463865967853604),(727,626468088256976651637409161369),(729,8597173647378352480404),(732,139103792046253),(736,1139534415010799689),(741,29319919509904116033167389),(743,316950433490308707625879183380),(757,33853944789827131434958891),(780,33853944816854227697106988),(788,132506520756425),(790,139104396091610),(795,69219305180665320205295780),(810,4169419070954866417684),(813,1544805048315002942),(814,21270183535851543029125133690326351932),(818,2596457951153642076648368861839408),(832,35063018187896851006038036),(833,1080978822957408400),(848,14020102025498220863548),(855,4543804502870635901818507262853267),(858,114852675792884722238455837),(860,990909029164441747),(861,1031443076219478152),(864,1153060609002840252),(872,15237587133263338209350),(886,63140865388220205011102408398063673374),(888,792315780876008606474164346905),(895,12148047933),(897,145687572529156),(899,216056316706820),(900,27202085455049552476389380),(901,218255339962372),(902,220454363217924),(903,4605269960567587193850556039180399830630547460),(904,129659803073003585993244677),(905,224852409729028),(906,10293846201363709247573),(907,10597068951717819286626081007325696212289009680407),(908,3449141),(909,217706389553168),(910,3514653),(911,213858098855952),(912,3547417),(913,779214005940240520),(914,16980025517),(915,3219725),(916,129660245848911147956273160),(917,215507366297616),(918,126033542186047456325828627),(919,220455168622608),(920,983017481616919004014505730073),(921,224853215133712),(922,128452869835063674763231274),(923,130568490019389275818967082),(924,124826092376219787239112746),(925,15385134060406556999730),(927,316947711304168647370381492256),(929,103366643671197),(932,3449113),(933,115153431089379335219609608),(934,114852675792889672457035836),(935,7971249444725963217195511197171739),(938,3501383072076922298810711849723603158101622802),(939,3416349),(940,115154464449364470645809188),(941,103366643802285),(942,3547421),(943,15532708012996233412658),(944,29015916919841163728584720),(946,15938536382617843548210),(947,2535571103424877847793002120101892),(950,3252519),(952,14227873881),(953,4482947375374627096552869110947985),(957,93393504332192393950740516),(958,3481901),(959,3547437),(960,34155290643372219738464281),(961,9445872508950931677341),(963,19275590939496133135402816916963885064),(964,4722875445156432445485),(967,3547445),(969,2596457951152719667388188522455069),(971,96718788228421267281387537),(972,3547451),(973,3416379),(975,130870721258093759498174490),(976,38690238400107759884599316),(981,3547457),(982,3219805),(984,3252549),(986,9335137994716412018888),(987,3449161),(988,3481929),(989,9335038892430503157908),(990,1031443076219084933),(991,216061149134924),(992,217710416576588),(993,71333744593204226374762653),(994,15237519572121028206614),(995,224307486343244),(996,3481959),(1001,2596309379608474481973849087016980),(1002,3449173),(1004,2596457946921479298736985873817625),(1006,3383639),(1008,3449175),(1010,3514711),(1012,3481969),(1013,102815948316816),(1014,792320314347832162433081188381),(1015,7121285481251126616208),(1017,14462540113055049826329),(1020,3514721),(1021,12482781247),(1024,3416421),(1025,3449189),(1026,3121509),(1027,7969682546116556038180),(1029,108505815185863076356096048),(1031,3449191),(1032,3578961118364252438557),(1035,8597142115583354110089),(1036,218256615301124),(1037,139100771754148),(1038,855787295844049043),(1039,106115422855328),(1040,3726688208735562776580),(1041,95668116070537),(1043,38689795687280279854383149),(1044,959369535705784467),(1045,11409850531),(1047,12550774947),(1048,454910296507858964),(1049,99516675170332),(1050,37783101318059661837344798),(1051,56523776100114064710279313),(1052,309521886338996882511407456288),(1053,837764099160416317),(1054,8560320691077555454084),(1055,146090526637718666236546646020),(1057,21270183535851542438757256940415844384),(1058,28713242729567838944772100),(1063,3137845),(1064,1139541013557887149),(1070,114852675792889670577692701),(1072,114852675792886373921857581),(1073,99516809183290),(1074,58035302341031319535329309),(1075,2596457949339478525431283525910588),(1078,309520072839573508968824668208),(1080,1139543212245459108),(1081,1031443076219478169),(1082,14228553845),(1089,103065206037017355815780372),(1096,792320314938127972791786840109),(1097,1031445275444158665),(1098,106390194929469434559201309),(1099,139103926198429),(1100,564539348152596590448851099708),(1101,12148056210),(1102,3416373),(1103,114852675792886373586272315),(1104,1153060608667295957),(1105,3911115109376611991556),(1106,3416405),(1107,139103926198485),(1108,3481957),(1109,107900909315475872514605076),(1110,1697253590914048327684),(1111,21269432945554720837013209443140288532),(1112,9445818463007228067985),(1113,3383655),(1114,2941285),(1115,3416445),(1117,139100369035417),(1118,107901352059856588154208288),(1119,16912392245),(1120,11363757331797856657428),(1121,3514709),(1122,3121461),(1123,1085495068914524333),(1124,102765963206874462404886548),(1125,316950432715432857192739782701),(1126,14020102025498824769596),(1127,871548477895258300936769241117),(1129,15237560107816880586802),(1130,6678500563740323643420),(1131,990910679572750483),(1132,93393246190384046278090777),(1133,2596457951153752743608609910784050),(1134,56219773415448028010422304),(1135,3137879),(1136,1139540462392541341),(1137,12987084341976316444704),(1138,3137895),(1139,3383679),(1140,3137893),(1141,479138842422789521978099931972568738930704),(1142,2596450519884857842440373899886617),(1143,117110606307475),(1144,316950433158339371892944109616),(1145,21270183520993843931095401662654054432),(1146,21269615559049534883946869228933939225),(1147,11843079942089057009684),(1148,84672664207507),(1149,1013428677709635732),(1150,3911115109377417396240),(1151,127555161317512),(1152,316949525873647335812071145504),(1153,170160459558530867678161821278641015996441),(1154,316946804609817449396808581152),(1155,77380144799410671918325920),(1156,119310501748820),(1157,119310501748832),(1158,1085491219751575688),(1160,972865490711134341),(1161,3219755),(1162,1031421083302281352),(1163,7707632599820350360592532994506768),(1164,2629941),(1165,855786745685713050),(1166,1153060608197230765),(1167,1085491219751575705),(1168,3219739),(1169,2892061),(1170,12544308434413077864468),(1171,703187724824866011978448142348),(1172,70126110225840184923062404),(1173,1153060609002537133),(1174,815219706637574181),(1175,12617949337),(1176,12953460894),(1177,21270183535851542844432479982553694220),(1178,127556302266504),(1179,12953444502),(1180,106115422724250),(1181,12752019606),(1183,93393799678285097522987044),(1184,96768030433416),(1185,1044961021927170212),(1186,196819359965222),(1187,153389321896012),(1188,14020102025497213886517),(1189,3984965149813551734822),(1190,14020102025497817874477),(1191,15237587127765779923006),(1192,140754468577477),(1193,1085495065693233288),(1194,9445872508951737270445),(1195,139104396026020),(1196,15033081921),(1197,132506252288153),(1198,534972734553397930395691778340015967838237),(1199,123705326698568),(1200,127558718087304),(1202,104464209068176),(1203,1139543211976859771),(1204,77380144799410671112683673),(1205,815237854485454933),(1206,12550791318),(1207,779214004799283336),(1208,103366643687583),(1209,1720445434789109822),(1210,89070979195029),(1211,779216205164724369),(1212,12544182333623511719955),(1213,4169419077552942923798),(1214,12544348970109400285204),(1215,1062977070777934025),(1216,21270000924825052278116832158268293152),(1217,103366241001619),(1219,1720445434587865182),(1220,3121493),(1221,1720445432708448307),(1222,11584834534455804051498),(1223,196820165500966),(1225,1032467685131204872661195202585),(1226,99135754527523827993837585),(1227,3726679203735130128406),(1228,316950433490308698279225212957),(1229,107598567364772951415431204),(1230,14020102025498824900668),(1231,93091568047717962198982692),(1232,1071986469458370733),(1233,95667780509840),(1234,8634107672321068671133),(1235,97318457319579),(1236,106115422920868),(1237,1153027620230865041),(1238,995382389537726610),(1239,132504641388689),(1240,106115490078874),(1241,93090424327065744601022489),(1242,1139531116543770772),(1243,6267581517961635212378278287867940),(1244,115154906977544363202510896),(1245,1044961021121560709),(1246,3514649),(1247,71334187369106840803901597),(1248,9445818463005819084976),(1249,102761941677051505598177305),(1251,93090424327065744601137177),(1252,792320313167227029267520135193),(1254,15369470133),(1255,1053944579265757355),(1256,1031415035250024599),(1257,117110606307485),(1258,196820165500998),(1259,196820165501001),(1260,93392766444406249623814152),(1261,316950432235930115561029345305),(1262,309521886043736398336352296985),(1263,1032469801304868081667202785300),(1264,4649879619237038901625805421880126757304172548),(1265,762606125446910048283285200916),(1268,445905846233350148),(1269,102816485245085),(1270,316950432125159568130907045917),(1271,21270183520993844373979409909257969700),(1272,1049447025274388617),(1273,38690238463179047536394260),(1274,855783445070250121),(1275,1139532766214004890),(1276,1720507007641796670),(1277,93091568047717962198982676),(1278,139100838273117),(1279,114852675792886372848074781),(1280,563012082606768164),(1281,2596457942085776020266374278848537),(1282,1866199586675567109017255218135060),(1283,316950433269073896575777447996),(1284,1153060605781328045),(1285,1153060609002799309),(1286,1044945626281066649),(1287,66497856833785376866992273),(1288,972888030229626980),(1290,11363757331797655191572),(1291,1044940128722804872),(1293,4237315833064222333890592887781456886658080798),(1296,102762974726248130400165907),(1297,125907571703941),(1298,1540279456777158678),(1299,1032480683002335215376782622780),(1300,7674638256168789745804),(1301,93092785762510957781098546),(1302,12953575568),(1304,7822230225905956069522),(1305,102762974748766128537247773),(1306,77380144857965713075601581),(1307,1720445434789085246),(1310,477433792404242448),(1312,8892375604548789969060),(1313,1058450378654703789),(1314,1058450378587480221),(1315,972888031169290388),(1316,2596457951152867254853227287904276),(1317,21270183535851542254136674022431424532),(1318,68010268698602296885641361),(1319,115154685603103580226994202),(1320,3137851),(1321,76473007546184552854880396),(1322,63145226135999178799854289615189409812),(1323,9445872508950931800237),(1324,1139543211641413805),(1327,1720445434587914302),(1328,4169256927623446462512),(1329,1724930340235657286),(1330,38690127728669760684703814),(1331,1720445433983516731),(1332,1720445432909774907),(1333,232759326779201260784242049044),(1334,129662016957052695708631072),(1335,86871620378773),(1336,210013230997563),(1337,139104127590618),(1338,93398263844395780231938084),(1339,130568268631434944645201956),(1340,217707664891920),(1341,316947711304168647370381459476),(1342,1153027620096811168),(1343,1139539913710731452),(1345,102762974748767778006278164),(1346,107598678099292685909925924),(1347,1720445434587914334),(1348,1153060605781188768),(1349,210014304739387),(1350,38688762466927079143505945),(1352,1724939137402552390),(1353,1720445433983492143),(1354,720660063086346385),(1355,102762974739760578751537172),(1356,1139536614571606189),(1357,792320313167218022068265410585),(1358,1328599825708761106),(1359,4649879619237038849629603098486195888878419972),(1360,93090424327067394069930009),(1361,77380144799411771899715744),(1362,1153060609002873052),(1364,217903139096921180044232376339),(1365,8276064952579355475497633100480532),(1366,14610114065644726239257),(1368,1860035030119137302),(1369,114852675792889672456904781),(1370,959355791340642450),(1371,123159530962997),(1372,126035018222852164209303587),(1373,51177630847315308589780836995687489552),(1374,703177749821822150881258446868),(1375,12544308438262509412372),(1376,1058448727910678691),(1378,38690238323562511285649468),(1379,38690127755698504871690290),(1380,20771662155537440301522509057554415676),(1381,1720445434587889761),(1383,477427195334377476),(1384,77380587534779240031101128),(1385,8412706208291128705224),(1386,123709353599129),(1387,12550840493),(1388,972894630923640980),(1390,693275741697817783197606526996),(1391,139103590424757),(1392,117110136389781),(1393,11400637340485293850674),(1394,2810197),(1395,35062317171089653396717588),(1396,1153060607123480620),(1397,140750441906333),(1398,576521232423067721),(1399,1661888742619365446),(1400,18777292762253341275872366427405434904),(1403,1607845547090944070),(1404,1139539913912131717),(1405,972894630990520453),(1406,1139531116745236628),(1408,1480764470798203241255334129614868),(1409,553984538695680016),(1410,972865490711019543),(1411,11806425149669892284448),(1412,1540282755513491526),(1414,792320315380849830560816037933),(1415,106115020202148),(1416,1044945627421900945),(1417,419247151901219388576914002084486090825744),(1418,12101573067495239655432),(1419,1724939137402322982),(1420,38690127742186055916830758),(1421,8707908163812768448712),(1423,130870499888155476302905380),(1424,309514329740751377404329918489),(1425,4612122914324043997206),(1426,4169464109700120559632),(1427,8707908163812835532964),(1428,114852675792886373922201660),(1429,999920078253678749),(1431,3911115109378692734992),(1433,14020088509751939137596),(1435,1612380483202334790),(1436,419247151069618309790499173073435807055876),(1437,983017483092681047909406638105),(1438,287228687880555185774088364040),(1440,14130485216627722174506),(1441,114852675792886372445421597),(1442,1535797849865699425),(1443,14610226662232278917138),(1446,1769961385082691605),(1447,1013428677709832349),(1449,841834288809837219203554377733),(1450,115758226189219107797663769),(1451,900816142943199364),(1452,94905288805022433112514586),(1453,1153027620231053345),(1454,792319407653467450361688490009),(1455,114852675792886373519163437),(1456,102762421292397422382063641),(1457,127554355789863),(1458,8892253984817319018653),(1460,14647169687227289714692),(1462,9335137996365679427757),(1463,299484376366752519679056059524125177585700),(1464,841829755338013664342807093253),(1465,972865491113812104),(1466,959377231817367688),(1467,96768030212135),(1469,999920078253367443),(1470,777463219196379063835288641562),(1472,15369281682),(1473,792320313167227029817074647065),(1474,2596457951153752739106110197735453),(1475,102763306875726195203448852),(1476,2596457943596822501729677848379417),(1478,104464745980056),(1479,139100905971775),(1481,1044945626281050257),(1482,209464549220390),(1483,14130782489940075184173),(1484,21270183535851542438757254739513286681),(1485,16040960174),(1486,1067482317055287450),(1487,9445818460806795624557),(1488,316947713075276781219739992100),(1489,107598235323386771469148165),(1490,1153027620096925872),(1491,20771662138202652494421466907389829140),(1492,8117540287061851127940),(1493,1139515171880214682),(1494,7121298999746992914589),(1495,7121298999197237100701),(1496,117110941851805),(1497,2596457951152719667388187985289241),(1498,14020102025497817915437),(1499,102816485187737),(1501,316950433490308707625543639060),(1502,128657961754837),(1503,1720445434587521071),(1504,161631296643111),(1505,1044945627622547465),(1507,66497856833787026402918545),(1508,1076489516310028442),(1509,127555161342085),(1510,881468016144641372692108836885),(1511,72544109330914749225156772),(1512,99516809453715),(1513,287236244995124885058167873556),(1514,2924887),(1515,1720443784515035230),(1516,115465033783041050582458430),(1517,107598235323386772274618404),(1518,66497819940297229112336524),(1520,1860038329056772166),(1521,1715941834356146235),(1522,7584096329),(1523,959355791609077892),(1524,1603343596529295405),(1525,1044945077666177176),(1526,117108861280405),(1527,1153060608599883949),(1528,129757741752521),(1529,1044931882184392850),(1530,1044945627422122150),(1531,1860042176340738086),(1532,7464553198301549749530888923578416),(1537,842262201297494148),(1538,12148056164),(1539,89070710702217),(1540,1153060609002922172),(1541,1067482317055295675),(1542,986392784616775837),(1543,37782658519623655907237908),(1544,1085496718383685796),(1546,12617949341),(1547,16980025388),(1548,14020088509751603241013),(1549,841834288957424684241984593945),(1550,983017482760617136584497856541),(1551,1032480683002335199981673553940),(1552,1153060608532979900),(1553,2596309379608474481973849086992409),(1554,130307497607341),(1555,103366241132692),(1556,138554573095021),(1557,83568588398613),(1558,1139514072368586907),(1559,309504657153562302308266835988),(1561,8707709976289488314501),(1563,9445872506202488266909),(1564,33854018617341321417424940),(1566,103065649051647038205034588),(1569,139100368904345),(1570,7121298999746992775321),(1571,8744612478234171678893),(1572,940873120095352198418110316589),(1574,948287762459799013968054755353),(1575,1540282755513466953),(1576,6494001601654128042133),(1577,309520072839573506767184166957),(1578,2596457943596933294784660747231257),(1579,128452869848574473645342762),(1580,162182327689232),(1581,1139540462862295213),(1582,96718788228419618752340000),(1584,1153038606957781045),(1585,990895280436936748),(1586,121504357056540),(1589,1153060607928795309),(1590,127557375934609),(1591,120960776315013),(1592,1153060607123480733),(1593,990910679572709445),(1594,4228177943),(1595,9335083871795551903797),(1596,1139539363686490316),(1597,6641530511650326749316),(1598,21270183501185594708728575764503871524),(1599,139101174472732),(1600,14020520861914041376821),(1601,1139515171880018074),(1603,8634121187518332969124),(1604,140754468479133),(1608,5977452229146098933896),(1612,972894628239057029),(1613,85770296074293),(1614,106115556941882),(1615,9445602264932655808665),(1617,1044961018638409861),(1620,6653284013773808845578436851466244),(1623,626470506403799818720421068957),(1624,2596457943597154669224343942463517),(1625,5131977049611521438990608588734508),(1626,176478126350395),(1627,97020576961465507016777764),(1633,99516675203221),(1635,9335061428572729606317),(1638,1139536614571597997),(1639,1783461189653897245),(1641,792320313167218020418259779601),(1642,9335083948771768795324),(1643,1801456345233416210),(1644,544750443219335355785240846484),(1646,11208376452),(1648,12080554069),(1650,3652860692347027234834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453876,get4 s1453876 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453876 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2443d84a910d5 0x21bc10e831115ae 0x1b9427183f30146 0x16c19188771112) (w 0xbcc38742f7911e 0x9244e7887b0bca 0x226c11a81fd13d6 0x143c43580d301ca)) (q (w 0x2ecc3af845307f6 0x21dc24b8925157e 0x164434f86950646 0x86c44588810bc2) (w 0x211c3ea8841015e 0x223c372886f176a 0x34e02d84d900b6 0x5bc1ccc0790595))) (q (q (w 0x239c3ae83d3177e 0x61c420884d0a12 0x1cc0d8885d0a4a 0xe2411b839f10d6) (w 0xc44124804710f6 0x87416d895315ae 0x21dc11480d304ee 0x1a7c37286950646)) (q (w 0x220424485e1111e 0x256402d821b1116 0x15643e340d3815e 0x1b5c36c87130c92) (w 0xdcc43d839f05e2 0x13645d9875f10d6 0x26c1fc83fb092e 0xc540ff889b0b56)))) (q (q (q (w 0x1a5419188770626 0x200c309835f0b22 0x2ed442088e7108e 0xeee34f805b0dca) (w 0x178416a8b9300e5 0x41c0a480ac8787 0xf0c11b82488293 0x21ba204c5e105aa)) (q (w 0xeee069888f0776 0x34c1dd821d0629 0x2224191887705ee 0x173c43540d380b6) (w 0x1064192823501ca 0xc5405785dd0216 0xbe435842f7844a 0x16dc2dd85f907da))) (q (q (w 0x17741148315015e 0x86c44580d3044a 0x223c34a86e50d3e 0x34e02d832310ee) (w 0x241210dc01d048d 0xbe6374839f068e 0xc441c6886b0362 0x22241a3c22510c6)) (q (w 0xb0c35680af0caa 0xc8c43b872510de 0x6c445e899a8777 0x7fc112886b1112) (w 0xc541a0826b071a 0x1ba416183bb0626 0x21dc392886f0d5a 0x6c53b43bb8646))))) (q (q (q (q (w 0x6e028820b0062 0x1ee45128111084d 0x11d43e887d70fba 0x138c25085c1082e) (w 0xe3443580bf07e6 0x1bcc15286c11112 0x34c4ac83bb1116 0x44602d832310ee)) (q (w 0x174c5d0892d01e9 0x1ba444481710c12 0xb0c35683470586 0xc8c43b872510de) (w 0x16c06984a11116 0x1784020843881eb 0x1942014c0290912 0x82e33c867b0c3a))) (q (q (w 0xb321a3c9510829 0x1b74178816f0ab2 0x18fc47388d30eba 0x19c43e887db0bca) (w 0x14c435e8abf0892 0x67455185070a7e 0x10e411f8321034a 0x29c24b820b068e)) (q (w 0x1c401480ef0136 0x21bc085830d0812 0x12242f089670e4a 0x9ac1a084a102e2) (w 0x2fc1ba887b0d5a 0x1bcc360838d10d6 0xa615288890b22 0x67611b82390415)))) (q (q (q (w 0x153c3a288e70db9 0x78c07c8aa3022e 0x1af403882b512ca 0x19e433d820b0c7e) (w 0x136421c802f048a 0x88c0ce89af068e 0x42c2508029062a 0x12242f082a512ce)) (q (w 0x21ac05f86ad04d6 0x6c437986c1071a 0x1bcc360838d10d6 0x44444080f50053) (w 0x16c191887701a6 0x8c2069c9590772 0x15040c240f598b2 0xbac1cf8af08223))) (q (q (w 0xb361af8c52848b 0x27821a3c1b113d9 0xeee34a88b71652 0x1a7c19485eb1339) (w 0x119600c8818882b 0x1e3c3ea89c712fa 0x143c359884d108e 0x198227fc0c50d2a)) (q (w 0x21242eb87e908fe 0x2cbc2fe8b2910da 0x29e439987cf09fe 0xe8448186450d3e) (w 0x4223fc3a30d2a 0xf5c3d283bb09b2 0xeee062847f0376 0x11fe29084d91405)))))) (q (q (q (q (q (w 0x13fc52543bb8776 0x13fe06286950a1e 0x1e3c12c82ed138d 0x210442685970e72) (w 0xb0c34a86ed0f7e 0x20d4163872b1226 0x29e427f847f04b3 0xe841d183bb058e)) (q (w 0xeee322869f073e 0x143c15f81ad04b1 0xb1c3b042599566 0xf3c1e886470316) (w 0x239c3d586d7146e 0x11fe34f8841109a 0x1d82284c1ad1559 0xa8c12d418b8316))) (q (q (w 0x1c2c3848775065a 0xbbc10687668a83 0x26745da86a105da 0x1e3c42389c71366) (w 0x1b9434a87db0faa 0x6ec51e457d86b6 0x2efc36b8b830c92 0x1f7447387ab0782)) (q (w 0x1b122c2c841109a 0x120a2e7c53f0c72 0x23944eb45eb8f9a 0x1db411845ef94be) (w 0x1b5c0f680f48c3b 0xafc45988e7131e 0x280406c8841058e 0x1914303869f133a)))) (q (q (q (w 0x7b626b847481eb 0xf4416382bf1625 0x11d63d5878f079e 0x23f41fc8523095d) (w 0xf4416382bf0356 0xc1438c87a7079e 0x1a2434386a70d52 0x11d43ed885b14be)) (q (w 0x6b43f941ab8192 0xf3c12c83d087f3 0x214c3d588b7183e 0x1a7c3228a5f10b6) (w 0x2a8212cc0c506b6 0x96452f8655909e 0x278a12cc35b0d3e 0x2534104884d0f1e))) (q (q (w 0xf42348c35b0dca 0x239c3d38bbf07f2 0x1f0439887850e32 0x1b9434a8b5f0f7e) (w 0x22ba364c35b0d3e 0x3132365c1b1017e 0x2242382c6d707da 0x26244e147098dd2)) (q (w 0x6b40dd8b248ec7 0xc5a3b4c3d10dae 0x21dc437887b08fa 0x25d40c2431786c2) (w 0x1a1c296476b80c2 0xa02296c6a70d52 0x58c385893303de 0x83c5248017016e))))) (q (q (q (q (w 0x5e292869f0d2a 0x3d402480f71421 0x5c26984d71102 0x2134479877f199e) (w 0xb0c430860d0a4a 0xdc41b9886f10d6 0x21ec24b892f0682 0x1a54069887710be)) (q (w 0x5e1c983a1073e 0x2de42088e714bd 0x21da07bc69f10ba 0x21da0b1c86b176e) (w 0x21ba107c86b11aa 0xd2423f820f10c2 0x58e42f816310f6 0xd7c16189b910c1))) (q (q (w 0x1b5c32c83ce88ff 0x210442688e70f56 0x5c07b81628cb3 0xe4c06989590ac6) (w 0x246c43740178d2a 0xf5c0b482c3026e 0x217442687ab0eba 0x6c405f83610a4a)) (q (w 0x21bc23e8c2681ef 0x22220b1c86b06e6 0x58c1af80f5139a 0x21ec07b886b06e6) (w 0x1a7c34a80d310ee 0x44207bc39f0736 0xe4c07b405f80be 0x17c22440f7802e)))) (q (q (q (w 0x984132800d038e 0x98c6068337103a 0x8741c4831080bf 0x11fc43b886f10d6) (w 0xe4c07b83470d2a 0xf5200bc0d3002e 0x23f207bc1bb058e 0x1632088c195152e)) (q (w 0x13b42a781a708de 0x220454383d70cc2 0x175c47387ab0fd2 0xb34420884d1092) (w 0x1a7c16188610c1a 0x2a7425641638c8a 0x171c2e484c30462 0xc0434682ed05de))) (q (q (w 0x17a0cac497060a 0x324435826186ee 0x65454342cd815e 0x22cc473878f0faa) (w 0x1a54420884d108e 0x11221b0c6450d3e 0xddc5228c0d0ed6 0x2334435850703a6)) (q (w 0x11f634f869510ba 0x93c2db828d188d 0x17442eb88810092 0x884166847d06c2) (w 0x22240b1886f105e 0x1a54069895901ea 0x21ec1d0839b06b6 0xeec42f428d873e))))))) (q (q (q (q (q (q (w 0x34c4ac8563051a 0xd6c1dc86fd0726 0x1a7c05b428d802e 0xecc1da8cd8859b) (w 0x20bc1bb847d12ea 0x141c34f885d10d6 0x21ea1b0c695119a 0x158c1668361048a)) (q (w 0x21bc00b835b12b2 0xe4c34a828d08fe 0x5c12c885f01a6 0x222c0698393051a) (w 0x6c405f8118802f 0xa362298b0284b3 0xc42166c017111d 0xe6c5c78313042e))) (q (q (w 0xa36343828c842f 0xe4e2838ccd10dd 0x2aec2fd87390f09 0x2a6447e88890b2e) (w 0x114c25585070a22 0x5440c43bb8192 0x1d7460e830502ce 0xa341dd447d8f1e)) (q (w 0x4dc128847d0fb6 0x21bc1bc8339066e 0xe6c37483d70586 0xe7c43d83a30742) (w 0x29e406483590c8a 0x30742328304851b 0x17fc10382848777 0x21bc666888888cb)))) (q (q (q (w 0x1df440c846507f6 0xeec3c2878b11a6 0x14440b288fd0b2e 0x114c25584ad0a0e) (w 0xe4c0b641658192 0x20640a38015040e 0xc142ac888905de 0x1d745438c1d1576)) (q (w 0x1f443ed88e70f1e 0x32424b887b02ca 0x28120b2c72b1242 0x5943448b030a46) (w 0x1ba4069828d078a 0x125c1d183a1073e 0x59653c80c906b2 0x1cc4d685031499))) (q (q (w 0x1145b980a902b2 0xde43ad833903ba 0x40c09940458092 0x1a41eb8a11034e) (w 0x124022886f0586 0x1ba426984d71102 0xf5a0acc35902ba 0x5640b282c7036a)) (q (w 0x21d437480d312b2 0x21dc1ac839b0942 0x5661cf887b042e 0x10f412782370249) (w 0x13b402480450496 0x6542e885c11102 0xc140ff8689150e 0x239c44e88a50602))))) (q (q (q (q (w 0x5643d187a51166 0xee40ae83590192 0xe8437480d312b2 0x85c43b84a110ea) (w 0xe7c43d8645059a 0x20bc4ba40458736 0x29cc363405f80be 0x21bc03481259112)) (q (w 0x320c1bd814f00be 0x21dc022886b0a86 0x256442f887b042e 0xe7c1cd86e9059a) (w 0x2e41778304808b 0x21bc45d887680bf 0xc143448a5e8173 0x1e8c3d288e7113a))) (q (q (w 0x21bc06481599122 0xdd41bc887510ee 0x5620b2c6e90942 0x268422441598dd2) (w 0x2a6431a853f0a62 0x1d6c32781ab1112 0x21dc064815910de 0x12840b2892f10ea)) (q (w 0x217c06989590dd2 0x2e20b2c2cd008a 0x217c0b2835906ba 0x25d45074165859a) (w 0x2a520b6c2970fd6 0x1b8c4b9419583b6 0x6d63728bb48357 0x2192146c6971831)))) (q (q (q (w 0x13ac57d429782ba 0xf161bc85568727 0xa0a21ec37b0a6d 0x1a7402f4283871e) (w 0x11964b58ce080bf 0x27fa261c69d1835 0x1a7451945038dc6 0x14fe1cf88108a6f)) (q (w 0x21822abc2ef1551 0x1ba403445c98dca 0x198637986c080d3 0x308a354c34f1711) (w 0x17544a546c186b2 0xcee372833a8e73 0x2e123b5c693136d 0x13542e546ef8dde))) (q (q (w 0x159e1b385668b97 0xd1a3b7c3751859 0x1a4c34843478dca 0x1dd61918b3a8d23) (w 0x32c2340c4d70d01 0x175c503477f86ce 0x6e1fb801a8f23 0x2dba296c69f0a59)) (q (w 0x1b8447847958d36 0x1f3e34d8aba8f5f 0x2a7a23ac69b08e9 0xd7c50d47d78d3a) (w 0x5ce34c81728fe7 0x14da14bc3b9052d 0xc8c36044d589aa 0x1a0634c86808a6f)))))) (q (q (q (q (q (w 0x1dfa34cc6a7158d 0x1a4c3c846a78dc6 0x6e05d801a8d83 0x14b205dc23d0339) (w 0x1b8c48b419d8cfa 0x11d61ac84748a5b 0x1fca3bfc3650fad 0x2040c547918576)) (q (w 0xa5a040c3d1079e 0x5741a0883b0962 0x1c9412288768317 0x25642b1887b10de) (w 0x34c02283cf0586 0xb3442f81650316 0x21ea122c6e90ca6 0x9143d188e71516))) (q (q (w 0x21120b2c65302ca 0x12c441d42458322 0x62214bc3411886 0x1aac17586d914a2) (w 0x2fe20c4c7610102 0x2fa409244b18c8a 0x2bc3d287bb1002 0x21bc1ab81591122)) (q (w 0xdec232887702da 0x21ac62181d30a86 0x256406986ad0dd2 0x5943298045059a) (w 0x83c437412590be 0x1ba41e782c302db 0x217c329804501a6 0xa5c43b420f82ca)))) (q (q (q (w 0x217c32982cd041e 0x62443d420f824a 0xf3c16382bf07a2 0x4940b289590ac6) (w 0x34c3298045041e 0xd0c43d41898dd2 0x4941078189052f 0x21ac62188768313)) (q (w 0x119632982cd041f 0xcac06581ef0489 0x27ec4cf86d90652 0x1a7443d86ab05d6) (w 0xa5c37480d300be 0xaac473889d08ca 0x4940c487a30f4a 0x194c022885f02ca))) (q (q (w 0x14c12e8280808b 0xb32092c43f0c1e 0x29fc22441658ca6 0x6262a18c0d0a96) (w 0xe7c43d876f1755 0x275460242458736 0x1b6c43d84c71036 0x22cc473864514ce)) (q (w 0x6c436583d50f46 0x1c9443782c30dd2 0x11426c8165048a 0xa5e1c68c148503) (w 0xa5c43580d30501 0xc8c43b428182ca 0x10fe1408045059b 0xeec00980590759))))) (q (q (q (q (w 0x2fc24b892508a6 0x1cac39382c3023e 0x6c423e87db0746 0x2fc1408ce106b2) (w 0x1d1c1638a79008a 0xcdc12884d90a2a 0x21bc1bc8339026e 0x6c40b2839b0586)) (q (w 0x114140887706b2 0x21dc1ac83d7087e 0x10fc58382810dd2 0x1ba41e880450362) (w 0xd6421f80450362 0x51a009c28110ee 0x13c0b3816f0a22 0x6c4398875114f2))) (q (q (w 0xe8c1ac805f017e 0x190c2fd873680b3 0x1c4c54c87c71112 0x5428385230a22) (w 0x94409b816702d2 0x21bc1bc83370672 0x594193839b00b2 0x26cc3ab87ab0362)) (q (w 0xbb4346868900be 0x4c3d2889d060a 0x2fc21f83590d3a 0x297c1408877008a) (w 0x239c44e83050d12 0xd6400987a30f4a 0x1ba421f88770d3a 0x4e02280bf0502)))) (q (q (q (w 0x5600688511865 0x21bc13182611486 0x303440e82b90586 0xb6400a43ad86f6) (w 0x1fac13182611486 0x561bd8c0d103a 0x824304877b13c5 0xeb400a886f06ae)) (q (w 0xcdc0c482511112 0x338443580c506f6 0xa04022895910ee 0xeee1cd801302ca) (w 0xcd40798027106d 0xb640c08185029a 0x1fac00a81d700ba 0x56200ac54306f6))) (q (q (w 0x31400a886f06ae 0x256443b8ce110d6 0x594022810b0942 0xeec21f80130502) (w 0x21da00ac7fb0027 0x190c3a740f38502 0x1b5c36c84fd07f2 0x239c4c6832b1526)) (q (w 0x1e140d881ad0556 0x1aac1a1878105d6 0x1ba443d82a7151a 0x3cc00a8013008a) (w 0x560e188888027 0x12843c9895b07e6 0x257c26b895f1116 0x4c4ac8045892e)))))))) (q (q (q (q (q (q (q (w 0x85c447869f01e7 0x5361cf887b10be 0x5340b2cbb710d5 0xe7c43d887710be) (w 0x85c372888e829b 0x21ec0a6887710be 0x1140b2414d873e 0x21dc34f89590026)) (q (w 0xdd4330404590be 0x222c4ac8045111e 0x217a022c8770026 0x28c00a40f381e6) (w 0x3cc4af816d12b6 0x4c44589590942 0x21ec355885f10ee 0x257200ac88f008a))) (q (q (w 0xaec667872b0eda 0x34c1e783d10f2e 0x115c301871681e7 0x5cc5128bbf094e) (w 0x1f7447388a51002 0x3cc3d187a50556 0x125c355885f0ab6 0x12840b8841709ae)) (q (w 0xf02079c88907e6 0x170407986d911be 0x2564250895f054a 0x1aac42f80131116) (w 0x5410780b90316 0x21dc0a6804510f6 0x1b34584401590be 0x11640687df0b8e)))) (q (q (q (w 0x22944008bcd03d9 0x105c2c883f3008a 0x17040b8888909ae 0x2564250895f054a) (w 0x1b9444780131116 0x5643b801510be 0x1afa05cc4570ea9 0x1b9407a40f38c5a)) (q (w 0x13a4000414d8d26 0xee442f88850126 0x118200ac2f5002a 0x2282049c049007a) (w 0x59657e86f30c5a 0x5b638c88470519 0x127c5d181f3037d 0x200c1948945177e))) (q (q (w 0xaac45988e711a6 0xbac2c88841108e 0x25145df8bc082e7 0xaac45988e70652) (w 0x16a40578c728317 0x1ffc3c28697142a 0x4f43cf87648387 0x70c1028767159e)) (q (w 0x1db40c587ff1746 0xbac2c88b430f82 0xa3430886a1129a 0x1a7c0b988cd0a0e) (w 0x62e372869706b6 0x28f20e1c61d0f81 0x2a1c2fe860b08f6 0x209442a865f0cc6))))) (q (q (q (q (w 0x191434f88b3101e 0x7ce58b86d683af 0x74c61b87bb0c59 0x21ec05780c910d6) (w 0x83e379899f0602 0x17aa10bc6ab08e1 0x1ecc21189950f7e 0x105c56286110c02)) (q (w 0x17541f988990792 0x158c26984ed1102 0x4c43a83b90002 0x21dc1ad86e5110a) (w 0x217c444869f002a 0x155c562876685b3 0x201c26b820d040a 0xfcc44c80a30c02))) (q (q (w 0x1b94444805b1102 0x1a7c00a887706b6 0x416c891f10be 0x4c44583b910be) (w 0x1b441e442d9910a 0x1f7445982fd082e 0x1c0a17ec4170b22 0x2e8c2d48035040a)) (q (w 0x1ffc213899512f2 0x105c17e87b30fa2 0x13b444085c107e6 0x21dc1dc800109a6) (w 0x164400a8875110a 0x25e4381403590be 0x8143d987d11952 0x135c20b82fd041a)))) (q (q (q (w 0x22042e083f3100e 0x221443b83b90002 0xd442f801510ea 0xb64447888912b6) (w 0x222c1dc885f0002 0x30da01ac8850026 0x21ec437886b0c5e 0x1bcc1a1835706b2)) (q (w 0xbf61bc86c485b3 0x171a19acc790d89 0x129418043bb8da6 0x335a1e4c7851082) (w 0xbb4177855b0e1a 0x1f744698a250782 0x125c34f83f50792 0x2cdc19043c9882e))) (q (q (w 0x28941e080f90da6 0xe6c20b87dd1166 0x11965af87c0887f 0xbb4290886f0e16) (w 0xc0c25383610196 0x1e143e888410602 0x217c000849710ea 0x2b1402d85570772)) (q (w 0x1b9400a887706b6 0x289a252c4d3110a 0x19243d280ff0e2a 0x2efc36b80810ab6) (w 0x239c21f8a250782 0x155c56284a50fba 0x21d410b887b0792 0x134c2b3869f06b6)))))) (q (q (q (q (q (w 0x125c20b86e500b6 0xee40008563110a 0x129642f801510ee 0xb043e9807704f9) (w 0xe7c30c809d04ba 0x1cf43bb855b147a 0xf045df8081051a 0x211c3df8441144a)) (q (w 0x1f74473877d0f4e 0x1e2c38c850f0a42 0x166418185ad0f0a 0x105c252868d0b2e) (w 0x166c00988750ac6 0x159c34f835b006a 0x4372805b09a6 0x5443b83b910be))) (q (q (w 0x21ba03bc881110a 0xd84065881908ca 0x1e1442083010606 0x21d41dc885f0002) (w 0xd6c372888500b6 0x3fa04ec01510ee 0x289436b855b128e 0x1f74473843f0782)) (q (w 0x219c43d8521013a 0xf2410b8557158a 0x21d424b84d7082e 0xd6c372888500b6) (w 0x220434f801510ee 0xc8411d845a813b 0x20407c839b0266 0x105c1e08a250a9e)))) (q (q (q (w 0x17e42ee8bbf09ae 0x239c3d38847051a 0x1e1438c81d30fba 0x1a344cc830310d6) (w 0x42b18077013a 0x16c43a83b910be 0xd444280131116 0x5443b835b0dca)) (q (w 0x21ea03bc8810d3e 0xd4315839f05c2 0x27644280131116 0x2d7c10382011145) (w 0xd8422b850f10de 0x210402f828d0d66 0x21ec26b843f0f0a 0x1b9402d8875073e))) (q (q (w 0x1dc440869f06b6 0x21dc1dc8001110a 0x292202fc85f002a 0x202065c8db05f6) (w 0x239c3d583c1177e 0x206420884d0fba 0x2c3440c873b0f49 0x81c5af827b0f82)) (q (w 0xbac43d40ff86b6 0x21bc30c83610d32 0x1484040828d01fe 0x135c2b380cb0a1e) (w 0x16c43a8563092e 0xd6c37280350b36 0x4c03b88810d3e 0x21dc1dc8001110a))))) (q (q (q (q (w 0x17e02f885f002a 0xfbc3a0818f0f81 0x219c420870b0e1a 0x21626b88cd010a) (w 0x27a42ab83ed0b75 0x105c042850f0a42 0x274437820709ae 0x7fc440835b10ea)) (q (w 0x266443581f10d16 0x1b9402d869f0d1a 0x1dc2cb80350bba 0x21dc44280131116) (w 0x1c2a042c05f002a 0x1f041f682070aae 0x115c28785bf0c32 0x20414686b30bf2))) (q (q (w 0x166c02d801309ae 0x7fc34f835b0dca 0x158c2ee8597010a 0x21d41dc885f0002) (w 0x220401a80131116 0x1a344cc807703e2 0x221402d869f00be 0x256c00a88770dca)) (q (w 0x444280131116 0x202fc85f0772 0x222c1dc885f0f6a 0x223c01a88850026) (w 0x125c257407780be 0x141c2a1886b0192 0xfb415681dd12d2 0x12242da867b0ce2)))) (q (q (q (w 0x1e3446180770bb6 0xb6402d8875041e 0x217c00086f30c4e 0x222c00a88770772) (w 0x223c01a88850026 0x7fc4ab405b80be 0xd402f888f00b6 0xd644280131116)) (q (w 0x32015c02b0019 0x8dc0ee88291932 0x4fc417815100b7 0xee4000803509d2) (w 0x223c1ad86e5117e 0x21ec42f801510ee 0x171a02fc39b073e 0xaa203bc6450bae))) (q (q (w 0xc82040c235042a 0x16c04082a913a2 0xd4274805b8102 0xd6c45f83b90002) (w 0xe6c00a8877111e 0x20642f839f10f6 0x1e40c7814702d5 0x333c38383d70e7a)) (q (w 0x3074063875114f2 0x1eac3c7875d0602 0x210442682ed05de 0xd6c37288cd0b5a) (w 0x2161d083a3073e 0x222a04ec4e90979 0x21bc4b085c90bba 0x24ec41788470246))))))) (q (q (q (q (q (q (w 0x384180800d0e32 0x141c46b809d015e 0x13a402f8081010a 0x22fc1dc8001006a) (w 0x5443b888f06b6 0xe7c43d885f082e 0x21aa02fc8810736 0x401a805f15aa)) (q (w 0x54202fc85f0772 0xc9c09f8945045e 0x2224440835b117e 0x21dc44786e51166) (w 0x5ca042c01510be 0x214063c87b0baa 0xd6c37288bf1082 0x223c34f801510ee))) (q (q (w 0x32e444805f1102 0x3409fc0e10975 0x7742d4882907da 0x21441782370ffe) (w 0x17540c5887b02a2 0x1acc43785070b22 0xd427480cb129a 0x22fc42f83b90002)) (q (w 0x5443b835b0dca 0x17c440888f0d3e 0xc7409940859112 0xecc0ee80730086) (w 0xee400084e9076a 0x22fc063885f006a 0x223c34f835b0dca 0x21dc444805f1102)))) (q (q (q (w 0x8c09a40c7802a 0x10c2478a29001a 0x20bc0ee80731052 0x62c43d83b50766) (w 0x30a443782db0baa 0x214063828d129a 0x2204447835b0dca 0x4274888900be)) (q (w 0xd400a88770772 0xc9c02d402390be 0x414411405b89d2 0x21619082b7049a) (w 0x7740808c070269 0x21411b8235018f 0x94405783d30572 0xcac1948a1502be))) (q (q (w 0x297c31f888b0bba 0x239c3d5878f0dae 0x13a4420884d0556 0x1b941dc8001006a) (w 0xbac42f869f06b6 0x1e5a042c01510ee 0x105451e8a151232 0x297c5df81610bda)) (q (w 0xcac1948a370dae 0xbac34f82ab11ce 0x2524293835b1686 0x2bc04e40cb8dca) (w 0x141c0658785142a 0x16c43d80851292 0x223c1ad86e5117e 0xee4000859b00be))))) (q (q (q (q (w 0x217c01a801510ee 0x285c09940858046 0xb540ee80730086 0x320a8c3b50766) (w 0xc640ee81011222 0x32080c237046a 0x2f2c124821511f2 0x57c1e982b90202)) (q (w 0xcac50a8137015e 0x17740a8887b05d6 0x1eac3c78a5f1116 0x210442682ab11ce) (w 0xee4000803509d2 0x5443b835b0dca 0x5d2080c85f0d3e 0x3844b7800d042a))) (q (q (w 0x10c09981350632 0xed41d981dd00e6 0xee4000803509d2 0x21dc447835b117e) (w 0x12f20a8c85f002a 0x32c3c28309015e 0x235c0a8887b05d6 0x21408086b30a0e)) (q (w 0x1a7c1ad86e5117e 0x13a42cd805f111e 0x5443b83b90002 0x216011885f006a) (w 0x2efc1e88c1d199d 0x213447387ab0f1e 0x314449d41019082 0x3415c8235042a)))) (q (q (q (w 0x27405780e1185e 0xee400084e911ae 0x3415c82ae82bf 0xc6405780e1185e) (w 0x1cc0218133026a 0x13a41da83b303ba 0x1e120b0c3b90002 0x58443d899f0196)) (q (w 0x1acc28388d702be 0x427480850202 0x1b9445f885f0772 0x1a7c00a887706b6) (w 0x8c2cd805f111e 0x2b540004023806a 0x217c011886b00bf 0x222a011c0350772))) (q (q (w 0xee4000895b029a 0x217c00a887706b6 0x141c44940859112 0x216042888e8197) (w 0x401a84e910e5 0x8c042885f0772 0x14ec3798ad08047 0x406207813e810b)) (q (w 0x101a09fc6f31549 0x20bc437415f81c2 0x3860708069001a 0x21ec042809d1116) (w 0x14ec27488d7073e 0x5443b83b90002 0x586444885f006a 0x3820b9c06910dd)))))) (q (q (q (q (q (w 0x4274853b11ae 0x21dc42f80350772 0x2744448023002a 0xee400080230a76) (w 0x17ba070c85f006a 0x2204070887b0d56 0x38601181611112 0x4042c4e90109)) (q (w 0x222c37480e082c3 0xd442f83b902c2 0x2c0c36a40e18046 0x203c3bc8855024a) (w 0x244c11885cd0ad6 0x29e4395854f0eda 0xae404b80750b12 0x21ac123886f00e6))) (q (q (w 0x48c090882f04ce 0x24ec43d80dd020a 0xe7c1d183a1013a 0x429d84e90736) (w 0x7ac42f80350772 0x25e32286e9046a 0x2b3c2a7865b09a1 0x14404ec58901f2)) (q (w 0xccc435846f1276 0x16bc331860f0bfe 0xb0c13f827d0962 0x99c43781dd179e) (w 0x191412881eb105e 0x25c4a788250ef2 0x128463b823503fa 0x1ba444084170bae)))) (q (q (q (w 0x3410a89571116 0x14ec27488d70202 0x217c00080e1006a 0x8c00a88770772) (w 0x5865a08a8a824b 0x25c092887b05d6 0x7f444582510bae 0x8d410a841712ae)) (q (w 0x38463b8101001a 0x13a446b84a11102 0xee400080230a76 0x217c01a801510ee) (w 0x4960e58b7281c3 0x8d4092872302e5 0x13a446b815f001a 0x21dc1dc80010a76))) (q (q (w 0x217c0248035002a 0x178416a88fe82e7 0x22242ef896082eb 0x4940ba888b02e6) (w 0x3840af8049001a 0x8c29d84e911ae 0x217c01a83b90002 0x223c1ad814c8047)) (q (w 0x38600a88771112 0x2202092c63915a5 0xe7c43d86ab0bde 0x14ec0928c5b10f6) (w 0x2224104886f01c2 0xee4000803509d2 0x8c42f801510ee 0x235c00640e18dd2))))) (q (q (q (q (w 0x2ac4b641018202 0x17dc19f800d0c9e 0x309422482650f7a 0x20bc080852f0a72) (w 0xe6c040816310de 0x217c000803509d2 0x194c37e88bf0dd2 0x21dc447835b0772)) (q (w 0x54402d4081802a 0x1ba4417886f08fe 0x204447835b117e 0x13a4070810111ae) (w 0x5443b83b90002 0x233202dc85f006a 0x20402d8507016e 0xd6c45f80e10dd2))) (q (q (w 0x223c34f801510ee 0x7f4128816080b7 0xe7c01181ff046a 0x5443b887b05d6) (w 0x427481010103 0xd4070885f0772 0x5443b888f06b6 0x239c54540ab80b6)) (q (w 0x2ac28388cd1082 0x22fc1ad805b10f6 0x1ba400a8877111e 0x105c2eb809680b7) (w 0x8c0ff823503fa 0x4042508c771102 0x4274805b0a76 0xd400a88770772)))) (q (q (q (w 0x24ea04bc0e110be 0x11bc23985ff013a 0x12c4331865f0666 0x175c20b894f104a) (w 0x7f413381dd0c8a 0x4040f58881046a 0x14ec666886f09d2 0x21bc10382c3012e)) (q (w 0x1ba401181ff199a 0xee4000805b0a76 0x217c01a801510ee 0x31dc080808101c2) (w 0x1284070805b0a76 0xee4000803509d2 0x16e42f801510ee 0x2222040c5df1285))) (q (q (w 0x223c1ad8081029a 0x7fc00a8877006a 0x222204bc05b0046 0x16c04b808102e6) (w 0x16e01181ff006a 0x91a04bc0d11569 0x25c06382370126 0x217c00084e9105e)) (q (w 0xb6c0ff80350772 0x8c444820910de 0x16c445801510ee 0x21ac2ea818a813b) (w 0x401a84e900be 0x217c00a88770772 0xe7c4448881111e 0x163a02fc09d10f6))))))))) (q (q (q (q (q (q (q (w 0x19b433782d50396 0x4042db82350492 0x17c2ee8c11177a 0xee4000803509d2) (w 0x222c01181ff10be 0x256c000405f80b6 0x16c44583b910be 0x14ec09f405f80be)) (q (w 0x21bc2f08b6c813b 0x222404282090912 0x16c445805f013a 0x217c00080350046) (w 0x61dc801510ee 0x56349861313dd 0x16b430084f90a51 0x2b8a011c68f18fa))) (q (q (w 0x11b201ac7751032 0x8a02dc4870c62 0x127426440238c22 0x1554590405f89ee) (w 0x1a7c2aa86ee810b 0x2ae1b989d2813b 0x23ec05bcc6f17cd 0x31bc5d440c78a7a)) (q (w 0x40613180c681c3 0x6c405e88f707a1 0xc8c04241518646 0x8c3b5408586b6) (w 0x29e429b8775006a 0xc8c01880330596 0xe841d186970d3e 0xd6c2c88015029a)))) (q (q (q (w 0x31f2011c6e50baa 0x181c2ec828d0eb2 0x57e34b835b0dca 0x586163847b0cc9) (w 0x22b453c88191601 0x13220b1c3a10646 0x1a3c3ee88b30776 0x5ce08f87870e8a)) (q (w 0x1b64323855b1671 0x2134473878f0dae 0x181c0b0828d1082 0x1a7c1ad86e50646) (w 0xbbc3b341618d2e 0xc1414686a11686 0x1e940bac89d116e 0xc8c0d880bd07a2))) (q (q (w 0x82434b835b0dca 0x5ca0c5c205041a 0x105c2ea81630066 0x1a5c1ad83230b22) (w 0x79c165418f89be 0xd6c37281748397 0x81410682090d2e 0x1c6c3c7877482eb)) (q (w 0x74e0da82c1109a 0xc8c1d183a11671 0x21ea0eec69706b6 0x12f20f3c39f0202) (w 0x2c405c40b7816e 0xa344a4819109fa 0x22dc1958a371182 0x1e9415588e7113a))))) (q (q (q (q (w 0xc8c34f86e50f46 0x2e6175839f06b6 0xc8c0d880bd14f5 0x2d0c30b88fc83e3) (w 0x11f4426828d16be 0x1a5c1ad86e514f2 0x171a107c3a10746 0xffc21242318b2e)) (q (w 0x1fd439087b70aca 0xcc23c856d0ffa 0x9763e088fd0f62 0x1fe45ae8b5f0395) (w 0x214c42c87ab116e 0x7c405c41cb90b6 0x2b2a05cc6e50d2e 0x2f9412e86490396))) (q (q (w 0x210c285851b082e 0x1a5c34f81bd0aaa 0x120a0e5c35b0dca 0x6ba12ec71f0f96) (w 0x6d442088b30776 0x137c20b8ad710de 0x17542c886e50002 0x9f6447888104f7)) (q (w 0x168c10183f10385 0x2efc4a2830b0c92 0x1b5c2ac85910baa 0x22cc4738803146e) (w 0x184c0da8841108e 0x1b944408ad710de 0x70e44786930d3e 0x2b142be420384fa)))) (q (q (q (w 0x1b941f984971386 0x9f626f835b0646 0xf5c13fc7750a11 0x21340e987ab0f1e) (w 0xc8c37281b50412 0xaa61d083a306b6 0xc40118205031d 0x1a4c0d880bd02e6)) (q (w 0x9f426f835b0646 0x8e20b85d50b22 0x63e00680d517b9 0x11245b28061043e) (w 0x14f45228263181a 0x222c011886b06ee 0x158c34986e501ea 0xe6c13e888506b6))) (q (q (w 0x8e00082a910de 0x54200ac2090029 0x62e1ad86e50316 0x1dd418586110f81) (w 0x1564324889d1002 0x2e0c4c088ed0f4a 0xc8c349869f0dca 0x87c60142ad86b6)) (q (w 0xddc0308b650302 0x303422442af84c6 0x60216ac377148a 0x123c02e80391806) (w 0xb541da83b300e6 0x98c1bb82db055e 0xbee5b282d4855f 0x71c15683b303fe)))))) (q (q (q (q (q (w 0x21bc1bb82af034e 0x175407a888b002a 0xd6c34986e50b22 0x8c0c5886b0a7a) (w 0x8e000827d110a 0x57c106820502c1 0x223c011888081eb 0x2e0a011c20310ee)) (q (w 0xaec0e987ab035a 0x6d4104833b109a 0x57e1ad83230dca 0x1502011c0231111) (w 0x25342ad80b30186 0x2ae451b86d7124a 0xaac47388a5116e 0x1a4c34f87a30f4a))) (q (q (w 0xa740f940c3892e 0x28c20b82cb0c96 0x4c34f86e50baa 0x2a6c1e883cf0376) (w 0xd24562839f0186 0x427183f30952 0x34c44786e51102 0xedc537893a8147)) (q (w 0x7f4025825f00da 0x35c0068235048e 0x30e10e831501d6 0x222a0b0c8ef0739) (w 0x30c15c82db0f5e 0x7fc18541d39102 0x3a442383151006 0x21bc1ca8613036a)))) (q (q (q (w 0x42c1dc81d3036b 0xd241cf86931102 0xc8c43b8161111e 0x21ec05188850002) (w 0x5820f9c8890046 0x42c1dc81d3036a 0xe7c34988810002 0x28c442888f0692)) (q (w 0x28e444802310f6 0xa8414d8b410dad 0x6ec07a81b58596 0x57c62e8a9b079e) (w 0x28c43b80b905d6 0x1a7c37288810002 0x21ec1a4839f1112 0x8e0f9888f0046))) (q (q (w 0x151c03080e7031d 0x21bc051c2d504c6 0x21ac43b88850552 0x13d404e827b12b2) (w 0x223c44486930216 0x2204011888709ca 0x21da073c39b0002 0x223c00081c3010a)) (q (w 0x39c01188871112 0x22140748ad881cf 0x2142a8886b10ee 0x1b9408584f5013a) (w 0x221c27288890d26 0xe7c00088810046 0x8e44780e710f6 0x39e28784991491))))) (q (q (q (q (w 0x3d630b86050f8d 0x14a20c7c35f062d 0x26744668b5f08ae 0x12c17482468387) (w 0x4242ee826700da 0x8d449d832503fa 0xc5407580d7001a 0x21dc44282250ade)) (q (w 0x42c1dc832301a6 0x21ec1cd80230002 0xbdc44741d3873e 0x20642cb8ae283e7) (w 0xcc53c88fd0e62 0x80e1d083a30062 0x3144c983f50efd 0x1cc44628b5e84f7))) (q (q (w 0x47c0dd850911fa 0x1a7c101827b0e8e 0x31434a83a10746 0x1b9450185210a1e) (w 0x8841bb82fa8407 0x7cc43b820310de 0x125c00b8bb310d6 0xe6c447869f0dca)) (q (w 0x426f839f10f6 0x1d1432287c48407 0x3e42ee81191116 0x3411a893b064a) (w 0x2bc07580d70362 0x894055831510d6 0xe7c43d839b0216 0x74c440800109be)))) (q (q (q (w 0x127401a427b8046 0xc1008599028e 0x1cbc0b1820f0ea6 0x1a7c018803314f2) (w 0x1a5c1d083a3073e 0x58a001c0bd0362 0xbb410387a719a6 0x47c3c38b3d0e92)) (q (w 0x1b940d880bd0006 0x70a001c69709be 0xd438c849d108e 0x1b9410085990606) (w 0xd640c86970d3e 0x1c2c3c2849f1561 0x29e401a88ad03ba 0x137c1d080310066))) (q (q (w 0x22b2107c003082e 0x4741608a79006a 0x1b943d5872107ae 0x17c0e140358742) (w 0x70e3f3884d119a 0xc26f85650069 0x8040ee40358e42 0x14243ba81dd840e)) (q (w 0x70c3c780350376 0xe843728003041e 0xe34b841709be 0x1e9c03b82cb07ad) (w 0xc143c287191166 0xcc0b182ed0b32 0x105c1d083a30062 0x16da01ac0bd0362))))))) (q (q (q (q (q (q (w 0x5cc14685d10bf2 0x1e1c3a3868d116e 0x6c405e8035023e 0x1a5c20b84df0dca) (w 0x98c5f68260806b 0x21bc110803510d6 0x21dc0e588870006 0x223c101888504f6)) (q (w 0xe841d1839b0b36 0x426f839f10f6 0xe0e980231102 0x27aa01ac35b031d) (w 0xd40014173844a 0xe011888f073e 0x8842f387051481 0xa34364886f0c32))) (q (q (w 0x280c28785210b0a 0x5c0f985dd10ee 0x1a7c372801301a6 0x426f859b111e) (w 0x21bc2b780c2802f 0x1e8c1e982b90586 0x17442ee888b129e 0x21ac11a81b1064a)) (q (w 0x3ac06b80e9001a 0x42c1dc8225062a 0x105c44786e50002 0x22040018017110a) (w 0x1a3407f40c38046 0x2d0c2938119098a 0x1d2451b8305051a 0x239c44e88b7183e)))) (q (q (q (w 0x2e0c3d187a50f4e 0x1b940d880bd02a2 0x3a634b83230d3e 0xaec38d840d0ee9) (w 0x2e0c1e781ad0376 0x3a40e187ab0f1e 0x21434b83230dca 0x2d0c2938c3881d3)) (q (w 0x307c36b8a5f051a 0x1e8c3d288e7116e 0x1b940d880bd1706 0x3fe34b83230d3e) (w 0x23342ac86490661 0x28dc36b8a5f051a 0x1e8c3d288e7116e 0x63e34b869f0dca))) (q (q (w 0x70e52f8bbf0595 0x17a42f381970595 0x115c02f85290dda 0x1f943e4828d119a) (w 0x214c42c8857116e 0xf3c0d681bb0386 0x3a407f818f1706 0x21dc1918697010a)) (q (w 0x1a7c37280170186 0x137c001859b111e 0x220401184170002 0x5e1a480348007) (w 0xe44780230006 0x16a2011c9d90601 0x3ec4108421083e 0x46422788950ada))))) (q (q (q (q (w 0x1e2c4de87f91152 0x8c18080310f1a 0xd62aa869b017a 0x17e16182090a6d) (w 0x295a061c1ff0601 0x2d5453840e98716 0x63e37485ee81ff 0x1e8c3ee88e717b1)) (q (w 0x275c322880a832f 0xa040b088848397 0xdd40e9c6611116 0x105c02241f38006) (w 0x1eac4e485c10b22 0x2fc0f687db114a 0x222c330838d10d6 0x137c442801301a6))) (q (q (w 0xc44488810002 0x80e0f9887b073e 0x2204355818f1111 0x7cc43d888b073e) (w 0x9c45ab8246831f 0x23c45085f30cd2 0xc34006823503fa 0x3a433080eb01ae)) (q (w 0x104a047c53b0de6 0xc5426082231416 0x63c379853b011e 0x408581f30406) (w 0x3f4475408f8006 0x105c57684cf0c92 0xaec2aa84df0baa 0x1f943fc879707a6)))) (q (q (q (w 0x29c442d88590f56 0xe3443d886f10d6 0xd0413583750716 0x6f4375888502c2) (w 0x1ab4047888700d6 0x222444080010006 0x173c1e28334811f 0x21bc16d862f06f2)) (q (w 0x1e3c4d981ff0412 0x2d8437982d90fb6 0xc00984971116 0x3a600083231102) (w 0xc2a02fc6e900bd 0x222c37988a10bf2 0xc043c588a900be 0x21bc4358209017a))) (q (q (w 0x22041a0837906f6 0xc34d80010646 0x1e3c3e7886a831f 0x20541d682c7077a) (w 0xe8c1d089d70396 0x1b7c00083230736 0x14ec36385f90d86 0x63c330888b0bb2)) (q (w 0x23c43b80e9110a 0x72e44088890006 0x21ac23a881513ad 0x15c422489f7029e) (w 0x21bc09286250c72 0x419181cb00d2 0x14ec36386c30dbe 0x22140c786611116)))))) (q (q (q (q (q (w 0xc047887701d2 0x1c22074c8811112 0x21bc092c209196e 0x1ba40f8886b071e) (w 0x1a6c00083230006 0x2364153414f873e 0x1854567418f892e 0x175418584711746)) (q (w 0x267c3c588a90b22 0x95c12a869b0412 0x267c3c282ab0652 0x1a6c191886f0412) (w 0x21dc43d82eb0686 0x22820e5c8811112 0x222c37981cb0c5e 0x2214355839f029e))) (q (q (w 0x21dc074887b031e 0x44408889011e 0x1a6c092414f8006 0xfc42d34125873e) (w 0x2a1432b85590f8e 0x239c45486d70db2 0x1a6c4cf87850f16 0x176437486ab073e)) (q (w 0x167c20e84588397 0x13343b4852b0b3a 0x239c4de811b11a6 0x127c05281430fba) (w 0x1e143c687190162 0x2ce4456870700aa 0x1eb40e5820d040a 0xafc39587330e4e)))) (q (q (q (w 0x137c07b8a9b079e 0xbac1a186ab073e 0x1a6c37481f1031e 0x1202ac323024a) (w 0x190c05880c1040a 0x2a4c36b89fb133e 0xaac473889d0652 0x49402a87a30f4a)) (q (w 0x53c330888b0dd2 0xe7c355834305d6 0x1ab42b180e910f6 0x419188810006) (w 0x222404788770d36 0x21ac1048034800b 0xd041bc837b10de 0x31943ca405589be))) (q (q (w 0x1ab41ab8209006a 0x2adc03584f509be 0x1bac2ea85910772 0xc8c0028887037a) (w 0x42c001808f10ee 0x29644088890002 0x2f940528cb310dd 0xee455b86ad0736)) (q (w 0x221c0de86eb00aa 0x23c43b8323000a 0x400188811112 0x1c0463088f4814b) (w 0xc8c1dc865308ee 0x8244c040e9910e 0xd207bc69b06ae 0x31941e2835903fe))))) (q (q (q (q (w 0x21bc63182db114e 0x294074888b01ee 0x137c00186ad00aa 0x2adc19188891102) (w 0x1ac1dc808f10ee 0x15543758001037a 0x1bac46e8005110e 0xc8c0028887037a)) (q (w 0x16000808f10ee 0x21dc442837502c1 0xc000832301a6 0x11ec0278728806b) (w 0x8043d481630066 0xb0c29b83d70022 0x4605e81b109be 0x254411388a10821))) (q (q (w 0x70431389570de6 0x1444080111116 0xde44378341006a 0x4001837b10d6) (w 0x2b9a02ac1f310ee 0x141c4428875082e 0x222c313813f1142 0x15436f86e90d9e)) (q (w 0x2f4002888109be 0x4001837b10d6 0x297a02ac1f310ee 0x255c44581590cfa) (w 0x5443d181ff11ce 0x21bc00280031706 0x21dc00080bd0362 0x1a342e08044811f)))) (q (q (q (w 0x125c4ef8a05082e 0x4fc4508507110a 0x1b7c374888b0c4e 0x21ac05e8055011e) (w 0x137c1a0837906f6 0xc00288810002 0x1160f98877006a 0xe6c0c4801110d5)) (q (w 0x1ba401a88810002 0x21bc0f9887718ee 0x4c442853b199a 0x1402286611116) (w 0x19f451540118006 0x15c436c898b15fa 0x2cac473889d0a9e 0x1c2443587a30f4a))) (q (w 0x21bc5398011011e 0x14ec66686c30d8e 0x4c374888518ee 0x21dc02286611116) (w 0xd4001800503e6 0x23ac34389868023 0x1f7447387f90992 0x1162aa87850f1a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532504),(1,16913072193),(2,15302459457),(8,123708481429569),(9,7583998017),(10,316950432826297992309933252653),(11,125902470520893),(13,2353017036080757964170407656497157),(17,1785000614852978234564148115701768),(20,5132046384832301979782318232444953),(21,108312969625746),(26,109963712667705),(27,2656538328690782707716),(28,7674638256168252833925),(31,115465033922666384537092118),(34,51344027725808609576870461620162371600),(43,1008922877648969781),(44,419275065364612319058586420451510654836761),(45,72846082657519208192385181),(47,34155880939179279372230681),(51,972865490711117969),(52,508962287592579117),(53,123151812567105),(59,1612350795582873670),(61,106390194929471083826520073),(63,106114550341789),(64,125908377215140),(66,4612122903329531928601),(67,128451320029296518781566984),(73,8412688192239324790921),(75,117108861247637),(78,4612208489316382941213),(79,783712657094131845),(80,8412688192242479046804),(81,7969952811029311627421),(85,117110539198621),(91,990910679572824221),(92,11843372681013041209369),(93,9445872508950126321829),(97,11363937476332707291156),(99,1013428677709676701),(101,1031443076219478109),(105,5704785977),(108,563012082606768176),(109,4058752117311491325974),(111,37783212016548400826122288),(112,990910679572979874),(114,99516675235989),(115,316950433490335737471323045908),(120,954862087519273109),(121,1153060609002799322),(122,1837537374759501869),(123,2596398521567504578008112414695456),(127,29318849481640505934020633),(128,8302007727799349387421),(136,254443782598804387826684152745179218808002090901864464),(137,810710061843685401),(146,34155880939182578645508141),(147,6494001601654664929431),(152,16106922057),(156,15385161086951720706101),(159,1139543212245655772),(164,87421711712403),(166,563012082606809148),(168,316932297389292598355365699609),(170,1013430326977323167),(175,37782658398028115235676185),(176,14295728309),(177,99373252396320157627063843763887949348868),(178,9335137992516784791700),(182,1391681011582509109),(184,15302557813),(185,125906632220829),(186,8458074320260343186084416144515092),(197,37782658398028115235545113),(198,1638471),(201,68725986992188),(202,869278850789572753),(203,11843246592868596850750),(206,102763232998679560843395092),(213,210015110307902),(215,15237587122817306656838),(218,174244844862239611570232291925971939082256),(219,871548476862227118710610698257),(220,792320314347832162433081122845),(223,207187025617633284),(224,139104396026052),(225,7748197418119631013524114122194960),(227,123706736386205),(228,106114550341785),(231,707149264204234897),(233,1139534413400809537),(235,888879638445325687875946545198),(238,6247291662581904932851011415121936),(243,68010047306124572525862975),(246,1531279404348022804),(250,15237276342003666550819),(253,128654404575399),(261,77380587593332631719510190),(267,287231710822347576694874218532),(269,792724804889387141),(276,99514191454269),(280,1612349146919665734),(290,139100368150591),(300,693273021504083733080027897878),(301,10994759392781251469346),(302,33853465088905123471802384),(305,102815948365981),(310,1032469801304868079467978063892),(314,56826376503412194704334981),(319,762608845529972652153246064665),(321,139101979648157),(326,1711436585125814325),(329,427425893280732122700422724603726981906458),(331,16980025501),(338,139104396026037),(339,11363577191111498047513),(340,37782658398028664991490073),(341,3383611),(343,72846082657509311044124829),(344,105014837387408),(345,131403183644834),(356,2361403943108284235792),(357,4132291374184401190928),(358,98960409042969),(359,1153027619090079901),(360,132503030833310),(362,918838790138994845),(364,9335137992506650107957),(366,8707732492637753811089),(367,72845197092188885391384712),(368,8892393595856011690141),(380,4169256927072952254493),(382,9445872506202152722605),(383,174245343525688410133942157300823287627796),(384,11363464596172608667668),(389,13134604257418382221348),(413,37782658398028115437027373),(419,37782068102217756731219993),(426,114852675792886372848066589),(457,117111478493317),(460,4132291374184401190925),(462,12617949330),(469,106115691405456),(480,188022797279305),(481,1085478022793167006),(482,9335110950025614958756),(508,1765446791144415257),(516,132504641372318),(517,8560320691627646886052),(525,563012082607030310),(541,70126110225840184923299976),(542,9335038892430503157900),(551,106390194929471083827011616),(553,102762974708232082422341652),(559,15237506058023611187222),(560,8412688192242478907524),(575,316950433269073875132683321389),(586,12953575482),(593,1427417854162338036340689111753177456894574613),(609,102762089264516544363667481),(618,1531277205324603421),(639,65965535748777603023199265901758554137),(640,8634071634176657293499),(641,14020088509750865002525),(662,940872212515431151126664429584),(667,38688024543114886778167321),(671,436884901942722589),(681,77380144830940816776495277),(690,693273021061321341265286209541),(691,38690238310050061189816349),(693,15237587127765780119590),(702,6916611190383738701679098063134745),(720,170161456236170985723697901083265981628436),(726,316950432383391463865967853604),(729,8597173647378352480404),(732,139103792046253),(741,3579091735398568075293),(743,9445872500153832145069),(780,33853944816854227697106988),(782,218256145440802),(788,132506520756425),(790,139104396091610),(795,69219305180665320205295780),(810,115757783444841691095670809),(812,7727915008517750424194824266022968),(814,21270183535851543029125133690326351932),(816,139104395993276),(832,508962288934920212),(833,1080978822957408400),(840,37782658398023166896316436),(844,4722888959255795712050),(851,37782510954694208404062237),(852,316950432567971496243014959129),(855,4543804502870635901818507262853267),(858,114852675792884722238455837),(860,990909029164441747),(861,1031443076219478152),(864,4722929494952252088380),(888,792315780876008606474164346905),(895,12148047933),(901,218255339962372),(903,4605269960567587193850556039180399830630547460),(904,129659803073003585993244677),(908,3449141),(909,217706389553168),(910,3514653),(911,213858098855952),(912,3547417),(914,16980025517),(917,215507366297616),(918,126033542186047456325828627),(920,983017481616919004014505730073),(921,224853215133712),(922,128452869835063674763231274),(924,486444290798067750),(925,15385134060406556999730),(927,316947711304168647370381492256),(929,103366643671197),(932,3449113),(933,115153431089379335219609608),(934,114852675792889672457035836),(941,103366643802285),(942,3547421),(943,15532708012996233412658),(945,115153431328101454638915609),(952,14227873881),(953,4482947375374627096552869110947985),(958,3481901),(959,69288605738228709588094417783083925508),(961,9445872508950931677341),(964,4722875445156432445485),(967,3547445),(968,63140926257732843367615236159144566814),(971,96718788228421267281387537),(972,3547451),(973,3416379),(976,38690238400107759884599316),(981,3547457),(984,3252549),(988,3481929),(991,216061149134924),(992,217710416576588),(993,71333744593204226374762653),(994,15237519572121028206614),(995,224307486343244),(996,3481959),(999,6247232239948603705663047141138448),(1001,2596309379608474481973849087016980),(1002,3449173),(1004,2596457946921479298736985873817625),(1006,3383639),(1008,3449175),(1010,3514711),(1012,3481969),(1014,792320314347832162433081188381),(1015,7121285481251126616208),(1020,3514721),(1024,3416421),(1025,3449189),(1026,3121509),(1027,7969682546116556038180),(1031,3449191),(1035,8597142115583354110089),(1036,218256615301124),(1039,106115422855328),(1040,3726688208735562776580),(1043,38689795687280279854383149),(1045,11409850531),(1048,454910296507858964),(1049,99516675170332),(1052,309521886338996882511407456288),(1054,8560320691077555454084),(1055,146090526637718666236546646020),(1057,21270183535851542438757256940415844384),(1070,114852675792889670577692701),(1078,309520072839573508968824668208),(1080,1139543212245459108),(1082,14228553845),(1089,103065206037017355815780372),(1097,1031445275444158665),(1098,106390194929469434559201309),(1099,139103926198429),(1101,12148056210),(1102,3416373),(1103,114852675792886373586272315),(1104,1153060608667295957),(1105,3911115109376611991556),(1106,3416405),(1107,139103926198485),(1108,3481957),(1109,107900909315475872514605076),(1110,1697253590914048327684),(1112,9445818463007228067985),(1113,3383655),(1114,2941285),(1115,3416445),(1119,16912392245),(1120,11363757331797856657428),(1121,3514709),(1123,1085495068914524333),(1124,102765963206874462404886548),(1125,316950432715432857192739782701),(1126,14020102025498824769596),(1127,871548477895258300936769241117),(1129,15237560107816880586802),(1136,1139540462392541341),(1137,12987084341976316444704),(1139,3383679),(1140,3137893),(1150,3911115109377417396240),(1151,127555161317512),(1152,316949525873647335812071145504),(1155,77380144799410671918325920),(1156,119310501748820),(1157,119310501748832),(1158,1085491219751575688),(1161,3219755),(1162,1031421083302281352),(1166,1153060608197230765),(1168,3219739),(1169,2892061),(1170,12544308434413077864468),(1171,703187724824866011978448142348),(1172,70126110225840184923062404),(1173,1153060609002537133),(1176,12953460894),(1178,127556302266504),(1179,12953444502),(1180,106115422724250),(1181,12752019606),(1183,93393799678285097522987044),(1184,96768030433416),(1185,1044961021927170212),(1186,196819359965222),(1188,14020102025497213886517),(1190,14020102025497817874477),(1191,15237587127765779923006),(1194,9445872508951737270445),(1195,139104396026020),(1196,15033081921),(1202,104464209068176),(1203,1139543211976859771),(1207,779214004799283336),(1208,103366643687583),(1210,89070979195029),(1211,779216205164724369),(1212,12544182333623511719955),(1213,4169419077552942923798),(1215,1062977070777934025),(1217,103366241001619),(1222,11584834534455804051498),(1223,196820165500966),(1227,3726679203735130128406),(1230,14020102025498824900668),(1233,95667780509840),(1234,8634107672321068671133),(1235,97318457319579),(1236,106115422920868),(1237,1153027620230865041),(1239,132504641388689),(1240,106115490078874),(1241,93090424327065744601022489),(1242,1139531116543770772),(1245,1044961021121560709),(1246,3514649),(1247,71334187369106840803901597),(1248,9445818463005819084976),(1249,102761941677051505598177305),(1252,792320313167227029267520135193),(1254,15369470133),(1255,1053944579265757355),(1261,316950432235930115561029345305),(1262,309521886043736398336352296985),(1265,762606125446910048283285200916),(1272,1049447025274388617),(1273,38690238463179047536394260),(1274,855783445070250121),(1275,1139532766214004890),(1276,1720507007641796670),(1277,93091568047717962198982676),(1278,139100838273117),(1280,563012082606768164),(1281,2596457942085776020266374278848537),(1284,1153060605781328045),(1286,1044945626281066649),(1290,11363757331797655191572),(1296,102762974726248130400165907),(1297,125907571703941),(1298,1540279456777158678),(1300,7674638256168789745804),(1302,12953575568),(1304,7822230225905956069522),(1306,77380144857965713075601581),(1307,1720445434789085246),(1310,477433792404242448),(1313,1058450378654703789),(1315,972888031169290388),(1319,115154685603103580226994202),(1321,76473007546184552854880396),(1322,63145226135999178799854289615189409812),(1324,1139543211641413805),(1328,4169256927623446462512),(1329,1724930340235657286),(1330,38690127728669760684703814),(1331,1720445433983516731),(1332,1720445432909774907),(1333,232759326779201260784242049044),(1334,129662016957052695708631072),(1335,86871620378773),(1336,210013230997563),(1337,139104127590618),(1338,93398263844395780231938084),(1340,217707664891920),(1341,316947711304168647370381459476),(1342,1153027620096811168),(1345,102762974748767778006278164),(1347,1720445434587914334),(1348,1153060605781188768),(1350,38688762466927079143505945),(1352,1724939137402552390),(1356,1139536614571606189),(1357,792320313167218022068265410585),(1360,93090424327067394069930009),(1361,77380144799411771899715744),(1362,1153060609002873052),(1365,8276064952579355475497633100480532),(1374,703177749821822150881258446868),(1375,12544308438262509412372),(1376,1058448727910678691),(1380,20771662155537440301522509057554415676),(1381,1720445434587889761),(1383,477427195334377476),(1390,693275741697817783197606526996),(1391,139103590424757),(1392,117110136389781),(1394,2810197),(1396,1153060607123480620),(1397,140750441906333),(1399,1661888742619365446),(1403,1607845547090944070),(1404,1139539913912131717),(1406,1139531116745236628),(1409,553984538695680016),(1410,972865490711019543),(1411,11806425149669892284448),(1415,106115020202148),(1416,1044945627421900945),(1418,12101573067495239655432),(1420,38690127742186055916830758),(1421,8707908163812768448712),(1423,130870499888155476302905380),(1425,4612122914324043997206),(1426,4169464109700120559632),(1427,8707908163812835532964),(1428,114852675792886373922201660),(1429,999920078253678749),(1433,14020088509751939137596),(1438,287228687880555185774088364040),(1441,114852675792886372445421597),(1442,1535797849865699425),(1443,14610226662232278917138),(1446,1769961385082691605),(1447,1013428677709832349),(1449,841834288809837219203554377733),(1452,94905288805022433112514586),(1453,1153027620231053345),(1457,127554355789863),(1460,14647169687227289714692),(1464,841829755338013664342807093253),(1465,972865491113812104),(1466,959377231817367688),(1467,96768030212135),(1469,999920078253367443),(1470,777463219196379063835288641562),(1472,15369281682),(1473,792320313167227029817074647065),(1475,102763306875726195203448852),(1478,104464745980056),(1479,139100905971775),(1482,209464549220390),(1483,14130782489940075184173),(1484,21270183535851542438757254739513286681),(1485,16040960174),(1486,1067482317055287450),(1487,9445818460806795624557),(1489,107598235323386771469148165),(1490,1153027620096925872),(1491,20771662138202652494421466907389829140),(1494,7121298999746992914589),(1495,7121298999197237100701),(1496,117110941851805),(1497,2596457951152719667388187985289241),(1501,316950433490308707625543639060),(1502,128657961754837),(1505,1044945627622547465),(1507,66497856833787026402918545),(1508,1076489516310028442),(1509,127555161342085),(1512,99516809453715),(1513,287236244995124885058167873556),(1514,2924887),(1515,1720443784515035230),(1517,107598235323386772274618404),(1520,1860038329056772166),(1521,1715941834356146235),(1522,7584096329),(1524,1603343596529295405),(1525,1044945077666177176),(1526,117108861280405),(1527,1153060608599883949),(1528,129757741752521),(1529,1044931882184392850),(1530,1044945627422122150),(1531,1860042176340738086),(1540,1153060609002922172),(1541,1067482317055295675),(1542,986392784616775837),(1543,37782658519623655907237908),(1544,1085496718383685796),(1546,12617949341),(1547,16980025388),(1551,1032480683002335199981673553940),(1552,1153060608532979900),(1556,138554573095021),(1557,83568588398613),(1563,9445872506202488266909),(1566,103065649051647038205034588),(1570,7121298999746992775321),(1572,940873120095352198418110316589),(1575,1540282755513466953),(1578,2596457943596933294784660747231257),(1579,128452869848574473645342762),(1581,1139540462862295213),(1585,990895280436936748),(1586,121504357056540),(1589,1153060607928795309),(1590,127557375934609),(1591,120960776315013),(1592,1153060607123480733),(1594,4228177943),(1595,9335083871795551903797),(1597,6641530511650326749316),(1598,21270183501185594708728575764503871524),(1599,139101174472732),(1600,14020520861914041376821),(1603,8634121187518332969124),(1604,140754468479133),(1608,5977452229146098933896),(1613,85770296074293),(1614,106115556941882),(1615,9445602264932655808665),(1617,1044961018638409861),(1623,626470506403799818720421068957),(1626,176478126350395),(1633,99516675203221),(1635,9335061428572729606317),(1642,9335083948771768795324),(1646,11208376452),(1648,12080554069),(1650,3652860692347027234834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453876 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c0db80870fed 0x6f401982c108f2 0x81c1008162809f 0xe8c1d080450602) (w 0x13c20b80bd037a 0x11626f86eb0aaa 0x105c02281970fd9 0xdec43b886f10d6)) (q (w 0xc1a0837506f2 0x401a888109be 0x11600888870dd6 0x5a405e816110ed) (w 0xce4437813706ba 0x1ff43ae839b1486 0x6f42aa86eb0ad2 0x8ac1e2404f8002))) (q (q (w 0x6e443b82b910de 0x1eac02787ed07aa 0x229c63285690ffa 0x22140228cd50a0e) (w 0x1ac0de86eb0aaa 0xee401a8011110e 0x426f80030d5a 0xbe2008c0051102)) (q (w 0x6c44ab888b0586 0x1c9414b886f10d6 0x41918877044a 0x4443d8003000a) (w 0x239c15289f8806b 0xe7c00283d10f46 0xd4008887b0d56 0xe3443581b10682)))) (q (q (q (w 0x222a022c0010006 0x1402286e9054a 0x11600181d30006 0x21ac632838d19a9) (w 0x114443806b0a7e 0x1400186ad0772 0x11601a801110f6 0x1e340e088c31191)) (q (w 0x125c15380c51116 0xc44288750026 0x14440800109be 0x11443b801110f6) (w 0xd41618a60809f 0x21ec02288770686 0x4fc44540558022 0x150c002800300aa))) (q (q (w 0xc1dc82770722 0x22b2035c0450022 0x46415181ef0066 0xca436b8565023e) (w 0x1e9c15588e70e92 0x137c0a889c90f46 0xbac1a186ab073e 0x13a043c0bd0362)) (q (w 0x21ac04386df1142 0x1ac4378635071e 0xc00288810002 0x21dc01a801110f6) (w 0xe7c07f404f808a 0x21bc29d8a9880d7 0x222c0098055110a 0x1ac443804f0cc2))))) (q (q (q (q (w 0xd402288770686 0x4002801110f6 0x34c44240038006 0xb1c3e7400582c2) (w 0x62c1eb8b070746 0x1e3c3d583230362 0x4634f874d109a 0x263436b820504b5)) (q (w 0x196415588e718fa 0x1b94303874d1082 0x1d3201ac2eb0d3e 0x1e449340458d3e) (w 0x1e3c3ae83d70f9e 0x140c60f884d0f4a 0x1122027c0bd0a3e 0x6f402740558802))) (q (q (w 0x2aaa027c3a10746 0xcb45ac8257169a 0x21e24b84d90d2a 0x2cc34c85210221) (w 0x21c0a282f31442 0x15641fc87331242 0x1f5451b83d11536 0xaac47387ab0e42)) (q (w 0x210442688470582 0xe7c4a6833b0576 0xdcc1c4887b10de 0x8a45d9886b182a) (w 0x136434a869f0dca 0x223c06984970002 0x21ea043c8851112 0x23e1cd839f05aa)))) (q (q (q (w 0xb5415783b3038d 0xaac14d898c814b 0x6ec1e787850596 0x2e44fd82eb035a) (w 0x29443d80b3951a 0x270c1f6805b011e 0x39c43585070afa 0x136424b85671406)) (q (w 0x222c34a869f0dca 0x21bc1ad83230026 0x21dc00080c50d22 0x2224442888f010e) (w 0x1f6202dc88512b2 0x16dc2fc84d9092e 0x176c112817310d6 0x1641cc4087802e))) (q (q (w 0x1e3c3ae83d702de 0x2174292884d0f56 0x4c34f86e50362 0xc8c1d083a3073e) (w 0x5b202cc001018a 0x1ccc27f873101ea 0xe8c34f86e514f2 0x29600083230742)) (q (w 0x81c60f85210efd 0xb041eb87d30f4a 0xc8c37280a50376 0x26fa052c001018a) (w 0xb6c315808f06ee 0x21ac052886f0442 0x21ec043887700b2 0x1b940018001073e)))))) (q (q (q (q (q (w 0x16600b80131116 0x4c44586e5010d 0x1cc2043c0010006 0x1e4438d884d0f1e) (w 0xf3c0d681bb0576 0x2492052c6951706 0x22943bf89b30032 0x148405287a5113a)) (q (w 0x1a5426c80e71406 0x4372869f018a 0x88431582e0814b 0x21c43b80a510de) (w 0x21ac00b80131116 0x16400080d3068e 0x394138882a810f 0x102418a8c1100e2))) (q (q (w 0x222c2ed8277044a 0xd1c43580030026 0x21c02c800101a6 0x3a4463886e81d3) (w 0xc009888b0bb6 0x31405280b281d3 0x21c43d80e910ee 0x4c372800101a6)) (q (w 0x221402c80170d2a 0x2b0202cc88f00b6 0x5540068449046a 0x7fc18a840901ae) (w 0x200c1f684010b56 0x243442384350082 0x184c4a684890bc2 0x16440a6886f1116)))) (q (q (q (w 0x1b941cf887b06e2 0x223c349800309ce 0x16e02c81610682 0x92407580d719b9) (w 0x14c3e34087862a 0x1cac490814702d6 0x28dc2ac855b0e66 0x12f42838bbd0bca)) (q (w 0x21c44d830d0136 0x222c15c82bb0bc2 0x6c43cb883907a6 0x1a7c19380ab10d6) (w 0x16c349800309ce 0x1d743d5884111ce 0x5841a0894d109a 0x223c372800100b2))) (q (q (w 0x5841dc8277072a 0x16400184e7169e 0x178416d808680b7 0x21bc10e814d1116) (w 0xc0b0834100b6 0x58202dc059111e 0x16c44440a586e2 0x2ce154815e80b7)) (q (w 0xbbc2898819168d 0xc140b78167041a 0x1a4c3c7875d0602 0x1944132833e81d3) (w 0x16240f1819900e2 0x19d431f86d50a9e 0x233414685070bf2 0x1e4074884d10b6))))) (q (q (q (q (w 0x42c1dc82cb00ea 0x21ec19186930d3e 0x178424480bd0362 0x4444582db0006) (w 0x21bc1ad886b0dca 0x1e92008c0010166 0x441eb853702ea 0x28c43581b1017a)) (q (w 0xe7c1d183a110f6 0x16427386e50736 0x21bc1ad83230006 0x223c02d88770166) (w 0xd2008c0011112 0x2cc15f83f91226 0x1b9405c83cf1706 0x6d41ad80010646))) (q (q (w 0x2e0c1e78a9b0376 0x40443d80b905d6 0x1b94008818b10d6 0xc02c84e70d3e) (w 0x2cc437835b0646 0x2224447805b10ee 0x8942dd40118002 0x233201ac4050bbe)) (q (w 0x5c27386e50196 0x1640018011111e 0x278c16081dc80b7 0x1b940d880bd07ae) (w 0x224a05cc0010646 0x1e3c05c886b0a7a 0x139c02d884d0f56 0xc008888f002e)))) (q (q (q (w 0x16205cc8bf00b2 0x3a60088003006a 0x2e443782210c6d 0x164008840509ce) (w 0xa8413f40b98006 0x1b5c5c183cf03fe 0x239c3d5878f0b76 0x222c420884d0bb6)) (q (w 0x1a7c372847f00b6 0x44202888f002e 0x4191800300b2 0x21aa02dc0b9117e) (w 0x8640ff8151018e 0x2e402d886f0c6e 0x5c27386e50002 0x1640088405111e))) (q (q (w 0x3a443b40118006 0x1abc43d40118022 0xee4421806b0a0e 0x6f434f86e50216) (w 0x27443585550002 0x16e0088887111e 0x21ac05cc4dd0139 0x1641cf887b0156)) (q (w 0x223c00888870d26 0x239c0d580ab8002 0x1b941af894d1082 0x31e4478011110e) (w 0x70a074c0a510f5 0x5bc1e98abd00f2 0x2bc47387ab0eba 0xc5428f8841109a))))))) (q (q (q (q (q (q (w 0x21ec10e886b06aa 0x1b940b080a50712 0x221c0de888f0d3e 0x21bc02c80010022) (w 0x31c44786930156 0x1e41a480e880f3 0x16444780c710de 0x20640ff8b1e80f3)) (q (w 0x14b453c802d109a 0x52c0f480750076 0x340c18185001e 0x2fb402d840100c2) (w 0x141c1318377011e 0xe8c1d0886b10f6 0x21404e806b1086 0x42c1dc84d30aaa))) (q (q (w 0x6f434f86e50006 0x221c1ad82cd0d26 0x2cc43780590022 0x4447807910ee) (w 0x21ec051886a805b 0x1b941cd839f009e 0x221c1ad82cd0d26 0x2cc43780590022)) (q (w 0x4447807910ee 0x1e443b8085005a 0x44443888f1112 0xc01a802d8002) (w 0x2fb4260403580b2 0x10142ef8943042a 0x2e4421886b0a0e 0x1b9400184d30aaa)))) (q (q (q (w 0x221c0de80590d3e 0xb400b80010022 0xee43b88bf111e 0x13742aa80cb1085) (w 0x221c0de869f0dca 0x223c00b80010022 0x22fc02c8003005a 0x4601a803b10ee)) (q (w 0x2e3c00bc66112b1 0x4444280131116 0xfec324870e805b 0x3ec43d84530a22) (w 0xdd424b8abf124a 0x10644b386610dae 0x229447380bf09a6 0x1e9c3a4811912b2))) (q (q (w 0x2fc1e887a30f4a 0x4400180010362 0x134c06980131116 0x21ac1c68016806b) (w 0x222c008802d006a 0x5c444488850026 0x230c5b88036805b 0x14dc59e878d0582)) (q (w 0x1b1201ac2091366 0xde452185cf0a02 0x18b201dc6f30c5e 0x13e1bd8c37181a) (w 0xec437803510d6 0xe7c1d183a110f6 0xc20c80010736 0x4c44586f301a6))))) (q (q (q (q (w 0x17844aa40358022 0x21dc444820910de 0x69c2a78aa28077 0x1e9c0ce8b830db2) (w 0x1c642a188e71186 0x26cc43587850f1a 0x125c01a803b02a2 0x3142b186f30912)) (q (w 0xee4016887700ae 0x222c00880030002 0x34c0b888890026 0x5a016c4d3110a) (w 0x222c008802d0682 0x4200bc8850026 0x178421c402d848a 0xbc46189c307da))) (q (q (w 0x3144d980230f1a 0xf1c01688770076 0x34c0088001077e 0x222c24486df09a6) (w 0x1bac44384970026 0xd64428003002e 0x4400083b90051 0xa6009888b0006)) (q (w 0xde03e82bb006d 0xdc437862f05f9 0x3f4410821710f6 0x96428883cd01f6) (w 0xc20c81b1167a 0x26f4009888b0022 0x31422987190f4e 0x270c1fd84c30a0e)))) (q (q (q (w 0x44d9878d1186 0x3f401b4059892e 0x8e0118119079a 0x18b4142804d0879) (w 0x208201bcc370bf2 0xbac10b832b09f6 0x132c07d803710f6 0x69c1e58aa30a9e)) (q (w 0x6743c1886f0046 0x141c1fd805910d6 0x1e9c26189c308a6 0x1f744de88c30efa) (w 0x1e343c587190556 0x31416c89b30f0a 0xd401488770076 0x1bac4438489092e))) (q (q (w 0x426980170dbe 0x222c00880030832 0x34c0b888890026 0x1bcc0274017910a) (w 0x24941f684368047 0x3140b88b3d005e 0x230c01d888510ee 0x8c43584d90f1a)) (q (w 0xee402b86f30912 0xe7c43d802d10ee 0x4c44580170736 0x40018011110a) (w 0x8c16c89b28047 0x15c37984890076 0x41dc802d10ee 0x4c44580110006)))))) (q (q (q (q (q (w 0x2212011c88501a6 0xa644289590052 0x222400084d900b1 0x122401d802302e2) (w 0x222c16c80030de6 0xee400880570026 0x2214014887701a6 0x1b7426c819c805b)) (q (w 0xae42f086790c7e 0x161c0d3854f079a 0xb443585430b1e 0x1c6447388c30f4e) (w 0xec4d987850f1a 0xb642b186f30912 0xa443b8057018a 0xee406980170046))) (q (q (w 0x222c00880030002 0x2f2200bc8850026 0x5a4224839b026e 0x1e9c2838531079a) (w 0x1e3438c813f0e3a 0xa443b83911366 0x18a415c81ff0516 0x19ec338834110e2)) (q (w 0xee437984890cc2 0x5c2ed80110c4e 0x34c00180131116 0x405f81b102ba) (w 0x8e4428959110a 0x21ac4ac8543027d 0x222c00b80110046 0x1b1a009c8850026)))) (q (q (q (w 0xb0c60b401786ea 0xdd417c887a8047 0x40d8802302c2 0x262014c0130022) (w 0xcf41448287008e 0x2dec054848b0ae6 0x55463780ed00e6 0x189431c844915fa)) (q (w 0xde462d875b18d6 0x17c53d886f10f6 0x21dc191869b017a 0x222408586e90052) (w 0x14ec00081b102ba 0xc008801309ce 0xc18684088053 0x22a42c885aa805b))) (q (q (w 0xec34d89e30f16 0x12e41f6802d10ee 0x161c1a085f9033e 0x198405788a1120e) (w 0x222c0b286f30912 0xc29d84e70052 0x444480110026 0xf4c65a887a8053)) (q (w 0x1bac0088b8f06ea 0x8c00081b1005b 0x8e443888b0022 0xd6009835d02c2) (w 0xe2c3618bef114d 0xee4380803510de 0x1cd201ac0110026 0x164c30182570c92))))) (q (q (q (q (w 0x15b424087cd0f7e 0x215c28e850d0ff2 0x1aac538890110b2 0xdd4016887b0582) (w 0x4420c8161171e 0x194c37580010362 0xc2aa84d306ba 0x84c07040378026)) (q (w 0x240415c8507010e 0x1aac26e8555005a 0x2e3c1ba85e110f6 0x4c001800102c2) (w 0x238a016c6eb0022 0xdc016403b89ba 0x221c00081b106ba 0xb60088c17006a))) (q (q (w 0x222c380805f15d1 0x4400980010772 0x15b42278480806b 0x1c7c3e584dd0aaa) (w 0xb0415d83a30ff2 0x1f4c01bc1510f1a 0x21bc026c20913c6 0x44001841906f2)) (q (w 0x21ec01a865306b2 0x6c405e82cd14f6 0x1a6c44386eb0002 0x2224014802d10ee) (w 0xc20c804c809f 0x21ec01a865306b2 0x6c405e82cd14f6 0x1a6c44386eb0002)))) (q (q (q (w 0x2224014802d10ee 0xb440ff83c4809b 0x290c1cd83b502a2 0x1344378c63114e) (w 0x21ec01a8653009e 0x1a6c1ac80bd14f6 0x1bac0168877059a 0x40d88029110e)) (q (w 0x222400980110d5a 0x21ac1c681608053 0xb600880130052 0x5943798177120d) (w 0x21ec43781251116 0x139c008837b071e 0x419180030026 0x1984034888a806b))) (q (q (w 0x21ac0168877006a 0x12840148c651112 0x13600880130d5a 0x1b6409b854f13ed) (w 0x1e1415588e70656 0xbac57e80af13f6 0x21ec22486ab0686 0x79c08082830c4a)) (q (w 0x1b0c36f804d10de 0xc8c34d80350d8e 0x4273802d10ee 0x319443588890006) (w 0x1ab400984a10052 0x82439f402d8022 0x21dc166887b0d36 0x6f4008838d06f6)))))))) (q (q (q (q (q (q (q (w 0xd644386eb0002 0x1d0c00b8caf0e01 0xd14035401798e2 0xee4002801710f6) (w 0x4c2508c650002 0xd444380110d5a 0x2224014886b005a 0x153c1cd80f6800b)) (q (w 0x1c043168b2b181a 0x1cfc43d8c710d8e 0x21dc166869b0412 0x22241dc8035000a) (w 0x12840148c6510d6 0x6f400886ad0026 0xb444386eb0002 0x21bc1c78cc6800b))) (q (q (w 0x21ac632802d000a 0x128435683b90052 0x224a002c0110026 0x25fa00bc53b09ce) (w 0x8c31380298bb6 0x5c1a0838d10d6 0xc0088013000a 0x1400b8cd48047)) (q (w 0xee400180110026 0x4c0118160805b 0x47c5e1856c8047 0x1e9c3d487490ff2) (w 0xd5c0de84050de2 0xdc1804035817a 0x189c2df81ff0a6e 0x2f42ef80351116)))) (q (q (q (w 0x1ac43d837b10d6 0x101420c84dd0aaa 0xb3444386eb037a 0x440098005002e) (w 0x21dc1ab80010006 0x29cc5f840238046 0x14011802d0a66 0x8e00180110026)) (q (w 0xb631a822b0b79 0x221c1bc806b10f5 0x31dc0008017059a 0x8c437802d10ee) (w 0x12840088003080a 0x1c02000c0050026 0x448e897f0bb6 0x5c011886f0c6a))) (q (q (w 0x4400183b9000a 0x81c18040018026 0x162ee86728007 0x2632008c23303f9) (w 0x19da009c2f104aa 0x112c47e401785a2 0x2b941e040238892 0x11c21c402d83da)) (q (w 0x21dc14b886a806b 0x12344e04037911e 0x2fc34a8b86809b 0x15e3d98426809f) (w 0x1660c1808b02fd 0xc2a02dc20d16d1 0x186309805f8412 0x3082034c4670c75))))) (q (q (q (q (w 0x854124406b9812 0x1f6283813880f3 0x12f2042c6230b6d 0x12fa043c4bf134a) (w 0x66c084408f814e 0x28e2ee8552813b 0x1b5436d829f1605 0x110c223863c814b)) (q (w 0xca415186d68157 0x138462a40b3874a 0x8241a583028173 0x190411840c785d6) (w 0xcac0c886d88197 0x155426740d3874e 0x229445b8a5481d3 0x6cc35340eb8d2a))) (q (q (w 0x3de054833881eb 0x3fe34d893f0611 0x2bba080c3651195 0x1914436865f0cfe) (w 0x1f74473803e8217 0x4462c880fe807f 0xfdc3c28acf17c1 0xd8c07f830907e2)) (q (w 0x1b7208cc69b0412 0x22d4185411b9522 0x22dc2814125928a 0x4e60d5836710a6) (w 0x4fe3718b970355 0x263409d813d107d 0x298a0a1c6ab0656 0x46e08d86dd0d16)))) (q (q (q (w 0xfac1f281db0755 0xbac35588d2828b 0x1aac12b8c56828f 0xf9c1d889308297) (w 0xd4c624414d87d6 0x5460ff85ac829f 0x311203cc23500f1 0x2e920aac36d0752)) (q (w 0x2e6c026415986de 0x123403785e10cf2 0x4e634b8138809b 0x197a073c6a301cd) (w 0x1f02052cb25014a 0x4a449b415d80b6 0x8544a041298392 0x58e1d4833682bf))) (q (q (w 0x53a0b2c2b50ca1 0xb8c1d5414f8d4a 0x5ae1b7814507ce 0x28f20b6c69710ed) (w 0x1bd449540cb8196 0x1784246803482e3 0x5ce05e8adc806b 0xf8a0a1c3510285)) (q (w 0x5d61d5807312e2 0x4207ac55501e9 0x192c08d401184ce 0x17a08dc6ab074a) (w 0xd34184405f8d36 0x5fe082832082ef 0xfa20c1c3df1262 0xeac19c4189945a)))))) (q (q (q (q (q (w 0x4e00981428317 0x26c41f382d3134d 0x50e1b781590752 0x13a08ec7450239) (w 0x56634a8525187a 0x63e34b834f113d 0x32a0c8c1d107d1 0xb1445981af08e6)) (q (w 0x37c420865d057a 0x183434f8b330c8a 0x182065c4170bae 0x27d409640618d2e) (w 0x24dc0ca81c9145a 0x19e0ed8066832f 0x250a0cec5df1375 0x293c4a441ad8bb6))) (q (q (w 0x6140be8507026e 0x5f6175834f0d4a 0x24da0d7c2210529 0x49e0e48237024e) (w 0x2c520d8c6670f85 0x2407641b589be 0x57430c40ed8016 0x6000887c82bb)) (q (w 0x5ca0dbc2e51419 0xb940a241b98e8a 0x25fa0a2c36f0dea 0x1b43f741bb8c42) (w 0x139c44341bd80e2 0x70e37b88868383 0x221a0e3c1d9110d 0x13a444341cb8a76)))) (q (q (q (w 0x7662bb888683a7 0x221a0edc6f9110d 0x14e444341dd8a7a 0x79e243888683c7) (w 0x221a0f4c55d110d 0x122c44341ef8912 0x7ce247888683e3 0x221a101c581110d)) (q (w 0x15ec44342058aea 0x83e2c18886841b 0x221a0efc1df110d 0x14bc44342178af2) (w 0x8a62bf88868433 0x221a0e6c1cd110d 0x163c44341e183c2 0x8c62c588868457))) (q (q (w 0x157a119c58d110d 0x158c24842458ac6 0x9662b184f484ab 0x79212dc5630a99) (w 0x158c27841e58ac6 0x98e2b184ee84c3 0x2132c5630df5 0x1b8402242678dea)) (q (w 0x31e34d80c6808b 0x1b020dbc5e1036d 0xd9400a426b8dc2 0x34e35580d2802b) (w 0xbfa059c6ab0165 0x1b84085427b8bb2 0x75e37081d68217 0x19ea009c3510025))))) (q (q (q (q (w 0x734039427d83de 0xa061678a7c84ff 0x2212142c3810621 0x22412342879856) (w 0x6ec4da84488513 0xdfc4c141bb880a 0xa3610c88928517 0x9f214bcc11190d)) (q (w 0x80c0c4427d8bc2 0x784039420383e6 0xac214ec1cd0537 0xa6614c82950116) (w 0xa7e09e81411145 0x532150c2ab0025 0x132151ca2d03c2 0x41c19042a585ce))) (q (q (w 0x31d42e642a78762 0x1914459845f129e 0xab60e586be8553 0x3340e7814900e5) (w 0x40c0cb41cf8206 0x2bdc18540cf819e 0xabe33b863f082e 0x104a101c1db0405)) (q (w 0x35c07084c10382 0xfa206bc0070016 0x11ac03240e1839a 0xa8a158c0990cf6) (w 0x76c1f242b583b6 0xf9215ac2e5056a 0x53415181cd1262 0x77c1f442bb8386)))) (q (q (q (w 0x13ac09a42bf83b6 0x171456542c18092 0x155434584c90d0a 0x672161c8e70fba) (w 0xb4c0e4419d844e 0xb1e17283e2844f 0x291a165c7dd01d1 0x6942b042cd9216)) (q (w 0x69622181e70462 0x79e22a84510845 0x91c09380430311 0xb46373888a859f) (w 0x223a169c1d31109 0x30a43d042d58dc2 0xb6643b887b111e 0x27ca170c34b17a5))) (q (q (w 0x242443d888f0d4a 0x3ae29280ea85cf 0x20f2174c0971109 0x10c5bb42ed9946) (w 0xe6c51683df1632 0x4ac12342f18dbe 0x20f2179c1830642 0x25d4096809f0486)) (q (w 0x12ac444852510d6 0x1a5424b888103da 0x73c435409f910a 0x21dc01e80c9001a) (w 0x27c0578197025a 0x8dc11a80db01f2 0x1f4417882f3045e 0x1a7c2eb86450552))))))) (q (q (q (q (q (q (w 0x222c442888f082e 0x76c0e981c31102 0x27e09484d30dbe 0xa5c4208bf71111) (w 0x2b443581530a06 0x341a0888f039e 0x1cc16386f5117e 0x222c43b803d0486)) (q (w 0x2f940cb812d032a 0x22041318417012e 0x8dc117809f0252 0xbcc18f82f3046a) (w 0x36e18d8246813f 0x27c51683df0086 0x3457c8888813f 0x3dc4c7824103f6))) (q (q (w 0xdbc44583e3066e 0xd8c0c9888f0dea 0x21ec40f83a910de 0x1f4445982c3028e) (w 0x21d443b886b09aa 0x1b7c0968cc312ea 0x3de11a822f092e 0x288c445897b1111)) (q (w 0x41400683c31262 0x8d407b80f90206 0x4a4269822f046e 0x242448584eb0092) (w 0x60c12340f7813e 0x27e04f804901ee 0x64c06581db1115 0x24a07bc6df09ae)))) (q (q (q (w 0xe5c07b8885010e 0x22041a086ad02da 0x70a049c86f0092 0x24c44786f50262) (w 0x440fe825f04d2 0x12404f8881001a 0x40c09383e3007a 0x4140398123062a)) (q (w 0x91c0218a2d0642 0x268c09740118306 0x24c2033c1c900ce 0x326c0c9409396e6) (w 0x330c174897510ee 0x8d411b8067025f 0x60e447809f0022 0x1f440248b05007d))) (q (q (w 0x21ac5f284d51102 0xba44ba888b0ee2 0xa1437a8877012e 0x72436f85550306) (w 0x4411a823700ce 0xc7c0994183813e 0xd9c5dd88810092 0x223c43b886b0d3e)) (q (w 0x70c66182e912ea 0x72405786df0306 0x4411a823700ce 0x36c4d54011813e) (w 0x2204024801105c6 0x1aac5a2409f97ca 0x21dc435887b09aa 0x223c661897502d6))))) (q (q (q (q (w 0x4140c9893b025a 0xfa40a689310682 0x36e02481291212 0x49a049c09307d1) (w 0x36c1314127844e 0x194c16880970c8a 0x8fc0968b731276 0x440a683d90642)) (q (w 0x36e0938931020a 0x28b20b5c5550ad5 0x4406d83e9013e 0x6540c4409f824e) (w 0x222c006810305ca 0x36e04f81270022 0x60e0828319193d 0x25c06d803d025a))) (q (q (w 0x440938237046a 0x24c41ec817e807b 0x44093814d059e 0x8dc008818281b7) (w 0xf406d417f81b6 0x8fc1318b72807b 0x444d583e912ca 0x60e0bf80db024e)) (q (w 0x28b402182630265 0x5fc093803d0306 0xf64026888a807b 0xb944454183945a) (w 0x27c01e818307d2 0xf60088127029a 0x27e024890b0265 0x44021823f0311)))) (q (q (q (w 0x22020c1c0db024e 0x222444281899062 0x8bc1f4824105da 0x6414f4195815e) (w 0x12b422985990b2e 0x229439d83090656 0x2054406878f0f32 0x21ac35585cd05d6)) (q (w 0x191420b887710ea 0x22046618c9110f6 0x8d41178341092e 0xea4516839b015e) (w 0x6541ec824f0ba2 0x134c01e809f03a6 0x36c0bf812d0266 0x60c0088127029a))) (q (q (w 0x4cc01e81d3110a 0x660c1812702fe 0x5fc099803d05a5 0x6920cbc183024e) (w 0x22220d2c06508d2 0x222c44085dd1062 0xf641278019032e 0xf404f81d3032a)) (q (w 0x36c1178011029a 0x60c09680af0266 0xc82008c12702fe 0x4411d8043145a) (w 0x27dc37a80f28033 0x4fc1228157111e 0xe6c1d883a906c6 0x24ec43b886f1112)))))) (q (q (q (q (q (w 0x222c4358211042a 0x25c07180dd01a2 0x10641318be5096a 0x24dc0e48019025a) (w 0x5e40d2403d8022 0x76c1018a29051e 0x640968027056a 0xb8c00889370392)) (q (w 0x2d4c0094043945a 0x1e143c682ab1186 0xbac1a5886b0612 0x21dc43a886f1922) (w 0x22241128221042a 0x21ec021888b0d02 0xe6c51683a900ea 0x4b426980af03fe))) (q (q (w 0x4449b81c90032 0xf40e98885092e 0x223c065886e8087 0x1b7c0e183410442) (w 0xf8c43a88891116 0x330c41882bf07d2 0xc8449d822f0472 0xf40e988850086)) (q (w 0x6409680af09a6 0x4cc00889370392 0x6649b81c90032 0x3450082151111) (w 0x70c4458341111e 0x7fc04982bf07c6 0x9c08289310206 0x178a01ec011026a)))) (q (q (q (w 0x40c20c800d042a 0x10e00880270032 0x25bc115817b0ee5 0x10c15a81db03e6) (w 0x40c01e8319049a 0x4d400c81051262 0x46417781be8087 0x171c43585e70c96)) (q (w 0x1f2406e85a51746 0x265c34d88851002 0xb43ef87e30b22 0x3a443788890ba2) (w 0x84410a88ff0aaa 0x3420b887703d6 0x3e40ff84db1136 0x6408289310206))) (q (q (w 0x4d40088027015e 0xf2021c0430127 0x640218a2d0126 0x118440388848087) (w 0x48c00682151112 0x106400881ff003e 0x28200fc0190206 0x2f94442888b0bba)) (q (w 0x105c20c85550b96 0x4444d886b10ee 0x4840e881df0206 0x10c0e489350032) (w 0x17545ed401f803e 0x105c5128bd50b22 0xbac03a80128087 0x21ac43d839b145a))))) (q (q (q (q (w 0x1bd4644814507d2 0x1e644008061111e 0x3a444587e70fbe 0x4a4082893117ca) (w 0x74c44d8877082e 0x2e044448043110a 0x6407c84d30206 0x21bc007801f03fe)) (q (w 0x1cb2007c011043e 0x21ec17780b5027a 0x32240a281bf10d6 0x223c3258acf0dea) (w 0x2e8c0f385c70c06 0x1ee43e485a500c2 0x265c3ef87e31002 0x21bc2f1855501d2))) (q (q (w 0x340f5821111fe 0x1a6c44281d3001e 0x22242c885d50086 0x226c20b88771702) (w 0x24c400f84d30256 0x6407c8103020a 0x3e20c801103fe 0xce200cc2eb02ed)) (q (w 0x6443d83a906de 0x21ac26a87db0f1e 0x2bc06680a9111e 0x72404f812d025e) (w 0x21dc43a8885126e 0x2c0678b750206 0x2204024801103fe 0x2804447401f801e)))) (q (q (q (w 0x6dc1a0836f1116 0x7fc0fc81f7066e 0x2e04444800f1102 0x10e1d48011003e) (w 0x1240ef890b0079 0x135457284ca807b 0x3e401e87710aaa 0x4400f889b10ee)) (q (w 0x3c4408885092e 0x24dc0e4812c80c3 0x12451880610127 0x21ac44d800f1102) (w 0x186008801f0752 0x18401384eb097d 0x44021802b001a 0x9e00f800f1102))) (q (q (w 0x1aac5f488e9150d 0x844168855510de 0x6dc4458393001a 0xb0403381df046e) (w 0x2e04444889b10ee 0x22042758011003e 0xb84445402b801e 0x7dc10881b710de)) (q (w 0x128401580af05d2 0x222434d800f1102 0x226c43b82eb1702 0x1e12015c011003e) (w 0x125c0648019028e 0x9c43d802b110a 0x1a6c2c881ff10d6 0x226c43b8b811112))))))))) (q (q (q (q (q (q (q (q (w 0xb9a013c011003e 0x6441a083870dbe 0x74409a82cd188a 0x24c082893102aa) (w 0x9c00788810092 0x1a9430984a28057 0x1b7c447886f0a2e 0xac1a083870706)) (q (w 0xbac18e8c450322 0x414498815510f6 0x1240ff8093059a 0x226c43b800f1102) (w 0x7c5c088890b22 0xae01381d10022 0x3e43b885550995 0x1f7424b893b007a))) (q (q (w 0x6dc4458be90ffe 0x21bc007888103ee 0x221401589750422 0x21dc5c08889004e) (w 0xf6008801f1136 0xf41d4814710f5 0x21bc4458be90ffe 0x25d40fb8211036e)) (q (w 0x220444284970056 0x222434d8591001e 0x7c44d88771702 0xb02008c0270022) (w 0x9c0e8801101ba 0xb82007c00f1102 0x9401c401185d6 0x7c40f985e2803f)))) (q (q (q (w 0x9e0cc80ac804b 0x1ce2007c00f0001 0x22242f1860916c6 0x42015c8810ca6) (w 0x32444140118d36 0xa4433d403989aa 0xf616d81db056a 0xb542d28805031d)) (q (w 0x1a6c329888f1852 0xd4401b40439112 0x34c38d403786a6 0xaac473870b0166) (w 0x165442080c10162 0xb540218b3305b2 0x21ec1758653111e 0x10e44488770d36))) (q (q (w 0x44c05e8c7f0575 0x1a6c17580c70612 0xc52024c8770696 0x8d411c806195c2) (w 0x24e306810a80cf 0xe741428341111e 0x277204bc2a71136 0xd0443d88330d4a)) (q (w 0x18344e689a9062a 0xa14442888f0056 0x8d411f823900ce 0x217c26f8417012e) (w 0x21bc20c82b9001e 0x222c2eb893105ae 0x37a015c00105ca 0x223c45f83650c1a))))) (q (q (q (q (w 0x8c2033c88b0bae 0x16dc35e8a7303d2 0x124c31985be812f 0x2fa444480970d06) (w 0x7342e6880d1002 0x2f9432282bb0386 0x175c20c841700ce 0x8bc11c82411116)) (q (w 0x21bc17189310572 0x13ca033c2e505ae 0x25e11882330396 0x1a0c24986330b79) (w 0x24a04bc1c3012e 0x2e0404b888f06ca 0x1f143ff8be91112 0x137c20b864517ca))) (q (q (w 0xc8407c81a30336 0xac43b8067054e 0x222c43783b10bae 0xb9416b893105c6) (w 0x3c42f84190002 0x17cc31d402b8572 0x342dd81fd0806 0x177c12580410b6e)) (q (w 0x21dc1a0839c80cf 0x24e370878901b2 0x24c4448b8100cd 0x41c447886f1116) (w 0x24c415c831f00cf 0x53a049c2e505ae 0x2f4443d88770ec6 0x18ec43585f3037a)))) (q (q (q (w 0x136434a849702b2 0x221400683ed0806 0x16dc040819d0b76 0x21bc445888f0c1a) (w 0x21da04bc3b11276 0x1b843c480d90dfe 0x222204fc88f1116 0x8e4120809f012e)) (q (w 0x1a7c37080930642 0xb9444582b910be 0x24c41d882d710de 0x12443d4093911e) (w 0x1b7c40481430f1e 0xbd44138be90412 0x226c14240498c8a 0x1af40c589ce812f))) (q (q (w 0x1884006850503fa 0x92c2db804114e6 0x12444485df1702 0x68c0d0809710ee) (w 0xae442f82a70642 0x21bc172888b05c6 0x24c49883b105ae 0x106007802b1102)) (q (w 0x225c1c381c50301 0x18c0a980ad01e2 0x2043198a730c42 0x67400681070b6e) (w 0xa1443b80491112 0x10411a82390482 0xb8c445886f0126 0x217c17282d71262)))))) (q (q (q (q (q (w 0xac44082b9001e 0x1d2c281402b8002 0x187420d40418366 0xb1415e85070e36) (w 0x222444580670972 0x12c2de85e10866 0x424036818713e2 0xac1238249001e)) (q (w 0x8ca024c86f111e 0x178c5f285bd096e 0x24444086771116 0xf6c1ee8561008e) (w 0x12449d83b1145a 0x92422385f30bea 0x2c0158001048e 0x24da024c1eb0012))) (q (q (w 0x12413880710212 0x26a4188837f01de 0x240fe8b0f062a 0x4142800f0016) (w 0x6ac2a782328013 0xf7444084f3189e 0x23404887dd11ce 0xe6c3e88311008e)) (q (w 0x136424b804f00e6 0xa9c05389370642 0x394419801d01de 0x2214142888f10be) (w 0x91c004831500c2 0x26000802b001e 0x7644783810575 0x223c29286ab174d)))) (q (q (q (w 0xd041b4838110f6 0x136430989dc8093 0x22044d782d080c7 0x6cc28c802d1202) (w 0x18c44782bb0aaa 0xe6c43d86ab006e 0x24dc19089b100e6 0x12418980a70152)) (q (w 0x125c145886b017e 0xbd4007885f09b2 0x894444821d10de 0x4004889b054e) (w 0x22042ea82ae805b 0x35c0e0820308c6 0x147c25e84c103b6 0x1a4c5d8886b0a0e))) (q (q (w 0x22240b08381111e 0x6cc26988ce8093 0x12fc0e085550dc6 0x16ac18583ed1102) (w 0x211c42588030ff2 0x280444580490d6e 0x223c35586930c26 0xd041b4838110f6)) (q (w 0x2ec40b08ae110d6 0x22242c8802d110a 0x89444d821310de 0x217c00481ff043a) (w 0x26000802b001e 0x10d405585f100a9 0x17840f7827d0cf2 0x71c1cb402d83b6))))) (q (q (q (q (w 0x222a024c3e907ca 0x220401680559402 0x1ab426984dd09be 0x8242cd836504ee) (w 0x76c02a402d90ee 0x91c204804a80cf 0x66c003800b045a 0xc841f4809d03c2)) (q (w 0xabc055856080e3 0x22040ee85d50462 0xf6c4d781f3072e 0x1c41d88a2d0752) (w 0x1ab4500888b056a 0x184c2cd827702da 0x21dc1b2820900ce 0x27c440b804a8127))) (q (q (w 0x8b41248247011a 0x27405380070016 0x4fa04bc32107d2 0x170c5eb409f8736) (w 0x21043ee88e7099e 0xd942aa8015133a 0x1b7c050c6130b22 0x27c190809701f2)) (q (w 0x5b442f802d0126 0x21dc2cd836504ee 0x24e1cd8a66805b 0x2e0204bc4df0195) (w 0x2040e08405011e 0x191456580971102 0x222c0a7884111ce 0x23e19086a510be)))) (q (q (q (w 0x112405e853510d5 0x17e430d86b90f42 0x27e4bf8629080a 0x3a405b807d0fbd) (w 0xf8c0ed839704b2 0x137c20b808d07d2 0x2e0404f88810096 0x2f2c126807903fe)) (q (w 0x217c04785dd0492 0xd9413b816d0d5a 0x21ec016888910ee 0x12203ec32101f2) (w 0x1ab403e86df0dc6 0x17c40b2404984ee 0x17740f986790cf6 0x1b8c370888b00fb))) (q (q (w 0x2f8c0a7408f8dbe 0x1f60ed807c813f 0x21ac45b8c81016d 0x9640d5813910a6) (w 0x17744d7807d00f2 0x28b4047809f1116 0x21dc43d80490736 0x126016888902da)) (q (w 0x31b41378b9d0ce9 0x702037c2b300de 0x101425f84d30082 0xbc053806f0096) (w 0x2f2c12680791702 0x3e442f85dd0492 0x1065c6833f0642 0x2e745c080690d71))))))) (q (q (q (q (q (q (w 0x177c4bf8081080a 0x222c37080971102 0x24e443580bd0082 0x1241d48321171a) (w 0x9dc1b2802d1112 0x5b4356887710be 0xdac5c68338805b 0x83c11484bc8083)) (q (w 0x10b4217824c8093 0x141c25e86b904b2 0x12426e85551086 0x69c0cd809d14de) (w 0x1261f283e30dbe 0x2a1a034c4dd01e9 0x11340d4825d0dc2 0x10a421381170106))) (q (q (w 0x91c2e8802f0236 0x215418481ff0492 0x1f843c787210f72 0x105c26787e70fc6) (w 0x2f41a786a505d6 0x31ec25e406f80d2 0x87c10d407998de 0x20e07680a7001a)) (q (w 0x76c12382210bc5 0x27403683e913e2 0x2222054cbf30212 0x7fc11085d10222) (w 0x15a055c247049a 0x15e2eb84170552 0x1b7c0ed888b09a6 0xbc025808d07d2)))) (q (q (q (w 0xfb405480070156 0x1e40e088810982 0x2f4020887b05d6 0x20c43b885f10d6) (w 0x15c44540798642 0x9241f485dd0dbe 0x12c26f8221011a 0xbc42f888108c2)) (q (w 0x22240ff805480af 0x10c42028249007a 0x12cc01080570856 0x85c1f4402187da) (w 0x84055403d83b2 0x1e401e84bf07da 0x21ac05e80690106 0x5b442f80490706))) (q (q (w 0xd3c35282eb0642 0xb4437804110f6 0x239c534402190ee 0x21ec37189491082) (w 0x222c31f8a34807b 0x210447380930dae 0xea443d839b1292 0xc7405640498d3e)) (q (w 0x187c00b85f512ee 0x112402486e11116 0x8640ec820502b6 0x12d401e81e303ba) (w 0x28b41d483b10736 0x8ca024c50710de 0x1b8444581f30ac2 0x7cc51a40558dbe))))) (q (q (q (q (w 0x1b5c445863f03b6 0x252442088e70126 0x8640f0844900aa 0x28b41d8839b03c6) (w 0x141c34f83a910f6 0xe6c2838049007a 0x6c2024c3a910de 0x3545f68bf30422)) (q (w 0x75402e8265030a 0x147c43583830502 0xf643786ad007a 0x9442fc81af1851) (w 0x1e6445b83290d62 0x222c049885b10a6 0x1ab436f83dd03b6 0x1a7c1d4887b0736))) (q (q (w 0x24448a802480ab 0x9ac445402598da 0x8841488889002e 0x19dc53a8a14802f) (w 0x22242f1859100b6 0x1a2c03b40578ba2 0x19140eb8a6500b7 0x15c051808f1116)) (q (w 0x174408d871b0592 0x3ec07e80170492 0x111c20b806f0ca2 0x134c0e085611102) (w 0x8c405e822b0a9e 0xa8c1c1886b004a 0x12401e81e100aa 0x21ec34f82eb069e)))) (q (q (q (w 0x28b41d783a900ea 0x21bc010839b0762 0x3c42f816d005a 0x21dc00083b90056) (w 0x16c26440178012 0x216442b87e50f92 0x8620b86450dba 0x1a6c10488ab00bd)) (q (w 0x844458aa51112 0x134c2a782ad0bf2 0x11c11582311102 0x692010c1cb0122) (w 0x960f98099003e 0x4444485b10559 0x91c12680251116 0x21ac43780bd0042))) (q (q (w 0x70c1a08387070a 0x28b41cd82bb03c2 0xea443d82eb0d56 0x2f400180128043) (w 0x2fb2001c34b05d6 0x60402c808902be 0x21ac632838703aa 0xcac44481370006)) (q (w 0x223c250834b17d2 0x1aac51680750736 0xe1d4887b05d6 0xe142a481d5178d) (w 0x222431a8294804b 0xc14180869b03fe 0x4dc012886b017a 0xbac194832b04a2)))))) (q (q (q (q (q (w 0x844149402d870a 0x6140128bed026e 0x21ac63281d500ba 0x21bc1c2802d069a) (w 0x1e3c3cc88010006 0x44c049885b10a6 0x223c250888b05a2 0xbac3558a2d0736)) (q (w 0xe43b83a910f6 0xc2400d82a10f09 0x164434d82090baa 0x19ea016c0bd05d6) (w 0xf62ee862718da 0xe14437802d1112 0x1ac440886b0682 0xc13389af1912))) (q (q (w 0xea403a887b0042 0x223c43b839b145a 0xf6133803c8043 0x1260f081c307d1) (w 0x15e024803d0261 0x29bc084800708c1 0x220402b805984b2 0x223c024806d0642)) (q (w 0x940b9886a80af 0x44c01f822d0e8a 0xb4426e80070016 0x177c5c685550212) (w 0x26bc123824d1116 0x1b40248057008e 0xc8407c888f10ee 0x16ca012c85f0042)))) (q (q (q (w 0xaec0f285490506 0x177c116838507c6 0x44c01f811c80af 0x222c0d3855509ba) (w 0x5c41f182bb0dbe 0x6ea02dc3851412 0x16c116897f0c66 0x217c02b824d005e)) (q (w 0xa9c005800701f2 0x205a017c321014e 0xbc12482470862 0x6e2017c321014e) (w 0x1374089886b007e 0x70c1c3888b0aaa 0xfa41f186df04ce 0x16c4470403f90ee))) (q (q (w 0x66c0f28059070e 0x1ae423185b280af 0x15c0e181cb055a 0xbc5f5804b048e) (w 0x2740398a6f000e 0x3e442f803f0336 0x223c01080250642 0xac007885f002e)) (q (w 0x572003c0090002 0x126424d86010c22 0x194c2d08ac901fe 0x178c2c88c0f07e6) (w 0x1a9444085d11112 0x82407f4017869e 0xe0c43540218696 0x145c29282b5004b))))) (q (q (q (q (w 0x21bc52c888f002e 0x178c2c883f30042 0xbe44085d11112 0x1554445811314d5) (w 0x12e1f282bb04ce 0x193412282b70535 0x29cc310850504e6 0x21bc44580111112)) (q (w 0x141202bc87b0016 0x2a94038862d048a 0xdbc1f086bf00ae 0x69c0cd809d0096) (w 0x3e443b885f007e 0x1444540578642 0x17e430688890566 0xe5c4ee8063067e))) (q (q (w 0x71c1f0800b10d6 0xd9442f84d9013a 0x1643b886f111e 0x22240ff85df0491) (w 0xdb443d80110f42 0x222c440886b0c1a 0x1b7c0ed80f71766 0x13645c6800507d2)) (q (w 0x2c8c4378365092e 0xc8407c887710be 0x21aa002c88f0d3e 0xf8c36f81c71766) (w 0x1a7c002800b87ca 0x21dc44783651646 0x217c26c832101f2 0xa7a002c86f092e)))) (q (q (q (w 0x5a4103805380a6 0x16642cb801902de 0x21ec0a3878f0eba 0xdbc3e887db10d6) (w 0x12c2618341070e 0xfc02b81a70a0e 0x2e3443b886f000a 0x217c26c832101f2)) (q (w 0x69c0254005892e 0x63201fc385007e 0x1f744458a2504fa 0x1f442fc86df0dc2) (w 0x21ac02789dd13b6 0x2c8c1a7800b0706 0x21ec355803f111e 0x136424b80050082))) (q (q (w 0x21dc42f832101f2 0x2e2ea8014800b 0x91c61481ff0085 0x11c2e885df1116) (w 0x28b403a8bf5135e 0x21ec43b888f069e 0x17e416e40158752 0x3ac11086b110d6)) (q (w 0x21bc4298889116e 0xb5404f8a6704f6 0xfe44786ab1116 0x23c12481ff0d51) (w 0x5a020c5dd00fa 0x7fc124802f0a0e 0x16442ea83f301fe 0x138c01f80411112)))))))) (q (q (q (w 0x223c1a780151102 0x21ec1758a2d0736 0xa6200ac8770752 0x2a241c2862f03fe) (w 0x841a6886f01fe 0x16442ea83f310d6 0x26bc4448c891102 0xbac516803d04ce)) (q (w 0x1cea017c3a910f6 0xb445338853092e 0x4443783850576 0x1aac43b82eb0b22) (w 0xe14529403d9116 0x44c32a8a66807f 0x125c3af404185a2 0x141c34584c28087))) (q (q (w 0x1b742a782310086 0x1e743cd87d510a6 0x70c1c3886b0026 0xd2c10380410576) (w 0x224048803f10de 0x1d40ff8247011a 0x191435582eb145a 0xea443d803d1112)) (q (w 0xbc44584e30736 0x21d4002885f002a 0x1c442800f050e 0xac000800910ee) (w 0x87 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,192),(1,4868305725670854737131160336080921),(2,3914975525127856720579648601890836),(3,1745062),(4,1482918),(5,38690238368604004312064045),(7,153),(8,4169419056659873243156),(9,777445085198363844808911486980),(10,41874596845225857931761242803940827156),(11,317181053024985951598939183417652377174036),(12,93091568020693064557502484),(13,2353017036080757964170407656497157),(14,106115019800672),(15,7674638258918038577285),(16,2109620692288900974400001464967188),(17,70730203705302985696591888),(18,106115557072924),(19,725166961248600211),(20,1085497267938042057),(21,177),(22,16782984216208330402987402029430939664),(23,5132046375160526415917970268528660),(26,132504641634449),(27,33539064496173),(28,287231408701550616182763323421),(29,12987084341976315985945),(30,42041703622902101987623625441984077844),(31,76473007568702550991732876),(32,39880490987079901953637867895159955481),(33,11140669477),(34,1711436585461653564),(36,9334921800490532610144),(38,1153054009248317585),(41,262461121644700039024862142468),(42,42705364342590221315641395561200320562),(47,13134568224771193348141),(48,117110136406178),(49,309521885785468456760634482713),(51,77680604916457861563252772),(52,563003283292266521),(53,1153060609002741948),(61,106390194929471083826520073),(62,72846230109866910005993568),(63,106114550341789),(64,125908377215140),(66,1058473471150235812),(67,8634107669572289274004),(75,316950433269073879530595524633),(79,38690238436166244321681453),(80,2596457949339810607358654265270294),(82,520012603739428314663316761238057490038800),(89,115464000904969117394944047),(91,990910679572824221),(92,316950432567971496792972238873),(93,9445872508950126321829),(97,11363937476332707291156),(105,115464000904969117394944031),(112,9445602264932790034528),(115,38690238323562511285583892),(120,954862087519273109),(128,38690238368580913225678893),(137,810710061843685401),(146,4280131069390608449572),(161,140754468479163),(164,87421711712403),(165,128452537784662598376448045),(166,140750441906336),(167,114852675792886373921808429),(168,408558903202503541432514945074),(172,38690238463185094850093081),(176,14295728309),(177,106115490078890),(181,15237587127765780144166),(182,12080619637),(186,7121289991997982359696),(190,31240103475240015037107315189198839861),(196,900775456515866644),(201,68725986992188),(214,1085493418573504676),(218,12101573063096722989064),(224,119311307448416),(225,141304224292960),(237,141303418986592),(238,121510330343520),(240,106113677795424),(248,114912455172192),(249,132505178087520),(250,15237276342003666550819),(253,128654404575399),(261,77380587593332631719510190),(262,141302076940384),(298,941364485729419361),(300,119310434631777),(301,8154442781860312612961),(304,119311239938145),(306,141304157569121),(307,17249050865),(310,1032469801304868079467978063892),(314,56826376503412194704334981),(319,869290396399829088),(322,139101174407332),(323,116558433525781),(324,792724804889354381),(326,8449595192838920413280),(332,71333670860272776936456353),(334,106114550341728),(335,32039338390617948640468996),(337,1153027620298260576),(338,140753663238289),(341,3383611),(344,348489191426448071479779545414693718917252),(346,132504104697952),(349,139101174464608),(357,1860039978324115478),(360,16107184225),(362,16912490609),(367,72845197092188885391384712),(516,132504641372318),(517,8560320691627646886052),(541,70126110225840184923299976),(551,106390194929471083827011616),(553,102762974708232082422341652),(586,12953575482),(691,38690238310050061189816349),(726,316950432383391463865967853604),(732,139103792046253),(790,139104396091610),(858,114852675792884722238455837),(861,1031443076219478152),(895,12148047933),(904,129659803073003585993244677),(910,3514653),(925,15385134060406556999730),(967,3547445),(972,3547451),(976,38690238400107759884599316),(984,3252549),(992,217710416576588),(993,71333744593204226374762653),(1002,3449173),(1012,3481969),(1031,3449191),(1049,99516675170332),(1057,21270183535851542438757256940415844384),(1082,14228553845),(1097,1031445275444158665),(1098,106390194929469434559201309),(1105,3911115109376611991556),(1106,3416405),(1108,3481957),(1112,9445818463007228067985),(1113,3383655),(1119,16912392245),(1120,11363757331797856657428),(1126,14020102025498824769596),(1139,3383679),(1150,3911115109377417396240),(1169,2892061),(1170,12544308434413077864468),(1172,70126110225840184923062404),(1212,12544182333623511719955),(1213,4169419077552942923798),(1222,11584834534455804051498),(1223,196820165500966),(1254,15369470133),(1262,309521886043736398336352296985),(1275,1139532766214004890),(1278,139100838273117),(1280,563012082606768164),(1284,1153060605781328045),(1297,125907571703941),(1302,12953575568),(1334,129662016957052695708631072),(1345,102762974748767778006278164),(1347,1720445434587914334),(1348,1153060605781188768),(1360,93090424327067394069930009),(1362,1153060609002873052),(1375,12544308438262509412372),(1380,20771662155537440301522509057554415676),(1381,1720445434587889761),(1391,139103590424757),(1397,140750441906333),(1416,1044945627421900945),(1421,8707908163812768448712),(1427,8707908163812835532964),(1428,114852675792886373922201660),(1441,114852675792886372445421597),(1453,1153027620231053345),(1470,777463219196379063835288641562),(1472,15369281682),(1482,209464549220390),(1484,21270183535851542438757254739513286681),(1487,9445818460806795624557),(1494,7121298999746992914589),(1495,7121298999197237100701),(1496,117110941851805),(1497,2596457951152719667388187985289241),(1522,7584096329),(1526,117108861280405),(1528,129757741752521),(1530,1044945627422122150),(1541,1067482317055295675),(1544,1085496718383685796),(1556,138554573095021),(1604,140754468479133),(1614,106115556941882),(1648,12080554069),(1650,3652860692347027234834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1453876 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1441fa80310e21 0xe1c155886b0026 0xc2415d87850f1a 0x21dc175834b0082) (w 0xa2401f40139116 0x10c00940318442 0x2224018886f00ea 0xea443d802f007a)) (q (w 0x28b442f80150736 0x21dc1438875000a 0x3c0048007110a 0x2fd2009c02b0002) (w 0x222400988810bbe 0x21ec00a802f007a 0x21d4002839b0752 0x21dc0038885050e))) (q (q (w 0xac007885f0012 0x95c01140058002 0x11140a0813b04a6 0x194195898d0886) (w 0xe1c04c82ab10d6 0xaec0f081f10f0a 0x21bc1a580410612 0x11c58881ff0442)) (q (w 0x1aac175888b00ea 0xf444485df1446 0x1e43b80c519c2 0xd2c02081c301c1) (w 0x28b403985b910de 0x222444585df000e 0x21dc0628ce1007a 0x12413f83e8800f)))) (q (q (q (w 0x4e5f280098386 0x1c440831b1116 0x2a82003c85f046e 0x9d43c7886b069a) (w 0x263c4378815070a 0x31451188890022 0x33944924015864e 0x1cec1838a8308a6)) (q (w 0x216c429878f114a 0x3404d84971596 0x44c0098881002a 0xe6c00484e105a2) (w 0x8bc32286ab000e 0x217c0628235046e 0x21dc175888b19c2 0x302c12d86c6800f))) (q (q (w 0xea41b78445088e 0x2224406898e8027 0x560ff822104da 0x263c409855514d9) (w 0x9bc00a803f1112 0x22c28c81130026 0x58c43584e1034e 0x2436f83e302ea)) (q (w 0xea40a1836f175e 0x8bc445800710f6 0x3142508235046e 0x2ea003c85f10ee) (w 0x2a245168299012a 0x4e1c28a090c5e 0x189c105845d1635 0xb444485dd154a))))) (q (q (q (q (w 0x28b403a82a51102 0x3224435834d0736 0x56133814310f6 0x22242c883f30041) (w 0x17442f085dd1102 0x82401c402385d6 0x2e02016c34d05d6 0x222431385b7004e)) (q (w 0x254039819b005a 0x8dc00a820b07d2 0x8c644886b0942 0x50c43d801310de) (w 0x22011c0c504ce 0x4c4378023002a 0x1c1338c8901e2 0x128443b823710be))) (q (q (w 0x2e7c564400799c2 0xfcc2ea82eb002e 0x21ba009c8891102 0x842928015804a) (w 0x138c2ea83f30026 0x222444082eb0b22 0x1f415281f310f6 0xa741f48a2d0752)) (q (w 0x1a7c06282b50682 0xf941a081928027 0x21dc11b80130636 0x4e003888f10be) (w 0x223c009819303b5 0x1fc4354013800e 0x4c1a0836707c6 0x1c4478877046e)))) (q (q (q (w 0xd0457540138636 0x44c2b380b910d6 0x223c43b84e104ca 0xf8a00bc88b05aa) (w 0xd041a78023892a 0x27c02a886e804b 0xe6c1d4887b05d6 0x9e01283e30546)) (q (w 0xb634f84971765 0x197a017c5970295 0xb144bc83fd0bae 0x1f0447e88a30f62) (w 0x1fa455f8521005e 0x212410382010faa 0xe941d387a1108e 0x31404f8011029e))) (q (q (w 0x21bc64e860d0c8a 0x39c016886b0706 0x9401384d9018a 0x222c16a8017053a) (w 0x3384003888f0026 0x1e43b823710be 0x774588811302a1 0x52426080730a0e)) (q (w 0x177c5118405001a 0x21dc1a782eb0dc2 0x2e54022400d97da 0x5e20b85cc8027) (w 0x222c2eb86451166 0x21bc11087c2805b 0x2104358814f0bf2 0x1fc0068881005a)))))) (q (q (q (q (q (w 0x1b8434f816d110a 0x21dc1a780131112 0xcc0da400d9116 0x2cc06988fd08f6) (w 0x2054407879910aa 0x175c01687b3002e 0x5e44586e10c8a 0x5c44085df164d)) (q (w 0x2d0c2fc886f0442 0x1ac40a78b290d6a 0x2224370869f110a 0x112200bc88b0026) (w 0x7042058085051a 0xb4440402f8bbe 0xa740138397005e 0x6446081ff0226))) (q (q (w 0x5c420884d0f1e 0x2224006886b017a 0x21ec175834f0026 0x1ab4442887710be) (w 0x3644586e102da 0xf8c1f282650539 0x9e3708096802f 0xfa4449820d0869)) (q (w 0x10142aa829d0382 0x9c54388810bbe 0x1834358884111ce 0x222400b836b10de) (w 0x2ebc43583670026 0x1a7c370800d0752 0x21dc42f86ad02da 0x22006c88b110a)))) (q (q (q (w 0x202009c2370636 0x216c440878f0186 0x22242aa8a8717ca 0x221443d86ab0022) (w 0x217c05e8113000e 0x21bc43b886b06c6 0x5a4491803a8023 0x7ec60586c70a0e)) (q (w 0xdbc19c8163026e 0xd8c008886b0366 0x21dc42f886b017a 0xe1c5d6401190de) (w 0x4c00182d10022 0x223c445888510be 0x8dc11a8007001a 0x18d45f84011845e))) (q (q (w 0x1ec4fe80a48027 0x47c44a844f0076 0x1d143f8882510aa 0x25ec0b5880f01fa) (w 0x4c44485d3131e 0x2f942aa84dd1102 0x69c03f886b017a 0xc168811307c6)) (q (w 0x223c00883850576 0x8bc42f888b001a 0x221443b8235046e 0xac0008005000e) (w 0x99c0354003801e 0x1740be887a801b 0xf8c1cd8a2d0752 0x1a4435807f17da))))) (q (q (q (q (w 0x2214440800b10de 0x8b2008c6e30b22 0x11c246801f05be 0xf8c1d88a2d0812) (w 0x1a4435401380fe 0x223c0088013002f 0x8d411b82b5001a 0x3643b8889110a)) (q (w 0x4642f807f002d 0x1e8408a810d0141 0xbac30982090202 0xdb41c1887b10de) (w 0xa92009c6e30d36 0x5a00fca2d07ba 0xa741f440138026 0x7c009801783b6))) (q (q (w 0xa7418d83e88027 0x2c00a402783b6 0x220401386e300d2 0x2e2c882370026) (w 0x9e41cd8b5b02cd 0x115414f832f16fa 0x17c00d80210c06 0xaac17585910baa)) (q (w 0x22a43c6871d0f0a 0x1a6c10480190f16 0x1440294013817a 0x1794283816f02d2) (w 0x27dc31684490d7e 0x12140d9819f0332 0x82c00483e900e6 0x22042f0801f009a)))) (q (q (q (w 0x1e340fa871d0026 0x82435580190f0a 0x21ac437887b017a 0x99c1c3838506de) (w 0x341a0800b111e 0x8dc11788890d36 0xfa2004c88510ee 0x223c0e0866b0022)) (q (w 0x8ec31386bb0872 0x21dc11b81ad0052 0x1c44284050bba 0x2c01a8a2c8017) (w 0x2e0038885080a 0x16b4420810f0595 0xbac0ff88cd1086 0x9443d8c110a0e))) (q (q (w 0x2fb45d78087016e 0x1b8c034886b00fe 0x217c26f82590aaa 0x223c34f88bf1102) (w 0xfa404a820a801b 0x177420b800d04ce 0x952008c0171102 0x99c552820b0a8a)) (q (w 0x4c20b800c8027 0x220418d80170022 0xc00485dd0016 0x21dc11a823710be) (w 0x40028007110a 0x622001c00f0056 0x221413080af1252 0x8f411181610626))))))) (q (q (q (q (w 0xa141c088890476 0x10ea003c22f15be 0xd045cc400984c2 0x245d8816110d6) (w 0x1a4c30981251102 0x8f4112886f1112 0x8bc0ff821d0476 0x1c447885f09ba)) (q (w 0x221437f81928013 0x1a7c371800900c2 0x3c2aa8007111e 0xc00282350002) (w 0xb540ac8832800f 0xad4187888b1852 0x1a7c0308885139a 0x28b2004c285111e))) (q (q (w 0x17e41f4888b1162 0x277444486df0dc2 0x21bc43580631766 0x241a0837d06fe) (w 0x18444284d9092e 0x217c142888f0d3e 0xc11a802b001e 0x1411b8007053a)) (q (w 0x7cc15840098002 0x5344458a2d06fe 0x2e0338a0107d2 0xac1a080370045) (w 0x8dc003829d05ea 0x8744378001000a 0x72006c0030012 0x88c444800d0016)))) (q (w 0x87411d823d044a 0x1c14e800903fe 0x400282370006 0x56) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h60 h91 h92 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1453876 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,Z869,Z1749,Z2758⟩,⟨⟨(R u7 Z342 7),(R (R Z4111 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1100,(R Z2034 u39 39),(R u57 Z2917 57)⟩,⟨Z520,Z1309,(R u101 Z2311 101),(R (R Z3315 u124 124) u127 127)⟩,⟨Z702,Z1539,Z2479,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z903 84),Z1837,Z2784⟩,⟨(R u1 Z401 1),(R u7 Z1139 7),Z2117,(R u57 Z3110 57)⟩,⟨Z573,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2346,Z3339⟩,⟨(R u71 Z742 71),(R u63 Z1562 63),Z2560,Z3613⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3873,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1003 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u51 Z2807 51)⟩,⟨Z454,Z1196,(R (R Z2168 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨Z609,Z1500,Z2370,Z3427⟩,⟨Z780,Z1611,(R u51 Z2595 51),Z3665⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,Z1051,(R u101 Z1936 101),Z2883⟩,⟨Z481,Z1224,Z2236,(R u63 Z3266 63)⟩,⟨Z659,Z1516,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3469⟩,⟨Z804,Z1648,(R u84 Z2692 84),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1754,Z2766⟩,⟨⟨(R u71 Z361 71),(R (R Z4155 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1112,Z2054,(R u57 Z2925 57)⟩,⟨(R (R Z541 u67 67) u107 107),Z1313,Z2330,Z3321⟩,⟨(R u7 Z707 7),Z1543,Z2483,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,Z1843,Z2791⟩,⟨(R u65 Z418 65),(R u71 Z1158 71),Z2139,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z579,Z1469,Z2351,Z3382⟩,⟨Z759,(R u91 Z1580 91),Z2565,Z3618⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3877,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u84 Z1018 84) u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 (R u51 Z2817 51) 63)⟩,⟨Z459,(R Z1203 u20 20),(R (R u43 Z2191 43) u59 59),(R u63 Z3213 63)⟩,⟨Z626,Z1504,Z2374,Z3434⟩,⟨Z790,Z1617,(R (R u51 Z2616 51) u59 59),Z3674⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3976,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1062,(R u101 Z1940 101),Z2898⟩,⟨Z485,Z1232,Z2262,(R u63 Z3273 63)⟩,⟨Z675,Z1527,Z2458,Z3496⟩,⟨Z809,(R Z1657 u92 92),(R u37 Z2706 37),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z891 84),(R Z1760 u97 97),Z2770⟩,⟨(R u71 Z367 71),Z1120,(R Z2059 u103 103),(R (R u57 Z2929 57) u59 59)⟩,⟨Z554,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2336,Z3325⟩,⟨(R u7 Z720 7),Z1547,(R u57 (R u51 Z2490 51) 57),Z3581⟩⟩,⟨⟨⟨Z156,Z3837,Z156,Z156⟩,(R (R (R Z938 u3 3) u20 20) u27 27),Z1860,Z2795⟩,⟨Z443,(R u71 Z1169 71),Z2143,Z3180⟩,⟨(R Z596 u92 92),Z1473,Z2358,Z3388⟩,⟨Z770,(R u91 Z1585 91),Z2580,Z3635⟩⟩,⟨⟨⟨Z264,Z3881,Z264,Z264⟩,Z1023,(R u37 Z1908 37),(R (R (R Z2858 u103 103) u115 115) u127 127)⟩,⟨Z470,Z1212,(R (R u43 Z2196 43) u59 59),(R u63 Z3225 63)⟩,⟨Z637,Z1508,(R u43 Z2383 43),Z3445⟩,⟨Z796,Z1629,Z2647,Z3707⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4018,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1073 u69 69),Z2022,Z2906⟩,⟨Z489,(R u57 Z1253 57),(R (R Z2272 u107 107) u124 124),Z3284⟩,⟨Z681,Z1531,Z2467,Z3505⟩,⟨(R u1 Z821 1),Z1724,(R u101 Z2729 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1818,Z2776⟩,⟨Z386,Z1128,(R u57 Z2070 57),(R u57 Z2954 57)⟩,⟨Z569,(R u91 Z1384 91),Z2342,Z3333⟩,⟨(R u71 Z733 71),Z1552,(R u57 (R u51 Z2503 51) 57),Z3589⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3854,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z997 84),(R Z1867 u99 99),Z2799⟩,⟨Z450,Z1182,(R (R Z2164 u105 105) u122 122),Z3184⟩,⟨Z600,(R (R Z1496 u89 89) u125 125),Z2366,Z3401⟩,⟨Z774,Z1606,(R Z2590 u113 113),Z3656⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3885,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1044 u5 5),Z1931,Z2866⟩,⟨Z477,(R u84 Z1220 84),(R u43 Z2227 43),(R u63 (R Z3234 u59 59) 63)⟩,⟨(R Z647 u69 69),Z1512,(R u63 (R u43 Z2394 43) 63),Z3454⟩,⟨Z800,Z1634,Z2659,Z3713⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4050,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1086,Z2029,Z2910⟩,⟨Z493,Z1291,(R u37 Z2281 37),Z3310⟩,⟨Z695,Z1535,Z2474,Z3527⟩,⟨(R u65 Z843 65),Z1729,Z2753,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,Z871,Z1750,Z2760⟩,⟨⟨(R u7 Z343 7),Z4134,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1101,(R Z2035 u39 39),(R u57 Z2918 57)⟩,⟨(R u91 Z522 91),Z1310,(R u101 Z2317 101),Z3317⟩,⟨Z703,Z1540,Z2480,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z904 84),Z1839,Z2786⟩,⟨(R u1 Z404 1),(R u7 Z1145 7),Z2126,(R u57 Z3111 57)⟩,⟨Z574,Z1406,Z2347,Z3351⟩,⟨(R u71 Z749 71),(R u63 Z1563 63),Z2562,Z3614⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3874,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1006 84),(R u101 Z1891 101),(R u63 Z2808 63)⟩,⟨Z455,Z1197,(R u43 Z2175 43),(R (R Z3207 u122 122) u125 125)⟩,⟨Z618,Z1501,Z2371,Z3430⟩,⟨Z785,Z1612,(R u51 Z2600 51),Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3961,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,(R u101 Z1937 101),Z2884⟩,⟨Z482,(R u84 Z1225 84),Z2238,(R u63 Z3267 63)⟩,⟨Z663,Z1517,Z2435,Z3470⟩,⟨Z805,(R Z1653 u92 92),(R (R Z2694 u115 115) u124 124),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1755,Z2767⟩,⟨⟨(R u71 Z362 71),(R (R Z4162 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1113,Z2055,(R u57 Z2926 57)⟩,⟨Z546,Z1314,Z2332,Z3322⟩,⟨(R u7 Z714 7),Z1544,Z2485,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1857,Z2792⟩,⟨(R u65 Z424 65),(R u71 Z1163 71),Z2140,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z581,Z1470,Z2352,Z3384⟩,⟨Z761,Z1581,Z2566,Z3619⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3878,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R u84 Z1020 84) u92 92),Z1905,(R u63 (R u51 Z2824 51) 63)⟩,⟨Z460,(R Z1205 u20 20),(R (R u43 Z2193 43) u59 59),(R u63 Z3214 63)⟩,⟨Z628,Z1505,Z2375,Z3437⟩,⟨Z791,Z1626,(R (R u51 Z2618 51) u59 59),Z3689⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z3977 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1064,(R u101 Z1941 101),Z2899⟩,⟨Z486,(R u57 Z1242 57),Z2264,(R u63 Z3274 63)⟩,⟨Z676,Z1528,Z2459,Z3500⟩,⟨Z811,(R Z1658 u92 92),(R u37 Z2710 37),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z892 84),(R Z1761 u97 97),Z2771⟩,⟨(R u71 Z368 71),Z1123,(R Z2060 u103 103),(R u57 Z2951 57)⟩,⟨Z558,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2339,Z3327⟩,⟨(R u7 Z722 7),Z1548,(R u57 Z2493 57),Z3582⟩⟩,⟨⟨⟨Z159,Z3839,Z159,Z159⟩,(R u84 Z944 84),Z1864,Z2796⟩,⟨Z444,(R u71 Z1171 71),Z2154,Z3181⟩,⟨(R Z597 u92 92),Z1475,Z2361,Z3390⟩,⟨Z771,(R u91 Z1590 91),Z2583,Z3652⟩⟩,⟨⟨⟨Z267,Z3882,Z267,Z267⟩,Z1025,(R u37 Z1910 37),Z2859⟩,⟨Z472,(R u84 Z1213 84),Z2223,(R u63 Z3231 63)⟩,⟨Z638,Z1509,(R u63 Z2385 63),Z3446⟩,⟨Z797,Z1630,(R u51 Z2648 51),Z3708⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4025,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1074 u69 69),Z2023,Z2907⟩,⟨Z490,(R u57 Z1254 57),(R (R Z2273 u107 107) u124 124),Z3304⟩,⟨Z684,Z1532,Z2471,Z3519⟩,⟨(R u1 Z823 1),Z1726,(R u101 Z2736 101),Z3759⟩⟩⟩,⟨⟨⟨⟨Z61,Z3805,Z61,Z61⟩,Z899,Z1819,Z2780⟩,⟨Z387,(R u7 Z1132 7),(R u57 Z2074 57),(R u57 Z2955 57)⟩,⟨Z570,(R u123 (R u91 Z1385 91) 123),Z2343,Z3336⟩,⟨(R u71 Z736 71),Z1553,Z2541,Z3591⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,(R u84 Z999 84),(R Z1868 u99 99),Z2803⟩,⟨Z451,Z1184,(R Z2165 u105 105),Z3198⟩,⟨Z602,(R Z1497 u125 125),Z2367,Z3403⟩,⟨Z775,Z1607,(R (R Z2591 u113 113) u122 122),Z3658⟩⟩,⟨⟨⟨Z285,Z3886,Z285,Z285⟩,(R Z1046 u5 5),(R u101 Z1932 101),Z2869⟩,⟨Z478,(R u84 Z1221 84),(R u43 Z2228 43),(R u63 (R Z3236 u59 59) 63)⟩,⟨(R Z649 u69 69),Z1513,(R u63 (R u43 Z2401 43) 63),Z3456⟩,⟨Z801,Z1635,Z2685,Z3715⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4062 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1089,Z2030,Z2911⟩,⟨(R u43 Z497 43),Z1296,(R u37 Z2285 37),(R (R Z3311 u124 124) u127 127)⟩,⟨Z697,Z1536,Z2475,Z3530⟩,⟨(R u65 Z849 65),Z1732,Z2754,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3780,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z873,Z1752,Z2762⟩,⟨⟨(R u7 Z344 7),(R (R Z4137 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1102,Z2049,(R u57 Z2923 57)⟩,⟨(R u91 Z525 91),Z1311,(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨Z704,Z1541,Z2481,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z905 84),Z1840,Z2788⟩,⟨Z410,(R u7 Z1148 7),Z2135,(R u57 Z3112 57)⟩,⟨Z576,(R (R (R Z1418 u20 20) u27 27) u60 60),Z2348,Z3372⟩,⟨(R u71 Z751 71),(R u63 Z1568 63),Z2563,Z3615⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,(R u84 Z1008 84),(R u101 Z1892 101),(R u63 (R u51 Z2811 51) 63)⟩,⟨Z456,Z1198,(R u43 Z2183 43),(R Z3208 u125 125)⟩,⟨(R Z621 u5 5),Z1502,Z2372,Z3432⟩,⟨Z787,Z1614,(R u51 Z2606 51),Z3668⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3964,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,(R u101 Z1938 101),Z2885⟩,⟨Z483,(R u84 Z1226 84),Z2241,(R u63 Z3268 63)⟩,⟨Z667,Z1518,Z2440,Z3477⟩,⟨Z806,(R Z1654 u92 92),Z2700,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3786,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z884,Z1756,Z2768⟩,⟨⟨(R u71 Z365 71),Z4163,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1117,Z2056,(R u57 Z2927 57)⟩,⟨Z549,Z1331,Z2333,Z3323⟩,⟨(R u7 Z716 7),Z1545,Z2486,Z3569⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,Z915,Z1858,Z2793⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1165 71),Z2141,Z3158⟩,⟨(R Z593 u92 92),Z1471,Z2353,Z3385⟩,⟨Z764,Z1582,Z2567,Z3620⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1906 37),(R (R (R Z2853 u103 103) u115 115) u127 127)⟩,⟨Z467,(R u84 Z1209 84),(R (R u43 Z2194 43) u59 59),(R u63 Z3219 63)⟩,⟨Z631,Z1506,Z2377,Z3439⟩,⟨Z794,Z1627,(R (R u51 Z2619 51) u59 59),Z3690⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4001,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,Z1957,Z2900⟩,⟨Z487,(R u57 Z1244 57),Z2267,Z3279⟩,⟨Z677,Z1529,Z2460,Z3501⟩,⟨(R u1 Z814 1),Z1712,(R u37 Z2716 37),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z894 84),(R Z1763 u97 97),Z2772⟩,⟨(R u71 Z369 71),Z1124,(R Z2061 u103 103),(R u57 Z2952 57)⟩,⟨Z562,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2340,Z3328⟩,⟨(R u7 Z723 7),Z1550,(R u57 Z2497 57),Z3585⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3840,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u91 (R u84 Z945 84) 91),(R Z1865 u99 99),Z2797⟩,⟨Z446,(R u71 Z1175 71),Z2156,Z3182⟩,⟨(R Z598 u92 92),Z1487,Z2362,Z3395⟩,⟨Z772,(R u91 Z1591 91),(R (R Z2588 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3883,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1028,(R u37 Z1911 37),Z2862⟩,⟨Z473,(R u84 Z1215 84),(R u43 Z2224 43),(R u63 (R Z3232 u59 59) 63)⟩,⟨Z641,Z1510,(R u63 (R u43 Z2388 43) 63),Z3449⟩,⟨Z798,Z1631,(R u51 Z2650 51),Z3710⟩⟩,⟨⟨⟨Z334,Z4028,Z334,Z334⟩,(R Z1075 u69 69),Z2025,Z2908⟩,⟨Z491,Z1288,(R (R Z2274 u107 107) u124 124),Z3305⟩,⟨Z685,Z1533,Z2472,Z3521⟩,⟨Z833,Z1727,(R u101 Z2742 101),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z901 84),Z1825,Z2781⟩,⟨(R u1 Z389 1),(R u7 Z1135 7),(R u57 (R u43 Z2076 43) 57),(R u57 Z2956 57)⟩,⟨Z571,(R u123 (R u91 Z1386 91) 123),Z2344,Z3337⟩,⟨(R u71 Z739 71),Z1556,Z2548,Z3593⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1000 84),(R Z1869 u99 99),Z2804⟩,⟨Z452,Z1186,(R (R Z2166 u105 105) u122 122),Z3204⟩,⟨Z605,(R (R Z1498 u89 89) u125 125),Z2368,Z3424⟩,⟨Z777,Z1608,(R (R Z2592 u113 113) u122 122),Z3661⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,(R Z1049 u5 5),(R u101 Z1933 101),Z2880⟩,⟨Z479,Z1222,(R u43 Z2230 43),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z652,Z1514,Z2412,Z3458⟩,⟨Z802,Z1636,(R u84 Z2686 84),Z3716⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4076 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1097,Z2031,(R u57 Z2915 57)⟩,⟨(R u43 Z500 43),Z1300,(R u37 Z2291 37),(R (R Z3312 u124 124) u127 127)⟩,⟨Z699,Z1537,Z2476,Z3531⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1735 u33 33),Z2755,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,Z881,Z1753,Z2764⟩,⟨⟨Z360,(R (R Z4150 u60 60) u124 124),Z360,Z360⟩,Z1106,Z2051,(R u57 Z2924 57)⟩,⟨(R u91 Z531 91),Z1312,Z2329,Z3319⟩,⟨Z705,Z1542,Z2482,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z906 84),Z1842,Z2790⟩,⟨(R u65 Z415 65),(R u7 Z1149 7),Z2138,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z577,Z1447,Z2349,Z3373⟩,⟨Z758,(R u63 Z1569 63),Z2564,Z3616⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3876,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1901 101),(R u63 Z2815 63)⟩,⟨Z457,Z1202,(R u43 Z2188 43),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z625 u5 5),Z1503,Z2373,Z3433⟩,⟨Z788,Z1616,(R (R u51 Z2615 51) u59 59),Z3670⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3965,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1060,(R u101 Z1939 101),Z2896⟩,⟨Z484,(R u84 Z1227 84),Z2260,(R u63 Z3272 63)⟩,⟨Z673,Z1519,Z2456,Z3488⟩,⟨Z808,(R Z1655 u92 92),(R u37 Z2703 37),Z3724⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,(R Z887 u20 20),Z1758,Z2769⟩,⟨⟨(R u71 Z366 71),(R (R Z4165 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1119,Z2057,(R u57 Z2928 57)⟩,⟨Z552,(R (R Z1335 u89 89) u92 92),Z2335,Z3324⟩,⟨(R u7 Z719 7),Z1546,Z2487,Z3570⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,Z917,Z1859,Z2794⟩,⟨Z440,(R u71 Z1167 71),Z2142,Z3179⟩,⟨(R Z595 u92 92),Z1472,Z2356,Z3386⟩,⟨Z768,(R u91 Z1584 91),Z2579,Z3632⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1907 37),(R (R (R Z2857 u103 103) u115 115) u127 127)⟩,⟨Z469,Z1210,(R (R u43 Z2195 43) u59 59),(R u63 Z3221 63)⟩,⟨Z635,Z1507,Z2382,Z3443⟩,⟨Z795,Z1628,(R (R u51 Z2620 51) u59 59),Z3696⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4014 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),Z2011,Z2901⟩,⟨Z488,(R u57 Z1245 57),(R (R Z2270 u107 107) u124 124),Z3280⟩,⟨Z678,Z1530,Z2461,Z3503⟩,⟨(R u1 Z817 1),Z1723,Z2722,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,(R u51 (R u43 Z1773 43) 51),Z2773⟩,⟨(R u71 Z370 71),Z1127,(R u57 (R u43 Z2067 43) 57),(R u57 Z2953 57)⟩,⟨Z568,(R (R Z1339 u89 89) u122 122),Z2341,Z3331⟩,⟨Z728,Z1551,(R u57 (R u51 Z2499 51) 57),Z3586⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3841,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u91 (R u84 Z948 84) 91),(R Z1866 u99 99),Z2798⟩,⟨Z447,Z1177,Z2158,Z3183⟩,⟨Z599,(R (R Z1495 u89 89) u125 125),Z2365,Z3397⟩,⟨Z773,(R Z1603 u127 127),(R (R Z2589 u113 113) u122 122),Z3654⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3884,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1032,(R u37 Z1913 37),Z2863⟩,⟨Z476,(R u84 Z1219 84),(R u43 Z2225 43),(R u63 (R Z3233 u59 59) 63)⟩,⟨(R Z646 u69 69),Z1511,(R u63 Z2392 63),Z3452⟩,⟨Z799,Z1632,(R u51 Z2653 51),Z3712⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4031 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1076,Z2028,Z2909⟩,⟨Z492,Z1290,(R u37 Z2278 37),Z3306⟩,⟨Z690,Z1534,Z2473,Z3524⟩,⟨(R u65 Z840 65),Z1728,(R (R Z2748 u113 113) u125 125),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3809,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z902 84),Z1831,Z2783⟩,⟨(R u1 Z398 1),(R u7 Z1137 7),(R u57 (R u43 Z2080 43) 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z572,(R u123 (R u91 Z1387 91) 123),Z2345,Z3338⟩,⟨(R u71 Z740 71),(R u63 Z1557 63),Z2551,Z3596⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,(R u84 Z1002 84),(R u37 Z1876 37),Z2806⟩,⟨Z453,Z1191,(R (R Z2167 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨Z606,(R (R Z1499 u89 89) u125 125),Z2369,Z3425⟩,⟨Z778,Z1610,(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨Z290,(R (R Z3957 u60 60) u124 124),Z290,Z290⟩,Z1050,(R u101 Z1934 101),Z2881⟩,⟨Z480,Z1223,(R u43 Z2232 43),Z3264⟩,⟨Z653,Z1515,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3467⟩,⟨Z803,Z1641,(R u84 Z2689 84),Z3718⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4105,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1098,(R Z2033 u39 39),(R u57 Z2916 57)⟩,⟨(R (R Z514 u3 3) u27 27),Z1302,Z2299,(R (R Z3313 u124 124) u127 127)⟩,⟨Z701,Z1538,Z2477,Z3534⟩,⟨Z864,(R Z1737 u33 33),Z2757,Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
