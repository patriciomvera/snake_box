import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2180910 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235080355) (lf 35738356211759) (lf 128108608643271)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082665643) (lf 99135754527523827993837576) (lf 1728691)) (node (node (lf 1237015) (lf 12483067962) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 51132995510293) (lf 3211543)) (node (node (lf 121506840682651) (lf 136353669906516) (lf 121506840682651) (lf 121506840682651)) (lf 101716973658265) (lf 9150593986187843141784) (lf 3244383))) (node (node (node (lf 11074117765) (lf 98966247473176) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 7084410014100092207262) (lf 66527500755017)) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (lf 130303739076749) (lf 647245) (lf 16712007864)) (node (node (lf 7895918115861830975622) (lf 138551351017536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163571364) (lf 1540282755513507862) (lf 3522857)) (node (node (lf 86441664369572614550798358) (lf 16643981412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 123709890977949) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 869298094524989600) (lf 136355080093896)) (node (node (lf 14161207443) (lf 116560312827956) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 13758931085) (lf 70926889590849)) (node (node (lf 88520954912905) (lf 16912449603) (lf 88520954912905) (lf 88520954912905)) (lf 828762948696850582) (lf 48934106505241) (lf 3359035)) (node (lf 53328528744465) (lf 35738221977645) (lf 9298167940976811344028) (lf 3473785))) (node (node (node (lf 110512261243017) (lf 10469900316) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 117111747289221) (lf 1957999)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446929) (lf 62128917192721) (lf 3482023)) (node (node (lf 120407194837147) (lf 14228774996) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023593) (lf 136904298930391) (lf 3457353)) (node (lf 123708011454617) (lf 139100906021021) (lf 123709890961569) (lf 11543830572)))) (node (node (node (node (lf 1597573) (lf 1106020) (lf 1597573) (lf 1597573)) (lf 24741763391523) (lf 11732412989545260630046) (lf 1071984270166999238)) (node (node (lf 9961593105864873607174) (lf 136350717116456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102266259734699) (lf 128106595147973) (lf 991317)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 6863008549520194945170) (lf 119311307530389) (lf 3473689)) (node (node (lf 121508719763613) (lf 14362116182) (lf 121508719763613) (lf 121508719763613)) (lf 136902151184553) (lf 14832853147) (lf 3408225))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 774711505958748292) (lf 96718788228421268288241712) (lf 62129454227497)) (node (node (lf 11879456905) (lf 11543642156) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488437388) (lf 1679555) (lf 2072701)) (node (node (lf 13745439023113) (lf 1597519) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163456660) (lf 118761685926086) (lf 3522861)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 123709890928845) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 102265050841116) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 1614019) (lf 62129722712165)) (node (node (lf 29138736029715) (lf 126455917625396) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 663631) (lf 70926621089889)) (node (node (lf 6789122479188201341064) (lf 13422420040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813353) (lf 53332287332377) (lf 3375425)) (node (lf 106113677910173) (lf 68723839311917) (lf 53332690001951) (lf 3219847))) (node (node (node (lf 1155085) (lf 94569274638376) (lf 1155085) (lf 1155085)) (lf 128104447385737) (lf 56630687899719) (lf 13503521126143666798638)) (node (node (lf 99516339658901) (lf 12214730806) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 123709085556881) (lf 3227913)) (node (node (lf 120409073868947) (lf 1695856) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 136903762043033) (lf 3244363)) (node (lf 8265006124671624773784) (lf 106115557073053) (lf 123709555343520) (lf 12214919222)))) (node (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 140200686117047) (lf 1908841)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 90673421238059478307602444) (lf 128107132035269) (lf 1024053)) (node (node (lf 100615582834835) (lf 12885549120) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447603) (lf 990910679573217476) (lf 3440927)) (node (node (lf 8117414157133615939732) (lf 17047404630) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405433594024) (lf 53332555816989) (lf 3514795))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 96718788228420168508112928) (lf 66528037642313)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 7315529805) (lf 16980345020)) (node (node (lf 84628054252196339615170568) (lf 14362894422) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1396149973103861782) (lf 118211594469526) (lf 3424565)) (node (node (lf 18144022470681) (lf 16912449648) (lf 18144022470681) (lf 18144022470681)) (lf 35738222026797) (lf 123709890863261) (lf 3457393))) (node (node (node (lf 79791760605864921497911300) (lf 109961632350236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322024707295297670) (lf 1613893) (lf 62129722662957)) (node (node (lf 46731190542357) (lf 17047126068) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 1712335) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 123158724870216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 53332287234073) (lf 3506497)) (node (lf 123708011454623) (lf 106115557187765) (lf 53332690051105) (lf 3506557))) (node (node (node (lf 9887797112474236461060) (lf 105564391079976) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123400) (lf 8486430125394151096454) (lf 111225898279995991999184976)) (node (node (lf 117110136316053) (lf 105565599039546) (lf 117110136316053) (lf 117110136316053)) (lf 797232803100295312) (lf 1008921229322190992) (lf 3211535)) (node (node (lf 981886983952621714) (lf 16913129596) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719513) (lf 136903762026697) (lf 3473749)) (node (lf 1335331) (lf 139100905971885) (lf 59930162274341) (lf 1105987)))) (node (node (node (node (lf 4630618117) (lf 2080903) (lf 4630618117) (lf 4630618117)) (lf 95119098552483) (lf 140200551866543) (lf 57731273498665)) (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125925) (lf 8560226109437932765320) (lf 2039929)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447589) (lf 990910679573102740) (lf 3408169)) (node (node (lf 6375596059) (lf 138553498501216) (lf 6375596059) (lf 6375596059)) (lf 1414164371881812010) (lf 53332555702301) (lf 3506533))) (node (node (node (lf 1237127) (lf 10201464856) (lf 1237127) (lf 1237127)) (lf 56628540153895) (lf 869299194305118384) (lf 136904835915977)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 14832771277) (lf 17114710206)) (node (node (lf 119307280507029) (lf 917571) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 53332287348809) (lf 3408183)) (node (node (lf 35736342732825) (lf 17047715964) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 139103053717661) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 117658213859356) (lf 110511187370117) (lf 110511187370117)) (lf 89464347826477860678565896) (lf 97926090784102505085681668) (lf 139104127393965)) (node (node (lf 83418980840616371454885892) (lf 109963377180726) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 62125695672337) (lf 53331750395977) (lf 3252619)) (node (node (lf 50031738724379) (lf 136352864600136) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 119311441764553) (lf 3227973)) (node (lf 123705863938193) (lf 103916399665309) (lf 106390194929471084095537184) (lf 10201653272))) (node (node (node (lf 112710479126669) (lf 11274936360) (lf 112710479126669) (lf 112710479126669)) (lf 32438613270563) (lf 44535120453641) (lf 111225898279995991730552880)) (node (node (lf 117110136283269) (lf 13893058618) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 14698602707) (lf 3326223)) (node (node (lf 51131384569877) (lf 123159530176596) (lf 51131384569877) (lf 51131384569877)) (lf 136901614297241) (lf 136904298930329) (lf 3473751)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 1612349146718330918) (lf 1105999))))) (node (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 35738356211743) (lf 131407277777095)) (node (node (lf 647185) (lf 11275108392) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 99135754527527676485877768) (lf 15168323762)) (node (node (lf 30238247673875) (lf 126456320278586) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 12544200349672429617172) (lf 3375385)) (node (node (lf 103914654638229) (lf 138552693194836) (lf 103914654638229) (lf 103914654638229)) (lf 136901614280873) (lf 1794139) (lf 3318163))) (node (node (node (lf 13221601413) (lf 100065759117336) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 9371806279240076607646) (lf 66527500754985)) (node (node (lf 10805715085) (lf 123156845821996) (lf 10805715085) (lf 10805715085)) (lf 6936768500368374268044) (lf 745551) (lf 16711876792)) (node (node (lf 7896026205551489900678) (lf 17047224384) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163571348) (lf 1540279456911376406) (lf 3162411)) (node (node (lf 10805829787) (lf 16912449636) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 139103053766869) (lf 3506535))) (node (node (node (lf 40133852209157) (lf 94568469331996) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 1597507) (lf 128108541313192)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 15906611405) (lf 70926889525345)) (node (node (lf 101715631349909) (lf 16913031292) (lf 101715631349909) (lf 101715631349909)) (lf 855785096552431766) (lf 66526426882073) (lf 3391803)) (node (lf 53330676293657) (lf 35738221977629) (lf 9298167940976811278492) (lf 3506553))) (node (node (node (lf 7379382255801213173892) (lf 136349911810076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716705222821) (lf 918844288368394372) (lf 62129856929895)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 101553310987325458780586000) (lf 3547567)) (node (node (lf 102814874558611) (lf 14362001487) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 123709622509721) (lf 3539273)) (node (lf 123708011454609) (lf 106115557138605) (lf 123709823844560) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 917511) (lf 1204359) (lf 1204359)) (lf 55528357404707) (lf 140200686117051) (lf 1071984270166999206)) (node (node (lf 1187975) (lf 138549740404776) (lf 1187975) (lf 1187975)) (lf 102266259726498) (lf 110514274869385) (lf 991285)) (node (node (lf 47832447000599) (lf 17047175226) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 121510330785941) (lf 3490073)) (node (node (lf 121508719730837) (lf 14362214486) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184537) (lf 120960977617050) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 13087473688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 810742502000967812) (lf 96718788228421268288241696) (lf 66527500738633)) (node (node (lf 11879587985) (lf 136350985551916) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 1794253) (lf 14020102025498287898684)) (node (node (lf 31337759301641) (lf 14227767363) (lf 31337759301641) (lf 31337759301641)) (lf 1499191) (lf 118761685926038) (lf 3359023)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 139103322218709) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 105563585773596) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 1630403) (lf 62129722712109)) (node (node (lf 29139004465171) (lf 12080513076) (lf 29139004465171) (lf 29139004465171)) (lf 26941189365801) (lf 647239) (lf 70926621089857)) (node (node (lf 7969714099905612644488) (lf 13893173320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 48933972287513) (lf 3408193)) (node (lf 123705863954589) (lf 68723839311901) (lf 12913148743045081579550) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 98967321215016) (lf 24740957921293) (lf 24740957921293)) (lf 6789194545579406164104) (lf 98530627489893313900199942) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 123709085524113) (lf 3326217)) (node (node (lf 837756402579759250) (lf 16643981391) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 123709622493385) (lf 3457357)) (node (lf 8265006124671624773776) (lf 139101174472877) (lf 1013430876934635680) (lf 12483354682)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 55528894308389) (lf 140200686117039) (lf 62129454243941)) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (lf 97318390292645) (lf 128107668906181) (lf 827477)) (node (node (lf 118207768879251) (lf 13893107776) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740181) (lf 990910679573217428) (lf 3359011)) (node (node (lf 8117414155484147122316) (lf 15033204832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9150449853405433495704) (lf 68725987057749) (lf 3539297))) (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (lf 56627600613411) (lf 106115691421881) (lf 66528037642281)) (node (node (lf 1204243) (lf 102266661453876) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 5167947789) (lf 139104060407996)) (node (node (lf 84628054252200188107210760) (lf 15033983072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501730326) (lf 1777753) (lf 3473717)) (node (node (lf 53328528793629) (lf 2080880) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026781) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 10469629980) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 55530505183301) (lf 68727060930605)) (node (node (lf 29138736029701) (lf 102266795671606) (lf 29138736029701) (lf 29138736029701)) (lf 26941055115281) (lf 1695943) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 13422592072) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 66526963769369) (lf 3522881)) (node (lf 88521223381137) (lf 106115557187757) (lf 53332555800657) (lf 3539325))) (node (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 8486466157489704943750) (lf 111225898279995991999184944)) (node (node (lf 99516339626117) (lf 13087752250) (lf 99516339626117) (lf 99516339626117)) (lf 864788446912544912) (lf 14430150867) (lf 3244303)) (node (node (lf 1286173) (lf 2080847) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 119311307448473) (lf 3539285)) (node (lf 2886000675) (lf 139100905971869) (lf 13134568226422339960868) (lf 1597575)))) (node (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 99517145063587) (lf 140200551866527) (lf 66528037642343)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 130303739125901) (lf 8560262138234951729288) (lf 13872528070709319761976)) (node (node (lf 118209782145171) (lf 12885721152) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 1761367) (lf 3424553)) (node (node (lf 4228112407) (lf 17047486560) (lf 4228112407) (lf 4228112407)) (lf 1414164371881811994) (lf 68725987057693) (lf 3539301))) (node (node (node (lf 1368199) (lf 136349643374616) (lf 1368199) (lf 1368199)) (lf 30239724199971) (lf 869299194305118368) (lf 136904835915945)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 15906513101) (lf 2089150)) (node (node (lf 88520954929289) (lf 1597552) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 66526963769431) (lf 3424567)) (node (lf 53328528777241) (lf 33539064438813) (lf 139103053652125) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 97926681115943859833552900) (lf 16913375436)) (node (node (lf 86321931657363) (lf 12214460470) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 62128917192781) (lf 3350935)) (node (node (lf 50029859659795) (lf 138551887888456) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542169) (lf 136903762043093) (lf 3342663)) (node (lf 123708011454621) (lf 139100906021045) (lf 106390194929471084095471648) (lf 10469212167))) (node (node (node (lf 95118293049477) (lf 13892911144) (lf 95118293049477) (lf 95118293049477)) (lf 58826892337187) (lf 44535120437257) (lf 111225898279994892218925104)) (node (node (lf 6641530511650192507012) (lf 116560715481146) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170915) (lf 14430134419) (lf 3358995)) (node (node (lf 85837127663781805736280084) (lf 14227898452) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 136903761928345) (lf 3490135)) (node (lf 12013838499) (lf 1564735) (lf 1612345848116068390) (lf 1695879))))) (node (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 34638576148527) (lf 131407277777063)) (node (node (lf 647199) (lf 126455112319016) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 99135754527527676485861384) (lf 1024121)) (node (node (lf 47830433718291) (lf 12483166266) (lf 47830433718291) (lf 47830433718291)) (lf 12550824099) (lf 121510599237843) (lf 3408153)) (node (node (lf 121506840682645) (lf 17047388244) (lf 121506840682645) (lf 121506840682645)) (lf 136901614280857) (lf 6376104027) (lf 3342687))) (node (node (node (lf 11074183301) (lf 102264782405656) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 1581121) (lf 66528037642341)) (node (node (lf 11879456909) (lf 11543543852) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488486540) (lf 876623) (lf 136904768684216)) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828761849185206420) (lf 12617996333166656798742) (lf 3391789)) (node (node (lf 10805829783) (lf 2080868) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 121510733455517) (lf 3539303))) (node (node (node (lf 40134925950981) (lf 98966515908636) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 565315) (lf 7449960491)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 14832738445) (lf 70926889525313)) (node (node (lf 119307817394325) (lf 2080835) (lf 119307817394325) (lf 119307817394325)) (lf 855784546461073558) (lf 53332287332425) (lf 3277119)) (node (lf 53330676293649) (lf 68723839311925) (lf 9298167940976408625308) (lf 3539321))) (node (node (node (lf 7379454313395251101828) (lf 138548935098396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289445) (lf 954875284410613892) (lf 62129856929839)) (node (node (lf 117110136283283) (lf 12214632502) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 123709085556937) (lf 3383707)) (node (node (lf 120407060603027) (lf 819279) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 136903762043081) (lf 3162443)) (node (lf 7084274890716363292816) (lf 106115557138589) (lf 123709823844512) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 1106032) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 106115691372719) (lf 1044962122311188646)) (node (node (lf 1302673) (lf 17047027752) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 128107132035271) (lf 1024101)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 33538661720085) (lf 121510599237829) (lf 3522841)) (node (node (lf 6936696433977169445004) (lf 136353804124246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614182553) (lf 1810525) (lf 3473761))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 810742502202318980) (lf 96718788228421268288176160) (lf 66527500738601)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 1794243) (lf 16980476124)) (node (node (lf 84626873552489231146975240) (lf 14228676692) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638307581975) (lf 972895731106496662) (lf 3457327)) (node (node (lf 12819095703) (lf 17047535718) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 123709890928797) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 1728707) (lf 68727060930661)) (node (node (lf 15944596496389) (lf 136351522422836) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622121) (lf 778319) (lf 70926620958785)) (node (node (lf 7969822190145161576596) (lf 116561655005256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 66526426865689) (lf 3440961)) (node (lf 106113677910169) (lf 33538661785629) (lf 1843297) (lf 3416479))) (node (node (node (lf 24740957888517) (lf 100066832859176) (lf 24740957888517) (lf 24740957888517)) (lf 8560118009301034123428) (lf 127008023060679) (lf 131407076245678)) (node (node (lf 99516071190661) (lf 138550679928886) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 1008921229322191048) (lf 3178765)) (node (node (lf 981871590655615122) (lf 16644694136) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 136904298930389) (lf 3342673)) (node (lf 8265006124671624741008) (lf 139101174472861) (lf 15504007331) (lf 12886007872)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969221) (lf 140200686117023) (lf 66527500755045)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 130304007577771) (lf 128106595131529) (lf 827445)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995733) (lf 972894631594852500) (lf 3391779)) (node (node (lf 8117414157133615890572) (lf 15033303136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405299277976) (lf 53332555767837) (lf 3391845))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 30239724216359) (lf 106115691421873) (lf 62129453998121)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122169894) (lf 100344827939109294114897932) (lf 139104060407996)) (node (node (lf 84628054252200188107194376) (lf 819267) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11437260579666835849238) (lf 53332287348821) (lf 3522869)) (node (node (lf 35736342749209) (lf 138555109113976) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 139103053717709) (lf 3506545))) (node (node (node (lf 92918464454789) (lf 13892812828) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826477860678582308) (lf 55531042054213) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 105565330604086) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672361) (lf 1958095) (lf 3195139)) (node (node (lf 32437673631771) (lf 126457259802696) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136297) (lf 66526426767385) (lf 3547567)) (node (lf 123705863938201) (lf 139101174472891) (lf 53332555800609) (lf 3383707))) (node (node (node (lf 95117487743109) (lf 13087604776) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 1646665) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 109963645616186) (lf 117108525670533) (lf 117108525670533)) (lf 864788446912512144) (lf 14698586323) (lf 3260687)) (node (node (lf 51129237069845) (lf 2080975) (lf 51129237069845) (lf 51129237069845)) (lf 101717107875993) (lf 136903762026649) (lf 3359063)) (node (lf 1306066984232058915) (lf 139100905906333) (lf 1892455) (lf 13422362631)))) (node (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 140200551833775) (lf 62129454243913)) (node (node (lf 1140957193) (lf 13892943916) (lf 1140957193) (lf 1140957193)) (lf 97318390243469) (lf 8560262142083443769480) (lf 136904835801273)) (node (node (lf 118209782210711) (lf 12885819456) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 52232641372183) (lf 3457321)) (node (node (lf 6375596055) (lf 15435874404) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 123709890978005) (lf 3359079))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 869299194305052832) (lf 128108608430249)) (node (node (lf 14161191059) (lf 12080242740) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 14832738501) (lf 17114710206)) (node (node (lf 119307817394327) (lf 16643981379) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552530086) (lf 53332287348761) (lf 3473719)) (node (lf 53330676293661) (lf 68723570860077) (lf 9298167940976811344076) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 10469802012) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 117111747322053) (lf 16913375404)) (node (node (lf 99516071190675) (lf 13893025846) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 62128917192777) (lf 3416479)) (node (node (lf 87421711769747) (lf 17047289928) (lf 87421711769747) (lf 87421711769747)) (lf 31339638497305) (lf 119311441764505) (lf 3375433)) (node (lf 106113677861009) (lf 103916399599773) (lf 106390194929471083827036192) (lf 10470088732))) (node (node (node (lf 112711552966797) (lf 116559507521576) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 48933703852041) (lf 1859795)) (node (node (lf 7822122132367603810436) (lf 117660227125306) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 14698569875) (lf 3522835)) (node (node (lf 85837127663781805736230924) (lf 126458065109076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288703129) (lf 9150593986187843240136) (lf 3539287)) (node (lf 15235063971) (lf 35738356244535) (lf 13208364209916567142438) (lf 14227767303))))) (node (node (node (node (node (lf 1335429) (lf 819207) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 34638576148511) (lf 131407143526599)) (node (node (lf 647215) (lf 11275206696) (lf 647215) (lf 647215)) (lf 95669055742114) (lf 114912455614661) (lf 991333)) (node (node (lf 30238650343447) (lf 136351925076026) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 119311307530437) (lf 3424537)) (node (node (lf 103914654638221) (lf 123159664394326) (lf 103914654638221) (lf 103914654638221)) (lf 106115288604825) (lf 14832853203) (lf 3375457))) (node (node (node (lf 13221666949) (lf 105563317338136) (lf 13221666949) (lf 13221666949)) (lf 810742502202319010) (lf 96716463925156082222497824) (lf 62129454227529)) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (lf 8707709974640019669132) (lf 12175328519692063703106) (lf 136904768684216)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 119311441748119) (lf 3457325)) (node (node (lf 12819112095) (lf 15435956326) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 139103053766813) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 100066027552796) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 581699) (lf 1941613)) (node (node (lf 15944596496403) (lf 12080414772) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 8707854109071898083468) (lf 70926889394241)) (node (node (lf 119309428072601) (lf 2080963) (lf 119309428072601) (lf 119309428072601)) (lf 1515577) (lf 66526963769429) (lf 3350935)) (node (lf 88521357631641) (lf 35738221912093) (lf 53332690034775) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 17046929436) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101716168319113) (lf 1630279) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 126456051843126) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 114912724066449) (lf 3178761)) (node (node (lf 120409073885339) (lf 917583) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 119311441666201) (lf 3195211)) (node (lf 8264866511433774596240) (lf 139101174472885) (lf 123709823778976) (lf 12214255623)))) (node (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 106115691372703) (lf 1071983720075411622)) (node (node (lf 1433745) (lf 98967589650476) (lf 1433745) (lf 1433745)) (lf 90673421238059478307651620) (lf 128107668906183) (lf 1024085)) (node (node (lf 84023517546408279781031942) (lf 109964048269376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363464596172608667668) (lf 121510599237781) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 138552827412566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7084382990303170461848) (lf 68725987057755) (lf 3490145))) (node (node (node (lf 73735) (lf 10201194520) (lf 73735) (lf 73735)) (lf 1368103) (lf 96718788228421268019740704) (lf 57731139051561)) (node (node (lf 14027202705) (lf 17047060524) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 119860593524930) (lf 16980476092)) (node (node (lf 84628054252200188107210772) (lf 14362001475) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396149973103861798) (lf 118761685827734) (lf 3391797)) (node (node (lf 1318945) (lf 16643981424) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 139103322218701) (lf 3441009))) (node (node (node (lf 79791760533807327459983364) (lf 13087506460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 1859779) (lf 62129722662989)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 909391) (lf 70926084087873)) (node (node (lf 7969822186296669536392) (lf 117661166649416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 66526963769417) (lf 3473729)) (node (lf 123705863954585) (lf 68723570745373) (lf 53332690051153) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 102265856147496) (lf 42334217805837) (lf 42334217805837)) (lf 8560118005452542083208) (lf 7896134315035445444742) (lf 139654017433774)) (node (node (lf 117108257235077) (lf 17047142454) (lf 117108257235077) (lf 117108257235077)) (lf 106114751733905) (lf 941365585509941392) (lf 3162383)) (node (node (lf 981886983952629915) (lf 16912449615) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719529) (lf 123709622493337) (lf 3391829)) (node (lf 8265006124671490523280) (lf 103915996946589) (lf 126459072495778) (lf 1597447)))) (node (node (node (node (lf 2483101701) (lf 2080775) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 140200551866551) (lf 57731273498697)) (node (node (lf 1695903) (lf 13087637548) (lf 1695903) (lf 1695903)) (lf 103915460059301) (lf 7969930299079227113608) (lf 696373)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 99517816152213) (lf 990909030104334484) (lf 3375401)) (node (node (lf 4228128799) (lf 136354475212896) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 68725987057741) (lf 3424613))) (node (node (node (lf 1122439) (lf 10201366552) (lf 1122439) (lf 1122439)) (lf 56628003282983) (lf 106115691421857) (lf 66527500509225)) (node (node (lf 1234000593027235859) (lf 12080144436) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11879702695) (lf 14027432133) (lf 2089198)) (node (node (lf 88520954929301) (lf 1597540) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 48934106603545) (lf 3359031)) (node (node (lf 53328528793625) (lf 17047683192) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 121510330736797) (lf 3539313))) (node (node (node (lf 92919001325701) (lf 116558702215196) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678582280) (lf 55530236715013) (lf 59930162339885)) (node (node (lf 46732801155093) (lf 13087719478) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446957) (lf 1712209) (lf 3227907)) (node (node (lf 32437539397651) (lf 13422690376) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136281) (lf 123709622509781) (lf 3178821)) (node (lf 106113677893777) (lf 103916399665325) (lf 106390194929471084095537232) (lf 10200743943))) (node (node (node (lf 95118293082253) (lf 109962437656616) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 44535120453701) (lf 111225898279995991998988336)) (node (node (lf 117110136348821) (lf 12482895930) (lf 117110136348821) (lf 117110136348821)) (lf 12282405043) (lf 14295916691) (lf 3293455)) (node (node (lf 33537319477269) (lf 117661971955796) (lf 33537319477269) (lf 33537319477269)) (lf 136901614297257) (lf 136904298930377) (lf 3424599)) (node (lf 11208532131) (lf 7084401006900703232156) (lf 1612349146718330950) (lf 13422878792)))) (node (node (node (node (lf 10000375941) (lf 94568200896536) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 140200551833759) (lf 62129454243881)) (node (node (lf 5435957257) (lf 116559775957036) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 8560262142083443753096) (lf 16712007896)) (node (node (lf 6715326495144419672198) (lf 136352327729216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 1540282755513507910) (lf 3506473)) (node (node (lf 6375858207) (lf 917604) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 139103322218715) (lf 3408231))) (node (node (node (lf 1122313) (lf 17046896664) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 869299194036617376) (lf 136904835670185)) (node (node (lf 10403111059) (lf 13893009460) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 15906480325) (lf 17114710206)) (node (node (lf 119307280507017) (lf 16644595832) (lf 119307280507017) (lf 119307280507017)) (lf 855785096552530070) (lf 66526426882121) (lf 3506487)) (node (lf 35736342700049) (lf 68723570860061) (lf 8265136760400524181660) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 117111478853765) (lf 15906472108)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 62125695639569) (lf 53331750363153) (lf 3449251)) (node (node (lf 102815008792731) (lf 14227767375) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 123709622509769) (lf 3424585)) (node (lf 123705863905425) (lf 139100906021037) (lf 106390194929469984315408416) (lf 11275395112))) (node (node (node (lf 918820095555379332) (lf 117659019165736) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736881380318601250) (lf 99135754527527676485877828) (lf 1859763)) (node (node (lf 7822230220957683957892) (lf 123157785346106) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550856883) (lf 1744981) (lf 3195157)) (node (node (lf 103914654638235) (lf 14227996756) (lf 103914654638235) (lf 103914654638235)) (lf 136902151184565) (lf 8265118743802991411352) (lf 3211615)) (node (lf 11476983971) (lf 35738356244527) (lf 131407277777123) (lf 14228185172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xff44ddc2d70851 0x241c45589af0762 0x16442e385d8937b 0x136c2cc85de937f) (w 0x4342e485209383 0x8fc33385f8821b 0x42c29e85229387 0x271e1c186a4938b)) (q (w 0x272610d82230029 0x272e0ec81cb0131 0xcc24e6c7cd0e5d 0x1b7c39849cf8e6e) (w 0x27461f386ae8e63 0x1da24e9c5ab0d59 0x425386d70f72 0x234047842093ab))) (q (q (w 0x27663e6876e93af 0x276e208841707ed 0x27762d185b5095d 0x14c23a9c6e30ea5) (w 0x1b6436b49df89f2 0x1f2437846d78002 0x1b6600080890daa 0x1ef44f0c7bf0e99)) (q (w 0x27960fe85ee93c7 0x279e002800f0451 0x1d244f4c7d50e6d 0x109c4f6c32f13d7) (w 0x27be1a682d10472 0x1a824f8c7d50f39 0xdb435049f38706 0x27de1fe88f493eb)))) (q (q (q (w 0xde44fcc5750d45 0x27f63e687ca93f7 0x1f343a549ff8e96 0xa940fc828a9403) (w 0x13cc2984a038552 0x22436d86f8940b 0x1be607b83268db7 0x14437787c70dcd)) (q (w 0xff419840518112 0x37c27b85128dcf 0x282620886ba940f 0x1cbe39787cd0e09) (w 0x1cd2505c4f30a51 0x28144a747358dc6 0x253a506c1010216 0x8e42fc4a0f8a86))) (q (q (w 0x284e34689529423 0x19cc1d686470d5d 0x18ec3364a158852 0x255c4a582dd10ee) (w 0x191c26b8674942f 0x16ac2b686ad0bc6 0x286e34989529433 0x254450c8a1d929a)) (q (w 0x255c50b8a150d9e 0x15b450e4a178cc2 0xb7450a86cf12a2 0x285c4f9869f10ee) (w 0xb1c1fd866112ae 0x254a50ac6b70d76 0x18444f988770c52 0x1eac509895b142a))))) (q (q (q (q (w 0x255c39b86e50e92 0x28662ad8a1c942f 0x1a4c4a64a1f8d3e 0x287c3018953141a) (w 0x42c4a7823912aa 0xe0c50c86a292ab 0x42c4a7895510ee 0x1adc50b8331065e)) (q (w 0x254a4aac6bb07f6 0x25564aa89590d0e 0x1dda506c4f50d05 0x1efc39d47778f7e) (w 0x285e279852a8e77 0x47a50cc1b90861 0x1ef250fc1a9017e 0xbdc19f47bd8f7e))) (q (q (w 0x288e085894e9443 0x2362512c35f085d 0x27de17b82f913ee 0x289e17e80e50645) (w 0x14b2514c9fd0f59 0x1f343c44a2b89e6 0x1a923e5c7cb0f13 0x28be1c28a2d8aea)) (q (w 0x1d443c7c7910f1d 0x28ce2d585129463 0x145c23184bf0d59 0x284c4ad8005124e) (w 0x277251ac0e509ee 0x256c51a89271296 0x284c4ad4a359426 0x28da51cc3f1146f)))) (q (q (q (w 0x1aea51dc90f07ce 0x28fe4ae8a3d87f6 0x1d2437287370662 0x1ac2520c10b0862) (w 0x15b45194a438b72 0x15b42d68512948b 0x6e40e1885112a2 0x29264f58330948f)) (q (w 0x29360858a4b8856 0x1b1c5204a4f8d8e 0x156c4a7856d12a2 0xff452484269483) (w 0x29044ad83db11ea 0xeb42ad894f0216 0x1452520c385105a 0x253c2f984f308a2))) (q (q (w 0x255c08582110ca2 0x1e54308833112a6 0x1b9436e869f0e6e 0xb4421387490e96) (w 0x23d41ed8a368dbb 0xb4452086dd07fa 0xe141c1882d10ee 0x28e444c83ad064a)) (q (w 0x20b451183308dbb 0x1a8c4fc87370ab6 0xff421387490dca 0x1a344ad83db11ea) (w 0xc6443b895305a2 0x1fdc49386dd1392 0x28e444c83ad146a 0x288e4fc882c8dbb)))))) (q (q (q (q (q (w 0x256c1f988510372 0x28de18c89530d1a 0x255c3a486c50851 0xff419887370dca) (w 0x253c4ad88f50216 0x214427983f307b2 0x21dc0dc8a4705a2 0xc941c28383105a)) (q (w 0x28e444c86dd146e 0x28544ae46dd875a 0x1eac21586c712b6 0xcc439b86e50e92) (w 0x25444a78a470216 0x18442b6855b105a 0x27dc35086a313f2 0xeb436e86810622))) (q (q (w 0xd1c1a78a228dbb 0x6b409046dd8dba 0x109a4fbc33d0682 0x1c6c36f874d147e) (w 0xb444fb822f04aa 0x20b443b889906be 0x28e451b86110ab6 0x1a8c4fc82071392)) (q (w 0xbdc1b683250d42 0x1fdc49386dd11b2 0x1b7651d83ad146a 0x129c37887c90ecd) (w 0x199c33186df8112 0x1cdc3ea87028ccf 0x288e198812f142b 0x23641fe810b069e)))) (q (q (q (w 0x23d4341820113ee 0x256c1f383db121e 0x25444a781bb1426 0x14cc2b6855b0a12) (w 0xc5418d80c50d46 0x3dc42880f1105a 0x1fdc36e80f9002a 0x1eaa36ec927146a)) (q (w 0x7f43414a138faa 0x25564aa895c83fb 0xa44ad89dd0a2d 0x1a044a980150d1a) (w 0x249c194832303f6 0x1b7451a87f71296 0x277628786b09297 0x254c346895b0d46))) (q (q (w 0x1a8a36ec6dd1296 0xd1c4aa494b8ab6 0xdfc487836d11b2 0x1b7636e8385105a) (w 0x28724aac9e90e2d 0xff44f746dd8dba 0x28761c286a293df 0x222251ac36d0d45)) (q (w 0x1ac251bc3850702 0x1fac00a4a3987ce 0x1efc3cb48f391e6 0x249c3fb89c88f2f) (w 0x28ee27b80c29393 0x28fe3ff89610131 0x29061c68387123d 0x291e2bd85731301))))) (q (q (q (q (w 0x1a9a496c92d0029 0x18fc3534a518af6 0x15cc06f814e94a7 0xc3c4e6874a94ab) (w 0x28065008794939b 0x1dbe2ef87890edd 0xbf43c4c0dd0645 0x296631f8a5094af)) (q (w 0x1d2c392c7cd0e49 0x126c25b846494b7 0x13d42894465893a 0x297e1c08a5894bb) (w 0xc82530c40b0d75 0x9d41d44a638436 0x1e563e6879494cb 0xb9c04c4a678f5a))) (q (q (w 0x1c9e3d9872694d3 0x29ae26884d30939 0xd02536c6e10e65 0x262537c2410602) (w 0x29ce15c8a71834e 0x29d6121840d0685 0x29de224844b0935 0x127424d845d09e1)) (q (w 0x1a9e2b886a689e3 0x10c2278c4f108c9 0x11b42964a7993c6 0x29f634b897a94f7) (w 0x1aec4cd4a7f8d2a 0x2a0e1f883209503 0x1ab2542c24704dd 0xcfa543c4bf097a)))) (q (q (q (w 0x16343564a89883e 0x1f343874a8b8c8e 0x2a3610e8a828e1f 0xfc4547c21d064d) (w 0x2a4e15f80989523 0x230454ac693118d 0x1a5c4c04a9794fe 0x22b254dc8cd1533)) (q (w 0x260a54ec3c1078a 0x53a54fc6970d22 0xf1441e4aa181d6 0x2a862ba8aa09547) (w 0x1e72552c2430131 0x7dc139479d9426 0x105404c4a1384e2 0x2aa621d8aa78826))) (q (q (w 0x2aae1e083af1125 0x2ab62dc83ed0d61 0x1ac24e3c63f138d 0x2ac62d98aaf87e6) (w 0x221a559c5b30d61 0x52a55ac88b0d8a 0xe3452c414b81d6 0x2ade20b833e94b3)) (q (w 0x16e455cc3e10d61 0x2af635d89b69577 0xe9c1d481a71525 0x144a55fc1a31527) (w 0x3ac560c5b909e6 0x2b1614183a89587 0x9aa563c6cb1019 0x106c04c4ac98432))))))) (q (q (q (q (q (q (w 0x69c5404acb8832 0xec44844a81839e 0x27364e68430959b 0x129a567c63f13e5) (w 0xa0c1d247678ece 0x7a404681ee95a3 0x11cc31e846e83d3 0x2b4e270867a83df)) (q (w 0x1d942534ad585c2 0xaec04c46d38da6 0x3bc28a42bb8156 0x2b5e08a80988ecb) (w 0x145a56cc4f30d05 0x1a1c42e4adb89ea 0x1bd43d3874495bb 0x10fa204c0890812))) (q (q (w 0x1bd60ee82ef070e 0x89e11380070459 0x1462116c7d50ee9 0x2b6a3a2c5ab0ada) (w 0x27ac21447758b46 0x186411c82548f4f 0xc4019833295b7 0x2b86085899095bf)) (q (w 0x1a6a571c239065d 0x45c1a04ae58aaa 0x18d426e848295cf 0x2bae2a7869a95d3) (w 0x109c576c9e10e0d 0xcf408083fb025e 0x1e443854aef8682 0x1a6c09787c30e17)))) (q (q (q (w 0x2bc60d481708f87 0x2bce11a8405065d 0x96257ac3b10851 0x90419e420f841e) (w 0x2be609d826a95ef 0x1a8a57dc07d0329 0x2bfe1bc8afd8af2 0x152c580c04d0269)) (q (w 0x2c060dd8b009607 0xcfa582c5690d45 0x11542814b07822e 0x2c2e2ca8b098a8a) (w 0x4ba578c0bf15e1 0x14b2586c5490386 0x1ecc3844b0f822e 0x96409a8b118e3a))) (q (q (w 0x2c4e16e835f009a 0x6e42154b158386 0x129e3b484a6962f 0xd023b4c3b3162d) (w 0x13742ef4b178236 0x10bc4f0875e9633 0x2c6e26e81c3090a 0x95a4f0c9e10e35)) (q (w 0x28c42ef495592aa 0x2c7e0688b00963b 0x96238dc7bf0e35 0xdfc3504b2193c2) (w 0x29e653c869a9647 0xcf2592c6cd037a 0x1b2c53c4b27848e 0x1b86370871c9653))))) (q (q (q (q (w 0x2b8a595c6390d3d 0x273a39dc74d0e76 0xc8a372c6e50216 0x3c41914b2d81ee) (w 0x27e2598c3e7165f 0xe2c4fc4b33871a 0xc3c3978134966b 0x2cde109835d0e5f)) (q (w 0x2ca2378c6f10111 0x1c32594c2d706c6 0x1efc38346e38dc6 0x15445768b008e0f) (w 0x2c062a88b008e1b 0x177a59cc5511631 0xb9404c4b3b8376 0x11a42fd42e585da))) (q (q (w 0x2cfe0858330967b 0x1a8a5a0c24113ed 0x29b438e4b438ac2 0x41c08186d88e3b) (w 0x109c4f58b3e94db 0xca25a2c34f07fa 0x1a1c4db4b4787ca 0x145434083269693)) (q (w 0x2d3634389a49697 0xd0419f82c314e1 0x29c626f84828587 0x144a5a7c5a30b15) (w 0x26125a8c4f30ab2 0x1cdc1994b538d12 0x269239bc7030faa 0x1a344d24b558d26)))) (q (q (q (w 0x4cc576843096af 0x28861b68a2096b3 0x2d6e17c83d7064d 0x4ca5aec37b0651) (w 0x2d8659f8b5f942a 0x29c00d814100c5 0x2d961c1832896c7 0x1ba253ac36f14e9)) (q (w 0x1ee43ac46e98f72 0x1f1c36880008eb3 0x1dc0e981948da3 0x2d9e02f82708f73) (w 0x1aea5b4c1010a55 0x1fac04c4b6b882e 0x2dbe123834296db 0x17062e284ab0b81))) (q (q (w 0x267a2e2c4dd0cf5 0x2c232ac6550ca6 0x2a9c35d4b7180b6 0x2dd608b815096e7) (w 0x2dde20e841f0131 0x220a534c2ef14d1 0x2625bcc217041a 0x14825bdc40f081a)) (q (w 0x161c2944b7d8202 0xcf408a8aa496ff 0x44c2954aa5867e 0xf4c205843c9703) (w 0x2e0e1fd843c87a7 0xe9a5c2c0770319 0x84c4524b878b12 0x1fcc3fd84ae8427)))))) (q (q (q (q (q (w 0x1fee33086788fe7 0x273e1fd87d5139d 0x108e047808d0845 0x11de2eb84770a3d) (w 0x19e45c4c6610d7d 0x2e3653089b29717 0x20645c7c4110685 0x2db647c8b6c9723)) (q (w 0x104440c897516f5 0x2e5608b852e9727 0x5225cbc6bb107d 0xe4001803701fe) (w 0xec1a24b998016 0x13141524b9b8072 0x58c1d344c58986 0x2e7e25d80b0973b))) (q (q (w 0x1d02539c0ab14e5 0x18cc4cf47418faa 0x1541354ba18c5a 0x2e9614582a29747) (w 0x10fa000c6d50001 0xe450f46d58822 0x2d8e01b8b62943f 0x19a160c2c1050d)) (q (w 0x112c2384067806e 0x11be225846e88e3 0x17ba239c44b08e5 0x113c4f245ef889e) (w 0x19be26a866e93cb 0x942231c44908c5 0xec12642518076 0x19b626a866c849b)))) (q (q (q (w 0x48a127c03b049d 0xe408f41238072 0x49601c8124823f 0x13b2090c0390241) (w 0x134427744ed89a2 0x18e01b806289a3 0x2a32032c03700c9 0x135415d44ef85f6)) (q (w 0x43e018810e8577 0x11aa271c4c909c5 0xbc027446b806a 0x11662228458809f) (w 0x172a22dc44508b5 0x133c33445cb899a 0x2a3617d8a908cd3 0x2d3a0f7c44b03dd))) (q (q (w 0x1b3c56a4a9189ea 0x2d3e20f86ba95ab 0x1192028c02f00a1 0xec44f7446594ee) (w 0x25e04b8abe93df 0x2c4a55fc545163d 0xc45364b138c6a 0x2c5631a8b1494db)) (q (w 0x13c2552c3751549 0x14e423b44f194ee 0x1bce379808888ef 0x222377c6ef0111) (w 0x1bec05b40898dee 0x2de37e80b68def 0x7d20d0c7110341 0x1c4c0fa46fb8e2a))))) (q (q (q (q (w 0x1bf639682b483eb 0x12d215ac72b0569 0x1f5437b44b58ed6 0x7d63ea81f48def) (w 0x1d8215ac7d50569 0x1ecc3d047118f66 0x1c563d987b08e27 0x12d237ec7b30df9)) (q (w 0x1e443bd44b58f66 0x1cb63e687428e57 0x1d7a37dc7cd0df5 0x1d5439447438f7e) (w 0x1c863aa87208e53 0x1c8a05bc755016d 0x1f1c37747238f8e 0x1bfe3e486fe8ddf))) (q (q (w 0x1d9a000c7c90001 0x1e0c04447558f92 0x1bae3a386ea8113 0x52227c44f0029) (w 0x12a400a44498892 0x113622680148953 0x52221c4430029 0x12b400a444b8896)) (q (w 0x1d1e3f78014895b 0x523afc9290029 0x225c00a4761924e 0x1dae43a80148ecf) (w 0x523bdc9470029 0x213c00a4783926e 0x1e8649880148f23 0x523d8c8b90029)))) (q (q (q (w 0x235c00a47b3921a 0x1f1e49f80148f7f 0x523e4c82b0029 0x24cc00a47cd9286) (w 0x5649d80148fab 0x12ba008c011095d 0x4c25740098012 0x132c223846a8027)) (q (w 0x11ae2698470888f 0x11ca237c4d308dd 0x1fc4221447189a6 0x112e01e844a8887) (w 0x1d7a016c02d0e8d 0x134c0f744738ff2 0x12be3fb876083df 0x1daa269c7e10ecd))) (q (q (w 0x20643bd47478fbe 0x1d8640487828ebf 0x1e823b3c7dd0f21 0x1ffc496476b9006) (w 0x1e0e3f287b08ef7 0x1efa3c8c7ed0f65 0x20443e347a18fd2 0x1ece3ec87c88f63)) (q (w 0x1f523dfc8150f99 0x203400a47c7900a 0x25e0488096802b 0x145a3e4c5511629) (w 0x443bd47cd8892 0x1f760b484ac8fab 0x12b43ee83070751 0x1ffe34085168fdf)))))))) (q (q (q (q (q (q (q (w 0x16243f783050751 0x20ae02a80b08fdf 0x145a3eec7dd074d 0x145a427c4c3097e) (w 0x213c26282a50982 0xc1c18284ac854b 0xbfc20b83aa898b 0x14fc2aa883290eb)) (q (w 0x225c507882c912f 0x1f1c2a987b2912f 0xa432d82a89173 0x110c23986d88553) (w 0x1e1636d87848887 0x235e1f3837f0645 0xbc2486c21104b1 0xf1c4494927811a))) (q (q (w 0x1a4c44149298766 0x210c1d88848925b 0xd3c40e49299252 0xb5c33d4931869a) (w 0x24de34988e49267 0x24ee33d871b0f5d 0x248a49fc2d50cf5 0x1cac291494386fe)) (q (w 0x1a8a507c73f128f 0x1a4c48d4a7786fe 0x2c7e1bf8a96962b 0x1ec25d3c23114d9) (w 0x2cfa5d4c0130022 0x2eae38189e9147a 0x2e9a5d6c6bb11a1 0x4c3ea4ba7846a)))) (q (q (q (w 0x1342a88ae88fab 0x26ac31c895a95d3 0x4c0088766975f 0x4c00888f29763) (w 0x2bd61688af49767 0x1a8a5dac9e915c5 0x14042ef4bb7871e 0x18d426e8b03090a)) (q (w 0x134a280c549009a 0x14025dcc0110026 0x38419145018386 0x1c443844bbb85fa) (w 0xbec10e8320977b 0x2f0616e89b0977f 0x13416e86351635 0x2f0e2b2869e9637))) (q (q (w 0x1a4c4d14bc58c72 0x1ec25e4c983178f 0x1d8a5e5c0f301c2 0x243c84bcd8e42) (w 0x1e0a5e7c0130022 0x2f4600980110012 0xa425dcc0091771 0x7d25e9c2d300d6)) (q (w 0x18d412c41f584f2 0x245d44bd5809a 0x11041768aa89753 0x2ece0048bb29553) (w 0x93c35b82c70d75 0xdb417b8320849f 0x1c1c1af850097af 0x1d443c7874d0e86))))) (q (q (q (q (w 0x2f6607087908a03 0x1c0a5edc78f0f69 0x14042174bdd845a 0x2f7e1af82dd0386) (w 0x4c00480110f41 0x6e442d48dd91ba 0x198435b4be18386 0x4825f2c67317c7)) (q (w 0xcf41a081ad0172 0x2fa6349885c97cf 0x240245fc8bf17a1 0x191c3564bd18d26) (w 0x1c144ec8b0897d7 0x2fb6349899e8e0b 0x3442ca8705157d 0x2afe10689cc8e0b))) (q (q (w 0x2ec2109c20d0425 0x244c5e74bb18012 0x2f3e1b986a09227 0x1c413e86d30dd9) (w 0x1f525f7c291051e 0x23417a47d58012 0x1a4c4d04bf1812a 0x26da5fac98117e7)) (q (w 0xfec5104bf79412 0x3843df4bf98202 0x22b44328225043a 0xec41d98bd70646) (w 0x2fee17b836d075a 0xd7c0e185010861 0x443a3450185ba 0x129a5fec0090026)))) (q (q (q (w 0x8941944bff8c9e 0x21ee43d8bfc9803 0x2ff60da819d025d 0x300e26484cd0bb9) (w 0x3016226844f0d05 0x301e1f883f31085 0x302626484cf0cf1 0xc9c19482f70725)) (q (w 0xbdc1b383229817 0xf9c1f9884a981b 0x1bc433284a6981f 0x1eca000c0010dae) (w 0x95a378c0e101e6 0x10aa00bc255002e 0x23ca608c3b3037a 0x30560708c1381e6))) (q (q (w 0x305e17b83670641 0x306616a82dd1129 0x2f9260dc3fb0d71 0x1a5c4654be58e2a) (w 0x157e2af85e4983b 0x4c00480110029 0x307e32c896992d2 0x1f52169c2d304b1)) (q (w 0x1a2c46047d592c2 0x2400887be92c3 0xcfa4b8c9710026 0x101c1984c218822) (w 0x10410a82589847 0x30963448982842b 0x2e9e1978ba70661 0x1a0a107c041041d)))))) (q (q (q (q (q (w 0xb5c4344c2789f2 0x24d440386de9853 0x133c3384c2b92ca 0x2b7c3f34c2d8992) (w 0x2b7e17e87a08fcf 0x30be1f283e31085 0x4ca618c5551299 0x22d20dbc1b7020e)) (q (w 0x1eca1dcc3b50772 0xbec6094c3385fa 0x304e190832905fa 0x1b7a61ac32d04ad) (w 0xcf261bc7db109a 0x41c6114c39845e 0xac415582549847 0x3cc070877a9877))) (q (q (w 0x13f417e8682987b 0x101c20286f2987f 0x22ec31c88c8880b 0x9410e8bd8880f) (w 0xdb417b8bd70646 0x138426d866697b3 0x5ea26dc67b0ce6 0x23520d8c1550362)) (q (w 0x2862333c35306be 0xfbc5ec4a1985ba 0x1dc6388877097b3 0x31061b682f70649) (w 0x310e42380f30f41 0x31164218bbb09a5 0x311e42283e9111d 0x2aa2624ca0f0665)))) (q (q (q (w 0x6e45814aa987c6 0x1a7a625c35f01a2 0xb141264c4d8ac2 0x17da126c60d0c12) (w 0xbf419142c58cc2 0x89410e88f3182a 0x22cc44988491826 0xeb41e283c90796)) (q (w 0x304e383878a8c13 0xcba60ac37f1551 0x8e42fc86611836 0xf944244c1b86a6) (w 0x2b6c5da8716989f 0x41436c4bb58422 0x45c5154c518212 0xbdc1b5834098a7))) (q (q (w 0xcfc1258ad698ab 0x2b5e1b88b7b067a 0x118a62bc59d0bc9 0x69408f4c59804e) (w 0x3f601280fc98b7 0x87c17c83d70641 0xddc0d6811e98bb 0x14bc27d8b430d76)) (q (w 0x1a8a62fc5610a52 0x156c5054c6186e6 0x7fe0ff828698c7 0x2b425cec3071739) (w 0xaf40ff4ad1860a 0x22fc1ac887a83ff 0x31761c18c5c857b 0xef44258bd91129))))) (q (q (q (q (w 0x2f6647883bf0772 0x2fee5fd83af119d 0x19ec632c7150e9d 0x194c634c42d18cf) (w 0xed43044c6b85ae 0xf141da88b28c13 0x31be2d18bb298db 0x2eca638c5ab0d61)) (q (w 0x1a042894c738b6a 0x31de639851698eb 0x31ca63cc6871201 0x2c842184c738b46) (w 0x31262348c489643 0x27c4162c2c50d6d 0x11fc485875d18f7 0x11a447f84dd0c3a))) (q (q (w 0x1b6263ec90511fa 0x14e463e4c7f8806 0x23d422888ff0a36 0x32062ad852898fb) (w 0x11ac6408c7d11f9 0x242452287eb1206 0x31e448389010d1a 0x1a3454389088fd7)) (q (w 0x31942184c7d9202 0xd7c16e8bd49907 0x1ab41f8865e990b 0x143463e8c878d62) (w 0x1a3448486951166 0x1c443c6450d9202 0x1b3c2a884850bbe 0x23c4412804d0386)))) (q (q (q (w 0x18ec1bf838510de 0x31f626e869f0d46 0x31f258dc5511635 0x144c2c689050c4e) (w 0x22cc47a87eb0a1a 0x242452288ff0d2a 0x31e448389010d1a 0x31bc289450d88a2)) (q (w 0x23e4286857108ba 0x241c480868d1212 0x2f6c33d450d98f2 0x1dd463b47eb8bbe) (w 0x1a3448488f90a1a 0x86c479450d9202 0x14143514a458446 0xfec51088d298df))) (q (q (w 0x4cc21381010216 0x1c7c38d870b0e9a 0xd7c317804d04b2 0x15c40de882511ea) (w 0x146447f85330aea 0x141c35147458e8a 0x21bc1688c6f0e8a 0xfcc4498849148a)) (q (w 0xc8c10383ad07e2 0x13cc47e84f7064a 0x143434088d711e2 0x31e4483868d1212) (w 0x31be48086951166 0x2c4612c8b110265 0x2eca63bc62f009a 0x13d447c8745150e))))))) (q (q (q (q (q (q (w 0x21241d684f311fa 0x224c168821107e6 0x1a0446b88f107e2 0x21bc34689090a1a) (w 0x31e44838c6f0706 0x1d1648086951166 0x1b3c56d89e10861 0x23d431c89051206)) (q (w 0x14f43088b11009a 0x16ac28288ff0d3e 0x84416881b90e8a 0xfc41f988931092) (w 0x1a0446b88f1075a 0x21bc1a3868d1212 0xdb4469810b0706 0x209428684f311fa))) (q (q (w 0x1a544598c6f070a 0x1d1663c89071202 0x2ecc2da845d0a31 0x143427a88f90ae2) (w 0x241c480868d1212 0xb7448249e198f2 0x23d4317804d1622 0x23c40e1853d13c2)) (q (w 0xd1c346890911ae 0x234c085838310de 0x209427988fd06da 0x31e44838c6f070a) (w 0x1a043a28327040e 0x240434a88b30a1a 0x143463888fe8a1b 0x240434689090e8a)))) (q (q (q (w 0x1d163a684268a1b 0x10ba469c38515f9 0x23ea4f0cae313d6 0x14362868afd97a2) (w 0x31ca5d9c1bb025d 0x2f7429148f991f2 0x2a40314bd1825e 0x1a94136826f0ae2)) (q (w 0x142434140638402 0x23cc03182fb0a13 0x3c407c80e5148a 0x1a5445983830a1a) (w 0x1a94480869311f6 0x240434a88b30706 0x10c4095848280c7 0x8b43a987430a46))) (q (q (w 0x19ec3d587b70f5e 0x23fc23486cf09ba 0x14cc2ad856d11fa 0x23c40dc82d70d46) (w 0x224c1d683e70ca2 0x23cc17d84ef0642 0x3e44248825148a 0xe0c07b80f101ca)) (q (w 0x1a4c48488b311f6 0x241447a868d0d2a 0x18ec31f89031202 0x18e28680630c22) (w 0x4ae17d83691681 0x241a47ec9c314d9 0x18e031890398f2 0x2402483ca3d0661))))) (q (q (q (q (w 0x1a82522c8b30d2a 0x8444804bdd868e 0x15c447f88f50f92 0x224c47886a30ada) (w 0x3141f883e70636 0x3c4412806310de 0x306a031c9050a1a 0x2c42286c9e913e2)) (q (w 0x1ac23e4c3530216 0x18e522806311f2 0x151436781bd0fd5 0x2bf23f5c59509ba) (w 0x3194339406380c6 0x23e62b686a291eb 0x18c484868d1201 0x15dc34f40639206))) (q (q (w 0x1e6c3908bd49207 0x291638e8bd4920b 0x19b257ec2d11769 0x306e35d86b7058e) (w 0x1102637c56d0d3d 0x19b2639c1d705de 0x31e635d86b70826 0x17da63ec5f50c85)) (q (w 0x70c512479d8f3a 0x322626186b0944b 0x32363578c8b8cbe 0x1ac2647c5711655) (w 0x19443394c918b46 0x137431a86789927 0x325e3ce8678992b 0x2c0264cc63b0d41)))) (q (q (q (w 0x117c3b24b01819e 0x326e2d185128ecb 0x2ffa64ec4f30a21 0x27c43ae4bff8c92) (w 0x19da64fc47f0bee 0x1c233bc42f18ca 0x2a0a038c6ef0dda 0x28c42ee46ed843e)) (q (w 0x4d418682589943 0x1d4c218871b0e0e 0x1772186c7930f16 0xdb4304478b89ba) (w 0xe14528479398da 0x1874234848294a3 0x294e2b28a529947 0x10b23b8c7710909))) (q (q (w 0x18fc3534a019402 0x329605684968d4f 0x325a653c3771931 0x16b42f24ca997c6) (w 0x32b623485229957 0x32be2e485c70dbd 0x1b8c3908c350265 0xbf44794c3586a6)) (q (w 0x6b435d4cb185f6 0x14bc27d811f1967 0x15046244cb58a52 0x18e42bf4c498216) (w 0x32e66098132996f 0x8d611a82310db1 0x31b236cc63f0d3d 0x2dca65dc6090706)))))) (q (q (q (q (q (w 0x15b46554cbd85de 0x70c36384309957 0x13cc2ad8512997f 0x330e1c1894a9983) (w 0x9aa662c55b0d49 0xbec5b1841304a2 0xf8c1908b650872 0x32641748c15043e)) (q (w 0x162a128c6a10c7e 0x72404c416182c2 0x6940a74b6383ae 0x4540a84cc782a6) (w 0xdd45424cc986ea 0x332e20986b8950b 0x1b46368875708b1 0x177a23bc5c708ed))) (q (q (w 0x14ba2e3c17702f2 0xd0a666c1170aba 0xb9c5bd8099022a 0x1be2667c38705de) (w 0x135435b4cd187de 0x1fcc1848c0499a7 0x312266ac0110012 0x2ec2c54cd78472)) (q (w 0x4c66a40bb89fa 0x112c01c89de89fb 0x1e2266ac4ad0ed6 0x219a3c4c2fd06fa) (w 0x4d266cc90b077e 0x2ec266dc04d0aa2 0xc0c58b485590aa 0x9b4054826e962f)))) (q (q (q (w 0x1b1c36789b09763 0x337e180844a99bb 0x33861ac835d104d 0x3384438835b1039) (w 0x53400d815099c3 0x28ce2ab8a3299c7 0x336a672c1a90241 0x20ca673c1c306be)) (q (w 0x14d641888350a6a 0x14de2a48537130d 0x14dc4bc853d12ed 0x184c2fc45358a6a) (w 0x2f7631f8bdc99d3 0x33ae3c1835b0f21 0xf3c19180e11095 0xafc1434ced85fa))) (q (q (w 0xd3c4774cef8752 0x3942244cf19246 0x231a679c5130a22 0x33de3488cf58d1a) (w 0x33e648d82d71149 0x227a67dc3e51819 0x21d267ec91505ae 0x88c5b24cff8582)) (q (w 0x1d84070885c9a03 0x34161ec83229a07 0x3402683c2c10d7d 0xbec5314d0181e6) (w 0x86c111875e94c7 0x86c1118c329a13 0x3392619cb650646 0x91c1a040bf817e))))) (q (q (q (q (w 0x13dc05c851699cb 0x2bde1808af69a17 0x154686c22104e5 0xc045a04d0f85d6) (w 0x9b400e82709683 0x90c20e833c9a23 0x9b45d882f29a27 0x21d605f88749763)) (q (w 0x33b2635c3c918d5 0x1f2c3554ced875a 0x6ec2cd87cb8bbe 0xe401d83409a2b) (w 0x144c25e84629a2f 0x16940044d198a2a 0x6f43e54d1b8b6e 0x88c22647cb8b36))) (q (q (w 0x1a041924d1d8436 0x19c268fc4f71a3a 0x34865f1879d8f3a 0x348e1a38c991835) (w 0x1ada039c0730319 0x2dac0314d258c06 0x13743618d149a4f 0xec1a14d158aa2)) (q (w 0x19b435b4d298072 0x70c26e8c689a57 0x34b63288c698d9e 0x115426e87711611) (w 0x34be1f886ae8ee3 0x110421c841316c5 0x17ec37d879e9a63 0x1bee11e82790416)))) (q (q (q (w 0x1e7e23484dd1a41 0x348642e80f31a05 0xcf2699c68d133d 0x1f6269ac341035a) (w 0x34de3f687e9069e 0x64a59ec6171679 0x177a69cc3dd02c6 0x2d0269dc4df038a)) (q (w 0x185c2fd4b41801e 0x1dbc0688b0a8c2f 0x33c23b7c1bb0b2a 0xd744364b0b9a46) (w 0xd4c4354d3d8696 0x2d8a69ecd3d1162 0x34fe21c843b05ce 0x1aca6a0c6810a51))) (q (q (w 0x1e2a6a1c3ed0b76 0xf42374d458f1e 0x27de68b89f688df 0xce634083390a61) (w 0x2dea6a3c6531345 0x22fa5bdcd3f18e6 0x123c2954c738b6a 0x8845d1448f8a62)) (q (w 0x34fe18187b09747 0x11a46a4c22d0a45 0x1467787dc9a97 0x5a60b48307001e) (w 0x20ec4c68c531301 0x14cc2a885390a8a 0x131c0c0816c8fbb 0xa4c14c83a70162))))))))) (q (q (q (q (q (q (q (q (w 0x14014801d052e 0x13cc4c6418180ea 0xd7c50c42979302 0x314e3a6842e9433) (w 0x25d400980110ebd 0x11a42a08bd099df 0x3536576812e97a3 0x353e26e861d08fd)) (q (w 0x2ece085853d1765 0x23426a8c6c30d55 0xe141924d538d2a 0x355e66381249aab) (w 0x120c5decbbd0265 0xc9226fc4df0382 0x356e0768d598446 0x95230bc22f0c2d))) (q (q (w 0x33ba6aec61f05ba 0x11aa677c9750012 0xf4238446b807a 0x7be01e81ee88e3) (w 0x2ea2658c2f91961 0x22745dc496d92da 0x1bc607486f0913b 0x311a5d4c0f71879)) (q (w 0x23404b4bb9985e 0x30be60f88a8812f 0x2f625fdc3b517f5 0xbac5d147938f26) (w 0x2f661a98cd69747 0xb0a5a0c00d1681 0x214c61b42c39a2e 0x1406367850090a7)))) (q (q (q (w 0x4aa5efc6cf17bd 0x1114368412b801e 0x2dee1b78b7a8da3 0x1dba3e5c3cb0f95) (w 0xf24676476f8a96 0x13c653584f0986f 0x110a535c6cf1635 0xd344f0402d805a)) (q (w 0x27860188c508887 0x32ba11ac0330469 0xd2c5114b1b899a 0x9461bd82509447) (w 0x137a3b8c6270ee1 0x8c15444df8aa2 0x2dce6698b728553 0x25d3c353174d))) (q (q (w 0x302426d4001899e 0x28ce2798a3289b7 0x4aa0b4c00b02d1 0x1b1c3e5412b801a) (w 0x29ae1af8a6a8f97 0x1dc261ec6c518d5 0x12426f47718a8a 0xaa623082a889bf)) (q (w 0x311e1c3805b0291 0x64a628c5a30d59 0x285419a4c6b82ce 0x18bc4864caf8266) (w 0x144c68d8d18921b 0x87411287be99a7 0x298c68087be99af 0x1c6c3a24ced9776))))) (q (q (q (q (w 0x285650a83308e8b 0x346e38d8c8512b5 0x2e02575c36115d5 0x2243d44b8189f6) (w 0x70402381328113 0x1ea617d8ade8383 0x146256fc01b00cd 0xbec6214d5f896e)) (q (w 0xe926b0c3290642 0x4140004d638816 0x131456240018212 0x2372262c3dd02ce) (w 0xc8a562c5a30b6a 0x32243574d6585f2 0x359e1c18c989913 0x35a606781b91399))) (q (q (w 0x35ae4cc86911189 0x35b64cf862f12ad 0x35b4314863512a5 0x221c30988849adb) (w 0x18a44d34d6f9106 0x187c4cf4d718c32 0x35be6b78d71133a 0x4a668c21d19a1)) (q (w 0x1f40094d718cb2 0x35ce0068007098a 0x254a6bac2dd0ced 0x1a544624d778d2a) (w 0x1a344454d799326 0x35f634a89a29af7 0x360667b8d7f919e 0x360e46582dd10d5)))) (q (q (q (w 0x127c24b863908e1 0xf745218d80893f 0x26bc32689b49b0b 0x1a2c4634d879342) (w 0xc146688d849b13 0x1a2c34388c69b0b 0x363634588ce9b17 0x363e467868b1369)) (q (w 0x3646343868912f5 0x2a5a6c9c37915cd 0xa0c153821d1b0a 0x2f22153c3dd1ae6) (w 0x13146c282a71ae2 0x232a153c007001a 0x4043e144c58d2a 0x2f26347897a8f87))) (q (q (w 0x23026b9c2a71b0a 0x1a341534d858d26 0x1a3444142a79ae6 0x36560d7842e9ae7) (w 0x1a3c6cbc68d12f5 0x366e0cd812e9b33 0x25fa6cec68f12fd 0xe0c5314d9f8d26)) (q (w 0x368e20b89b89b43 0x25d26d2c695119d 0x4a26ac4d50d6e 0xc824bac5bb0b4e) (w 0x8341474da786fe 0xf6c6d04da985a2 0x36b60dc8b449b57 0x30326d7c3690641)))))) (q (q (q (q (q (w 0x3f61f38c1701fa 0x14c267dc0f719f5 0x8e419a4db1822e 0x32fe1688cbe9b67) (w 0xc8a6dac5571415 0xff46084db787b6 0xbdc1b583229b73 0x36f6106830e9b77)) (q (w 0xc926dfc1110681 0x19e26e0c2f706d6 0x3b41944dc398ca 0x371e27b844c9b8b) (w 0x1e2a6e4c5750a31 0xd7431a804d061a 0x1762186c1c305ba 0x2cba0bbc17902ee))) (q (q (w 0x8d4199417986fa 0x372e16e84288bb3 0x2cfa28fc4690a3d 0x27c33c4dcd86ae) (w 0x26ee1e089ba813f 0x290a6e7c4510931 0x11a46a74dd187ea 0x37561ef86ae9ba7)) (q (w 0x375e1a883fd0851 0x10ba6ecc3db0d61 0xddc3524dc39b86 0x11b42ac8a0a9bb7) (w 0x263c66089829bbb 0x168c2da88549bbf 0x16944b84de18b72 0x260c6f1c8650b6e)))) (q (q (q (w 0x218c2dc89b49bcb 0x33044c44de79302 0x16bc2cf896c9bd3 0x37b66cf899e9bd7) (w 0x21da6f7c6931311 0x220a6f8c63b0c72 0x2a1c62c4df38c76 0x25b262cc5110a26)) (q (w 0x144a6fac5a30b6a 0x2152013c511004e 0x32245598df78b3e 0x13544e54df98d62) (w 0x26626a80989397 0xb0a549c4d51525 0x135455242c389aa 0x2a9e26a8aa6954b))) (q (q (w 0x2dda565c4d51595 0x13545394b7789aa 0x4e26a801294e7 0x42172c4d505c9) (w 0x1354004401189aa 0x2b5e26a8ad68013 0x2aa260ac4d51829 0x13545b14aa989aa)) (q (w 0x32f626a8cbc96c7 0x2dea128c4d504a1 0x135427e4b7b89aa 0x333e26a8cce89fb) (w 0x35c2698c4d51a61 0x13545344d7189aa 0x334e26a8cd294d3 0x25d2153c4d5054d))))) (q (q (q (q (w 0x84c43444d589aa 0x3284215421396f2 0x4c3b549758386 0x37ee2d58c589943) (w 0x109a6fec5b51225 0x1b3c2184dff947a 0x380e16b8e018386 0x2652702c4330d75)) (q (w 0x2fc1d34e078d8a 0x66e0cd81329c13 0x2c62705c5a710f5 0x169c3ea4b198d9e) (w 0x38361fa8c890d62 0x383e4bc85b310ad 0x2612708c6931325 0x38564d28e138d26))) (q (q (w 0x385e4ae863f1119 0x25b270cc6931149 0x3d428c4e1b8b46 0xc0469f4e1d88be) (w 0x387e17f86829a7f 0x1462710c013095d 0x169c4b64e2388be 0x9244fb4e258b76)) (q (w 0x2e40c180fa8493 0x14ac01386b10bca 0x13cc2ab85ab1466 0x28ce27285e28307) (w 0x386a55bc2ff156d 0x33ba70dc6b11912 0x389e3588c890b46 0x38a600880130891)))) (q (q (q (w 0x2e8434d4e2b8fe6 0x2400987c69c5b 0x446504e2f8022 0x357c2f54ca18012) (w 0x337e1818cde9abf 0xe9a718c5a70d61 0x16940084e3387c2 0x90c04c4e358b6e)) (q (w 0x13fc6f08de49c6f 0x18c431289529c73 0x105c17f83449c77 0x267c31589569c7b) (w 0x16d4717462b9c76 0x18346888cde9c7f 0x1ac2306c67f048e 0x19644b64d11958a))) (q (q (w 0x23c41db884a9c83 0x23ce1d788f29c87 0x2122722c3af1211 0x390e72183c3075e) (w 0x23c2722ce451241 0xc2c72283b9078a 0x391636289ae8773 0x7be30781ef0c15)) (q (w 0x209a305c54d1861 0x123c235460f9546 0x18ec31f846a891f 0x29cc012826a9547) (w 0x30c602b8ce3029e 0x262723c1d302a5 0x1747234e4980ba 0x14e029815280bb))))))) (q (q (q (q (q (q (w 0x240a723ca310861 0x2ddc55249038c72 0x2b243d84e4b9a2e 0x7ba564cba305d6) (w 0x36c3d84e4d8cd6 0x393e0e9814901ce 0x38fa728c6050d6d 0x394e4e986ad18a2)) (q (w 0x13f2705ce0b1081 0x4c3b04e559912 0x26272bc0090022 0x443d94e5983a6) (w 0x2b0e2ae8ac29cb7 0x39760ee81cd0131 0x397e1238ccf04e1 0x333a730c0250f61))) (q (q (w 0x4545444e63848e 0x2dbe1ba8b6e9ccb 0x11fa575c63715d5 0x4c72d447f89ae) (w 0x167c46e4e5b8012 0x39a62da8e5a9ccf 0x39ae07280f91809 0x2b02124c00f0491)) (q (w 0x39841904ac181ee 0x22fa730ca630646 0x14aa736c5a50b6e 0x3462737c4fb0236) (w 0x1ec2738c3250446 0x1d7a739c21b0446 0x74c1614e75844a 0xb4455f4e77828e)))) (q (q (q (w 0x36c073877a957f 0x36c07387be9cf3 0x39ee34789b881b7 0x1ec273ec5751c29) (w 0x19273fc0dd01da 0x2340d38149003a 0x31b41dc88ce9d03 0x23ce479878298db)) (q (w 0x2aac45983b1111d 0x21ac1e2888a9557 0x233c1e4888e9d07 0x3ac73c4a9d953a) (w 0x278e4f1869a9cf3 0x240098011089d 0x16d428286830fe6 0x4f473b45058b46))) (q (q (w 0x1a1434389a29cef 0x3740768c049d0b 0x3a2674083249d0f 0xd84745c2d10861) (w 0x3a3e01485169d1b 0x3a461e082d10851 0x3922749c3c31085 0xf046d44e49806e)) (q (w 0x26342ba89769b53 0x34a471b83429d2b 0x71e0e38e589c6f 0x36323e6c44d0f99) (w 0x1a1c4bd4d8d8d0a 0x86c111877a9cb3 0x3a66121826a9d2f 0x3a6e1d983af1089))))) (q (q (q (q (w 0x9ac17182eb0131 0x2d344db4e9d8432 0x3a2e1e08e8a9d3f 0x3a863408cdf161d) (w 0xb0a751cde110ad 0x3a960a7814d014e 0xf6c1904ea7822e 0x3aae1e08dbc9d53)) (q (w 0x2582756c3d71159 0x168c6fe49618d12 0xde61bc86a29bfb 0x1ec2757c3df111d) (w 0xdc0a74eb181de 0x2954077844a9d67 0x374088814e9d6b 0x3ae60f581509d6f))) (q (q (w 0x86c68e84490a29 0x53c1928d5b0072 0x371c68c4ebb81e2 0xdc07883250436) (w 0x3aea6e3c06100ae 0xbdc1ba8dc71d6e 0x346401485149d7b 0x4400484ae9d7f)) (q (w 0x3b0e17c86829d83 0x118a762c2f91b6d 0x3a1c6db40238046 0x168c71f4db785f2) (w 0x3a1e00b804e9c7f 0x2da63408b690661 0x3b1e23280290935 0x3b2611c86230bf1)))) (q (q (q (w 0x3a41c282f91a09 0xfcc1fa888e9a0b 0x3b3631c8a509d97 0x5b2600c0ed1801) (w 0x151458c4ecf8356 0xc2c3488d8e8a8b 0x22b41da88929da3 0xe9476783a89da7)) (q (w 0xfcc5dd8d609d9f 0x88c3d04d61908e 0x35841f98bbb0436 0x28c42164d61908e) (w 0x39ca76ac2d71632 0x39fc194832305fa 0x3a5c6e24ed794c6 0xe045318a570ef6))) (q (q (w 0x214452988589b8b 0x194426e893294a7 0x13dc73849338c4e 0x371e0788dc71d76) (w 0x18261d68d650c11 0x289c53182230f7d 0x18261d686090652 0x1f1a64dc4f51935)) (q (w 0x3741924ebb94ae 0x19643594ed985fa 0x12e02582348d67 0x290a76dc2391ab9) (w 0x14cc3514edd87e6 0x2a6e4b08a9a9dbf 0x396a770c5bb0d65 0x376a2ddc5bb0b4e)))))) (q (q (q (q (q (w 0x10409a4ee38c7e 0x1db6375876c9dcb 0x17e2773c6591225 0xdb419142af855e) (w 0xe0c6194ee985ee 0x3bae518842a9867 0x1bb617b83690dd9 0x3bb617b83690645)) (q (w 0xc40178033195d 0x87c17e84d28063 0xe0c5b283230446 0x9462240339b42) (w 0xe0c6d08bd70dda 0x2c742174caf8066 0x1d1a58ec2e109c2 0x3bc60708eef81e6))) (q (q (w 0x3bce4208869054e 0x3582629c70718a5 0x3bc47744caf995e 0x21a4436884109de) (w 0x2c2c4364caf995e 0x1dbe26e876e9ac3 0x9626a6cd4d085d 0x2f2a778c04d0c6e)) (q (w 0x3547724bcb854e 0x3b962b286a281ab 0x218a676c3d919d9 0x20ea5e5c8ab1796) (w 0x3aa277ac35f06c2 0xd8c4da4ea985f2 0x8743a34ef7907a 0x134a77cc869044a)))) (q (q (q (w 0x3be410f821b0446 0x3ab61ed8eac9df3 0x21be43783d91081 0x113277dce731111) (w 0x3aa476280bd004a 0xb5c6494efd9d86 0x3c060798c049dff 0x30e08c815d0185)) (q (w 0x3bba00dc01b04d5 0x3be4190832905f6 0x46643483ef1776 0x5760c880771525) (w 0x3bbe4638d0510b9 0x3ba4112821d1a05 0x340e42e83ef17ae 0x3bce4348ef316b5))) (q (q (w 0x425eccbd911c9 0x2d6a781cd3900fa 0x167c45f4f05844a 0x3c262d98ab89e0f) (w 0x3c1e3588c891e0d 0x37e61d683c31bf1 0x399a785c3ad1e0d 0x399e1d686b11912)) (q (w 0x1aca786c65911b9 0x37dc3584f0f8b5e 0xeb44948f0f1bef 0x22646b88ec09e1f) (w 0x21442cf83c71ae3 0x3c2435886af1912 0x247104ec1875a 0xa3432f4e218022))))) (q (q (q (q (w 0x3b8e2bb8ee29e13 0x3c461c683831041 0x4ba783ceaf1e0d 0x138a789c1b901a2) (w 0x3c5633986790962 0x3aba78bc63304ad 0xbdc3d44eaf87b6 0x8e26080228f53)) (q (w 0x38fa260c2fb19a1 0x10946364cd18b56 0x311e0ee8c4698db 0x356a3eec54f0fb9) (w 0x1b345754d5b8702 0x38fe1b58eb695d7 0x35823b2c5730ec9 0xfd47704d618cce))) (q (q (w 0x30e18180c29d6f 0x357a6d6c3b31b59 0x130c7054d5f8b52 0x92618082489c17) (w 0x3a72725c3751c95 0xd647484e9d801a 0x3a2e1ac8e8a9d23 0x3b6a30cc6191421)) (q (w 0xe0476b4edb869a 0x33b61c18cec9daf 0x30c26b4c3c31ad1 0x6b47404c318006) (w 0x2afe1e08abe9d03 0x32ba6e3c3811b8d 0x1b3c1864caf980e 0x397e1b78e5e861b)))) (q (q (q (w 0x3a2258ec6cf1639 0x1b3c76a4e89835a 0x60604681809dab 0x2afa6b4c35b1ad1) (w 0x15441864abf86b2 0x7160e28b1c861b 0x23320c0c4ab0301 0x2c76444883b1dae)) (q (w 0x3b863088a511ad9 0x6f42168a310a89 0x3c6e1d98f198b2a 0x3c7600480131809) (w 0x3c7e1f98bbb1cc1 0x28561a78a151e25 0x22ac5e5821f16b5 0x3c8610185ee9e27))) (q (q (w 0x2c9a672c36919c9 0xd6c4354f2386d2 0x30a42184f2586be 0x20f2614c1b91432) (w 0x254a793c98f022e 0x28d2310c6210c2a 0x3943d94f298ada 0x1a041914f2b81f2)) (q (w 0x3dc2dc83f30a26 0x96423d867a9e5b 0x1e5438d87150be6 0x8443a5874d0e9e) (w 0x135c2f1447b8ca2 0x3cbe355867b0b1a 0x12a029c0ef00a5 0xa42244045808a)))))))) (q (q (q (q (q (q (q (w 0x3cc60778e228097 0x2ea2758c0df1d61 0xbec5d44f33854e 0xfbc79ac3290642) (w 0x8bc59e4f37843e 0x15442a089869e73 0x3e407280149e77 0x3cfe1f780329e7b)) (q (w 0x11227a0c3d91659 0x3d0e288802701c6 0x2c82679c02719e5 0x314c0994f4585a2) (w 0x335e66b88ac98a7 0x144a7a3c0f50329 0x1d242154f439e86 0x10941a78d609e93))) (q (q (w 0x3cec29e894e9e97 0x1be279dcf3b12a2 0x8447a24f4d87b2 0x39865138e609e8b) (w 0x3d0617f83691e81 0x1ec27a7c1d90585 0x3d327a8c0f901ca 0x85c6b44f4d85f2)) (q (w 0x1cd41874d6985ae 0x3d4e2d188be8e6b 0x24327aac0cf0e5d 0x1cba3a2c2d10e8a) (w 0x37e4785472f841a 0x1d161d887449bf3 0x322474b859f0021 0x3aa61ed8ea90d62)))) (q (q (q (w 0x34045dd8da10ef5 0x23e27abc38307e6 0x27747624f598706 0x18ec34f4f5b87b6) (w 0x3d7e37288e29ebb 0x39ca4bac4dd12e9 0x3dc7a6819102c6 0xbdc1b48e609ec3)) (q (w 0x1d1602687449cc3 0x3d8e1ec83d71085 0x221a7b2c1b913dd 0x17b46794f6785ae) (w 0x11747154f698cfa 0xa3a715c0270a22 0x1ac252dce0114b6 0x87c1c94f6b99a2))) (q (q (w 0x222437688aa9edb 0x29b27b7c2dd05ae 0xcbc198823f047a 0x2c00187b29ee3) (w 0x2b361e48acc9ee7 0x5740c94ed39da6 0x2e7477c8ef282bb 0x2392779cf631082)) (q (w 0x2242681c9a11a06 0x340e68188ab1dd2 0x3be67b180331e25 0x36846228d011085) (w 0x3be45e58c5d0706 0x23aa5e5cef31ec6 0x31161b1834f1e96 0x21bc4338d2310c5))))) (q (q (q (q (w 0xcf21cbc39707b2 0xd1c1cb83a503fe 0x200436f439785f2 0x2e6c60246df925e) (w 0x32fa400c0f31886 0x88c620486f86be 0x2e6c57b8c051002 0x20060b9836d05ee)) (q (w 0x200406085ef0d05 0x288417b8f2315ee 0xdb45a1480186da 0x310e2b08cb49737) (w 0x366a36fc9630dbd 0x348c7924cb5832e 0x21942d88998997f 0x18a410882549b37))) (q (q (w 0x1fcc0088f1c9de7 0x38967128aae9df3 0x3c4e64485a71df1 0x3be2792c3f3155e) (w 0x322445f4f639912 0x3dde31f857e9eeb 0xddc3508f798d46 0x3df61fe88ec9ef7)) (q (w 0x3c923c2c7850b95 0x3db41914f2585ee 0x38c47ba4f6d864e 0x23fc1fe88e29eff) (w 0x3bdc691888a91ff 0x3e0665f88cc9def 0x1e127c1c63f1785 0x25423c2c78b0092)))) (q (q (q (w 0x18fc551894f1886 0x152c351869f071e 0x3e1609385330a92 0x16bc7c3c6590d59) (w 0x373e01f8dce9f13 0x39127c5ca3d16a9 0xab419a4e458d82 0x345c1b487de866b)) (q (w 0x18cc4f184289f1b 0xbdc7c649e385ba 0xbdc10f8dae9f1b 0xa2614482049b5f) (w 0xcf25e5c28d1795 0x2ef42404f8f882e 0x2ef63638e068903 0x3c026e5c6c51b95))) (q (q (w 0x2e745eb8ee903f2 0x345c20b83d9074a 0x2f1a5cec36d05ee 0x1d242134f018d1e) (w 0x3e4e7c58ae29f23 0x3e564ad89331345 0xe3a7cbc6971189 0x15dc34f86a30c7e)) (q (w 0x3e6e17c8f629f33 0x37de6038c891bed 0x3c04558cab117d1 0x34045dd87609f3b) (w 0x395a7cfc3831b42 0x169c1f98fa19912 0x1b3c4ba4fa3955e 0x3e966b38c1a92eb)))))) (q (q (q (q (q (w 0x1d3a60fcc1f0cbd 0x1b3c7008be597ca 0x21ec16e86291c5e 0x38947d18fa5183e) (w 0x1abc64485a70c8e 0x3e7478083f3155e 0x2cfc42c4c1f8d12 0x2c644288c1b178a)) (q (w 0x2f847c586b10b1a 0x2172712c85b0a92 0xe0c5298fa39266 0x2f1442f4a538d9e) (w 0x21042808f9310a2 0xb5c5a2885914a6 0x38941ed8c071092 0x1d444f487150f1e))) (q (q (w 0x1b3c21587490e9e 0x218c780884710c2 0x3e2c42d8be115ba 0x214431c8c1a9093) (w 0x1ac42c68b1910bf 0x294a712c86110b6 0x294e42d8f7b0a36 0x294c420850110bd)) (q (w 0x1c543c78e25180e 0x1b3c215874f0ea2 0x13fc42489f510c2 0x218c2a481271e02) (w 0x3e2c42d8be115ba 0x1342280cf9d183e 0x179c4eb85498976 0x14062808a949093)))) (q (q (q (w 0x15962b28f83176d 0xad242fc5a7117d 0x157c42442b584ee 0xb1c210455f8d76) (w 0x1aec2af81a70d6e 0x140634b85008abf 0xc0068cd50fe5 0xbdc78f48498016)) (q (w 0x294e466888910c6 0x348c65f8f251081 0x49c3478ef714a6 0xd8c1ad835f068e) (w 0x3dc2280c501188a 0x2bb46254bb780da 0x157c3564c1f884e 0x28560858a148abf))) (q (q (w 0x2fca247c48f0a61 0x149c2f14c4b8d12 0x197c2ff84e90d06 0x2c5c35b8efb1762) (w 0x3c8c5bb8ce51a26 0x37ac35686ed1022 0x149e44482f7048e 0x2a5266ac68f1115)) (q (w 0x17bc77e4a958d2e 0x307a6d5c3831b56 0x34946264c1f85ba 0x3e2c50a4c439886) (w 0x310c6f789371a4b 0x312c28081271836 0x37ac5cd8dee9bd7 0x27c42fd4b9b9896))))) (q (q (q (q (w 0x2bbc2348749045e 0x109467c899d084e 0x1a4c06881b91f16 0xbdc3768bed0dba) (w 0x1a3c5e3864306da 0x28d42bb85011736 0x37ac62589f50c22 0x6e47c58c1e9737)) (q (w 0x359c5f6892d183f 0x24b62808c4b1736 0x21dc16e8e5115dd 0x2e6c6b38bed125a) (w 0x27d417b836d0aee 0x140406881b9146a 0x24b654a8deb1896 0x152c60d89031435))) (q (q (w 0x2652481cc4b125a 0x24b64a88881183e 0x286e3678eeb0a89 0x14dc4718d25130d) (w 0x2ecc576842a95df 0x6e4476898f19ba 0x23a4692898a95db 0x2f146b3892c9737)) (q (w 0x306c4818c4b0a02 0x306c6b38c4a925b 0x221c382899e983f 0x16540dc8f8b1436) (w 0x24b460f8bc50dba 0x24b660d8c4b0a02 0x1a5c3c78b191175 0x3074367842b0ea2)))) (q (q (q (w 0x3e142b28f970b2a 0x1094093851b125a 0x312c28081b91f16 0x3545d345659206) (w 0x1d243a689e90e0e 0x21fc36781c50856 0x34944b1892f1316 0x24dc2ca81b91f16)) (q (w 0x312c2808aef1ace 0x240c2b285371836 0x230c5d988b081ab 0x10ac3a686970e0e) (w 0x3547cb8c1d0d9e 0x3440dc8f8b0aca 0x2a5206ac9030a02 0x32dc4fa41c5925a))) (q (q (w 0x13fc0938c1b146a 0x240c0e280d51896 0x37ca06ac4ff152e 0x32fc60d89f50d26) (w 0x312c06a835f188a 0x716632842881ab 0x14061b1835b1f01 0x2d522b2c5f50cd9)) (q (w 0x2eac58640d581aa 0x198430c49038216 0x154110802a925b 0x13e627c852a80ab) (w 0x288a497c9331341 0x1a4c7cf49378216 0x3541d68bf31efe 0x309c2df4a1b9e02))))))) (q (q (q (q (q (q (w 0x359c17c8b430bde 0x1dba511c3831b42 0x211446588c70d9e 0x3c2c586c8c51176) (w 0x1ac464484ff1446 0x288e7c180d5075a 0x288c0318fa51d35 0xeb46464a2381aa)) (q (w 0x31747838b0c9757 0x2c3606a8bab051a 0x211446185331429 0x18fc4f9869f1162) (w 0x28567c58b6b161a 0xe0c4f98f0f1ef1 0x28540318e9b0766 0x13fc0938a1b1446))) (q (q (w 0x1a5c7808bf301aa 0x1ac42d38f9a942b 0x22fc78080d5075a 0x3c0435885a71912) (w 0x1d8250dc0d5075a 0xbec17e80090c52 0x19847ba8f630ce6 0x10bc3a787150d6e)) (q (w 0x70c61786cf05ba 0x18c1d88e0b1c5e 0x322450a8f8b1436 0x2acc0b986af0c8e) (w 0x3541d686b10b4e 0x306a50dc6971e02 0x2b7c0584a239886 0xa6414a84ed16b6)))) (q (q (q (w 0x80c56582870536 0x162461383a91092 0x146c51181e90b7e 0xbe435786b11912) (w 0x37ba14ac4170832 0x2ac4733854b1a4a 0x1aec14a84171d82 0x3c0450a8bf31436)) (q (w 0x109427f80d5075a 0x17fc321429b824e 0x161c34f86b71d86 0xa5414d85bf0afe) (w 0x285427f8425024e 0x1aec50d86b11912 0x3541d68f0117e6 0xa6e5e28c1a852b))) (q (q (w 0x1ac4644859f1df1 0x2bbc42d454b85f2 0x211c48188589093 0x349443f49039436) (w 0x373c09a4ab190da 0x1d344ec87070a06 0x35d421784d70e96 0x2e6c3678ab105ba)) (q (w 0x181c06288491206 0xa643368b5b0c72 0xea43308203050e 0x161c2c486b71d86) (w 0x152c5f085bf0a6e 0x106420b82950536 0x3e2c27f82f90d76 0x1ac42c68c89142a))))) (q (q (q (q (w 0xeb45f986af0c8e 0x80e50d8f0101aa 0x2f7c2fa84070d41 0x105c465866d071e) (w 0x231435d86b70832 0x49c101886b1bf2 0x2fcc50a8f8b084a 0x10ba101cf0101aa)) (q (w 0x1b3c16e862917ca 0x216c430885d17c2 0xec41d98df71082 0x28547c580631d36) (w 0x3541d686af0c8e 0x80a14aca1b1e02 0x80e34482950d2e 0xa560c980a30321))) (q (q (w 0x2aba14dc1f91a0d 0xf0442243a98b4e 0x3a4c4474407878e 0x10741a24407880e) (w 0x1dc04c45038486 0x2f2c1cb45379406 0x32bc5294397882e 0x18c1da83b11dee)) (q (w 0x349a1cbc347072e 0x311428083970766 0xd3c1af835b06c6 0x2d5406a81270406) (w 0x3cc070875e81ab 0xe5e76888cc8407 0x263414b85570a55 0x152e4c081010216)))) (q (q (q (w 0x39cc147816314c9 0xf6417c8f4d040e 0x10c43a58725072e 0x26044d782d70ca6) (w 0x35445589b50792 0x2cb44bf46079112 0x21261ec82f90706 0x232c481c6911361)) (q (w 0x181c44380d51092 0x3cd45968e969093 0xf6417c83831776 0x35454f88c093b3) (w 0x285667a88ce9407 0xb5c77f8d470ce5 0x1a5459f89889437 0x286c33086b907f6))) (q (q (w 0x1d3c4f48715142a 0x294e16b84310e92 0x42c532ca3d1495 0x2a8c5058a531142) (w 0x2a74637856d0c22 0x2392529ca031ad6 0x2ac64588a9f8d2a 0x2ace06a89d914a6)) (q (w 0x2acc56fcd731115 0x292a303c6071092 0x23ac4cb83fd0a96 0x23e44ca484981aa) (w 0x2d144bb4ab392fe 0x237c4bc8cfd1686 0x264a577c0d5084a 0x2cb64cc8b0d8d1a)))))) (q (q (q (q (q (w 0x2acc5778b9b91f2 0x3b4c03180d50706 0x1d24372887e9757 0xff42d6842b1982) (w 0x21f4436888101ee 0x3b4c42480d51756 0x26225d5c60700c6 0x2f2e4618bc58d2a)) (q (w 0x10ac3a489e9167e 0x1a344724bdf87fa 0x2f7c60ec8ed17cb 0x15b46378aa31416) (w 0x280e6b58ed31406 0x21f4440838f11f1 0x3b4c4248bab1406 0x1094093860700c6))) (q (q (w 0x39144da460781aa 0x2662501c6071093 0x27646c04bab9c0e 0x280c3038ab501aa) (w 0x2acc47c8aee97bf 0x2eac6c080d50706 0x2f7c0318ed3156a 0x3d82303c6071406)) (q (w 0x29244dd4a0387b2 0x280c46689af147a 0x152c0d789810b5a 0x181c4cb88ab01aa) (w 0x26f24ddc8eb1112 0xff419889e90e92 0x265c2a589bb00c6 0x26d472280d511d6)))) (q (q (q (w 0x26ee06a897e8a97 0x33dc1c188f91b31 0x23e41c18d7e937b 0x3544de89831407) (w 0x2ad634688a4937b 0x33da4dec9bd1659 0x2202577c8f90706 0x152c4de887d1956)) (q (w 0x152e06a8607035e 0x26d4303c68d1341 0xe9414d86f8937b 0x27641ec82f910fa) (w 0xa6e1fd83fd00c6 0x1aac2c6868d1bd1 0x3dc59f865513b3 0x1d2c4f489fd1b2e))) (q (q (w 0x1b1c1e4842b0e92 0x2cb606a829b0386 0x3b545a2858d1bbd 0x26c44ad82d70aa2) (w 0xe0c0318ed30d4e 0x260c4458ced01ee 0x35414d81c3165a 0x2ad655a88ac8537)) (q (w 0x1b94461429b8536 0x2cb634689888dcb 0x152c4de829b1b01 0x152e348888e8537) (w 0x268214dc29b1839 0x2f7e4668bab8d2a 0x5cc3548de7155e 0x21f260fc29b01aa))))) (q (q (q (q (w 0x310e55785b91eae 0x312e460869512f5 0x191c33b4cab81aa 0x307c6218caa8cef) (w 0x283a655c0d50536 0x42c59f854108d2 0x3d7445d88c31192 0x49c2b68f990306)) (q (w 0x13cc7c18c58941f 0xb5c4654caf8ab6 0x70c65788c3168a 0x10944358a0f118a) (w 0x35462185b907fa 0x26742a08cac996f 0x15b47cc8f5d12a6 0x1cfc39586951326))) (q (q (w 0x49c5e2810b167e 0x1cae2dc8caf084a 0xb5c656c695133d 0x1cac0e18bcb168a) (w 0x1cae1fe85b9195e 0x1cac657c6951105 0x32ac55d8063196e 0x35414d8c1f1886)) (q (w 0xf0452188c08e57 0x1cac5584cab875a 0xa6c60f8c431956 0x1b3c526472b81aa) (w 0x32de34a88a49957 0x310c3958cbf911e 0xa6e06a829b183e 0x19ea395c3f31cc1)))) (q (q (q (w 0x2f7a60fc4dd0c3a 0x26f406a89810e56 0x260a395c29b1112 0x33e606a8ced9b32) (w 0xb5c701861d18cd 0x22ec46588c909ba 0x256c60f89aa9a0f 0x380c3a787150d22)) (q (w 0x240e683890305ae 0x1cac67c83771735 0x34cc4d849ab8536 0x30ac0cc89749737) (w 0x1b741cd85970b1e 0x1aac13e82770d1a 0x2e6c16b8f9514b6 0x1d3c3a089fd0e2a))) (q (q (w 0x10ac04d87490e96 0x81c40083fb16ee 0x18c76983250a66 0x3e3407b8d1f1ce2) (w 0x1a9c1958f4105ee 0x33e44d58cdd0386 0x666395829b06ee 0x1b767018c651265)) (q (w 0x200645d88cb118e 0x66454e8c991205 0xddc35389ab19ba 0x66614d872b19f2) (w 0x19544d886511345 0x1a4443541998332 0x6660cc8ade9207 0x2ad24bac3771295)))))))))) (q (q (q (q (q (q (w 0x13144cf41998332 0x19ec26e8d769357 0x380c683874f0e2a 0x26ac16b8d790d9e) (w 0x16e447c86ad0c8e 0x18fc3088c99152e 0x1b3c3cf49ab8d42 0x1ab445188a10c8e)) (q (w 0x22642dc88f91296 0x26ac44f88a9114e 0x326435086110c7e 0x2dac55580d506ee) (w 0x26ae657886a8f3f 0x1cac0cc8c430f3e 0x261a0ccc0d50536 0x2f4214dc9790ab6))) (q (q (w 0x262c465810b019e 0x255c63189a70706 0x2a8c31d8ab312fe 0x2652395c8e90c7e) (w 0x1a44465479f98de 0x2aae34a885c953b 0x216c47c8383108a 0x23e45864ab390ae)) (q (w 0x1b1452983831b32 0x35a44584a538372 0x238c47c838311ca 0x1b1452988df1122) (w 0x280c4cc4a5381aa 0x3545598a531306 0x1a9c7d188509407 0x21143a783830e2a)))) (q (q (q (w 0x210c34883c91c06 0x1b3c06a885710ca 0x380c4ff8d5094a7 0x193445249ff8ca6) (w 0xe0c35388991a2a 0x166c4ff80d5113e 0x166c4ff854b0796 0x42c199454b8796)) (q (w 0x1a9c7ca4b6b931e 0x3544c186cf0706 0xf1c701874f0e2a 0x233c6b489a2983f) (w 0x294c2a588ad183e 0x26f45cd8a030d9e 0x36b44c6454b8332 0x23ac21280630abe))) (q (q (w 0x157e06a89810b56 0x1ac42af83db17bd 0xb5c06a89810b56 0xcb45db817c8abf) (w 0x13cc080848e865b 0x1442018330891f 0x4bc2e9817d00da 0x4b60dc83c7025a)) (q (w 0x1bf20becc7f0661 0x1d5411d827b0cca 0x10043c0877f0dae 0x1e1402181030b96) (w 0xb5c09a812f17fa 0x40e36785510f16 0x17ec56a85910659 0x119c4d4861309b6))))) (q (q (q (q (w 0x4040838a2b14f6 0x6e449e896b101e 0x1d244f889e905ae 0x1944279874b0e1e) (w 0x1b3c49989590ab2 0xf1c701874f0e2a 0x4b2083c0d51302 0x184c33d89c315aa)) (q (w 0x1d244f889e905ae 0x1d34383874b0e1e 0x1c5436789330ca2 0x4b61e38e030e9e) (w 0x5f2083c96b020e 0x11442f9820b11fa 0x31406680c70a2a 0x184c4e18ad5020e))) (q (q (w 0x25642ac8ddd1352 0x13cc4d086511266 0x260449e896b101e 0x27c44f486cf01aa) (w 0x1c543a587950e92 0x265c1e38e030e9e 0xcd2083c8eb0abe 0x1ac1d2805107f6)) (q (w 0x24cc52d829104ea 0xc9c10389a10ca2 0x33403183db05f2 0x2d140868b59018a) (w 0x2634085853d1766 0x6e4475896b020e 0x8b44f486cf05ae 0x1c1c3a587250e92)))) (q (q (q (w 0x380c3a787150e9a 0x1461e3855f132e 0x2c644e085910205 0x1d3c36781b90aa2) (w 0x1c1c5d987510f1e 0x1ae1e38e030e9a 0x2334081cd691341 0x157c4cb86cf00a2)) (q (w 0x6644558863135e 0x1c4c16240518a96 0x28f42348b3f0e7a 0x18fc2ad89571316) (w 0x1a8c4bf89a70c22 0x23a41c18d6713e6 0x2a8c631410781aa 0x5f62ad869f021b))) (q (q (w 0x28f449b423b9376 0x33c162c53304f7 0x354395879e865b 0x9ea19ac9bb0372) (w 0x3cec2afc0cf0372 0x173431f88cb1316 0x232c2af898a8b97 0xcd42e5869f0a66)) (q (w 0x218408388e90476 0x2d1211dc0510332 0x1a8a19ac0631252 0x29922e5c3831eb6) (w 0x42c19a85cb080e 0x70c367817d10b2 0x210c4238ab305ae 0x1440cc80d510ae)))))) (q (q (q (q (w 0x1b722e9c23b0a96 0x25ec4bc86658d9e 0x3e0c4a683831686 0x2a8c62f46dd81aa) (w 0x33c0358979189a 0x237c1e386dd1182 0x257c3fe892b113e 0x49c7c1817d129a)) (q (w 0x3aa47bb406b81aa 0x1bf61c189f30d46 0x150429a8f991299 0x1bf446080cf04f6) (w 0x237c67e8977066a 0x6e406a8425024e 0x34b44c4453580d6 0xb5c19a894f0536))) (q (q (w 0x18c1fe892901aa 0x228c65588a08dfb 0x24a403183fd0dfa 0x1b3c26e8ca88dfb) (w 0x239c47182d708d2 0x1bf444888d911c2 0x172c35186a70c22 0xe0c6b389f31eb2)) (q (w 0x28f43728f908b97 0x9ec2a08d768dcb 0xb5c0dc86e5019e 0x2314067827a8dcb) (w 0x1bf60dc85330ada 0x1b9634f863f0dc9 0x19843568a3d0ced 0x137458c86b70b1a)))) (q (q (w 0x157c3a888bb0f1e 0x15c437e86cf1c06 0xb5c5e586e50a66 0x18fc44c46778372) (w 0x9ec29985410d3e 0x19dc450888f019e 0x101c558806b0372 0x6e403585350b96)) (q (w 0x152c028823b0ba6 0x184479740518332 0x166c4408c6f0ada 0x1d3c4fe87150d56) (w 0x1b143298c290e96 0x35443e888705ae 0x210443483c71112 0x35c19900a2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1260143204043472814577201588117687783630356484),(4,14631403653),(8,14631403667),(9,14631403683),(10,89070240825456),(11,89464347826477860678582277),(13,55617081717386495296446597),(17,13423386765),(19,990910679573217413),(22,3286111874179291240596150509764612),(24,26598655680018799678136327),(25,9187325324954447282220),(34,1582208708279871308746537518120969),(37,887299847174111366),(39,9740205143287027277828),(40,5172465111095521619920273870749721),(41,65289853400915678338359429),(42,59243748495756043683463301),(46,65289410679056260041703569),(49,1523770),(50,900812294115631236),(51,900812294652502148),(53,5172465111093898306441787430207513),(56,1582216129874555527191914881269764),(57,56825417187140972093513861),(68,13540261456164526620678),(75,846779546229547167),(76,95668115996806),(79,911162558709727164254541455369),(91,1950072933779144723),(93,120960977117331),(95,117658147291287),(97,7748456757111532191891),(106,5704785945),(109,9297888682611179692156),(126,626461740068109465145184551058),(129,5030354530627615167851941951938585),(131,5172630998083543352473673187917849),(134,1121524414750040233),(135,10256777044239291965458),(140,6789217063027182239784),(143,819742003801809042),(144,963857191877664914),(145,963870386419859607),(146,963870386419851410),(149,7896030721796641939608),(150,84566048272526711968581572867197353332672362862264340),(165,65289853292827638014066824),(174,4462595634781988683334969405374598),(176,990912328638914717),(180,986391685037916307),(187,871548476862227118709805391893),(188,7859182273494592667801),(190,136903627808937),(192,34564086254850300066267488124841107589),(193,9335065929424987127960),(204,631401409638605476091035713561),(205,693273020692386448246155976712),(208,126940679326662691903455254),(216,703177749821822150881258446868),(219,693275741697817797491660365832),(224,693275741697817789794676293649),(226,111528129518700475678392368),(227,783714856385847430),(244,1008911880453062808),(247,8781690634858845773990),(250,15237276342003666550819),(254,115460667646115),(255,11544125607),(257,1144013822027341973),(263,732891937394506636878170759173),(265,94569274712101),(266,732891939054749633958316810245),(275,98967590600869),(278,3383639),(282,1582191373794258791636246970105860),(292,8523359633541422145688),(294,70126220951332925597876386),(295,1148544360092328098),(296,631424682789077917966160699526),(317,631376019613556657984570073108),(324,559605119375428575655932231843),(330,8117414155484147122321),(331,1117008714118381652),(333,9187487474327342465108),(338,527425932905113608858195280020),(339,102815948365981),(340,76170185836009530773053573),(343,13208364209916567085103),(346,1022571720197425513278413840422),(349,1076457628526428294),(350,8043699249428669407289),(352,131403183644834),(353,6789226075724264423568),(354,631415007471239229775454347284),(361,732891937394493123879929782280),(370,869292046472691846),(390,279803768797938281252567457817),(406,631415007471239229775454380057),(410,3772954084804041860872332883787801),(412,968382783818195111),(444,136903694672025),(459,138555109572728),(468,139102919237789),(476,1135012671696379957),(489,9408708775136103604384),(514,119686534117683002794442758),(515,810742501396193341),(516,193137688850243785514731831302),(529,1144019321196298385),(545,316943782295268410074354491424),(547,179226167279687),(548,887298196832829572),(549,109412279795844),(550,950348591616016516),(551,1022406185653944452),(556,11953868503918762827780),(557,11953940565911115702276),(561,112163609419908),(562,70125667485961969869062276),(565,15436677319),(567,14362935495),(568,15436792007),(569,89070240825423),(571,7140254970161464499737096033476677),(573,53337869759104901490456542479332515881),(575,99139628415845147576156228),(576,17281748978009432141264988485082857480),(583,1049465171444670487),(591,75263602228335191608819848),(595,14610298737421724516418),(596,923326993851793540),(598,986377388634980484),(599,900808995714924616),(602,128452353245149422426816524),(608,959366238043398301),(610,12080513125),(616,114912656949392),(617,774708206148550700),(618,139103053308061),(621,4103511359879034376757658085426249045511487494),(623,257520847316024669460018413585),(625,12396644407632368042000),(630,123159329734856),(631,1139511872942612643),(632,574471886044213639015920894084),(636,120411020517526),(638,981896881436541108),(640,1148516865388519449),(641,9408663734191960432790),(642,1139532216323973298),(644,1017932827092992149),(646,124830999183119043946422297),(655,12618036868861905264713),(659,2843689419778732103359669136355235001292226600),(667,4787114188138110172750569282969734),(674,871543943390394555002683662368),(676,130306155282576),(687,631376019613601695081764724761),(690,16040444007),(733,1139532212296941592),(736,1135030266232471708),(738,911162558709718157058575507504),(739,871548476862200092713994657813),(748,421963096293700297373998323740817594908676),(759,15436898466),(771,16644022392),(772,623986161888943201129045958717),(773,954873080286224409),(774,70126220762173494709846185),(775,9298023787845046935576),(779,13208620914545437253702),(780,13208364209366676987945),(784,109959283810407),(789,13422764137),(810,8389500973),(818,2292162378419719047778052985954329),(819,864791187838803993),(820,1648379043718709294),(822,16040902830),(823,17047609518),(851,1121513418694000809),(857,1139531665762648237),(872,207996898847158477818741964804),(873,14352044320389790793794),(874,9408708773487305949344),(875,14647012050793696116740),(876,136903694819497),(877,15089787958356128956422),(878,338956964755960450573265971998822804856857),(879,529870376669163829950157144080),(880,3481897),(881,3547417),(883,11437274092115052650518),(884,3252489),(885,3350793),(886,1139511323186798761),(887,14351918195407746891782),(888,815240603533221912),(889,14610172612439680614406),(890,869299193029795985),(891,1860000941231734803),(892,7859159751647963676829),(893,257522661737771761182796259363),(894,347129390882536339093538333938185853444121),(895,3219733),(898,250093207523047756379608817689),(899,3449113),(901,3514649),(902,794786824365816650125386391572),(903,3416349),(904,3481929),(905,3481959),(906,3481969),(909,3449129),(910,2531625),(912,3547433),(913,3186987),(914,3416365),(915,3481901),(916,3547437),(918,3416379),(919,14622725036875598029631430935873486856),(920,3449141),(922,15975150614599996571668),(923,1265542285307985942),(925,11843273600171770306601),(928,3383611),(929,3449161),(930,16782984223636575101623001793100513305),(931,756693807639068712),(937,3547457),(940,3252549),(943,139648849559684),(944,89070240825444),(946,959382182840967301),(947,729668911339962396),(948,792320313167227029267520135193),(949,963859390498111574),(950,2760969),(951,316946805938140662435688980505),(952,279804977834523939713377796104),(954,1139531116543770772),(955,3449175),(957,954852191243370580),(961,810737003167514676),(962,2157849512833412652930105949924568384436562015976371068934),(964,869298094323474579),(967,3514721),(968,864780198695960640),(969,9187343342102675169341),(970,3416421),(971,3449189),(974,316946806270231605805736132678),(976,819744202422255670),(979,93998705134288352645152816),(980,99517815881782),(984,1116981777828708472),(985,729666712316706840),(988,66497856833785376866992273),(990,3449209),(991,1134996176338190460),(993,3062960799375302653823828923457556),(995,1008895386771816544),(996,17281749012667219031494766579553607688),(997,37782916796574630708518941),(998,66498779121444518171295876),(1002,119860996178004),(1006,9150476873897981190217),(1011,170436516577287),(1013,2292179711696774761222180664901661),(1015,66801232054392092378579076),(1017,14631403655),(1021,111229993524735998929010736),(1023,990909029164671124),(1024,33234351045293523029801468493602070553),(1045,62870636635070970534658181),(1060,1135043454197235777),(1063,1067470223769706644),(1065,386269332112014665571836854288),(1066,119860458913820),(1071,9335047908976948912180),(1079,792319407653467450360950235161),(1082,77076917049169904617586839),(1085,119860459012136),(1099,963880281621602393),(1102,119860459044908),(1116,67705823328126532246773849),(1119,119860459110452),(1129,136904298635417),(1131,9335174003719268614292),(1134,119860459126838),(1145,56221692169610204904169533),(1146,97021019899524099196387376),(1148,136904298897592),(1151,8264979114614571147327),(1153,98967321813032),(1154,883923342897642492283918254105),(1155,1396256075975942166),(1158,732891031327367254858969456648),(1161,119860459208768),(1171,797232803100295327),(1174,13208945173718607781929),(1175,7464540791093354219834851428147245),(1176,756688304644497463),(1177,911162558709686628011282538541),(1181,89767464981835224367890480),(1183,911162558709718157057434427433),(1185,1144051206966386752),(1187,1932092624492609558),(1189,136903627808952),(1194,93997819650032720083730440),(1200,14228553849),(1204,14631403632),(1206,136354073247864),(1208,138553096503420),(1210,1121514519010926761),(1237,12080971816),(1246,16913465464),(1247,871548476862213607912668135453),(1248,871548477452536439868466921501),(1249,13208377720715449131055),(1250,12618009843414642122777),(1251,1121515067961417897),(1252,7379512873936181411912),(1253,1013405584475791494),(1254,2596309379608474481973849087016980),(1255,1860091653223014422),(1256,139104060186805),(1257,139104060448981),(1258,2150158270771006118228631549427716),(1259,864796144299327633),(1260,7707932207907959587731155861553212),(1261,77076068507949713904205980),(1262,1139530017032077461),(1263,120410953269398),(1264,1764762774112797123438590556241924),(1265,2596448044912322200130085485740073),(1266,15436898469),(1267,94569275629715),(1268,3383607),(1269,2629943),(1270,1445689569004937254),(1271,31132238197548901095252000),(1272,3383655),(1273,136904768397481),(1274,136904768413877),(1275,64684320575458385446764690),(1276,136903493353625),(1277,136903493345433),(1278,3416445),(1279,2535581004225182918266818543329305),(1280,107901352059856588154208288),(1282,118211795796118),(1283,990910679572750483),(1284,17114341559),(1285,118761685950662),(1286,124259512524978),(1287,23112771389361644275582586599722141748017414701081),(1288,13208364209916567019561),(1289,8560118009301034098824),(1290,16912908340),(1291,118761685950614),(1292,792320314938127971691268382745),(1293,911200035963551054071419379757),(1294,136903694655641),(1295,100065961246871),(1296,1121500773102297238),(1297,9408960997608574599320),(1298,792320314347832162432544219161),(1299,959370087072440467),(1300,3121521),(1301,972895731307823254),(1302,1121523864859771033),(1303,1121523864859746457),(1304,2892097),(1305,1013430876934611145),(1306,136903694672053),(1307,833265447134494760),(1308,139102986444981),(1309,7859114700806403817619),(1310,2089023),(1311,954858789118541908),(1312,833258850064728128),(1313,139102516641949),(1314,765081099126245985893602328601),(1315,977391630326628436),(1316,1445689569004937238),(1317,316932297389292600005908234262),(1318,2596363850481581705682712344657945),(1319,20771155043292078894044525664435175449),(1320,1121523864054440089),(1322,64382716314343088936083592),(1323,846777897163366547),(1324,136902687924377),(1325,153825576393761963745002200266310311772185),(1326,990912329042010260),(1327,1121506820281933977),(1328,17114341563),(1329,846777897163497635),(1331,3023205),(1332,869292046204256390),(1333,279803768023152512159233417241),(1334,1582191373794443236556237485244420),(1335,828762948092846230),(1336,812120101421584147896101642248),(1337,105015240040582),(1338,869295345141883030),(1339,136903694753973),(1340,2596448042192239105996070062522400),(1341,8523368657784919367830),(1342,14227898421),(1343,1736757),(1344,88521357598816),(1345,9334881263146218397860),(1346,70126220757662197494259848),(1347,16980222149),(1348,9408668240540568117398),(1349,16979435613),(1350,1139510223138218132),(1351,6936791021115491508372),(1352,139102919499930),(1353,56826413405900393277423750),(1354,1474645),(1355,1736884),(1356,136353669906485),(1357,16644735156),(1358,12080619632),(1359,12214255669),(1360,75263491412734719762284680),(1361,136904835653801),(1362,57430728741759516167766150),(1363,1148524020670529670),(1364,77076142272406910624071814),(1365,10469416988),(1366,139102516682909),(1367,139102986346653),(1370,16912842796),(1371,1148520721666203798),(1372,139102986395805),(1373,139102516633757),(1374,16644554872),(1375,38688024543113237846294548),(1376,9335025397028340801693),(1377,1139528917520195737),(1378,1139532216055283766),(1379,74225692909633),(1380,5030493195932348730587519055364216),(1381,1148522920890466438),(1382,1135009365041324077),(1383,136902688022697),(1384,855787295844180131),(1385,911162558709718157058575302673),(1386,111225344855152483302383633),(1387,69822587350213885338714246),(1388,124259244089522),(1389,732891636823294734149783724068),(1390,10469974044),(1391,16912810024),(1392,1144031956787470359),(1393,11437445230550160171049),(1394,113643749955250746483474457),(1395,7932928714643804045465),(1396,99136086609449551411879961),(1397,13872496532315708071977),(1398,2810185206963395002235929020310858184297488404),(1399,1121520016568950909),(1400,119859250946199),(1401,11437247068867953811497),(1402,792320313167227029267520266281),(1403,855785096552456355),(1404,455615133428830169469295992983),(1405,66498484090646673965162644),(1406,255046175868089589565036535849),(1407,136904298651801),(1408,693275741144415474181533311001),(1409,693272114366956623696335413268),(1410,136903627571353),(1411,7932955736791659724953),(1412,102762421346446116274118676),(1413,9187343339902711832601),(1414,15033409632),(1415,7969961829224420925593),(1416,17281748935912820717339926705188552712),(1417,2292130184724847454198364400459796),(1418,12885598272),(1419,968375087236694163),(1420,871543943390394556651951104032),(1421,2150175607069896720337866078683142),(1422,9150431803264070909976),(1423,136903426318521),(1424,21269757464107774800830190233114116104),(1425,136904768495797),(1426,2454429082889721525773491677560861),(1427,8523251547150365376681),(1428,2454451367926048846944040179204121),(1429,136904701575369),(1430,14362320982),(1431,7859159753297432559769),(1432,76472417272896590869577881),(1433,136903493230745),(1434,136903493427353),(1435,2048741265551575773503484044935176),(1436,871548477452536442067221741593),(1437,871548476862218111511825719321),(1438,13208332683068834390054),(1439,11437373172956122243097),(1440,7896035226495780937880),(1441,136904298913976),(1442,215421214094099937019488895001),(1443,7121271974300132548756),(1444,17047683173),(1445,65289853454974268908798100),(1446,2080889),(1447,17114259615),(1448,990910129817329812),(1449,17047388281),(1450,2080853),(1451,2080893),(1453,842272647731773588),(1454,7121289988698977632404),(1455,93997229354213564211183624),(1456,1785067465428599140553771607834632),(1457,869290396399935622),(1458,9187325324954447413396),(1459,70125113957525223174881425),(1460,93699720981945933902577719),(1461,767598994579336432766962417689),(1462,837765198806908986),(1463,8523251546599669833878),(1464,62870636635070971071570060),(1465,140200685731974),(1466,65289927187904618030112904),(1467,1148522920622030982),(1468,92362533871653),(1469,7121289989798489202822),(1470,1540314091997560919),(1471,995415928669397190),(1472,118761685459091),(1473,869298093987987519),(1474,56825896815999337094086801),(1475,8154447273364238590130),(1476,17114316911),(1477,911200944945379585826962931760),(1478,12953542768),(1479,9408708773487305867414),(1480,7121271975399778336903),(1481,106115691372688),(1482,972895730301067417),(1483,12751929368),(1484,64079857652130375701569671),(1486,9408960976715706179741),(1487,71636418769958504596865160),(1488,8121032745),(1489,6789181034780523896965),(1490,465521676315952699018382164108),(1491,6287740115727710018373574700695556),(1492,815240603533221972),(1493,16643981365),(1494,12752158772),(1495,9298280537558256238664),(1496,574462213456943489783199744164),(1497,693275741660924309344107044884),(1498,255046175757382102974789427241),(1500,869298635421351964),(1501,846777897163399315),(1502,123153960378433),(1503,846777897163530403),(1504,1134975280180764713),(1505,136904768676041),(1506,14362001461),(1507,16912449621),(1508,14228103268),(1510,2695465),(1511,136904768495799),(1512,255041944922841808748360679444),(1513,742796666782169733297973993489),(1514,732894658104826098746225098777),(1515,1121499673590669476),(1516,55009925272152608008904729),(1517,3023201),(1518,136902687924281),(1519,16644472952),(1520,1008892082800304153),(1521,2089071),(1522,12214837302),(1523,64684320575458385446764693),(1524,10469679132),(1525,16980344941),(1526,917589),(1527,224496517633718386492145986908729745885438107503951876),(1528,105564995911839),(1529,16643981397),(1530,16644735096),(1531,136352395354232),(1532,1121496924676415511),(1533,9298280510066505785403),(1535,119687825596956837415600194),(1536,6936804533563640979589),(1537,12987084341976047935520),(1538,801729803912790148),(1539,1139514621720625180),(1540,13577380161131920351280),(1541,614076294861681134167680811156),(1542,869298094457921684),(1543,1139514621720789020),(1544,792320314347832162433282539549),(1545,2892057),(1546,77078208348275562740187270),(1547,869298094457921700),(1548,864785694038827049),(1549,2089190),(1550,16912924726),(1552,9408708773487305965718),(1553,11437247068867953680409),(1554,138552693194873),(1555,124259512541362),(1557,32040223973968166032490512),(1558,13577380161132188991567),(1559,1139541012483276844),(1560,534847829968333896031388483717),(1561,75262569062026832405233688),(1562,71946574860353840919886549875855400968),(1563,58035228558553680548700205),(1564,855785096552529959),(1565,89464606297072073175277604),(1566,309519165813032273039031902240),(1567,124259512262803),(1568,1121496924677243028),(1570,100059920670745),(1571,7121204404911619604625),(1572,31133049917339089525587993),(1573,14228553812),(1575,7121294495048188510236),(1576,139104060399829),(1577,21269432945554720837013209443140288520),(1578,824258248752439446),(1579,1013430327178862752),(1580,9335043411976606335176),(1581,819743653069250706),(1582,1121499123700572329),(1584,136903694753975),(1585,136903627808966),(1586,3023169),(1587,97021019899522999416127536),(1588,18777536198219978401174215792364224537),(1589,66499000599488434212601996),(1590,1135009372758876221),(1592,139103322153148),(1593,9335047916675745087540),(1594,990910679572963476),(1595,16783288479585856710620094892066676758),(1596,17114644673),(1597,1860126840816721990),(1598,128106527785063),(1600,1121514519011147974),(1601,111528129518699375898263584),(1602,89464679944441726964629529),(1603,139102986535093),(1604,16980222140),(1605,139104127254700),(1606,16980082860),(1607,136904701550793),(1608,139102919499964),(1609,911162558709727164258098479149),(1610,911162558709727160407928733737),(1611,316946806270213590855927250992),(1612,136904701313193),(1613,1139531116745236628),(1614,990910679707459780),(1615,272378244514519280773090558020),(1616,119861130395734),(1617,812122821726039217393512292360),(1618,65289410742128095838478472),(1619,136904701305001),(1622,917557),(1624,99517815881786),(1625,17114062999),(1626,84628054283738580041015316),(1627,11543158828),(1628,106690950460167170545598472),(1629,9187316311155169304637),(1630,1148524019731210374),(1631,12081004588),(1632,1121517267924459668),(1633,1121514519010910377),(1634,1121523864994226360),(1635,7969822189595405746312),(1636,65288746528717261757423752),(1637,140203706032303),(1638,968391031162069145),(1639,58337423101966889293914246),(1640,139103053717600),(1641,7969952822025300189332),(1642,138549740085288),(1643,9297974255401676275756),(1644,1144016570403495997),(1645,693275741144415467583859531796),(1646,138547122937921),(1647,109413689352324),(1648,864783497632882741),(1649,7969822190145161576581),(1650,8523220020303370723478),(1651,84628386370172851560062996),(1652,13208377724013984391206),(1653,58035080899032148666163225),(1654,16913170516),(1655,17047437516),(1656,1144019870682652697),(1657,66498890031626628634001542),(1658,12080619572),(1659,1474685),(1660,138552692711449),(1661,959372835784401053),(1663,77077839386373590229467290),(1664,9187325324954447356037),(1665,465520164125417278084743528476),(1666,1121499123700441241),(1668,1144013822497169554),(1669,990909029164441747),(1670,70124486732196270763475077),(1671,8560118007651766509701),(1672,1139527816331051062),(1673,9408668240540568248489),(1674,309519165960682791220285775897),(1675,101167352135815),(1676,7969952822025300115588),(1677,8539518425368019362344575426658329),(1678,7785341243557791547526),(1679,64383085249239957564981382),(1680,815240602995949596),(1681,140204444033081),(1684,104465954168967),(1685,17114644654),(1687,139104060088493),(1688,77076142290422958602297478),(1689,1024112),(1690,828762948696850591),(1691,864791194214916153),(1692,66497819940297229112336524),(1693,871548476862218111511356252177),(1694,819754099502686233),(1695,1116993324915392632),(1696,118761685827763),(1697,1139540461855711389),(1698,1062191243502485005502205468704),(1700,1860035030454681622),(1701,15237474524030059487254),(1702,21269432945554720837013209443140288532),(1703,812122821726079750339444654148),(1705,17047126117),(1706,9187293798107452743828),(1707,4381530368342877960579801465110664),(1708,6789217068525546537093),(1709,815249400431583365),(1710,732894659211671279963491057700),(1711,8302007727800557240468),(1712,9187343339895195615257),(1713,9408708775686597656746),(1714,846779546632364180),(1715,136904701288617),(1716,316946805937996529653548032025),(1718,13422633001),(1719,15436415081),(1720,76473302829213116002795564),(1721,11275313192),(1724,15033860192),(1725,138549740216360),(1726,16912449589),(1727,16912908412),(1729,810740296265924657),(1730,116560312967220),(1731,138555109081197),(1732,12080586852),(1733,1474681),(1734,16912908409),(1735,138555109572732),(1736,1736825),(1737,9187446923244502040729),(1738,96720005997258559044649008),(1739,14228103252),(1740,1736829),(1741,9298154421375527026716),(1742,14228103280),(1743,14227996773),(1744,1121499673456353443),(1745,1135012122008674428),(1746,138550545711205),(1747,9187347846801680384164),(1748,90673421260580225223573545),(1749,76473745605104733437370502),(1750,26296534919090384597655577),(1751,846777347407716521),(1752,968389381894627481),(1753,93695551328666912121233430),(1754,123709488275654),(1755,76471458001670710783844486),(1756,792320314347832160783813763101),(1757,846777347407552660),(1758,93089501971846010809688084),(1759,6789226075724599992467),(1760,824258248618221716),(1761,21269940117222110271084279698156814368),(1762,7822266263499940503636),(1763,65289853472984818926297241),(1764,9187469457736521162900),(1765,792319408243763261820174270505),(1766,11437526309087750840345),(1768,139102516519069),(1769,812122821726079750340384202820),(1770,139104060137645),(1771,792320315233275876871829381168),(1772,139102986395829),(1773,1121523865061089449),(1775,76171514105143635567362132),(1776,139103053717532),(1777,1135028616427438108),(1778,1135028610454421532),(1782,1736816),(1784,1121524415822626856),(1785,1121524415822856232),(1786,1139547059999383672),(1789,9335065929974743187656),(1790,1139532216055365696),(1791,96723473701414890734223392),(1792,792315780876008606474164371481),(1793,792315780876008606474164346905),(1794,140200686100665),(1796,64684541958910216705867927),(1798,1139527265568399444),(1799,9335047913369357680668),(1800,15033172053),(1801,17047388261),(1802,2080980),(1803,1144051210186719272),(1804,11543420972),(1805,1139547059462307960),(1806,8117540287063193264261),(1807,124258908332215),(1808,119860459274312),(1809,8117540287063193190533),(1811,139654957015228),(1812,981896882174345348),(1813,8117549295912521187529),(1814,13872528070708245757993),(1815,123159933714528),(1816,139102919295133),(1817,9334908288042517373082),(1818,121510330343571),(1819,57430765657765662059315344),(1820,121510330073116),(1821,109959283875945),(1822,1148520721598955670),(1823,7969817698090406273160),(1824,9335169524311380041848),(1825,864793393506000949),(1827,106692426240240859199438880),(1828,905319193217540233),(1829,9408663734191557648528),(1830,77077544414125838975705254),(1831,5030493192607359946244923663122552),(1832,140203370799271),(1833,139104060350560),(1834,9335034389382376636596),(1835,14631403620),(1836,14228070484),(1837,119860458881048),(1838,869290396399902854),(1839,574474000815766656490729963654),(1840,74961259975859756508455032),(1841,69822587350213336656715910),(1842,9408668240540568117401),(1844,9335047916675744858136),(1845,7859128224800230776966),(1846,995412627718119476),(1847,118761685704851),(1848,4381527900321481439729077982666900),(1849,9150400305012298367096),(1850,9371761236095836373138),(1851,8006711184589094887577),(1852,729669461565677652),(1853,17047715925),(1854,139654688612505),(1855,9150400301163202388088),(1856,495233748711197223085636001940),(1857,9297969753445880012840),(1858,2064505),(1859,402938189067800922036604726386664038072329),(1860,4056954869442607325415189937070228),(1861,96718788228416319479160864),(1862,792320315233275876870889742368),(1863,8117526774612627718277),(1864,96718788228421267818389545),(1866,8006850782430895980628),(1868,55617340003333672759754888),(1869,810733699196231739),(1870,55616971036922052972101768),(1871,2081016),(1872,7969961814379738636420),(1873,1139532212229275676),(1874,65288783485265699161686164),(1875,65289927187904619238072468),(1877,93089686439286747905204244),(1878,851283146057941036),(1879,1139514622123343916),(1880,9150544416351278243960),(1881,7969822186296669536391),(1882,4320650957624447180485462869581960),(1883,139101979648157),(1884,37222765357876624705280241754222755976),(1885,554653963902589310454398484576),(1886,7969952807180618244249),(1887,7969952822025300254868),(1889,124258908332213),(1890,1139513522411446420),(1891,70125667485961969869299848),(1892,13208413752811002978345),(1893,1139514620110077996),(1894,1121523314298626201),(1895,65893393987040003075834002),(1897,1135009372222005309),(1899,9150431836807028220024),(1900,828761848245592211),(1901,89464680079549716725309476),(1902,139102516584605),(1903,16711614553),(1904,1121495823286083625),(1905,1121520015763759273),(1906,136903627710648),(1907,9335119974268373672000),(1908,1121499673590669460),(1910,846777347407683732),(1911,9187320805957025824796),(1912,732897075956465328004574511129),(1913,732894659137843766874228465702),(1914,1116976274834137129),(1916,14631403698),(1917,9150400302811999830056),(1919,911162558709727164258098618413),(1920,2064469),(1921,66498963701488990584733843),(1922,842272647731642501),(1924,15906471981),(1926,9335119974267702583350),(1928,1121498023382646808),(1929,1139532214377529501),(1930,61151303012679763385051158056427454480),(1931,732897077432204853901338656776),(1932,21269940085029926593766806030534443037),(1933,21269940085029926593766806030467334173),(1934,981896880899375238),(1936,15436898475),(1937,8523251546600475345065),(1939,9297983254902872915992),(1940,1121520016569065653),(1941,7859128216003466666008),(1942,9335025395926883016861),(1944,8117540287063193231493),(1945,6899897530218219479124),(1946,6936804533563037032532),(1947,6789217065776767541332),(1948,13208620914545437368393),(1949,1008923977697665049),(1950,959366237305086064),(1951,75262310771581003788091436),(1953,66498890031626627358892166),(1954,21269757553240968934262071898373619720),(1955,66498779238544706290942085),(1956,124524082079557739306483744),(1957,1121496367135924249),(1959,68008866579398615341703318),(1960,9150544426797242687608),(1961,9335047913926362038324),(1962,1785000614852978234564148384178184),(1965,9335029899526711738549),(1967,1022606179010669762527881527321),(1969,139102852186290),(1970,255035295314320597772304359449),(1971,756640474814849064),(1972,69823841895464978548695174),(1973,139102516641888),(1974,5030513007506928803144281770623124),(1975,626472620031542074596320092209),(1976,51509674117993261889267651375756607492),(1977,89070643503128),(1981,75263897376242568776720536),(1982,9297978736455878959163),(1987,139102986543277),(1988,139103322087597),(1990,100617461751848),(1991,9408681751889541742758),(1996,75263934211172925856710808),(2000,139102852186212),(2002,140204444131497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2180910,get4 s2180910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2180910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c26e87fb0d6d 0x3341fd8f708477 0x123c330812d0d72 0x220c3288eff15aa) (w 0x1c5411d8df1110a 0x380c3a4874f13d2 0xb5c51188810d9e 0x156c34f88870c22)) (q (w 0x21cc43c886d024e 0x4b61e380d510fa 0x123e35885a31ec5 0x1a8a29ac3db05f2) (w 0x14d41c7886b065a 0x21fc44382d7066a 0x6e4035888b025a 0x2224436884110d2))) (q (q (w 0x1094093805110fa 0x792028c19901aa 0x14ac2f2811d015a 0x166c4cb85570bc6) (w 0x1d2c4fe86ab0b1a 0xb5c36286530862 0xf1c2128127135e 0x13cc43181b91156)) (q (w 0x1ae4da80d51302 0xda468985271a55 0x34aa08ec2f71112 0x13cc34188111ed2) (w 0x344c06a89811bea 0x2562096c2f706d2 0x1c540968559125e 0x265c3678e030e9e)))) (q (q (q (w 0x218c1e38425023a 0x3544c0806b135e 0x22ac0cc80511112 0x265c3678102823b) (w 0x26bc08e88cd0306 0x260443188ab024e 0x664028806b01aa 0x1ae405f8cfe80d7)) (q (w 0x4ac1fc8417156e 0x49c1cb8e6106d2 0x26044448051084a 0x40e035819901aa) (w 0x145c427856b08c5 0x4762d589d319e6 0x26fc4e0806d13a9 0x9f4392878f0522))) (q (q (w 0x296c3a5875104f2 0x265c3678e030a7a 0x26bc16b8651023a 0x39cc11180b31342) (w 0x39ac68f8325040e 0xda41ed812b00c6 0x203c0938e6105ee 0xf1c49e896b1022)) (q (w 0x3544c0898d0372 0x386c4ed86ba823b 0x22ac06a8981023a 0x2224035810310c6) (w 0x25fa035c0510332 0x35a2081c0d50dba 0x25e44bd88c10d9e 0xddc5a1810312fe))))) (q (q (q (q (w 0xf1c035805110fa 0x66406a8857113e 0x109c63d87488207 0x253423486bb07f6) (w 0x25fc771861105ae 0xddc0938f7b0d42 0x215c0dc889f078e 0x329c081897712fa)) (q (w 0x664035805110fa 0xdb4481410381aa 0x144081894b06ee 0x35a4441411d80d6) (w 0x60c44088870d9e 0x21a4435811d1116 0x252c1bb836d1082 0x40c0288199024e))) (q (q (w 0x193468a411d80d6 0x347c4f28682825b 0xbdc79e81839882 0x267c262880d06ee) (w 0xddc0938b41194e 0x3e347358182865b 0x21420c1c37705ee 0xcd642e885b0cca)) (q (w 0x35a438a823b12a5 0x1b3c70188010e9e 0xcd616b83351af2 0x17dc2f887350f49) (w 0x1adc330879d193e 0x1b3c23484dd019e 0x22944518899111e 0xcd442188a1114e)))) (q (q (q (w 0x18441968183080e 0x1a9c3508b411e76 0x49c1bb8ca711f2 0x1ac08180510332) (w 0x93c4fb4183823a 0x39ac6208229000a 0x3102127c2f706da 0x27dc0fb82010a12)) (q (w 0x80617b836d001e 0x8a40028e5113ed 0x8047358c41049e 0xdb417b89f5146a) (w 0x21ea100c7df024e 0xb5c6ff424f8b46 0xc3c398874d110e 0x80443580cf0426))) (q (q (w 0x210443481b9078e 0x1440cc811d0306 0x1202028c06b0206 0x39aa035c4570086) (w 0xf5c17c8b5b15a2 0x40e1fd83fd00c6 0x260470d83f117bd 0x47602889bd01aa)) (q (w 0x25ea0c1c3fd1495 0xf7470441998c9a 0x80617f8417156e 0x84e59f89eb0ed1) (w 0x3cfa196c21f1881 0xe0c79b4335851a 0xff40e18a4e872f 0x120645888c51186)))))) (q (q (q (q (q (w 0xa6c47f8f5f1e91 0x4b447244c581aa 0x142642388e911b2 0x253c15681590f09) (w 0x4d460188591316 0x308c197839b0732 0x1d04383878f167e 0x1d243a6875113d2)) (q (w 0x14241fe80310856 0x2f8465d86a3098a 0xe5c3538bbd1e76 0x5f457784810706) (w 0x3312018c0631976 0xecc576810d821a 0x40c03188651332 0x87c62e839711f2))) (q (q (w 0x205447688cf0706 0x317467b410381aa 0x40c018811d00a2 0x47467c805101aa) (w 0x14462e8a148063 0x29344c34103823a 0x2c6209ac8e311fe 0x21644c5894f02ea)) (q (w 0x1d043c78b3f0736 0x10ac3a4875113d2 0x2ef409a850907fa 0x84a09acf3b17c2) (w 0x21944c783fd0d9e 0x4d447689b11332 0xe5c30488f90d4e 0x4d606280d50706)))) (q (q (q (w 0x233c6368aef0901 0x40c031817d026a 0x33e408e80510062 0x1f2c32688c68063) (w 0x22ec465884509ba 0x317410088cf118a 0x40e79d8377024e 0x1d9c257812d0ec1)) (q (w 0x39479e87bf0f8e 0x1a9c196839701f2 0x18c5fd8a1506ee 0x1a9c4ba8b410206) (w 0x49c018837711f2 0x47467c805101aa 0x40e3488d7c8063 0xf7403d82a90055))) (q (q (w 0xc60818030826b 0x3cea0bac5a518d5 0x261c34f827b0c7e 0x216c0678be111c6) (w 0x216c37e829a8403 0x84e2b6830b01aa 0x312a018c03115bd 0x232a14dc0d51f4a)) (q (w 0x232a083c11d020e 0xc402881070dda 0x33c29e827a820f 0x41e656810684f7) (w 0xaa66448f530d61 0x2d92156c3df18ba 0x87c1f886a313ba 0x283c462432d8706))))) (q (q (q (q (w 0x27a43a487690d9e 0x22c446183fd167e 0xcb4422842502fa 0x2c6c6a243979ba2) (w 0x192416782e10f46 0x1e7464b85f70c9e 0x1b3c35b84dd0cc2 0x3cec30888c308d2)) (q (w 0x231c46488c51176 0x23e435386a11296 0x6e41cb8377194e 0x18c3f188b7108a) (w 0xa6c1968dd1055a 0x334413d8ca0855b 0x2f842d18ac51bc2 0xf7c6388c890d62))) (q (q (w 0x13d427e427b9ba2 0x15b47c48f991bf6 0x60e0858182859f 0x2f8442d88470d9e) (w 0x238c109820085c3 0x14f42af8a9e8403 0x8040318bc505c2 0x9ec721832d059e)) (q (w 0xab4093817d084a 0xc4028829b1ba2 0x264a100c107023a 0x107471b42138d2a) (w 0x404336808f012a 0x26744a98bd10d6e 0x2aac067869506ee 0x1a9c4a58be1178a)))) (q (q (q (w 0x8041bb8ca711f2 0xa6c6e88107055a 0x41e08e803100a2 0x476644824f0d61) (w 0x21f408e83f11355 0x3540288031020e 0x8061fe8dcc820f 0x19a2127c2951525)) (q (w 0x66a044c4cf0112 0xd9c19e4197832e 0x674198419b85ee 0x7dc0fd833c833b) (w 0x13dc27a817084f7 0x96c12e80b08537 0x345c5bb81f70452 0xfbc18c833f0682))) (q (q (w 0xbdc0c7819515e2 0xd040fb84a8855b 0x246a167cd171476 0xe5e49082e18d1a) (w 0x20f41eec68d106d 0x348c1cb80510857 0x1aea028c2530d32 0x29c24982710676)) (q (w 0x46c0f685810156 0x1f3451d80c300a2 0x88c10d85130a2e 0x6240e389cb1a3e) (w 0xc941f983ef02fe 0xda47768d131f1a 0x3dc67d82f704a6 0x624747822880a3))))))) (q (q (q (q (q (q (w 0x3dc191832507de 0x443f984488187 0x117c22e85170b16 0x62428985170b02) (w 0xdac1b680f702fe 0x46e17b80510186 0x22c14a81650891 0x117477c816103da)) (q (w 0x3be20b0c5170052 0x5842d284818b6e 0x30c1b580f719f6 0xbdc08d86f900a2) (w 0x46c2c08cd28237 0x30c1b6836b01ee 0x3be2061c2f700a2 0x46e056865d098e))) (q (q (w 0x46c0f681a50585 0x6240c3844d0052 0x310468b83f307de 0x33ec17b836d1dd2) (w 0x30c27a84f701ee 0x46e34689b48187 0x5862d282f70901 0x61e17b83691ab1)) (q (w 0x1ec4602836d1a2d 0xef4478448185ee 0x124e7698921112a 0x3d9a262c68d0ec1) (w 0x2bc40c744c785a2 0x14260b08aae899f 0x1424293ce851379 0x4822afc36d0a97)))) (q (q (q (w 0xd04279850700ba 0x7dc0fe841f16ee 0x3dc192800f04f6 0x8a417b855f1a2e) (w 0xa419183ef0d4e 0x3dc17b855f064a 0x10740e3405d8a96 0x3c13d81a50242)) (q (w 0x1440bf8229059e 0x118c25584b7055a 0x152c660805d0046 0xfbc1ec8d1702c2) (w 0x157c19280290646 0x5c2014c0f705ee 0x30c0c780bf1512 0x14641ec88f90aea))) (q (q (w 0x8a401084f509e6 0x13dc68f832307de 0x345c0b080290a2e 0x3dc17b855f064a) (w 0x2a2405f818e80a3 0x3d3c0c7405d8396 0x160402e829b0242 0x52202ec4f709e6)) (q (w 0x172061ce77099e 0x7401080c300a2 0x345c68f83ef0452 0x146428b84f5064a) (w 0x157c19183d90052 0x14607b82f702c2 0xfcc02885710a4d 0x58401485190646))))) (q (q (q (q (w 0x14607b82f70abe 0x4fc06180791df1 0x7dc5bb834113ee 0x13dc27a805104f6) (w 0xa428b851909e6 0xc8c1928d1707b2 0x3dc17b81610abe 0x1461fe8ae28053)) (q (w 0x21c202ec2451c99 0x1e648d88950422 0x53a061c0391d65 0x1a1440841219aae) (w 0x15d43538d18827f 0x5fe1208e9c82c3 0x32720fec2d51de5 0x15c435142458ab6))) (q (q (w 0xc7c35883968537 0xb3e255865e855b 0xab61568dfd072d 0x246a20fc6951169) (w 0x141e45a84cf8d2a 0x141a293c55b08dd 0x35441f42ad855a 0x3445d9454b930a)) (q (w 0x160653385f28abf 0x172e0de83c70861 0x39a22e9c6630bed 0x1d4c60845f18b46) (w 0x1a0c17d8cf28c93 0x17d460d464f89e6 0x194c1e786aa8cd3 0x1b761c289f88cef)))) (q (q (q (w 0x212a372cb15122a 0x199c43846f987b2 0xbec54746679616 0x1cae0858d488dfb) (w 0x157e08587370abd 0x6822eccc230bb1 0x17240aa85250eee 0x1cc610682548343)) (q (w 0x15a46c98681161d 0x26dc0be888c8e6b 0x35408389851322 0xa4425985f28e6f) (w 0x326c77c44b38cae 0x112422685108eab 0x1fcc00980090022 0x3ec0e7816a8eef))) (q (q (w 0x374462b8a910176 0x1ac432f83f107be 0x13d401384ab13a6 0x1dda0e7c5ab0ad6) (w 0x1dfe2d5856b1466 0x1dfa3c0c67d1c55 0xc0410241cf839e 0x7dc0f742058f02)) (q (w 0x1a1c452477f844e 0x1a0422e87548f0b 0x16ac0e785130a32 0x117471441cf8ad6) (w 0x2e462d45ab88be 0x3947384755826e 0x1b0c33b478b85fa 0x44c29646778b36)))))) (q (q (q (q (q (w 0x3ad40a7411389f6 0xdd408b8ccd14de 0x9ba0a7c0610aba 0x93a296c0610c7a) (w 0x41a127c30702c6 0x1ec7a3479d9a46 0x6f41e184308f3f 0x1f2e60d89ac8f47)) (q (w 0x27da3fdc57114ed 0x29a20fbc1f71296 0x2006220843b081e 0x7d2421c0f90651) (w 0x15ec32142318462 0x358a321ca1d0d42 0x194c49f485b85f2 0x21ce076832690db))) (q (q (w 0x21fe2a8804d1ea9 0xccc06980c90469 0x6de0db81c10262 0x706279855d0a25) (w 0x38ca11ace350321 0xf54358488582be 0x229e16e8e0087ab 0x1e8a464c56716e9)) (q (w 0x4f453a47a385ba 0x391c58c413d9cba 0x29d472e48e18d9e 0x232603081171192) (w 0xe45b68e3d1031 0x24c048808b0076 0xdb409f48e78fd2 0x1fa400187a91a2e)))) (q (q (q (w 0xf401c8a0491fb 0xd0434085309207 0xe4345881106e6 0x1f943f4803d0076) (w 0x1cd409f48fd91fa 0x23f43c880d50fb2 0xc00589030ef6 0x1fa401e803b001a)) (q (w 0x1a443f24735902a 0xec01c8c5511fb 0x23f2494c8150fd2 0x1fa401d89f705ee) (w 0x2c49488150e6a 0x1cd41b688fc8e6b 0x205409f88150fd2 0x1ea41b38d16827f))) (q (q (w 0x202239ac7e90006 0xdcc5c848fd8d26 0x1d7a494c03b0072 0x34001800b1412) (w 0x2b1c3c8492f8fd2 0x34001800b125e 0x24bc4948810925f 0x1b3c40649298fd2)) (q (w 0x2c494c9290f22 0x202249bc00d0006 0x3ca449fc7e50d2a 0x24bc4088937100a) (w 0xdcc5c7492f8fd2 0x2bfc7b980d50fda 0x24de01d800d0072 0x20443658a090fd9))))) (q (q (q (q (w 0x24bc3bd87e9126e 0x34001800b0ebe 0x24a43e347ed901a 0x34001800b0fda) (w 0x2c240893e8fdb 0x12063f48003001a 0x18d411d8c651c01 0x1f141fd86489253)) (q (w 0x142434d83450ece 0xe41ca88b90f52 0x4fc47387e90076 0xc00587910fda) (w 0xd1c2408699001a 0x1a2c3f246498b9a 0xe4497cc551173 0x203249bc7e90076))) (q (q (w 0x94c49b86490c66 0x3e3445c46338902 0x12043f486330c93 0x24de344877a8c67) (w 0x34001800b0c66 0x19243f446338902 0x1d9c1fd87688c93 0xe543d48509068a)) (q (w 0x1fa401d80391ee6 0x1d4c129869911ce 0x192431b869b0f8a 0x1fdc29f83470f22) (w 0x36d4401813f039e 0xc0058633100a 0x1fb4240803d001a 0x1fa401d8039125e)))) (q (q (q (w 0xc00589370902 0x22e209fc481001a 0x120409f834105ee 0x4fe3f4803b0072) (w 0x1f941b9868b1021 0x1d7c2088d290e6a 0x4fc00680030016 0x1a1c404413f8fd2)) (q (w 0x16d42d187f2839f 0x16dc2d287f2872b 0x2c35d875e8903 0x142600683fb0006) (w 0x6da319cba90ecd 0x4fc3f887f9009a 0x192634a87e4836f 0x24fa39ac62f1011))) (q (q (w 0x1da60e7881114ee 0x2044350837f0c91 0x10fa324c809039e 0x9640d78717139e) (w 0xbc410882d518ee 0x94c049808b0fc2 0x134406863506a6 0x2bea178c13f0216)) (q (w 0x3143b3848107d2 0x4cc09881af0376 0x120600680030016 0x120438189e9120d) (w 0x42c026835305e2 0x1f1c324869d027e 0x34001800b0ada 0x14cc40c81cf1022)))))))) (q (q (q (q (q (q (q (w 0x120640188090ed2 0x1204324c6930ef5 0x202400680030016 0x120463186488903) (w 0x34001800b1012 0x12060e78811007a 0x1a4c51f8c8f1a55 0x206404980910116)) (q (w 0x12043fb81cf1022 0x10dc5cc44819012 0x20544e88c891a86 0x1dec1c586bb0d1e) (w 0x34001800b166a 0x12043ec81cf1022 0x15d432444379032 0x2c00181cf1022))) (q (q (w 0x19a43af4481801a 0x1da6006800b0006 0xc00586b70ebd 0x20223f4c66d001a) (w 0x192440444818902 0x2c35685b50fdb 0x20523f8c00d0006 0x1a463f287f10d22)) (q (w 0x54406186f103d5 0x120434888d3070a 0x22c01b80390fb2 0x73c21b88110122) (w 0x1c545c540c3801a 0x314c38483fb0903 0x1b3c26e81c30266 0x34001800b0ebe)))) (q (q (q (w 0x1a462a0813f0216 0x6bc0dc86331abd 0x2054362850918a6 0x1a4440285a90d5a) (w 0x28ac401810b0a82 0x4fc1a6803d0072 0x134406863505ba 0x30c06a8a3f0fee)) (q (w 0x2c00184370f22 0x22c0498091001a 0x1f1c34888028a13 0xc005856d0ab6) (w 0x28fc0e78811001a 0x22c049809101aa 0x1a4447c88048c67 0x28ac2848803071e))) (q (q (w 0x3540268a3f0c66 0x1fdc31a80c3024e 0x244045803d0072 0xd34129832b0126) (w 0x1e4440682dd027e 0x340058003086e 0x3532061c1cf1022 0x1b3c0e186bf07f6)) (q (w 0x19b4085853d018a 0x18e440185190f8e 0x126c51584b909ca 0x28fc22e8571092e) (w 0xf401b803901aa 0x4fc04980910116 0xc005875f101a 0x126e0e78811001a))))) (q (q (q (q (w 0xdc27886390fd1 0x15ec049808b007a 0x203416e849b0fb2 0xc3c8813f069a) (w 0x73c408800d0016 0x13c4469893e89e3 0xb74061849b0fb2 0x2c21b8791069a)) (q (w 0x204409f800d0006 0x1a8a061c80d039e 0x326440844378712 0x1a34404449b839e) (w 0x126e24d8d2a89e3 0x20441c480931032 0x142606187df039e 0x3400189f30455))) (q (q (w 0xe2413882e904de 0xec01b81cf1022 0xcac7a5810685d3 0x73c3af8811027e) (w 0x18ce00680030016 0x9bc179821f152d 0xec01b8a2d04e2 0x20441c680930116)) (q (w 0x2a8475c403b839e 0x22c01b80390aea 0xbce0e788110122 0x1f6401d863b1a55) (w 0x14243c8875f0c66 0xc00580c30fbe 0x73c4088093001a 0x1426695875e8187)))) (q (q (q (w 0x20441c680930935 0x204224dc819039e 0x1e8a336c1cf166a 0x137416e86cf18ce) (w 0xd243368791101a 0x1fdc3b387e50e6a 0x146424f80eb01e2 0x4fc01b8575048a)) (q (w 0x130c32381cf1022 0x1f1c06184bb097e 0x1f7c00680030016 0x2c3ec87ed0936) (w 0x205224dc00d0006 0x1cd4348449f89e2 0x34dc31982dd009a 0x34001800b0f22))) (q (q (w 0x19b6093813f0656 0x1f944f4870b036d 0x24341bf87170e3e 0xd4c02682d505e2) (w 0x42c2a881cf1022 0x20343368809027e 0x32643f441b78fc2 0x19640db87df0712)) (q (w 0x200c406866d093e 0x22c47e8a3f048a 0x73c40880930122 0x1f1c06184bf0986) (w 0x126c00680030016 0x126431c8508836f 0xc00581b70fee 0x24c01e8037001a)))))) (q (q (q (q (q (w 0x12ec25f81cf1022 0x130c2f141b78186 0x30e0db80c30976 0x2c061856d0fd9) (w 0x73c408800d0006 0x17d423540c3836e 0xbc62fa8640836f 0x17ba235c5f508e1)) (q (w 0x17d44f244718bea 0x127e2ff87ca8937 0x1f2a261c6010f95 0x18f43e545098c72) (w 0x17fe31d87ca8bdf 0x1f2a300c6030f95 0x17b43e54247848e 0x180e33587ca8bdb))) (q (q (w 0x1f2a302c6050f95 0x92c3e5446d88da 0x18e653d87ca8497 0x1f2a31dcad70f95) (w 0x2a143e5424d849a 0x190664c87ca8c7b 0x31e2335cc8f0f95 0x329c3e5466d8bea)) (q (w 0x1bc66b387ca8d23 0x1f2a384c5f51add 0x7bc3e547d99be6 0x1f7e72f87ca83df) (w 0x1f2a3f0cb6f0f95 0x9243e5460d8c1a 0x1f9673187ca8493 0x1f2a3f4cb270f95)))) (q (q (q (w 0x33943e547f19e46 0x1fe659587ca8fef 0x36aa401cf690f95 0x14b43e548058bea) (w 0x205676687ca8a5b 0x1f2a3bfc77f0f95 0x17d4790405d80ba 0x17d62fa86428f97)) (q (w 0x28fa0e7c1cf1021 0x1fcc2f1859d0d26 0x22c26880930122 0x190e40484750186) (w 0x1da4284866b08c9 0xf401b8643095e 0xc006800b039e 0x119634a8782807b))) (q (q (w 0x2442b688fd147d 0x73c01e808b0126 0x2c00187ec807b 0x2f8c33a408b801a) (w 0x1ecc2ba814a8123 0x6bc0de81c30ece 0x1f1c0e780370072 0x34001800b007a)) (q (w 0x198451e8dc2806f 0xdc367875f0d6e 0x1cd409f834d05ba 0x1f1c26e808b0e8e) (w 0x34001800b007a 0x1dd451c80fa806f 0x2ab423187f3072a 0x22c0e780c3166a))))) (q (q (q (q (w 0xc01b879108ea 0x1efa01bc00d0016 0x2c01b8039898a 0xc00a8003001a) (w 0x1d8201bc00d0016 0xe143c180938d2a 0xf40458b3505e6 0x2c001800d039e)) (q (w 0x52e1fe84428187 0x1ecc1a989ed1449 0x4fc33582390186 0x1f1c367874705ba) (w 0x22c0e78015007a 0x340018037095e 0xc3af8a3d0016 0x1192179c00b001a))) (q (q (w 0x1d8417987910ff6 0xc0058037095e 0xde04581cf001a 0x1e4401d86330f65) (w 0x73c2ff82e90077 0x94c00680030016 0x2c01d42f3806e 0xdc129800d0006)) (q (w 0xb201dc03705d2 0x6ec5d981a1018e 0x18c65187670086 0x102c381875d155a) (w 0x8f439587bf07f6 0x13c435d84df047e 0x1dac0858c4908d2 0x1d7c691808b1206)))) (q (q (q (w 0x13741798611027e 0x18fc2578551101a 0x18cc3c8803d0f8e 0xdc12980c30f66) (w 0x73c006800b0006 0x1a1c3b040038076 0x33c71c87cc8017 0x1e0a006c003018a)) (q (w 0x1cbc269402d8d16 0x1f1c6e8804d0386 0x14cc2b680fb095e 0x343bb87cd0ae2) (w 0x33ac06a81070ef6 0xc241d68a090f22 0xb43d886830d62 0x113c25484ad0f06))) (q (q (w 0xc09386a9089a 0x3c7418a86b0806f 0x1e4406a877b0f9a 0x12a425680371472) (w 0x1ea434140378006 0x1134227834f19d6 0x5201dc003084a 0x37843b58dad05ba)) (q (w 0x32c43d480371902 0x3543bd844b1d86 0x113426287bf0d06 0x1a643af8107089e) (w 0xb1201ec0030076 0x23e4351876b17c2 0x13f41c78c811576 0x12a4256844b0656))))))) (q (q (q (q (q (q (w 0x94c0938425089a 0xec34c875f020e 0x1efc01e8783001a 0xc26280d50ef6) (w 0x13459b87608117 0x14542998571095e 0x33442dc81c301f6 0x1e8470f88f3006e)) (q (w 0xf43c1800d0116 0x112434c875f020e 0x1efc093844d089e 0xec06a877b098a) (w 0x2c4b6400d8006 0xc25484ad001a 0x362b885148017 0x53201bc19912fd))) (q (q (w 0xf346de403b8aea 0x22e34e824c807b 0x2a4a04cc0030131 0xc15d40c38006) (w 0x6660018aa4827f 0x2b2a0e7c003154d 0xc5bb42bb8006 0xba60018a72858b)) (q (w 0x1fba179c0030951 0xc22643098006 0xe5600184ac862b 0x1122221c003089d) (w 0xc17244498006 0x11360018c0485cb 0x3052227c0030c75 0xc55444658006)))) (q (q (q (w 0x12b60018b628953 0x942262c0031979 0xc5bd42518006 0x13c60018b7289a7) (w 0x333a27ec0031a39 0xc69846338006 0x190e0018a688c77 0x1f7a381c0031cd5)) (q (w 0xc72e472b8006 0x1cd600187e48e5f 0x1f323a3c0031b6d 0xc68f47698006) (w 0x1e860018cf28eeb 0x3d0a3d4c0031005 0xc0ae47c78006 0x1f36001880482bb))) (q (q (w 0x12a29bc0030a6d 0xc0e3404b8006 0x16ae00185aa838f 0x93a327c0030c9d) (w 0xc09e424f8006 0x1f7e00188c8827b 0x369a001c0031001 0x168c4b447e585f2)) (q (w 0xdf459847ed8b6a 0xa0c1538ece8fdf 0x2ac04c4283801e 0xade21d82b7034a) (w 0x156c6628aa31455 0x200650489b28fe7 0x23a2401c04914e1 0x20e408588019002))))) (q (q (q (q (w 0x10dc3f985751316 0x7023f9c3890202 0x41c4d9480581e2 0xe241c6891d1072) (w 0x20261298699068e 0x27c4508480d9296 0x3daa40cc7171023 0x19ac4a848b987be)) (q (w 0x234e1f58f6a9193 0x1fe2473c3890c81 0x45404c48f38af6 0xdd4123852c91f3) (w 0x1fa61ba87e88a5b 0x10fa398c2d50e61 0x6dc66648fd9726 0xc04341414f829e))) (q (q (w 0x10340cc49038bda 0x1036340872f03ba 0x3aea483cb930331 0x24be10988c501da) (w 0x2ca231cc5590c71 0x1a1c4c94937878e 0x18de31b8ae4927f 0xdac6dd8bbf125d)) (q (w 0x84c462899907e2 0x21ce112887292eb 0x3daa4beccd11331 0x28e44cc498787ce) (w 0x32324cec213118a 0x26a61f389a7851a 0x279c11481f701f9 0x369c46b802506fe)))) (q (q (q (w 0x25f44ce49ab87ce 0x2676112865e92fb 0x25f44d6ce1112f1 0xca4740842092fb) (w 0x23cc277892f0e8e 0x1bc441a838512ea 0x19a435b82c701aa 0x38bc2d186bb12f2)) (q (w 0x23141f886b11912 0x24644cc899b0426 0x1d1e49f899712fa 0x26623cec2530f39) (w 0x2322497c9ad1ed6 0x238c47f89ef0e8a 0x266c3ce888106be 0x20d44cc8edd17c2))) (q (q (w 0x246410988c50dba 0x24fc4cb806312fa 0x1d145fc8c769193 0x28d4299857112a2) (w 0x24bc1ed80631192 0x8441af8edd17c2 0x1b7441a879d1102 0x1d1c45182d7135a)) (q (w 0x266410988c5132a 0x265c4be89191336 0xa0a109c993127e 0x84a3a3c5ed141a) (w 0xa4c1604213961a 0x216c21c86b903f2 0xa4e1bf87e50816 0x372a160c3850be9)))))) (q (q (q (q (q (w 0x15ec50e45f5869a 0xbec02585148fcb 0x15d419183290d02 0x20d61c28a5701e2) (w 0x1caa42dc2ff1f1d 0xc3a440c5ef00c2 0x2e4c19f430f8e3a 0x1c7617b836b188e)) (q (w 0x14a2451c2f91b8d 0xf94269446d88da 0xbdc1b4832489a7 0x23261818dbe918b) (w 0x2ada471c05b1c95 0x24661ba88ff8222 0x30e14a80c30321 0x29d20c8c1630469))) (q (q (w 0x8d6397824315f2 0x26214ac05b11f9 0x328a47ec2eb05c6 0x3e4782492f8a82) (w 0x3c00380fa927f 0x254634689b881f7 0x149e33585270d3d 0x259a4bac0d512bd)) (q (w 0x19a44b949798d92 0xb746418c0892fb 0x265634a89649327 0x84a4cbc6050679) (w 0x1a4c4b245778aee 0x266e279846c9333 0x4c008800908e5 0x84a4d6c5a308e7)))) (q (q (q (w 0x76c109456b8ad6 0x15b62b6821283b7 0x84a2b0c5610425 0x15bc10945798af2) (w 0x16ce2d982128adf 0x84a0ecc1d90425 0x16b410941d583aa 0x139627282128b5b)) (q (w 0x84a2d7c5af0425 0x16a410945b18b62 0x13ae27582128b53 0x84a274c4e90425) (w 0x155c10945638ac6 0x7860f082128aaf 0x84a2f0c5e10425 0x167c109459d8b3a))) (q (q (w 0x16862d082128b3f 0x84a0e8c1d10425 0x78c10941cb8396 0x77e0ef821283c7) (w 0x84a2f5c5eb0425 0x179410945e38bc6 0x179e2f382128bcb 0x1702109c5e90425)) (q (w 0x17340f445c18b9a 0x13b62e684ec83d3 0x16f22bfc5cd0afd 0x17342df45bd8b9a) (w 0x170e2e685c28b7f 0x7aa0f6c5cd03d9 0x17340f341eb8b9a 0x15f62e6857c83cf))))) (q (q (q (q (w 0x3cc22e6ccd11c1d 0x15c44e345e98ae6 0xe1b780029377 0x1b521b7c3710fbd) (w 0x1b3c499437186e6 0x1b561e4886e86e7 0x200a3efc35d1601 0xe1c11a48038aa2)) (q (w 0xe1e1af88a6846b 0x27fa437c34d15f9 0x82c11848a78792 0x8c61ac87a28417) (w 0x3c6a3d1c6cf1e31 0x189c23d49338d9e 0x1d161af874488f7 0x1bc243fc35d10fd))) (q (q (w 0x6cc0d047cd8f9a 0x6ce1a985d88343 0x21404186251855 0x129425184a1010e) (w 0x14540fd804a8bb3 0xdf43c484f30652 0x1b7c4af80f10fde 0x154c29d8547105e)) (q (w 0x128404380850106 0x14cc1f384a50946 0x16bc2cf847283f7 0x22f40fd84739472) (w 0x11cc45e41fb932a 0x30b44b34547932a 0x1e3438a86af0c8e 0x1334264858d0bae)))) (q (q (q (w 0xf9c0fd85470d62 0x259a0fdc995117a 0x11ca0fdc1fb0bb2 0x265445e81fb12f2) (w 0x11ce2848b2283f7 0x265445e81fb12d6 0x20bc2b8897483f7 0x142445e8a510d3e)) (q (w 0x7ec488896b132a 0x20c3438c2a83f7 0x128c2508087010a 0x30aa0fdc1fb094a) (w 0x1ac44d6895f0d26 0x21c04280831912 0x132625284a30942 0x259446d83fd0e89))) (q (q (w 0x264c367856d146a 0x259c43c863506be 0xeb44b9896b0f3a 0xf6c47b83f11136) (w 0x128c1f988530372 0x20c04380850942 0x244406a895f094a 0x265445e84c907ce)) (q (w 0x2ca22a3c1fb1292 0x151c2aa89670c62 0xfc444d83ad0372 0xfcc42983e71222) (w 0x25244ca88bd0992 0x21425084a303f6 0x151e2528083010e 0x4044b1853f0a49))))))))) (q (q (q (q (q (q (q (q (w 0x132c12387f715ce 0x22f41b582f7099a 0x2c1c36f44cb932a 0x2bd434d83fb0a7e) (w 0xdac265887906c2 0x1ef46eb88db05ee 0x1edc3d7822d0ea6 0x18c43658c090f56)) (q (w 0x128404380850106 0x265445e84a50946 0x26644af408385ae 0xeb4041896b0dba) (w 0xf9c48883f11136 0x22f426483db11ee 0x20bc0fd8949132a 0x20e4be89670a8e))) (q (q (w 0x36e2042c5790d45 0xb1c2b240879462 0x179405685e283f7 0x20c346896e8943) (w 0xa146b1408392ca 0x68c0b581e50132 0xbec07880f70636 0x144c250858b001e)) (q (w 0x13d42ce85e50f42 0xa161b2863683cb 0x262251c5090d49 0x35444a44a583a2) (w 0x135455744c9903e 0x1a3c41e44cb907a 0x1ecc34784ca899b 0x3a407080f301aa)))) (q (q (q (w 0x135626a86b08997 0x1354292c68f1241 0x384079879107de 0x135607484c90996) (w 0xb541068a450079 0x254493454786ba 0x18961f38c168bb3 0x29b2204c0830811)) (q (w 0x20c37946318106 0x129e04184a68c6f 0x1b6a352c0830ddd 0x20c36946db8106) (w 0x1b7e0418bee8da7 0x1012377c083174d 0x20c4f044058106 0x1c604180708de7))) (q (q (w 0x2752022c0830089 0x20c0d947ef8106 0x20e0418bfe8367 0x1a7a417c469128d) (w 0x178a429c6cf0ada 0x171243cccd10ada 0x15e450e489b8d9e 0x7045038120917b)) (q (w 0x16a42ce88dc8383 0x193e3d4864e91b7 0x129a46ec0f10df9 0x1d6622c84a78eb2) (w 0x1a0a47bc3e716b9 0x2f34574491185ee 0xf945dd492797aa 0x151e0678546928f))))) (q (q (q (q (w 0xdfc1c488d1111a 0xf3c68a856d0d46 0xdfc67b43cf8ca6 0xf3c4ae85710d46) (w 0x37c3af43cf9366 0x257e0fc804a9293 0x1ac2061c1670185 0xfcc42b41678b9a)) (q (w 0x25966ea898292c7 0x259e4c183e71b89 0x1f524b5c2bb0d75 0x25be1eb89831912) (w 0x23d24b9cba91709 0xb746e5864d0c52 0x36544b949758d8a 0x1edc42b875302c6))) (q (q (w 0x1b144ba86730796 0x18a416e83d7006e 0xc220b1c97b12fe 0x25bc4b286b10532) (w 0x8743bd81631306 0xfec35b8661044a 0x105c46f834d0576 0x245462e887d0d76)) (q (w 0x58e4c083d70526 0x167c36788f51449 0x25bc4b286b10c8e 0xfec35b86611306) (w 0xc841c288310d76 0x245416e82f902c6 0x317443e83d70526 0xf2c4ba42999302)))) (q (q (q (w 0x1adc33086290532 0x105c46f834d07f6 0x245462e887d0d76 0xc9c79988570526) (w 0x26041eb82f902c6 0x58e72c897b12fe 0x261214cc59f0d61 0x159435b416382c6)) (q (w 0x2596284894c8613 0x25be35b841d0ac9 0x1a841fd8347167d 0x25ce4f489850d76) (w 0xdfc59c80871229 0x2f0c350894d068e 0x21e0dd89f511be 0xd1c1bf8c111229))) (q (q (w 0x261435d86a107f6 0x21c4bb89730e92 0x2452043c9f511be 0x1dea4b9c6cf1646) (w 0xe142778a571802 0x25cc043883112f3 0x58c47d86871302 0x167c2c6897b12fe)) (q (w 0x383442b83f10d62 0x365c4c186590faa 0x260c1f88978810f 0x104c1748ba492e7) (w 0xbd4151497988ca 0x24544eb828b0f3a 0x1aec35b8979058e 0x2f5c194801f130a)))))) (q (q (q (q (q (w 0x26041f88163044a 0x126c24f401f89de 0x2a0c4c286b70d06 0x13bc00f877b05fa) (w 0x1f541f886b10b0e 0x259200fc8310cb2 0xecc16e814b18d2 0x245446f887d07fa)) (q (w 0x7c1bf836d0706 0x18444bf816311f6 0x25cc41881bb010e 0xfc4358859f1302) (w 0x19643ea8e0d10ae 0x1dea00fcd971306 0x25e4341822505fa 0x73c277849f0146))) (q (q (w 0x1adc1bf84650cda 0x1b3c4c289150d76 0x25fc0b18981003e 0xfc435885870b3e) (w 0x365c4c186590faa 0x7e4bd8687010e 0x7e00f8d2f19d9 0x21e1f18daf04a1)) (q (w 0x10445a782e50871 0xb940e7843882c7 0x372a128c1d103c6 0xed41fe834d0e76) (w 0x34bc01b89828517 0x1aea00fc01f0c8e 0x322c4e84037858a 0x1fba17ac983003e)))) (q (q (q (w 0x10222c3c15702b2 0x25c32144098566 0xdec17c84390876 0x1e746e28830812f) (w 0x10b239dc9851302 0x25ce1b9896598ca 0xf1c1fd86cf037a 0x215c35d8579129a)) (q (w 0x34143348a1d102a 0x261400f889f05ae 0x83c377497d9302 0x1d243a689e90e36) (w 0xaec21388df0136 0x6e435d83fb082e 0x227c16b892b078e 0x1bba04dc35f0c52))) (q (q (w 0xa441078259013a 0x1d344f487250e36 0x84432887490e96 0x59c4c1409d8c52) (w 0x24ac04e85f51c06 0x227c51e835f05ae 0x26c42b8b9d11be 0x1ac204ec01f12fe)) (q (w 0x2741e489831e26 0x25f4418809b10ae 0x7c44f873b10fa 0x261417c898112fe) (w 0xf6c34689828137 0x28f4216409b8136 0x258c04ec6cf037a 0x23ec1d8898505ae))))) (q (q (q (q (w 0x260c646801f113e 0xdcc3db87531b32 0x28742bc8a47129a 0x26044bf801f113e) (w 0x59e4bd8e590136 0x1a941fd815b0735 0x19843ab86b90da6 0x9f413b86d108b2)) (q (w 0x12cc2f98eff04f2 0x1c943ca8715051e 0x11ec02380410e82 0x3d143a4874b0e9e) (w 0x194436781c31c02 0x18a410883b105ae 0xff45da404186be 0x15dc51a87f911be))) (q (q (w 0x265a0adc01f113e 0xbdc4fa836d18fa 0xfec1fe86b911be 0x24ac3fe804102b6) (w 0x20c43ce887d06be 0x26c47d898502ce 0x25fc72c898105ae 0x17d64bd801f113e)) (q (w 0x6fc0dc81b500e1 0x9dc22b85f50e8a 0xa3c14884b30be6 0x321438c87250f2a) (w 0x24ac020815b129a 0xec416b86510ffa 0x227c108809b11f6 0x25ec4bf8629003e)))) (q (q (q (w 0x26043ce887d06be 0x59c4188e59130a 0x260c1f382f4803f 0x7e00f89151b32) (w 0x2bd2038c2f71cc9 0xd341fe805113d6 0x56e2b085288137 0x241c18083030ebd)) (q (w 0x374088871c82cf 0x1a1c59989b6836b 0x6fe4d28e13134a 0x298c6848203168d) (w 0x9de1f2837b128e 0x336217ace170d41 0xf3c09688af18ba 0x94c17a81bf107e))) (q (q (w 0x26941c186a30ada 0x9de13b88671366 0x289c2878d0911ed 0x9dc4dc83e71472) (w 0x242a13bc3830d46 0xdcc4578c5d0dce 0x33c4417873f0f6a 0x26cc08582771246)) (q (w 0x2644299856d134a 0x5f437886a305ea 0x6fc41f82530706 0xbd65aa898511de) (w 0x3a7a1e7cedd1371 0x210c3af42f585ea 0x289c5318d0908af 0x15861bd83e70a53))))))) (q (q (q (q (q (q (w 0x9dc2fac68f003d 0x9de4918685136e 0x1fdc369c49b0d05 0x3f460680bd0172) (w 0x6fc2b0862507ce 0x2f649182f505ee 0x134c05e82771371 0x4aa05ec2f51246)) (q (w 0x1a445a440fd9296 0x3f45a4427785ea 0x261407c80e50016 0x6fc41f80bd01aa) (w 0xcf207ec2f506d2 0xfec23489f10c2e 0x226c63489910f56 0xb5c328855b0ada))) (q (q (w 0x26cc4ae878b0c4e 0x14a41d682f70d4e 0x2d5c4dc86ed115e 0x34241b4877504ee) (w 0x261417a80fd118a 0x6fc41f80bd01aa 0x15ac23140bd9692 0x3c07287a10a2e)) (q (w 0x15b451a40fd800a 0x2f605e89a4837f 0x354a13bca270ebd 0x15c44d286a306fe) (w 0x1bfc06c42f59c2a 0x2d605a810f0e02 0x2d206cc6c30b89 0x65c61a85c70a3a)))) (q (q (q (w 0x4cc10a8ae90bba 0x1e3c512843119ce 0x1d4c37187210e86 0x189c3db87af0f6a) (w 0x154402682dd09ba 0x13d467740b586be 0x21e462c86ad0976 0x15b44dc8cd108ea)) (q (w 0x1d9c1128842821f 0x1cba0cbcbbf144e 0x313c47842e785ce 0x134c1e886f889a7) (w 0x15bc6688a0689a7 0x15860d380988a53 0x171627b845f0629 0x2622e3c1fb0d75))) (q (q (w 0xa341fb461783be 0x1b9e2d489688c4b 0x262377c4f70629 0x282a37cc1df1502) (w 0x8d414a46ff8aae 0x2a6a14ac37504d6 0x10fc09b813d0a2a 0x1cac2ff873506ea)) (q (w 0xc0c180804b0fc2 0x113c5c9868105ee 0x19ba38ec6f50e03 0x91c0f7871d0822) (w 0x1c7633f8701011e 0x5240128cdf1b61 0xdd4340871d022e 0x7ba38ec70103ba))))) (q (q (q (q (w 0x15f239dc4430cde 0x19f425c84e90a2e 0x268434289a289d3 0x1cac2ff8a9a8cfb) (w 0x7bc27484ed0ade 0x1cac2ff82471102 0x19bc0ee837502a6 0x1cec01280211056)) (q (w 0x77404787350096 0x10441a081110e02 0xdd438e8ae70fd2 0x19bc3bf4021848e) (w 0x104401082190bda 0xdd438e87e915ce 0x86380808f048e 0x88c57384110e75))) (q (q (w 0xbdc3f881b50436 0xdd4380808f0042 0x18342274021848e 0xdd4010805b04d2) (w 0x91c39a82950e6a 0xdd411a843e8043 0x18ca0f7c05b1726 0x59a0f7c1ef04c2)) (q (w 0x3bc54b416785de 0x4540a482f702ce 0x190c0e681ef06ea 0x59e321840f0d76) (w 0x10fa10cceb11301 0x59c1358235066e 0x190a0b3c37503de 0x104437a41ef9992)))) (q (q (q (w 0x26dc130c1671c96 0xdd40f7843e889f 0x8d6173823483df 0x1a1434489671535) (w 0xbbc21a819885cf 0x59e11a800302ce 0x311c17380ef1291 0x9045c9833b089e)) (q (w 0xdd40b38295087e 0x38520b3c23504c2 0x59e1308167166a 0x38541b88265179d) (w 0x8d60b38a750e5e 0x97402d8b930685 0x8d212ec16706ea 0x30844db42358aea))) (q (q (w 0x52401282351a7e 0x29d4397837504ba 0x1cbc12e815102ce 0x179211ac37514ea) (w 0xc50e80ff0316 0x11d401082f11666 0x59c01282350222 0x190c0f7833b04e2)) (q (w 0xdd40a98235022a 0xbcc2e187768007 0x2045b8418b872a 0x27ec07f408189da) (w 0x59c01282350222 0x86c179808081ff 0x44423a80ff043e 0x4543218167004a)))))) (q (q (q (q (q (w 0x3ac70a4081846a 0x45432183710102 0xc1ba8153046a 0x1ec41788a128007) (w 0x44423a80210006 0x9411a81150c86 0xe0b3837502a6 0xe0018b9303dd)) (q (w 0x662040c6931301 0x9a45c98ddb1a7e 0x3fe0b3801d00b6 0x2bdc025851517e9) (w 0x1034088816706ea 0x7745c98235026e 0xe63080ff0006 0x4f432183711cf9))) (q (q (w 0xe11a81150006 0x94c0b38efb17bd 0xc07fc2350222 0x15ec2358ec68007) (w 0x1841b7863f0d4e 0x860b3802106ea 0xc0b381b51391 0x22ea09bc0ff0042)) (q (w 0x8400181370d2a 0x84001895301fe 0x15c686400381fe 0x90410d826e8043) (w 0x331c30b815281ff 0x4f61718e98826f 0x3af20b3c57906f1 0x1a4c46189771d2a)))) (q (q (q (w 0x1520ccc9890d2a 0x1a1c0cc41b580ea 0x3b40da41999312 0x77606f8a3a836b) (w 0xce20f7c6891229 0x1a042958567036e 0x1f841ba8343160e 0x54211ac199022e)) (q (w 0x2e5212ec05b03be 0x3a845738247036e 0xdd40a88ce300c2 0x3a82130c199022e) (w 0x45c1ba83371862 0x2a6a134c2350332 0x941398b951546 0x50411a82e901da))) (q (q (w 0x91c0a782611d4e 0x6641ba826915ce 0x29bc5c0844a8283 0x5040cc8375022e) (w 0x2c3c0898314829f 0x45c5378141029e 0x2a6a089c3750332 0x1a0427d844d1ab6)) (q (w 0x15a41ba811714de 0x5060cc81130aba 0x6620a7c2f70fed 0x2a5a0a0c1411b62) (w 0x5040db824718aa 0x45c08985670aba 0xb1435f41138332 0x15e42b78a9a822f))))) (q (q (q (q (w 0x16a42ce80088283 0x8d64fd88cc8333 0x8d2130c4eb05e1 0x2c211aca971b16) (w 0x986687807504c2 0x982134c3750d45 0x1a2c3d8426185d6 0x5fc11a826904c2)) (q (w 0xdd412e8111011a 0x91c5d1809284c3 0x2340bf823504c2 0x24e1ba825d0222) (w 0x154058845108fd 0x44409c87b100ea 0xdd4046817f05d6 0x50404941398a66))) (q (q (w 0xd0c02e88f88127 0xdd472582c50cfe 0x17612381130a36 0x1ec20a0c68b0469) (w 0x5fc09e822102ce 0xdd408881150132 0x97601b89b682cf 0x5040b381510af2)) (q (w 0x1d7a049c3750126 0x59c71b82c51192 0x4f4110824302fe 0x2a0434583750132) (w 0x24e11a809303be 0x3a240a6857316a5 0x2614078833f034e 0x1c408a82f70d12)))) (q (q (q (w 0x1c45aa414186d6 0x3c401d416786d6 0x26dc1618167130a 0x23408a80710282) (w 0x3a9201dc36b05ee 0x278a038c36b05ee 0x14620a0c3610d96 0x15bc2948cd10096)) (q (w 0x5fe30086b682cf 0x392a121cc0710c9 0x3c18082411592 0x8d434b821884c3) (w 0x2dc424881b500aa 0xdd417580751a1e 0x8d434b8a4680ab 0x392c04c82f71992))) (q (q (w 0x88409e89b700aa 0x15f202ac37500ae 0x3324049814901de 0x392c04c82f7022a) (w 0x88409e81130a36 0x1d72077c37500ae 0x52408081391a92 0x184402b80531d62)) (q (w 0x44c23483751a1e 0x8d404987dd1532 0x26dc077846f00ae 0x4564ac81130a36) (w 0x91c08a8e7f030d 0x26dc1ba80ef1592 0x1ec402a87b100ae 0xc04471826080ab)))))))) (q (q (q (q (q (q (w 0x2a6a077c9b706ea 0x16c0a480dd01be 0x15418181111c96 0x15607789b706ea) (w 0xdd402d8a5517e9 0x26dc1818e4b0222 0x38fc54d40df9112 0x392c0ef805b0afa)) (q (w 0x146c4db80550606 0x118c28b41158226 0x28ec0b784ab0b12 0x37c08a8eb109ee) (w 0x24642818a89038e 0xdd400283030222 0x222402a80ef136e 0x84178824680ab))) (q (q (w 0xdd402b822104d6 0x19842348c968043 0x174367861309ba 0xb2417589af022e) (w 0x3ac40c380930042 0xc48f89b70226 0x2044ac805701de 0x1d404c40219342)) (q (w 0x3ac422f8cc70056 0x4f40108bf50ae6 0x1543d880570442 0x86444837501de) (w 0x15cc22f8ca500a5 0x11ac02b837517ea 0x156089851b0a5a 0x1a0417b87651535)))) (q (q (q (w 0x1564db80551c96 0x1760478309136d 0x114410b858106e5 0x14c01582350ade) (w 0xdd44c08219030e 0x15c0038003123e 0x2ac05286930ca2 0x18f413589a10c22)) (q (w 0x22ac1ba805d048e 0x8402a895900ae 0x8d2015c25d1112 0x86446280539756) (w 0x17b414440558482 0x392c02d826f05e2 0x26dc1ba8d1310b6 0x3af434a823480bb))) (q (q (w 0x1ec402e8a471342 0xdd44c080551192 0x22240158bf31a7e 0x3bec029402b8042) (w 0x1fba02ec02b00ab 0x12cc4df866300da 0x1e543c78ce90522 0x1d444f881f50e4a)) (q (w 0x1b3c21687490e96 0x52429981af03be 0x184c1158e7f1c7e 0xb5c407893d0ca2) (w 0x1445583b1040e 0x218c464822f0166 0x268400781111c9e 0x232419f824707f6))))) (q (q (q (q (w 0x392c02d805d0222 0xac4db83750226 0x2224001891f00c6 0xbdc02940038042) (w 0x23fc02a40038006 0x26dc1ba802b0006 0x26da001c9af1112 0x240a002c35b020e)) (q (w 0x9400d402189e6 0x27da00dcd3f0ffe 0x12fc00d83411a16 0x91c32e8df50cbe) (w 0x962ab864e8037 0x31a46688e530036 0x22ac4d086510c4e 0xfec1b486ed1ede))) (q (q (w 0x39841d682f70fe2 0x20ec48f80d51302 0x2f9c01087b08037 0x87c5d188c501ca) (w 0x3e3c014801b07f2 0x1fc4162824706d2 0x260473089b705ee 0x6e41d891f01aa)) (q (w 0x6c4ac85ef16cd 0x1fc41628369048e 0x314200dc9b705ee 0x342c22e85ab0cbe) (w 0x17bc5d88efb1bea 0x33442f340219112 0x844ac862718d2 0x22ac1fc89a10ca2)))) (q (q (q (w 0xb2447e82e9015e 0xfec16283ad0036 0x398469a8d131f1e 0xbdc1b487f70fe2) (w 0x26dc4c088cd0052 0x2fdc48f80d5000a 0x20ec4448247135e 0x213c07e401b8006)) (q (w 0xc7c66880c11ca6 0x19445d88c691df6 0x344c23a89a105e2 0xd0400d861d075a) (w 0xfe4455833d07f6 0x3544c080291cc2 0xbdc44483691f1e 0xc41d8005119a))) (q (q (w 0x34d447e891f136e 0x22241b482f70592 0x20ec48f8005119a 0x3d4446240218006) (w 0x26ba015c24104b6 0x2604466802b0042 0x222448f80d5000a 0x2af2010c0031076)) (q (w 0x84029c643081e 0x14c44440219112 0x1a0c6fa878080a7 0x5ac2ac84f31522) (w 0x34d401480e517ce 0x280202ac2f71f1e 0x11442b585f30d9e 0x2c5c2358499093a)))))) (q (q (q (q (q (w 0xc9410382651df6 0x2684328861300aa 0x6e445580a9015e 0x23f404c83fb07f2) (w 0x3e3c43183ad135e 0x39846898d35067a 0xbdc1b4802b0052 0x144db8981119a)) (q (w 0x2564029891f01aa 0x20ec44482c90042 0x1b4a010c01b0006 0x17c1358efb09ee) (w 0x8400d8d350132 0xbdc68980d51302 0x144668369136e 0x2224001883b123e))) (q (q (w 0x13dc17b86d28057 0x14466801b1df6 0x20ec48f80d51302 0x3d4419280538006) (w 0xbdc06a89810482 0x247c00288cd06d2 0x15644480031076 0x9b202dc4710d05)) (q (w 0x154015805305e2 0x247c00288cd06d2 0x6c001883b1112 0x10fa001cbf70042) (w 0x129421f400583c6 0x21d455b4005800a 0x862bb87f88037 0xae455879d115d)))) (q (q (q (w 0x32fa029ccd118b1 0x207c4558575143a 0x168c27a8c5880ab 0x17e34a888e80bb) (w 0x1512036c68d1159 0x386444f4075837a 0x8c202ac0550103 0x13cc0ad40938d9e)) (q (w 0x30bc60c8dac814b 0x22446608a5d1142 0xdb418d8c071126 0x394c65b888f1d5e) (w 0xac4348cd11ed6 0x132444f856d0d46 0x22ac44a8055024e 0x17a036c8a500da))) (q (q (w 0x2294455806d06fe 0x20202fc8ab0d46 0x17e455805f0ada 0x3232036c2f71355) (w 0x20665b888f07ce 0x2a62ca80d10ee1 0x1ac464485a31139 0x15409384c9113e)) (q (w 0x52c44840af8102 0x22a451a86cf1832 0x70c45585710cd6 0x49c264889f00be) (w 0x20444a802b10d2 0x2bc756889300aa 0x306449440b38d52 0xeb405988991152))))) (q (w 0xd7c457805f015e 0x225402a802b10d2 0xae55a8cbf0102 0xe9202ac5710945) (w 0x144c28c84f712be 0xbf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1260143204043472814577201588117687783630356484),(1,136351723749416),(2,7121298997547969658976),(4,14631403653),(5,729663412841750553),(6,9187437930890198024340),(8,14631403667),(9,14631403683),(10,89070240825456),(11,89464347826477860678582277),(13,77076917049170455245963416),(15,14228562004),(16,136902687375456),(17,13423386765),(18,8117535783462223265888),(19,990910679573217413),(20,1148535015250239645),(21,11543707692),(22,810737003167514745),(24,77078318699913452672319513),(25,9187325324954447282220),(27,17114259600),(28,138549337931908),(29,824258248886706329),(30,93089354384378223936118804),(32,2843498837225973763241282906836906537113559046),(34,180759195041015678651917811721),(37,108312969625746),(39,9740205143287027277828),(40,93695551342179360338010153),(41,9335025395928628002912),(42,1121513418694000742),(45,115460667621479),(46,1139531116745236680),(47,4462664967282649281553711116886164),(49,1523770),(50,900812294115631236),(51,900812294652502148),(53,17282012686473387559693595313042538501),(54,5132066182200859856618491544305816),(56,7969817698090406297748),(57,56825417187140972093513861),(58,871543943390394555002683662365),(60,864785697729937445),(65,14610330273066020192322),(66,136901546942560),(67,9408960980014106779817),(68,33854018603800831694340102),(69,5050879605798554385459939581902950),(72,111230583752989614445035568),(73,96718234970215893875105821),(75,7121298999747731169449),(76,11678236816),(77,38689426549713732821688361),(78,792358698333044854105695453213),(79,911162558709727164254541455369),(82,1121514519011049568),(84,279804977834492407915963686920),(90,4114661732478157694124296549674799032544002073),(91,1950072933779144723),(93,120960977117331),(94,17047134377),(95,117658147291287),(97,66499000599488435621961876),(106,5704785945),(108,911161652015353446086694477872),(109,9297888682611179692156),(125,810737553594581141),(126,66498779337648088959574112),(127,70124486763725866201800840),(129,2064437),(131,9408379945285042110489),(134,1121514519010934953),(135,9372067502857978118217),(140,6789217063027182239784),(141,138555109081189),(142,1139527816330936360),(143,819742003801809042),(144,534854781291855219797137703048),(145,963870386419859607),(146,963870386419851410),(149,7896030721796641939608),(150,309519165702428374188352053273),(154,41875002483513201614377615823303934085),(155,65288783444719558284345440),(159,131403519107230),(160,36574175403855696391274537),(165,316943782295254899275472379936),(167,824258248953741414),(174,544750443698973227946163257492),(176,616558522612475122111766233220),(177,9408708775686396371117),(179,76472417146783704796004448),(180,986391685037916307),(186,66196547783655892404306060),(187,871548476862227118709805391893),(188,7859182273494592667801),(190,136903627808937),(191,140203370537062),(192,34564086254850300066267488124841107589),(193,2596363850481507914202817879080985),(195,824258248953725061),(197,623987069653133492836201693281),(200,64382236712511820130320531),(203,64382236699012567194107932),(204,121510330146912),(205,869299193969549478),(206,11437409201753141207071),(208,1967611635297845658095384078295062),(216,703177749821822150881258446868),(217,51508923621792879963710693824400588804),(219,13423403111),(223,1121513417486016608),(224,544758907138968248728580948104),(226,111528129518700475678392368),(229,88521357631584),(231,140200686117008),(232,106113677910112),(234,88521223381088),(236,88521223315552),(237,106113677893728),(238,7859114700806605160595),(240,106113677860960),(241,106113677795424),(242,77077101647231524588134496),(243,5940563246247708852321),(244,864779649611399265),(245,7084274890716363227233),(246,7084274890716094791777),(247,116561118437440),(251,5050847409383341519895346650742930),(253,16040583271),(254,89464680070537568997154854),(255,11544125607),(256,93696215524048504420229145),(257,1144013822027341973),(258,36558191984233262256601242251142922403),(261,124825317383255969222696995),(263,732891937394506636878170759173),(265,118761215754336),(266,732891939054749633958316810245),(275,98967590600869),(278,3383639),(285,911200942104472903286461571120),(289,6973684497164993396764),(290,1121517267924459716),(291,100616656707686),(292,7896035226495378194534),(293,100617059360870),(294,70126036357782601903390822),(295,66497856896837970941870227),(296,77076142290422958401003616),(315,76774648705282250026270852),(317,855785096552423587),(321,8043627195683594150051),(322,13872528070707239002137),(325,37783101291024319775170601),(329,9408960980014576656565),(331,1117008714118381652),(332,139102919295072),(333,136903493492920),(338,527425932905113608858195280020),(339,102815948365981),(340,1139527816331034676),(342,959372284820365376),(343,13208364209916567085103),(346,1022571720197425513278413840422),(347,58337681405931764204232855),(349,140200551866512),(350,8043699249428669407289),(352,1121495824293109863),(359,15906594988),(361,732891937394493123879929782280),(368,12885925952),(370,106114751766686),(372,12819243169),(377,112710814679172),(378,139654688481473),(390,279803768797938281252567457817),(391,10957636226550998532116),(406,9335174014714384851113),(410,9187293795359009251476),(441,111225344823623436009480237),(444,136903694672025),(451,96718234970215894344867865),(458,120407396073604),(459,16913006656),(468,139102919237789),(476,1135012671696379957),(487,1144031415488454780),(489,9408708775136103604384),(490,139102986444987),(494,10201571352),(514,14610105065593773359110),(515,810742501396193341),(516,33550016045297714216435718),(527,105565196689472),(529,1144019321196298385),(533,16912678936),(539,136903694753961),(545,124805442584708),(547,179226167279687),(548,108312768168068),(550,97867407704196),(555,628937922193672192215345283218),(556,11953868503918762827780),(557,11953940565911115702276),(561,112163609419908),(562,9408960980014106779808),(565,14362927207),(566,972895731106521190),(567,14362935495),(568,15235039335),(569,1121506821087338598),(571,7140254970161464499737096033476677),(573,6510970429578124238647167698706473),(576,1052326109423912937165463093296),(583,139102516641970),(585,1135012671697289277),(589,15235063911),(591,131407277744230),(592,120960775757920),(595,1463728159052103746),(596,9408708773487171707040),(598,106114550341789),(599,900808995714924616),(601,7221280614359363798183568682098724),(602,128452353245149422426816524),(608,959366238043398301),(609,128108339978342),(610,140200686002345),(611,92363339210797),(613,815237854216757313),(614,138548666343448),(615,12885426229),(616,114912656949392),(617,851279839670779932),(618,7084364962158684577836),(621,4103511359879034376757658085426249045511487494),(623,257520847316024669460018413585),(625,12396644407632368042000),(626,114912724066400),(631,1139511872942612643),(632,17114341520),(636,120411020517526),(638,950359038520238226),(640,1148516865388519449),(642,1139532216323973298),(643,12886376512),(644,136904835670118),(646,124830999183119043946422297),(655,12618036868861905264713),(658,138551350698048),(659,1121523864859893862),(660,1139527813981954144),(666,139102516633781),(667,584364524919202901947090976925),(674,871543943390394555002683662368),(675,34154847867463557793947673),(676,130306155282576),(677,139652205051969),(683,119311441764448),(687,240186664894139115863856619545),(688,105015038714000),(689,119311441272928),(690,16040444007),(693,119311307448416),(694,136903762026592),(695,119311307055200),(700,136903761535072),(703,8006850814871858249825),(707,2150123604822501335320604474130436),(718,121510733455456),(719,139103053766752),(720,121510732996704),(724,121510330736736),(725,119861063262405),(726,121510330343520),(727,139103053652064),(728,121509793472608),(729,139103053258848),(733,1139532212296941592),(734,9298154428528259072097),(735,8154442781860312612961),(736,1135028616360591457),(737,9298154428527721807969),(738,959382732597141666),(739,17114718311),(741,792320314347832159134009368605),(742,1139532208202743836),(745,13208377722364784074822),(748,97318323159199),(752,121510598811744),(753,120960776274016),(754,120960775880800),(755,120960239009888),(756,990909029500002437),(757,990910679237263456),(758,15235047526),(760,1139532216055037976),(762,14228562045),(767,136904835407974),(768,131407277514854),(769,140203772993638),(770,131407277252710),(771,16644022392),(772,623986161888943201129045958717),(773,954873080286224409),(775,9298023787845046935576),(780,13208364209366676987945),(784,109959283810407),(786,7084401006900703100973),(789,13422764137),(792,163424709612943488351884935172),(795,1783450743219552262),(796,7933059333877948137574),(797,9408708775686396313757),(800,136901547073638),(801,106114751733918),(804,954852191243370597),(807,8117540288163510394982),(810,8389500973),(818,2292162378419719047778052985954329),(819,9187343339895665401881),(820,2089063),(821,136903493492838),(822,17114341479),(827,14020088508101597437981),(830,16913465444),(840,136901479964774),(850,1751925545827958790),(851,1121513418694000809),(857,1139531665762648237),(872,207996898847158477818741964804),(873,115460667646055),(874,96718677692073662367473689),(875,14647012050793696116740),(876,136903694819497),(877,1841997538375368710),(878,136903493329049),(879,27404360062709431466254141568975897514718521327620),(880,3481897),(881,3547417),(882,1121501872479477824),(883,995415378711412832),(884,3252489),(885,3350793),(887,117112149655684),(888,136901345747046),(889,215421515808933400127878594564),(891,1860000941231734803),(892,95668317397088),(893,257522661737771761182796259363),(894,846776247359135892),(895,118211795796064),(897,959366238378934421),(898,250093207523047756379608817689),(899,3449113),(900,11275149415),(901,3514649),(902,794786824365816650125386391572),(903,3416349),(904,3481929),(905,3481959),(906,3481969),(909,3449129),(912,3547433),(913,3186987),(914,3416365),(915,3481901),(916,3547437),(918,3416379),(919,106114550341785),(920,732894659248524234065264844838),(923,4427605922996132577305),(929,3449161),(930,2048704128861886609078791503609881),(931,64382236712521716808835174),(937,3547457),(938,100066363891861),(940,262470492258837264976979705860),(943,139648849559684),(944,89070240825444),(946,959382182840967301),(947,729668911339962396),(948,8117526748223207784580),(949,963859390498111574),(950,2760969),(951,316946805938140662435688980505),(952,279804977834523939713377796104),(954,7859263336088862007444),(955,990911779286196428),(957,954852191243370580),(960,8375812721243422630089),(961,810737003167514676),(962,11543715884),(964,869298094323474579),(967,3514721),(968,864780198695960640),(969,9187343342102675169341),(970,3416421),(971,3449189),(974,9408960966815872720921),(975,66498779238551853317988485),(976,8117540287063797440674),(977,2292152471272627305893066048929821),(979,93998705134288352645152816),(980,8375812720143709413478),(984,1116981777828708472),(985,729666712316706840),(988,66497856833785376866992273),(990,3449209),(991,1134996176338190460),(993,3062960799375302653823828923457556),(995,8117540287063797285021),(996,17281749012667219031494766579553607688),(997,15235113063),(998,1139547607473234089),(1002,119860996178004),(1004,1121524407165812776),(1007,84628386370166254490329113),(1010,136902688022681),(1011,170436516577287),(1013,2292179711696774761222180664901661),(1014,139103053717616),(1016,7010587006259187490918),(1017,9187437921542201016343),(1020,136903694819430),(1021,1121513418694074549),(1023,990909029164671124),(1024,12952928310),(1025,99135754568056224639819793),(1026,990910129817165977),(1028,136901614182512),(1030,1121514519010812016),(1032,15237506058024617697321),(1034,1121506820281802854),(1036,10957861432924001722409),(1047,15827770334388765138966),(1050,1121513417821560985),(1060,1135043454197235777),(1065,9187523500927552987201),(1066,119860458913820),(1069,1148520721666203814),(1071,9335047908976948912180),(1078,911162559152462532824600518697),(1079,31133566390147654909009961),(1081,6936791021115491426437),(1082,77076917049169904617586839),(1085,119860459012136),(1087,1967574488935790530401647559155737),(1090,9334908288042517389469),(1099,963880281621602393),(1101,911158025053409143213663985712),(1105,65289853472988117662507161),(1107,309519165554831899202223972377),(1116,1139527816263868512),(1118,136901345615968),(1119,119860459110452),(1129,1139527816666521696),(1131,9335174003719268614292),(1133,995412627851837494),(1134,7859159751647628124313),(1136,18777313062001057206856291759597944864),(1139,136902151053414),(1145,136902687793254),(1146,97021019899524099196387376),(1153,115461003173990),(1154,883923342897642492283918254105),(1158,732891031327367254858969456648),(1160,124258908299445),(1161,119860459208768),(1171,2292152467645739126044641764605977),(1174,13208945173718607781929),(1175,812122821726034709945124069384),(1176,756688304644497463),(1177,2292152471272627305893065981820957),(1179,2454451367926048846935792969555993),(1181,89767464981835224367890480),(1183,959369537115234437),(1185,1144051206966386752),(1187,869295895300251795),(1189,136903627808952),(1192,17047715941),(1194,93997819650032720083730440),(1200,14228553849),(1202,111528129518700475678326816),(1205,17114292368),(1206,136354073247864),(1207,140200551833703),(1208,138553096503420),(1209,174243349257724507631687205824524741615648),(1210,2535581008154523873408789913206825),(1212,347129390395704041665342163591628246499468),(1219,1139527816666587232),(1229,972895731307847782),(1230,1067465274020896901),(1235,16980082733),(1236,139101174407213),(1245,1121513418693976233),(1246,16913465464),(1248,871548477452536439868466921501),(1249,13208377720715449131055),(1250,12618009843414642122777),(1254,2596309379608474481973849087016980),(1256,139104060186805),(1259,864796144299327633),(1260,7707932207907959587731155861553212),(1263,120410953269398),(1267,94569275629715),(1268,3383607),(1271,31132238197548901095252000),(1272,3383655),(1273,136904768397481),(1274,136904768413877),(1275,64684320575458385446764690),(1276,136903493353625),(1277,136903493345433),(1278,3416445),(1283,990910679572750483),(1284,17114341559),(1285,118761685950662),(1288,13208364209916567019561),(1290,16912908340),(1291,118761685950614),(1292,792320314938127971691268382745),(1293,911200035963551054071419379757),(1294,136903694655641),(1295,100065961246871),(1296,1121500773102297238),(1298,792320314347832162432544219161),(1299,959370087072440467),(1300,3121521),(1303,1121523864859746457),(1306,136903694672053),(1307,833265447134494760),(1308,139102986444981),(1310,2089023),(1312,833258850064728128),(1313,139102516641949),(1315,977391630326628436),(1316,1445689569004937238),(1320,1121523864054440089),(1323,846777897163366547),(1324,136902687924377),(1326,990912329042010260),(1327,1121506820281933977),(1328,17114341563),(1329,846777897163497635),(1333,279803768023152512159233417241),(1339,136903694753973),(1340,2596448042192239105996070062522400),(1342,14227898421),(1343,1736757),(1344,88521357598816),(1347,16980222149),(1349,16979435613),(1350,1139510223138218132),(1352,139102919499930),(1354,1474645),(1355,1736884),(1358,12080619632),(1366,139102516682909),(1367,139102986346653),(1372,139102986395805),(1375,38688024543113237846294548),(1376,9335025397028340801693),(1377,1139528917520195737),(1382,1135009365041324077),(1383,136902688022697),(1384,855787295844180131),(1385,911162558709718157058575302673),(1386,111225344855152483302383633),(1388,124259244089522),(1389,732891636823294734149783724068),(1390,10469974044),(1392,1144031956787470359),(1393,11437445230550160171049),(1394,113643749955250746483474457),(1397,13872496532315708071977),(1401,11437247068867953811497),(1402,792320313167227029267520266281),(1403,855785096552456355),(1409,693272114366956623696335413268),(1410,136903627571353),(1412,102762421346446116274118676),(1416,17281748935912820717339926705188552712),(1417,2292130184724847454198364400459796),(1418,12885598272),(1420,871543943390394556651951104032),(1421,2150175607069896720337866078683142),(1422,9150431803264070909976),(1423,136903426318521),(1424,21269757464107774800830190233114116104),(1426,2454429082889721525773491677560861),(1428,2454451367926048846944040179204121),(1430,14362320982),(1431,7859159753297432559769),(1433,136903493230745),(1434,136903493427353),(1436,871548477452536442067221741593),(1437,871548476862218111511825719321),(1438,13208332683068834390054),(1439,11437373172956122243097),(1440,7896035226495780937880),(1442,215421214094099937019488895001),(1445,65289853454974268908798100),(1446,2080889),(1448,990910129817329812),(1451,2080893),(1453,842272647731773588),(1454,7121289988698977632404),(1455,93997229354213564211183624),(1456,1785067465428599140553771607834632),(1460,93699720981945933902577719),(1461,767598994579336432766962417689),(1468,92362533871653),(1470,1540314091997560919),(1471,995415928669397190),(1473,869298093987987519),(1475,8154447273364238590130),(1476,17114316911),(1478,12953542768),(1483,12751929368),(1487,71636418769958504596865160),(1488,8121032745),(1493,16643981365),(1494,12752158772),(1495,9298280537558256238664),(1497,693275741660924309344107044884),(1498,255046175757382102974789427241),(1500,869298635421351964),(1501,846777897163399315),(1503,846777897163530403),(1504,1134975280180764713),(1507,16912449621),(1508,14228103268),(1512,255041944922841808748360679444),(1513,742796666782169733297973993489),(1514,732894658104826098746225098777),(1515,1121499673590669476),(1516,55009925272152608008904729),(1517,3023201),(1518,136902687924281),(1521,2089071),(1522,12214837302),(1524,10469679132),(1525,16980344941),(1526,917589),(1528,105564995911839),(1529,16643981397),(1530,16644735096),(1532,1121496924676415511),(1536,6936804533563640979589),(1541,614076294861681134167680811156),(1543,1139514621720789020),(1545,2892057),(1548,864785694038827049),(1550,16912924726),(1554,138552693194873),(1555,124259512541362),(1561,75262569062026832405233688),(1563,58035228558553680548700205),(1564,855785096552529959),(1565,89464606297072073175277604),(1566,309519165813032273039031902240),(1567,124259512262803),(1568,1121496924677243028),(1570,100059920670745),(1572,31133049917339089525587993),(1573,14228553812),(1576,139104060399829),(1582,1121499123700572329),(1584,136903694753975),(1585,136903627808966),(1586,3023169),(1588,18777536198219978401174215792364224537),(1593,9335047916675745087540),(1594,990910679572963476),(1595,16783288479585856710620094892066676758),(1598,128106527785063),(1602,89464679944441726964629529),(1603,139102986535093),(1604,16980222140),(1606,16980082860),(1608,139102919499964),(1609,911162558709727164258098479149),(1610,911162558709727160407928733737),(1613,1139531116745236628),(1614,990910679707459780),(1616,119861130395734),(1617,812122821726039217393512292360),(1622,917557),(1625,17114062999),(1626,84628054283738580041015316),(1628,106690950460167170545598472),(1632,1121517267924459668),(1633,1121514519010910377),(1637,140203706032303),(1640,139103053717600),(1642,138549740085288),(1643,9297974255401676275756),(1645,693275741144415467583859531796),(1646,138547122937921),(1648,864783497632882741),(1658,12080619572),(1659,1474685),(1664,9187325324954447356037),(1665,465520164125417278084743528476),(1669,990909029164441747),(1672,1139527816331051062),(1674,309519165960682791220285775897),(1676,7969952822025300115588),(1677,8539518425368019362344575426658329),(1680,815240602995949596),(1681,140204444033081),(1687,139104060088493),(1689,1024112),(1692,66497819940297229112336524),(1693,871548476862218111511356252177),(1694,819754099502686233),(1696,118761685827763),(1701,15237474524030059487254),(1703,812122821726079750339444654148),(1705,17047126117),(1706,9187293798107452743828),(1709,815249400431583365),(1710,732894659211671279963491057700),(1712,9187343339895195615257),(1714,846779546632364180),(1718,13422633001),(1720,76473302829213116002795564),(1721,11275313192),(1725,138549740216360),(1727,16912908412),(1729,810740296265924657),(1730,116560312967220),(1731,138555109081197),(1732,12080586852),(1733,1474681),(1734,16912908409),(1735,138555109572732),(1736,1736825),(1740,1736829),(1741,9298154421375527026716),(1742,14228103280),(1743,14227996773),(1744,1121499673456353443),(1745,1135012122008674428),(1746,138550545711205),(1747,9187347846801680384164),(1748,90673421260580225223573545),(1750,26296534919090384597655577),(1753,93695551328666912121233430),(1756,792320314347832160783813763101),(1757,846777347407552660),(1760,824258248618221716),(1761,21269940117222110271084279698156814368),(1763,65289853472984818926297241),(1764,9187469457736521162900),(1765,792319408243763261820174270505),(1768,139102516519069),(1769,812122821726079750340384202820),(1770,139104060137645),(1771,792320315233275876871829381168),(1772,139102986395829),(1775,76171514105143635567362132),(1776,139103053717532),(1777,1135028616427438108),(1778,1135028610454421532),(1782,1736816),(1786,1139547059999383672),(1790,1139532216055365696),(1792,792315780876008606474164371481),(1793,792315780876008606474164346905),(1794,140200686100665),(1801,17047388261),(1802,2080980),(1805,1139547059462307960),(1806,8117540287063193264261),(1808,119860459274312),(1809,8117540287063193190533),(1811,139654957015228),(1814,13872528070708245757993),(1816,139102919295133),(1818,121510330343571),(1820,121510330073116),(1821,109959283875945),(1822,1148520721598955670),(1824,9335169524311380041848),(1828,905319193217540233),(1833,139104060350560),(1834,9335034389382376636596),(1835,14631403620),(1837,119860458881048),(1846,995412627718119476),(1847,118761685704851),(1848,4381527900321481439729077982666900),(1849,9150400305012298367096),(1850,9371761236095836373138),(1852,729669461565677652),(1853,17047715925),(1857,9297969753445880012840),(1858,2064505),(1859,402938189067800922036604726386664038072329),(1861,96718788228416319479160864),(1862,792320315233275876870889742368),(1864,96718788228421267818389545),(1869,810733699196231739),(1873,1139532212229275676),(1875,65289927187904619238072468),(1877,93089686439286747905204244),(1879,1139514622123343916),(1883,139101979648157),(1886,7969952807180618244249),(1887,7969952822025300254868),(1890,1139513522411446420),(1892,13208413752811002978345),(1893,1139514620110077996),(1895,65893393987040003075834002),(1899,9150431836807028220024),(1900,828761848245592211),(1901,89464680079549716725309476),(1902,139102516584605),(1903,16711614553),(1904,1121495823286083625),(1906,136903627710648),(1907,9335119974268373672000),(1908,1121499673590669460),(1910,846777347407683732),(1911,9187320805957025824796),(1912,732897075956465328004574511129),(1914,1116976274834137129),(1916,14631403698),(1920,2064469),(1921,66498963701488990584733843),(1924,15906471981),(1926,9335119974267702583350),(1928,1121498023382646808),(1930,61151303012679763385051158056427454480),(1931,732897077432204853901338656776),(1939,9297983254902872915992),(1941,7859128216003466666008),(1942,9335025395926883016861),(1946,6936804533563037032532),(1948,13208620914545437368393),(1950,959366237305086064),(1954,21269757553240968934262071898373619720),(1965,9335029899526711738549),(1970,255035295314320597772304359449),(1973,139102516641888),(1974,5030513007506928803144281770623124),(1982,9297978736455878959163),(1987,139102986543277),(2000,139102852186212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2180910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267a015c7850055 0x2be34380818d96 0x1462059c31b0d61 0x2d0438140c18b8a) (w 0xda427e832501e2 0x34627984f705ee 0x26206fc5571939 0xadc21c40ef834a)) (q (w 0x4563668db88227 0x146208bca5d0b55 0x3a1c78b413981e2 0x13cc2ab8512827b) (w 0x117c07c85148293 0x6d62cd8b3a82b7 0x13cc0e3c5570a55 0xe00188ea83bf))) (q (q (w 0x141a0fac93b17a9 0x85e52183ed07e6 0x85c10cc01f1895 0x45e08b8518842f) (w 0xaba10fc2d915a5 0x16142ee422b8566 0xf6c7b542318bbe 0x1114253845a846b)) (q (w 0x96e6f086b08483 0x1a8a12ec68d10b9 0xfac01542618ada 0x191c32886af04cb) (w 0x9ae75186b084d3 0x9b6473866d10cd 0x18ea137c68d10c9 0x1c5a138c389098a)))) (q (q (q (w 0xe92139c1fd0a1a 0x1adc46842898832 0x19446ea802a852b 0x171c14a42af8c8e) (w 0x1e4c4ba429591a2 0x1aec33083fb082e 0xa543fc42b38d6e 0x167c45f42959176)) (q (w 0x3abc64486b1056f 0x22fc2cf85e28587 0x16bc7c342c589a2 0x11d416189d7058a) (w 0x2302161c02b052a 0x211435689330b6a 0x370a162ceb70cb2 0x3b2c42281bd17c6))) (q (q (w 0x3a6c21442d98d9e 0x22fc3db85a70ea6 0xb6435786471136 0xac16284dd0d9e) (w 0xeb40e2889a858b 0x1b3c35686b10c8e 0x230403a8844838b 0x1ed402e85a70f1e)) (q (w 0x3224157889b117e 0x163416282d900c6 0x11d416184dd038a 0xd1c1fd88c7052a) (w 0x1d646588b50d46 0x230421485b9080d 0x1b3c34981c508f6 0x16bc15b41c5851a))))) (q (q (q (q (w 0xade25082ba855f 0xfdc0ea85490bd5 0x1ab435882b713ae 0x1d414681c5055e) (w 0x22d443588cb1b06 0x18441a3838b1e22 0x233c468869f0d46 0xa5423a83fb19ee)) (q (w 0xde45d68127118e 0x6cc06286f680eb 0x11442c386310a32 0xa442f9827d0032) (w 0x2bcc2598bd3051e 0x27a410587250f2a 0xeb448687170e32 0x194416a8211108a))) (q (q (w 0x1f8c01582171ed6 0x334427f8627116e 0x21aa0d9c353009a 0x22cc46981b3086e) (w 0x22c46c28cd107aa 0x233c03a8c611042 0x15b454b41b3884a 0x1d20d9c1b3038b)) (q (w 0x844589420b8af2 0x17ac01580c5035e 0x2a1c25d86590a32 0x13cc4618541117e) (w 0x17466880531ca6 0x1e74460886b0ada 0x2344105882101aa 0x11d434c81b3116a)))) (q (q (q (w 0x2d411d41b3919e 0x232c6c186cf0417 0x21ac31780d50386 0x167425080368477) (w 0x6cc159886a806f 0x1a8c1c788c70a02 0x22d43ce88cb024e 0x231c11d82950d32)) (q (w 0xa5434c88b50f3a 0x22ec11d88c68367 0x23040d9856d0ae2 0x1a6445a80d50f3a) (w 0x24345048d3c8367 0x94c35883eb0056 0x168c639423b809a 0x230467a88cf0476))) (q (q (w 0x1c843a1848508aa 0x137429987b70f5e 0x13446586350366 0x9a4048423b918e) (w 0x9a632680d88123 0x2461348091119d 0x232c31a81b309ba 0x147a11dc23b118e)) (q (w 0x17dc15884531636 0x2cf40248d4f0ba6 0x5f44618ca308d2 0x27c43a186931182) (w 0x1f8c3d587af045a 0x232c30984dd116e 0x2440d988c711ce 0x21ac47388c70c26)))))) (q (q (q (q (q (w 0x232c26e85330476 0x19b40d940498366 0x8ee085882e8123 0x2ee475b885f0d61) (w 0x1a3c05488cf108a 0x2e7c32d40a98056 0x1054033853700ee 0x10f43cf83d3039e)) (q (w 0x2ab41f48e6d095a 0x6d45ed867080cf 0xaa203bc6c30c9a 0x211403b88cf07d6) (w 0x180c05488c100ce 0xb5401586b70cc2 0x244473886b009a 0x11d429981270c4e))) (q (q (w 0xb240d988cb09ba 0x2a5a024c8c70092 0x71402488bb0ae2 0x22fc7028c888093) (w 0x230423a88cf00ba 0x6cc14a8a950d46 0x32e40da40498092 0x33d4024405d8376)) (q (w 0x19e59a8a968093 0x208403a8575152d 0x1d646880498092 0x327450584870bc5) (w 0x22ec50a807799a2 0x15342aa88c31182 0x233429985530a86 0x16cc42a409180ea)))) (q (q (q (w 0x16bc6cd40a992e2 0xa740c640a98152 0x12a473d418d8652 0x16f20d9c37f003e) (w 0x6320e2c2f3072a 0x143c0c5418d81ee 0x39d419441cf81f2 0x73e5138bbf039e)) (q (w 0x6ac0d9818d04c2 0x12a4220843b05ca 0x73a0c6c37f07c6 0xba40e881c90d76) (w 0x6ce1bf83e305ca 0xbcc1ca85c304c1 0x289c5df8329044a 0x1a8a0e7c37f07c6))) (q (q (w 0x73e1bf81cf0a1e 0x73c79a863b1ce9 0x2efc27f8a270366 0x6ce0c6837f07c6) (w 0x61419482250389 0xf8c5df81db128e 0x17042f086a2838b 0xdfc0c681b3038a)) (q (w 0x1ecc0058790831b 0x263a0d9c835144e 0x70c1a78183165a 0x73e16e88e0838b) (w 0x23b20edc6e5104d 0x207213ec83d038a 0xff45354295820e 0x266a14ec8e512a6))))) (q (q (q (q (w 0xecc476827d0296 0x20a0a5c57110ca 0x55c0f884db0dae 0x6c40bd818b02b2) (w 0x15406280f901ca 0x8540a5836d1882 0xd7c09389a30c52 0x1c3c4a0881305ba)) (q (w 0x1c543a6871b0e96 0x2ce44ad85710e9e 0xecc50c87510f1e 0x20e0e1858d10ca) (w 0x15441af81c3039d 0x21b451486aa8297 0xd4c5b541598ca6 0x1daa0bdc23913d2))) (q (q (w 0xbf464486af133a 0xf9c46b832905f6 0x167c650418b86fe 0x1ac4644850f0afe) (w 0x1a84351850907ce 0x62e093837f0316 0x20da0e7c5ed0885 0x19ac6b641f181aa)) (q (w 0x35458f891a8553 0x35b44bd88f3106e 0x8e44d086a10552 0xaa46cf42af8c22) (w 0x26bc11c82af0c52 0x3592157c2af0c52 0xaba159c06309a6 0x362c46642af9742)))) (q (q (q (w 0xaac33842b780ea 0xab419142ab8cf6 0x13bc01542ad8642 0x167c2d78e5a8587) (w 0xb6634a8836858b 0x15b4171c6931061 0xb1c2b042e5906e 0x1aec35b85e50942)) (q (w 0xb1641f82e5058a 0x20da172ca09107d 0xb1441d82e78d0e 0xbae24f86b685d3) (w 0x324a178c6891061 0x25bc5cb42f385aa 0x20ec1bb883f0c82 0xfc4015430185ce))) (q (q (w 0x31f42b882e28607 0x20ec35186a10602 0x2082171c83705ce 0x20ec171836d05b2) (w 0x1d4c04e42e385ce 0x191c44d809d8f6e 0x141441286ad0766 0xba434988311eb6)) (q (w 0xc0440e82dd107e 0x28d4308836d05ee 0x27d4284882d106e 0x20ec17182d91042) (w 0x132c19142e385ce 0x206c01483f31062 0x208417b836d05c6 0x20fc173883b05b2))))))) (q (q (q (q (q (q (w 0xb8e1728839104e 0xb9651c8c890b7d 0x127c0f386b70845 0x110461f81a708e2) (w 0x89414f87b30872 0xb8c1d486af05d2 0x69e1bf84ef0d42 0x25e20f3c5bb1471)) (q (w 0x13bc0d384a90146 0x79c1728c8d0d76 0xa4c1bf82e909e2 0x20ea051c3e7107e) (w 0x396a051c0a305e2 0x28a0d3c3e71912 0x28e0d38a390b46 0x25ec6688a391b15))) (q (q (w 0x1a1c4d1891b0d12 0x79e40887ba834f 0x150c178c0771311 0x268c4bd89530a66) (w 0x79c3438ae50d36 0xd540d380d50d96 0x27c42fc41a78c46 0x1b2434d81e78f76)) (q (w 0x188c1aa81a70aa6 0x1a1c4cf41a78472 0x1a1417381a70603 0xb9e3118818834f) (w 0x1a6c34386c9133d 0x332a184c62306aa 0x10e439781cd027e 0x7361f3837d0876)))) (q (q (q (w 0x37646448b871cad 0x4f218ac3db05f2 0x111c270875b0dd6 0xc7e3648c950cf2) (w 0x8e431181e70611 0x268c561885c83cf 0x262a184c97b1312 0x27c43d5831f0a5e)) (q (w 0xb6c23385331d92 0x1b6c1aa86230472 0x49c08080350802 0x111c3ad8403034e) (w 0xd60f3854f0a76 0x188c39e87131421 0x1e943908034863f 0x188c1aa8a110666))) (q (q (w 0x18da01ac31f0472 0x95c270804f0dd2 0x267c16e8679002e 0x1c843d586870fce) (w 0xd42fe87a513e2 0xd5419584030802 0x69c09382390c46 0x1b3418f81e70a9e)) (q (w 0x5e1aa831f15c6 0xd618f835515c5 0x362c4d281cd1235 0x5c0d38e850d0e) (w 0x1ac200bc03507f6 0x7c460404f8fda 0x27e16f809e839b 0x79e271876d0279))))) (q (q (q (q (w 0x7841648b830069 0x363201ac1a7002e 0xac01a83eb07c6 0xb7448d830105aa) (w 0xb263438301006b 0x19e4258847d03cd 0x27c43d5809f0ce6 0x188c1aa869b1422)) (q (w 0x5c0d381270472 0x1db478a41e785ce 0x27c33c8479027a 0x1f044f887150bfa) (w 0xd5416481e70f76 0x69c09382390c46 0x27e1738301002e 0xb9c04f803504ad))) (q (q (w 0x8e431183550d0e 0x167c77340358602 0x27e1f88d2f0d62 0x7846c6837d0951) (w 0x1b2c34289211372 0x69c00b8301006a 0xd541738730827b 0x120f3c2390c46)) (q (w 0x1604a84150bb2 0x95a04ac56f1849 0xb240a8803f05ce 0x79c467837d03c2) (w 0x1b2c490813d0056 0x1a1404a8301006a 0x188c11c81a7002e 0x255419942df86aa)))) (q (q (q (w 0x49406e8153007e 0x1404a82df0202 0xac0f388cf06fa 0x24844dc81e1027a) (w 0x188c1aa82530656 0x1a1400b81a70472 0xb2418080350d96 0x81c1738254800b)) (q (w 0x8e431183551db2 0x54a04ac2c9034e 0x258205cc1510172 0x4f600b81a70ade) (w 0x4f405c81e10a0d 0x2541738257007e 0x1b2c00b81a70472 0xc0431183550592))) (q (q (w 0x1a2400f4095806a 0x5c0d3856f027a 0x10ec1f585d88173 0x54409281ad087e) (w 0x69c129832b0172 0x95c01f8095000a 0x188c11c835505ce 0x32cc09240b98592)) (q (w 0x5442b781ee824b 0xfc05c8923024a 0xd5419582e704ae 0x5c0d382390c46) (w 0xd418082c90d96 0x3c428340b9812a 0x1a2448a856f0242 0x7841738257007e)))))) (q (q (q (q (q (w 0xd5419580950172 0x5c0d382390c46 0xd418082c90d96 0xe4404f8078812b) (w 0x5c129832b0d32 0xd418080050d96 0xd541738255012a 0xd611c86230592)) (q (w 0xd540f381fd118d 0x258205cc2e70472 0x69c04a803506fa 0xfac05c802a8243) (w 0xd41be81211ed6 0xc040028017034e 0x2dfc77c4005812a 0x1c4c2fe84671a82))) (q (q (w 0x13e477c40358e7a 0x12e46d98b690202 0x8e43118355006a 0x179410984b907f6) (w 0x1aec35b82c70df2 0x69c0028563169a 0x2b8c1fd8b89002e 0x2d341aa87bb13d2)) (q (w 0xbec0ad8760800b 0x254c3c4817909e6 0x1a1c6c5897b1312 0xf9c6c540178d12) (w 0x153c29d8e85002e 0xf9c74240178a66 0x3dac4bd40359b16 0xd434386891d0a)))) (q (q (q (w 0x2444104017802e 0x25ec2a98986806b 0x5c01a88371d0a 0x1a1c344868b0d36) (w 0x5e1aa8623000a 0x3a144bd82f112a5 0xa142a186870d12 0x1434d85330aa6)) (q (w 0x452048c62306aa 0xba44f4881b0e92 0x20c441e80511e5a 0xd41c98091104e) (w 0x1a2c129832b0d32 0x1a6c29986850d12 0x5c3118355000a 0x1d246dc8308806b))) (q (q (w 0x1a14344805113d2 0x1434d853b0d0e 0x246c01a862306aa 0xc9a048c0170d0e) (w 0x3c41f88a8d02ce 0xac04d891a812b 0x362c0788c75012a 0x14cc343809119a2)) (q (w 0x188c1aa80050d36 0x1a2c0e68035002e 0xaa002ce850d12 0x67c0ce40178546) (w 0x246140802a806b 0x5204acc5d0055 0xf945dd8a631a02 0x9c44d940159012))))) (q (q (q (q (w 0x26c400a8a9c8173 0x18da00ac0b907da 0x271205cc4050342 0x55c06380b70efa) (w 0x8f403580b90dae 0x31240dd84df047e 0x1844299883908d2 0x239c691899f12ae)) (q (w 0x1a9c35086a31666 0x5443089b304c2 0x1fcc40489391016 0x564bf880d1316) (w 0x31c05b877d0a45 0x54400406b82ae 0x545c68062802b 0x37b200ac99f0d26))) (q (q (w 0x1e7441c880913f2 0x5448e86991366 0x5418089ae802b 0x8dc11582b4802b) (w 0x2de4f88c3b0596 0x26c2023c04705a5 0xf8c01541219b3a 0x4f61f7802a824b)) (q (w 0xaa0a8c2ed0055 0x8740154157844a 0x5e6110802a82cf 0xaa0cec3d70055) (w 0xa341fc41a187be 0x7361468226834f 0xaa0f0c6590055 0xa34143407d80fa)))) (q (q (q (w 0x7be146822883cf 0xaa10ec3f50055 0xa7c015407b80f6 0x896150802a8443) (w 0xaa113ca8d0055 0x1ee4015422996b6 0x8de152802a8457 0xaa11ec28d1831)) (q (w 0xa340ff423f88ca 0x95e69c802a83ff 0xaa0b4c28d02d1 0x2b4401541818302) (w 0xa06260802a84e3 0xaa143c2a70055 0x574015429f9ba2 0xa86196802a82bb))) (q (q (w 0xaa151c3350055 0x4d401542a59c82 0xa9e7b6802a826b 0xaa03cc28d00f1) (w 0xa3424942b58dfa 0xb2e14689e68593 0xaa169c79f0055 0xa3403642df977e)) (q (w 0xa0e141802a80db 0xaa173c7470055 0x300401542ed927e 0xc06439802a85e3) (w 0xaa184c8b90055 0x3c0c015431f91ba 0x65e0cb802a8643 0xaa196c6b30055)))))))) (q (q (q (q (q (q (q (w 0x34bc0154087810e 0xcd6786802a8667 0xaa0b1c1630055 0xa34167425184a2) (w 0x6360c6802a851b 0x157a015c09f0055 0x16fa04fc3530472 0x1ac464486af051a)) (q (w 0xcde1658ed8859f 0x16b407b856d0a25 0x146402583268673 0x3dc140868109ee) (w 0x15b409e83390b5a 0xcee0b3804a8673 0x76a1a0cd611045 0x30c19043438cce))) (q (q (w 0xc861818f6a8187 0x152c4d2868d1372 0x38521b7c943070a 0x8fa1b7c36f04c2) (w 0xdbc1bf812504a2 0x7c60f8891a84a3 0xdc615f82b9002d 0x15e41bac69303e1)) (q (w 0x94413086a3003e 0xddc1c284cc86ef 0xdf60bf8d4086f3 0x9441bc80d50a49) (w 0xb8612882e086f3 0x24821c5c1570ddd 0x42170c25105c2 0xafc15c80e5046e)))) (q (q (q (w 0x14ac0d68421023e 0xdf42798c270d7a 0x2cb405286010986 0xddc1c2836d04a2) (w 0xde400f856d0d3e 0x1bbc68c411f86de 0xbe417682e70e06 0x7c2b6866b023e)) (q (w 0x1d54006411f86f2 0x123424482130a56 0x1a7c59680a509e6 0xe0c1b68c7d0ada) (w 0x47c006c56d0d3e 0x47e1bc801f06ee 0xb6c16686450111 0x267c0aa8dad0c32))) (q (q (w 0xe6c41c880b10c2 0x1cf439687130732 0xff414580510e72 0x2261da8699052a) (w 0x55c0b386ef1d7d 0x2245f24155863a 0x7c19c836d0113 0xd1c1c1838506f2)) (q (w 0xb8408f836f06ee 0x27a459f83dc835b 0x2d7a109cdcb0e92 0x15040858b3f0372) (w 0x255c41c8861009a 0x19ac5f283fd0426 0xce41b683b5035a 0xb8414a8379003e))))) (q (q (q (q (w 0xddc1a38383070a 0x47e08f869906de 0xb9c0aa87030451 0xbe42b683770cd6) (w 0x11342d48010835b 0xbb414186ef0f42 0x79408f806305f2 0xddc1bc801f0ada)) (q (w 0x5ec38b411f86de 0x81c37f89b11db6 0x14541938d190912 0x6b414187030dde) (w 0xa5434f82f905da 0x1a641a3838305c2 0xde400f856d03ca 0x20f41b688ed06de))) (q (q (w 0x5ee1bb8385023e 0x27a43a48bc1084d 0x2920d6c3fd00a2 0xb746d6898f02fe) (w 0x18c1d981ad1362 0xa542b6869f02f6 0x23b434c83470706 0xce443281b906da)) (q (w 0x20f41b78379003e 0xb841bb8385023e 0xac06a801e814b 0xe140528f6b058a) (w 0x1332015c25106ee 0xac181801f01aa 0xc0c29240a5917a 0x944052801f0056)))) (q (q (q (w 0xdb4044800c814b 0x4f40ce8063072e 0xd1c128802b0606 0x2941308383117a) (w 0x6e40d6400d86de 0xdb400688ed107a 0x6740318397052a 0x94401583ad0606)) (q (w 0x9841c188bd068e 0x3634c836f014a 0x211c121828b10c1 0xe5c14a836d001a) (w 0xc0c09e819d00c6 0x22f41a382510056 0xdbc05282610706 0x974121400d8d32))) (q (q (w 0x16a472b4089827a 0x84c59681490d1a 0x52208fcbe507fa 0x15045b0417b8dce) (w 0x1340bd8b2d0216 0x47c41c89570372 0x346208fcbe507fa 0x377c27985a90012)) (q (w 0x26c416e8dad131e 0x22408f88ed107a 0xe5c14a800d0cd6 0xdb41c1831b03ca) (w 0x13fc130856d068e 0xc0c03188bd014a 0x94401583ad033a 0x3302006c69906de)))))) (q (q (q (q (q (w 0xc6c13e883d0106 0xae00686cf0606 0x22041c37d0d3d 0x12f4041827d1936) (w 0x2d2c3408c751a32 0x19ac0aa800d064e 0x142c34140838d46 0x1c346dc40a58d62)) (q (w 0x23b4432883d12b6 0x3e407281cf014a 0xac04180c50626 0x19ac0aa800d0d9e) (w 0xc0c027402b8d46 0x70c105404f9362 0x3b7441e895b1346 0x13c36782dd0056))) (q (q (w 0xc2c335869f0c22 0x60a015c4ff001a 0x23b441e898f0386 0x35c40a585f08107) (w 0x322435785a30b1a 0x1b3c04183030d62 0xac2ad8571009e 0x20f41a9802b801a)) (q (w 0x20e36e88ed1116 0xcd401583530be1 0xccc358811d0b46 0xae36e83030542) (w 0xac41e879d0105 0x82a015c6990dba 0xaa44ad8cdd05ba 0x13fc185866b009e)))) (q (q (q (w 0xb9c0d98347052a 0x67421282ed05f2 0x70c03189a3012a 0x3434c86dd107a) (w 0x18c17c819d091e 0x13fc14f826a809f 0xecc1d68de30107 0x144a052c04f0056)) (q (w 0x1344ad85710182 0x2cfc39f870b0266 0x2946ef853d0216 0x70c08380f70502) (w 0x20f4432834f07fa 0xeb41d9808311da 0x3436e804f0056 0x388a015c69909fe))) (q (q (w 0x1e8434086ef0e06 0x224193404f8ae2 0x1a04377870302ae 0xca433f808a8107) (w 0x3e40ab8089064e 0x13c3d0855b08de 0x23640c1894e8117 0x1a3468140a5988a)) (q (w 0x30634c8847027a 0xff40c18a6b1315 0x1b1c1da80a50182 0x306622800d0386) (w 0x218405a82dd04d1 0x8c12b885110ba 0x114406080631ada 0x22c00580e50a2e))))) (q (q (q (q (w 0x1e7404187a10ab6 0xc2c0e18c450062 0xac36386a909fe 0x20e34c804f001a) (w 0x1c0c40d824f0321 0x674176844d106a 0x84c41c40b585f2 0xa8c1fe8931103a)) (q (w 0xed440d88231066 0x281c0ab87668183 0xe142ba813d064a 0x18c01580c1106a) (w 0x2d66608083016a 0x15d440d82a30115 0x1a0417e8c750ed2 0x3caa045c083016a))) (q (q (w 0x20e041808b01e2 0x60a045c0f11aa9 0x67417340b5876a 0x1a3414e40c185f6) (w 0x914430846d08a2 0x2d442c84f30ab6 0x311401880c100c6 0x211c045881b0386)) (q (w 0x20c17d81670502 0xac36386a90d32 0xa744cf4083801a 0x91423684510d1a) (w 0x1a6401884f30ab6 0x71208fc6a9188a 0x2f941e586c70d52 0x3404183dd023e)))) (q (q (q (w 0x1da208fc6dd0056 0x4f617e8157062e 0x267a0aac00b0f65 0x52e34689530296) (w 0x13c1a3829507ba 0xbb406088350366 0x47c0318095033a 0x3404183cb0b36)) (q (w 0x20e0158699084a 0x19ac2c683cb0295 0x1b742158c450062 0x1aa400680830d32) (w 0x1a3401540318056 0x16942db8e568057 0x20c018802b10ba 0x55456c82488057))) (q (q (w 0x310407c80e5039e 0xc61b682f70116 0x1bbc48882eb13e9 0xac018815702ce) (w 0x109449883408057 0xae334802a8063 0x46008800902a9 0x20e15a838b064d)) (q (w 0x389a045c5a30011 0x26e204ac02b0606 0xae015809516ae 0x248c04ac1251b4d) (w 0x248a060c02b05f6 0x289c22b411f8056 0x30408f837f024a 0xdfc09282768183))))))) (q (q (q (q (q (q (w 0x3040ab8167023e 0x47e0158dfc8183 0x39407c82fb0071 0xefc0968f3c8073) (w 0x335c79584af0ec2 0x25416f819700c6 0x304006837f0526 0x3dc07280f9106a)) (q (w 0x304c66d414b8ae2 0x6ec1a381b510e2 0x243c36184dd1b42 0x24843c8884b055a) (w 0x15c40a5891d03b6 0x314015800d0a66 0x52e07b80e501f2 0xe40a58a77072d))) (q (q (w 0x145a01cc6b10056 0x6520a5c7ff0106 0x1b8c09981af0046 0x17442584850ec6) (w 0x42c26e8635009a 0x245c48786c30a7a 0x2484438834311aa 0xac006891d03b6)) (q (w 0x330477480330d62 0x52c22882b5009e 0xcec194405d8072 0x52c02e837f144e) (w 0x47c1cb40398072 0x47e01c802b00bb 0x42c02683fb16c1 0xd4c0c58d710872)))) (q (q (q (w 0x322408e85a30442 0x252c63e8533035e 0x1abc0518d110652 0x29dc11f87fb031a) (w 0x3ba408f837f0d42 0xe441a80c10066 0x143c53b805c8067 0xce01580390066)) (q (w 0xcc0928303072d 0x1b941ba402b8056 0xe647a842e8067 0xac02ec693003d) (w 0x3060f8897a8147 0x2f2208ec0a30056 0x47e05189a30056 0xad452b82f10ec1))) (q (q (w 0x4cc181811e8267 0x28e051811d070a 0xbf43b0802b0c91 0xdfc19481570646) (w 0x28e0518125056a 0xe208ec02b0be9 0x207401882dd0c52 0x198416385650de2)) (q (w 0x20dc35d86b7147a 0xccc0de82e30c8e 0x13542a5881b107a 0xac00f80d50146) (w 0xe608e800d0d9e 0x322435883950b7d 0xac00683030586 0x28c06e80ed070a))))) (q (q (q (q (w 0x47401c8bc7023f 0xac00f80a309aa 0xac08f81208073 0x135406a80391072) (w 0xcc015801f0146 0x219a019c02b003e 0x2c0c0d7823f0406 0x28c062800d0e0a)) (q (w 0x49416f802b003e 0x200201cc03306fe 0x1343b8803906a6 0x2c243b986e30066) (w 0x314015801f001a 0x1dbc44340398146 0x7c01c81191082 0xcc1bf800d0056))) (q (q (w 0x1adc30089de8073 0x1abc6448d708233 0x1d5463e81191e02 0xe44ae823f1412) (w 0x494015801f0146 0xcc1bf8ee50d42 0xcc04380bc8073 0x1a843368508810f)) (q (w 0xdfc351857f05ea 0xcc015800d024e 0x164c3588bc6823b 0x464172411f8b1a) (w 0x8fc5048755030a 0x494051802b001a 0x4ce019837f0d42 0x22344ae804d0ee1)))) (q (q (q (w 0x1ac463e8bed0266 0x47c04380c5178e 0xac00f81250d42 0xdfc772800d0146) (w 0x1b0c09041338066 0x21c01c81330d52 0x7c0198125023e 0xe608e800d0056)) (q (w 0x2624441809f11c9 0x27e77285091a42 0x21c01c816318fa 0x7c09282df0d42) (w 0xac019837f0146 0xb944d1411d801a 0x46469081730d1e 0x1d5404f857f023a))) (q (q (w 0x28c006823f02c6 0x49416f802b003e 0xdfc35086a3024e 0x269401c80870066) (w 0x3743b0400d8072 0x28c04a8157106e 0xcc1bf812505be 0x8fc3af4039801a)) (q (w 0x49416f80ed028a 0xe435180a305fa 0x3441b803306fe 0x42006c02b00ba) (w 0x5444340118026 0xae3618d328027 0xce4c48bd9106d 0x253201cc1430bd5)))))) (q (q (q (q (q (w 0x122043c82d01aa 0x260a04ac36d0d2a 0x21fa04fc83d01aa 0x28e10681bb079a) (w 0x215a054c59f0151 0x46642e80dd8d26 0x219c3ce89f91035 0x1a64136884b0232)) (q (w 0x212c3ce88668233 0x4641c683891036 0x19b41c741198d32 0x47643381190616) (w 0x217411c861f04e5 0x206c08c884110c2 0x474024800d108e 0x1d2024c867068e))) (q (q (w 0x146208ec85d0d2a 0x9bc7b585cd0636 0x17cc1b984510ada 0x1c6438d87950f5e) (w 0x1944108884b17aa 0x474006837f05aa 0x2fa442b866b10a2 0x18a4024881b068e)) (q (w 0x464420886110ba 0x219c04a885c8093 0xe1408e40498092 0x322478440958092) (w 0x212c607811f93a2 0x219c29a80630082 0x1f6c00686dd1036 0x4644208861109a)))) (q (q (q (w 0x13fc42e825d10ca 0x37408e809504c2 0x1aa4054404190ba 0x3b402b8152812b) (w 0x2a6279863880af 0x39407c800b1e55 0x2b74431400b81e2 0x15cc75e40418082)) (q (w 0x3b62ab8e6e81bb 0x85a08cc63501b1 0x109434689b90d26 0x2b8208ec041134a) (w 0xd4c00f8c770ab6 0x1b44ae88ef0d26 0x1a3429989b905ea 0x6ec4d282110d46))) (q (q (w 0xb541bf811d02e6 0x3405e888d1366 0x9fa036c127136e 0x1a9406385910362) (w 0x1d5c36887590e46 0x116415881f30c8a 0x7f4179828f17a6 0xdcc10a84b30be6)) (q (w 0x35410886290ca2 0x1e54392870f078e 0x1c543a6871b0e96 0xd7c36785cb0e9e) (w 0x205c4d280c785aa 0x26dc4d9800d128a 0x1b449180bd111a 0x36663280d8823b))))) (q (q (q (q (w 0x1044d2868d079d 0x1b4491854b023a 0x3d94477406d824e 0x257402480630a12) (w 0x8d476e869f146a 0x2234354810f04c2 0x15b4093800d017a 0x1b4093854b12a2)) (q (w 0x9847094049936e 0x26dc024892306fe 0x384a024c9a500da 0x2694024883f0dba) (w 0x2a024cb4d136e 0x1b6153839305be 0x374a05ec1bd157d 0x13740ac410f8a72))) (q (q (w 0xb543298118823b 0x26940248d528233 0x4862d680408093 0x4d2092c2170081) (w 0xd4022413381ea 0x1c6c3c787310bb6 0x1d4459080cb13d2 0x6f405e87490e9a)) (q (w 0x16342dc80410b96 0x1f1a01ac20d09ba 0x3ac02040458dde 0x32e2c6859b0a32) (w 0x4d611c88190e61 0x220a0a2c1d50081 0x1f9440e41578d0e 0x21f41f3887101aa)))) (q (q (q (w 0xfec240878c82c7 0x13743d186110a8a 0x1a8436781bd0b2a 0x12440e88bd146e) (w 0x10443b80d5098e 0xf9c1f9816310e2 0x4c00684ff075a 0x22f440e41639112)) (q (w 0x33520b3c88901aa 0x20720b1c68902c6 0x4c59a82611a2a 0xdfc0b1887d075a) (w 0x222c32983e50082 0x2224006801307ce 0x1fec43b417b82ae 0x22240b1887d02f6))) (q (q (w 0x252c43e417b82ae 0x5fe0ab888902c6 0x22241a383850529 0x55c0bd88710092) (w 0x216c0ff801a830b 0xa540188029034e 0x124006816310fa 0x55c444817b10e2)) (q (w 0x1b740c2817f0d52 0x55c444816310fa 0x1241d6809c8037 0xa41b988828053) (w 0x104130857110ee 0x6c44583f30d46 0x5ec43884c7030a 0x55c444800d0026))))))))) (q (q (q (q (q (q (q (q (w 0x222a00dc16310fa 0x3400d8d73023e 0x2f5c0fb800a813b 0xc45138ee905ee) (w 0x2744388295068e 0x6c41a86990092 0x47e1bf82608063 0xdfc43882950091)) (q (w 0x21ea0b1c699068e 0x6c64482cf1c62 0x21c434c8167001a 0x3354018887d013a) (w 0x222200dc03110fa 0x30a018c01b0d0a 0x3dc020409d9c6a 0xe9402583708187))) (q (q (w 0x25aa07bc0910a32 0x2f244d1416783a6 0x59e0b3804882f7 0x1220bfc6b90091) (w 0xe7c03941858d76 0x2472039c2bb073a 0x1aea0c5c2d1047a 0x39c0b3804900e6)) (q (w 0xc1c17c802c80e7 0x1452016c30500e6 0x11243bd8e790aea 0x1a0401687b10d2e) (w 0xc1c18280730f06 0x1d4466402d85f2 0xf6c07e816a80e7 0x1dda07ecf6b155e)))) (q (q (q (w 0x12a0b3ccd10ade 0x188c441418d84f6 0x52409141918c2a 0x3ba091c1a50eaa) (w 0x3be19e833f0496 0x24820cbc24713ed 0x1ddc3ea419d813e 0x178a0d2c5e309ca)) (q (w 0x14cc2d48511096e 0x225c30584f30aa6 0x28f402441ad824e 0x9c07684ae8363) (w 0x182c27985530a66 0x240a076c127112e 0x154c07686ff036e 0x49c44b860b09e6))) (q (q (w 0x287c2c58e2081db 0x182c2798553038e 0x49c07681ad112e 0x3b42ce8e2081db) (w 0x3b62a9860b035a 0x1020d6c5a50081 0x169c02041b38796 0x6560ca8040836b)) (q (w 0x144a0e2c4170091 0x71e27a856f0b3a 0x26044de83031c35 0x31d404141cf97e6) (w 0x1a0404141d58a26 0x1b3c23d85ca8107 0x36445fa41e585a2 0x25ec1d68a4283e7))))) (q (q (q (q (w 0x35b408e895283ef 0x26842b8802b133e 0x2d7208ec9a31d0a 0x2a44c441fd8446) (w 0x254c4bd869b0a76 0x2bac3448101055e 0x27a43de8331065e 0x375c1fe87490e9a)) (q (w 0x2a63668355000a 0x7bc16581f91d9d 0x3c43b285a3064e 0x20dc2798ac1100a) (w 0x14cc29d85531312 0x1a2434d895312f6 0x1b341aa825315d6 0x240417c8e8507b6))) (q (q (w 0x10a41fd831483ff 0x231c0ff87c50ea6 0x240436683550d16 0x2e8474282d10152) (w 0x10434481f68153 0x269a0fbce85078e 0x1a2c46381ff87b6 0x3c408b42039d0a)) (q (w 0x80429f883712a6 0x944c441178a66 0x27a40f98cd1022e 0x375c1fe87490282) (w 0x231c1018901000a 0x2a44cf86cb0d16 0x1a641688e8503ee 0x2a65308048800b)))) (q (q (q (w 0x49201ec0cf0079 0x32d206bc0cf01ae 0x12208bc19f02ee 0x24414441258d6e) (w 0x148410480008123 0x2b5410785cf0dbe 0xd7c367867b0ce6 0x1d3438d8749045a)) (q (w 0x61c3874f0e2a 0x1b5c29085c90c6d 0x96402382330252 0x8b430f80b71aba) (w 0x2de1ec8040808f 0x8ac04c82bb1109 0x4a610e802d0122 0x1220a0c1e70755))) (q (q (w 0x44c19f41779412 0x44e1b382f70336 0x38e07a80e30f7d 0x27a04ec3070139) (w 0x3d61e183c51bc6 0x3d428b84610011 0x1efc03d817509e6 0xa1c04f80e3013a)) (q (w 0x10941dc83c50782 0x261d683c30082 0x362c07ac56d1369 0x67e04f842503da) (w 0xc34493851d18ed 0x363a0f3c2dd06b6 0x7640f3895b0ae2 0x6bc004898f0c1e)))))) (q (q (q (q (q (w 0x3a0c4d1820705a6 0x14cc18587bf02f2 0xeb404e804b0a32 0xee4143809f01c6) (w 0xf0c02083c1084a 0x31d407b4009878a 0xb4c0d18099033e 0x2743df807b0326)) (q (w 0x3de143809f01c6 0x1ec00b80091361 0xb4c18580f70156 0x27c071809d0f7e) (w 0xee414383c5075a 0xf0c02083c1084a 0x25c40c081328013 0x1ec0ba83a30742))) (q (q (w 0xa1c071809d0f7e 0x29c05680ab0012 0xc2c169819301ee 0x38c04e87bf00f6) (w 0xa1c1e283ad013e 0xf0c02084250772 0x27c27f8de50782 0x3792004c3c3078a)) (q (w 0x1ee1e283c3178e 0x57c04c80910091 0xeb403d822b02ba 0xb41e0828701b6) (w 0xee41e180410012 0x4a2004c3c5084a 0xf1453f8e3901d6 0xebc1e1804100c6)))) (q (q (q (w 0xb602480090782 0x1abc0f08e310021 0xeb41e18041005a 0xcb2004c0090782) (w 0x14e458c402d8b6a 0x2462da86ac80f7 0xe3a04ec01103c2 0xde2b68261006e)) (q (w 0x9c07d80bb0ec1 0x1f7c4a985711936 0x28643a68707006e 0x267c4d0821d0082) (w 0xc2c21286950d62 0x2742d184f50012 0xd6c024810704a6 0x1b3c01b40a785b2))) (q (q (w 0x124212899f1342 0x27418580a70d2a 0xd6c024810704a6 0x49c01bc68b05b2) (w 0x5fa04ec0d50432 0x1b3c65640a78cc2 0x10406780bd0157 0x1240838103013a)) (q (w 0x2eaa056c68b06b6 0x14f402340bb8d16 0x24d44a989890cd6 0x33040318695100e) (w 0x16e464280bb1572 0x31406a8219015a 0x244e680c901a6 0x1c6c3a482d1041a))))) (q (q (q (q (w 0x41c0558e8b0e9a 0x124081809d06b6 0x11e65681c30d16 0x31428c8a870021) (w 0x2741468cd11d56 0x35410c856d1ca6 0x12408380470206 0x2ae093868b06b6)) (q (w 0x38f2022ce1d0089 0x814022862510ea 0x8bc4a9827500ee 0x1c9c12a8c851b52) (w 0x1a5405587330dc2 0x98434f838f0c22 0xb4410681270ada 0x7343238f6b19a2))) (q (q (w 0xc2c1ad810704a6 0x864729809d051a 0x11c345804901aa 0x2eac65684250206) (w 0x15bc09c40458d16 0x1de1c68084808f 0x16342d681b30d55 0x199c1ab891e813b)) (q (w 0xd840ab40ab91aa 0x2ee2aa80ec815b 0x2aa05ec00d039d 0xbdc3f840ab988a) (w 0x34e07c81868193 0x28e206dc38302c5 0xd3402840e38b3e 0x25e1e8809680a3)))) (q (q (q (w 0x15a075c36901fd 0xd7401e40578702 0x3b61b28ef0807b 0xbca07bc3510229) (w 0x1dd473840fb8c52 0x41e16a847a81ff 0x60a08ac1b9126d 0x4140354129869e)) (q (w 0x2d61a780b480d7 0x1b202fcc7500bd 0xd2409a406d801a 0x4ce1a68212820b) (w 0x285a014c2d70051 0x104402441358ab2 0x55e20580488273 0x1220aec41d0091))) (q (q (w 0x1054024415f8826 0x5d620d804882c7 0x102024c4190091 0x16dc020416582ca) (w 0x1f603e804082f3 0x102074c0e90081 0xf9402040e181c2 0x60e1f680408303)) (q (w 0x1020c3c3f30081 0x74c020419f87c2 0x6ce0eb80408347 0x102079c0f30081) (w 0x62402040e781ce 0x7260e480408313 0x1020e6c5a10081 0x72c02041cf8b62))))))) (q (q (q (q (q (q (w 0x74e10e80408397 0x1020c9c1930081 0x5cc0b54041831e 0x5be0b9816e82d7) (w 0x1fa0b6c17302d9 0x5cc0f4407f82e6 0x75e0b985be831f 0x69a0ecc17303d5)) (q (w 0x1984092417382e6 0x12840e58098834f 0x3ce419e41cb8bca 0x7a60ae809883cf) (w 0x249c27989110155 0x6120f5c46708de 0x54a0f6c12503f6 0x27e202cc05901ce))) (q (q (w 0x1b62073c6991482 0xe0c20f41f78ae2 0x2cfa0fdc6a31236 0x61411d83fb0e7e) (w 0x243c2a088d50156 0x209c0be891703ee 0x17fc58a821901ce 0x34417b805a8403)) (q (w 0x8045a0869500e6 0x1a642ff869d1236 0x8640fd80e702fa 0x27cc283405b962a) (w 0x69c33a405b80b6 0x2c5410c856d09ba 0x76c5ea871b0f5e 0x19440c5832b0686)))) (q (q (q (w 0x1e4438891d0c52 0x133c039800d00b6 0x37820fdc91b0d32 0x31428c8cd10376) (w 0x42c2a08b110262 0x130c0f54131809a 0x282c0298c7d08ea 0x1a7c098891709e6)) (q (w 0x1c2c2f9845103f6 0x2f5438c871f0f2a 0x76c58a821908ea 0x1e40c5832b0686) (w 0x194402d88710c52 0x133c039800d1236 0x24b2098c91d0d32 0xfec38b817f13e2))) (q (q (w 0x243c3358bb515b6 0x62c48d80790262 0x133c039800d0686 0x2c5410c86990656) (w 0x141a03cc05b10e2 0x2c5410c8571146a 0x492098c07911aa 0x310416589f70c0a)) (q (w 0x252c63e82490e06 0x341b689f505ee 0x23544fd81310a0e 0x2c5410c805b00f2) (w 0x6b452e405b872e 0x4c62ce8a5c80f3 0x247a0a1c1430bc9 0x62e48d805b0d0e))))) (q (q (q (q (w 0x166403784530969 0x44489406f8cae 0x20dc1b1891a835b 0x208c1a8883a83b7) (w 0x262055c0ab104e 0x246a0afc16302be 0x2a002c8e5000a 0xeb4304816394c6)) (q (w 0x26d459a898283d7 0x22a0fdc6870d26 0x11415b408b8b6a 0x1ffc2308c868403) (w 0x55406a82190016 0x49c10082fb05fa 0x1a1c63480f48407 0xff432882d70c4e))) (q (q (w 0x23b44d1895b1362 0xb2406a82191212 0x36470140f5884a 0x18440528d3305ae) (w 0x33042b686a10386 0x19541648c4500c6 0x1ffc22f820301ea 0xbe417b8681004e)) (q (w 0x2c09382fd02aa 0xbec21280d50432 0x1a1430340d98402 0xbdc07a80d9040b) (w 0x1ffc22f8681004e 0xbec17e81550016 0xbe406a8219024e 0x80418882030402)))) (q (q (q (w 0x93401980a481b3 0x1a7423781c30d1a 0x36c1c18cc10ada 0x35410c800b024e) (w 0xca407a8063040a 0xbe433f82c901b2 0x117c340802705ee 0x1ffc025812702aa)) (q (w 0x109406a82190016 0x80c10082fd05f6 0x29634289a08067 0x804019800d0409) (w 0x81674289b481b3 0x80c019800d01b2 0xc0c35840338402 0x34057884881b3))) (q (q (w 0xcc10080d90402 0x1b142b689ae815f 0x1a0401386c10d8e 0x80417d82fd02aa) (w 0xcc06a8219024e 0x1cdc16b8dac8067 0x3c2435640d98026 0x9c17b82f901ea)) (q (w 0x1ffc230845f0d02 0xbec17e81550016 0x35410c81270402 0x362013c0af0066) (w 0x24943fa88d9018e 0x380c3a7871506e6 0x56a019c3b3188a 0x22c10c40af8ab2)))))) (q (q (q (q (q (w 0xbec17e815501aa 0x22e1008027024e 0x3d64d188a7133d 0x80e4da88a7135d) (w 0x156c1b9815b12b5 0x2d143a7898f0e2a 0x229c16b8e0311da 0x70c62280d50432)) (q (w 0x56c34689b082b7 0x1a0407a8c450406 0x49c17d82fd02aa 0x9c2c682f7188a) (w 0xbe421282c900c6 0x8640cc808b0402 0xbec17e815501aa 0x9e1008027024e))) (q (q (w 0x22c013800d1379 0x3df448440278402 0x9c0458e8482b7 0x1be26c806e804f) (w 0x395a045c0e90651 0x6663588c89036a 0x3020b2c1650325 0x395a074c0e90186)) (q (w 0x268c181802d1922 0x2684342800d03e6 0x62463a4193801a 0xe04111832900ae) (w 0x15c2ba80a480af 0x88c19481871346 0xe0417d82fd0ec2 0x10940748027106e)))) (q (q (q (w 0xca40c389a31b32 0x109407483810446 0xbf43b08027106e 0x61c35741b585f6) (w 0x21b444d89a30c8e 0x254c6b6871509ba 0x26c21488150e9e 0xe14042899f0d9e)) (q (w 0x14168834d1342 0xff41d881b51106 0xbe441b88e51202 0x64c212802705ee) (w 0x27645be814c836b 0x174411689fd0aea 0x1eb40d78d990baa 0x46461e81590f56))) (q (q (w 0x53632a86cf09ba 0x3664065849502a5 0x1b3c61e8159035e 0x39240ae827a8197) (w 0x6be02c815303de 0x26424b815d0319 0x135c0d781a30276 0x3a9c038846b0196)) (q (w 0x294404d88e50076 0x5344a988150af6 0xec419b83251106 0x2144cf86cf0326) (w 0xe1419181871346 0x18c0da842501d2 0x3662065c30b1dde 0x15ec0d781890a32))))) (q (q (q (q (w 0x36642c68dc88277 0x4ec4a984dd02b2 0x239401d827b0096 0x220c06583fb07fa) (w 0x64c1d88337064a 0x268c042899f0d9e 0x3a41c28323030e 0x3bbc03181b5084a)) (q (w 0x32e4418ee10616 0x68c04c815d01dd 0x268c0c38dba81df 0x17a40c480588277) (w 0x4ea02ccb2f0ae6 0x220c0c980050d0a 0x32c4d0842501d2 0x268c0c383228197))) (q (q (w 0x88c10d87608277 0xe046cc813a829b 0x109407481b50196 0x356c0b080a482b3) (w 0xe0409d81590eea 0x6d421280e90196 0xb5c3d38b3e8197 0x330c00989890d8a)) (q (w 0x24041fe86851342 0x4ec1918c37016e 0x3040da80e90326 0x31144728253084a) (w 0x5660a680cb106e 0x2684342825b1345 0x3040ac831901b6 0x56612984250196)))) (q (q (q (w 0xc9c06d81870cf9 0x6d40748159064a 0x56612984250196 0x5641b486850275) (w 0x62621280e9036a 0xfec4f88c390bf5 0x11a444d8c690f56 0x156c4c486910c3a)) (q (w 0xb5c4a980ff0ada 0x268400986a70caa 0x3bb409d83ad0312 0x64c129815906d2) (w 0x30441b81b501d2 0x92209dc4250196 0x4027836d0c3e 0x2d429e8953183a))) (q (q (w 0x1c5466089d90232 0x165c2c7872513fa 0x3d43a5874f0b1a 0x24d440381c30daa) (w 0xd7c21280c101d2 0x220c16880cb106e 0x19541e486a90276 0x26844cf86c50326)) (q (w 0x23941fe81328003 0x15b40a48a351312 0x30407480010242 0x4ec44184250196) (w 0x64c1e489a1133e 0x17c02481ca8003 0x109406081210ada 0x19ac4a9404f9342)))))))) (q (q (q (q (q (q (w 0x1d3438d8c851db6 0x2394103804f0daa 0x18c05b8ee9064e 0x3040da80e90002) (w 0x220c0658837084a 0x26844cf81930276 0x13e0c3825a8003 0x304000805f9346)) (q (w 0x302000c4250196 0x1a1421280cb00be 0x16d472b40018002 0x5ba02fc9a30b46) (w 0x71419f40b58356 0x17e342805e8197 0x77406580b5067d 0x118c0a684ab0222))) (q (q (w 0x3746e08517016b 0x3c417b80d301a2 0xd4405681db11ca 0x17c0008425068e) (w 0x34c05a8dc081d3 0x2d61c080f105ee 0x1d343de862b0d35 0x268c762890101ee)) (q (w 0x15bc05a88e50d0a 0x145c28985330ae6 0x20400083810eea 0x2d602f80f101d2) (w 0x15cc2b78d6d1649 0x14ec09b40f58a66 0x1ef412c869b007e 0x574214874d0e36)))) (q (q (q (w 0x12c13d8ba107f6 0xcdc10380f50a32 0xb44002836b1b82 0x20144c480b51106) (w 0x41e3842501e2 0x3a402f80810326 0x3a42a18e2c807f 0xf1c746874d0f7a)) (q (w 0x20400081b90326 0x2d601f88371106 0x154c09a81a901f9 0x1e047428a791522) (w 0x117432789110322 0x262427985590a22 0x1ef41428953016a 0xb440028e8d0e9a))) (q (q (w 0x64c1e384251106 0x6e4074805f0102 0x16000803f106e 0x121c07581230bd5) (w 0x37c00584890916 0x26240a481df0dfe 0x14cc05d85430aa6 0x1401f883700be)) (q (w 0x10c416b899e816b 0x40409787070e9a 0x6e404083c70a56 0x1f0c29840bb89e6) (w 0x1a0c2f681b70c42 0x31400580bb0ab2 0x9c07480810326 0x401f88370372))))) (q (q (q (q (w 0x267a05dc4f3016a 0x2ec5a8862b1652 0x6e402f8193078e 0x2d4000803f106e) (w 0x3a1402f8dd88177 0x342c54885aa81bf 0xda40a78197017e 0x37c480812911ca)) (q (w 0x45471d861b1d0a 0x2d405d8989133e 0x20dc01381b9000a 0x41e3805f007e) (w 0x1a640f980810326 0x356c57b8760800b 0x2884088836d05ee 0x181201fc0051342))) (q (q (w 0xcf44fa817f0582 0xfec01f82f706da 0xf1c04281bd085a 0x64c4cf82d70002) (w 0xfe00289a106da 0x270432580430481 0x19ec1188483021e 0x13743ae87870f56)) (q (w 0x1504234856d1a96 0x2c30e8d190202 0x34c0688a2112a6 0xfec5ee812b0192) (w 0x6e41af842d1106 0xfc41b80c103e2 0xb5c00083c7084a 0x144d08193133e)))) (q (q (q (w 0x11c4378405f8a36 0x220c09580d10d06 0x109441b80c106be 0x146c17b80051342) (w 0x15142bd89528103 0x27e410c8a1d0b2a 0x20404281bd016b 0x402f87510f1e)) (q (w 0x144d0836d133e 0x1d443c780b480bf 0x4042803f037a 0x144d0836d133e) (w 0x226c54588e0807f 0x27d42b8861112a6 0x14f433b89a3146a 0x26844cf82d7078e))) (q (q (w 0x40dc8193000a 0x1d3c4fe871504c2 0x3040dc84310e96 0x109402f803f106e) (w 0x267c16b8001078e 0x144d0836d0326 0x10944a580c0807f 0x2624582805f9342)) (q (w 0x144d0836d007e 0x254c52c8882807f 0x1e3c2e5807b069a 0x19dc3e987d10ea6) (w 0x267c16b89a30b36 0xc54031407b837a 0x254c3d183fb07fa 0x27e410c8a1d0af6)))))) (w 0x214582898900f6 0xb5c00083c7070a 0x64c00289a1133e 0x3dc03f11ca))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,99512513732636),(1,136347495350312),(2,99513923305537),(4,4362575925),(5,959366237305086017),(6,16711589932),(8,119860458881089),(9,917544),(10,1384560),(11,6936768498718703976492),(13,136901345738792),(15,14228562004),(16,136902687375456),(17,13423386765),(18,8117535783462223265888),(19,12013019161),(20,111530380237669492146413597),(21,8658067553),(22,1139527817471950892),(24,99517077626920),(25,272256135907823835022843100757934009983001),(26,104089262472216437929948772288926076218171382842337805203189112873),(27,9335011851584909254700),(28,66498890009094884722647136),(29,824258248886706329),(30,11363433064927097757721),(31,824258246201868353),(32,8117288053044910587932),(34,4362510361),(35,8117526766917120106592),(36,12819325103),(37,108312969625746),(39,139102516584476),(40,11437445232199628939305),(41,9335025395928628002912),(42,1121513418694000742),(43,4381527891555994416702531077971996),(44,527423212047224700747528577052),(45,16711680064),(46,14228562021),(47,7932928697597480960065),(49,1523770),(50,900812294115631236),(51,136902151143577),(53,26599578080275078760833043),(54,35394590075937753811403797627438374956),(55,128452095013248739093880861),(56,7969817698090406297748),(57,12080578612),(58,16711581748),(59,136900540309600),(60,986407079945338908),(61,815235653784338497),(62,112709404557340),(63,918813498284212253),(65,7859263338287885090860),(66,136901546942560),(67,954873082366459969),(68,103915995889692),(69,6936804533563036999708),(72,139104060350669),(73,96718234970215893875105821),(74,139103052759068),(75,869299194237984937),(76,11678236816),(77,38689426549713732821688361),(78,940901230867312222064534618177),(79,1135023664531472449),(81,29319144589005041095122969),(82,16644022372),(83,1556591),(84,1581243),(85,1116998272919207993),(86,92367097438265),(87,7933059333877948391557),(89,1139531664420413589),(91,103916399665180),(92,4415679593490701402746927489742404079704997894),(94,12147687468),(95,117658147291287),(96,116561118691428),(97,117110136283164),(99,18777394204012222819145922218060619782),(100,855784546662424678),(101,842274297670418582),(105,959367338091946117),(106,5704785945),(107,1139445893653798933),(108,2434050102477029672684164038762521),(109,1121498024188772392),(110,7859218299542832488601),(112,99515802738716),(113,1139531115201470560),(115,1121513416546263104),(118,89464975092337560468619289),(119,455617249381033367099914633244),(121,99515802624028),(125,111225898279995991528939561),(127,534854479650705149092980662420),(129,2064437),(130,279807698175922012762839293993),(131,794796195016860868975484313641),(134,1121514519010934953),(137,869299194305110197),(139,479164098200922444845710854575112971329561),(140,111225787599524400567001129),(141,138555109081189),(142,5111704550476260482067504424132649),(143,1121513418157105248),(144,121510329843740),(145,66498779211523657947078752),(146,238),(148,316938946591980946557893869593),(149,7896030721796641939608),(150,309519165702428374188352053273),(152,986407079945338976),(156,12953575607),(158,66498779207029954796863532),(159,131403519107230),(160,57430876315714855227310125),(161,8117540271666809184352),(162,88520954478620),(165,66498779274588898083373100),(168,106114751537196),(170,729666712316706881),(171,12953575611),(173,9297996782744185086015),(175,12953575568),(176,616558522612475122111766233220),(177,64382236699012566925615169),(178,66499000599466993064706076),(179,9335034403127479705696),(180,986391685037711405),(181,837756402512576541),(182,981871590588432413),(185,9298023808194400591901),(186,12819325087),(187,1581239),(188,121510330736668),(189,16913170532),(190,136903627808937),(191,1949886),(192,106115557138460),(193,139101174472732),(194,190),(195,139100905971740),(197,1572928),(199,864779649342513181),(201,12147523628),(202,8117414157133011845148),(204,139100838199324),(205,869299193969549478),(206,1135023667216056444),(207,139100906020892),(208,139100906020908),(209,88520954880028),(210,8117549295911714947156),(211,111),(214,119860459208856),(215,2408754099040267733818742752722175188036591644),(216,63),(217,106113677795356),(223,1121513417486016608),(224,544758907138968248728580948104),(226,12819325111),(227,986405426651365472),(228,106113677910044),(230,121510732496924),(231,121509792972828),(232,106113677910112),(233,139100904849436),(234,66498890031614534005981228),(235,8154442781860312129565),(236,7084274890715557535773),(239,118211795402848),(240,139104127393836),(241,106113677795424),(242,2292162378419719047775853224468509),(243,7261573110939566468578862659461193),(244,105015642669200),(245,76170185777458886855893053),(246,103),(247,756695457980252205),(249,2031828),(250,174243349399718708133714199318589193093145),(251,136903493492905),(253,1135013219238117477),(254,7121289988698977501317),(255,139100771754029),(256,12080128025),(258,16913465468),(268,1736788),(271,911162558709718157058575278097),(274,130303202009132),(275,1139510222467006508),(278,3383639),(282,1139527816263934048),(301,139102516641820),(304,136903493353568),(306,139101174472748),(312,855787295844098092),(317,855785096552423587),(326,15906594861),(331,1117008714118381652),(332,139102919295072),(333,136903493492920),(338,9335169524311379607596),(341,111225898279994892218925103),(345,6789217052025824952348),(350,8043699249428669407289),(372,139098422247448),(384,6936791021114149085228),(385,139100905971756),(388,1139527816263237676),(391,10957636226550998532116),(399,7859159751646956953644),(400,1139527815860584492),(411,6789217063026914648109),(413,887308643468460076),(441,111225344823623436009480237),(459,16913006656),(516,33550016045297714216435718),(561,112163609419908),(568,15235039335),(569,1121506821087338598),(571,7140254970161464499737096033476677),(583,139102516641970),(589,15235063911),(601,7221280614359363798183568682098724),(609,128108339978342),(621,4103511359879034376757658085426249045511487494),(659,1121523864859893862),(660,1139527813981954144),(675,34154847867463557793947673),(693,119311307448416),(694,136903762026592),(695,119311307055200),(700,136903761535072),(724,121510330736736),(725,119861063262405),(741,792320314347832159134009368605),(754,120960775880800),(755,120960239009888),(770,131407277252710),(800,136901547073638),(801,106114751733918),(810,8389500973),(818,2292162378419719047778052985954329),(821,136903493492838),(827,14020088508101597437981),(851,1121513418694000809),(873,115460667646055),(875,14647012050793696116740),(878,136903493329049),(879,27404360062709431466254141568975897514718521327620),(880,3481897),(881,3547417),(888,136901345747046),(889,215421515808933400127878594564),(893,257522661737771761182796259363),(895,118211795796064),(899,3449113),(900,11275149415),(904,3481929),(905,3481959),(906,3481969),(909,3449129),(912,3547433),(914,3416365),(916,3547437),(920,732894659248524234065264844838),(923,4427605922996132577305),(930,2048704128861886609078791503609881),(937,3547457),(944,89070240825444),(954,7859263336088862007444),(967,3514721),(970,3416421),(971,3449189),(980,8375812720143709413478),(991,1134996176338190460),(996,17281749012667219031494766579553607688),(997,15235113063),(998,1139547607473234089),(1004,1121524407165812776),(1013,2292179711696774761222180664901661),(1023,990909029164671124),(1025,99135754568056224639819793),(1034,1121506820281802854),(1050,1121513417821560985),(1065,9187523500927552987201),(1078,911162559152462532824600518697),(1079,31133566390147654909009961),(1101,911158025053409143213663985712),(1105,65289853472988117662507161),(1118,136901345615968),(1119,119860459110452),(1133,995412627851837494),(1145,136902687793254),(1153,115461003173990),(1154,883923342897642492283918254105),(1160,124258908299445),(1175,812122821726034709945124069384),(1189,136903627808952),(1202,111528129518700475678326816),(1206,136354073247864),(1209,174243349257724507631687205824524741615648),(1235,16980082733),(1236,139101174407213),(1245,1121513418693976233),(1246,16913465464),(1249,13208377720715449131055),(1250,12618009843414642122777),(1256,139104060186805),(1268,3383607),(1271,31132238197548901095252000),(1272,3383655),(1277,136903493345433),(1278,3416445),(1292,792320314938127971691268382745),(1293,911200035963551054071419379757),(1298,792320314347832162432544219161),(1299,959370087072440467),(1303,1121523864859746457),(1306,136903694672053),(1307,833265447134494760),(1308,139102986444981),(1315,977391630326628436),(1316,1445689569004937238),(1324,136902687924377),(1327,1121506820281933977),(1340,2596448042192239105996070062522400),(1342,14227898421),(1343,1736757),(1344,88521357598816),(1347,16980222149),(1352,139102919499930),(1355,1736884),(1382,1135009365041324077),(1383,136902688022697),(1386,111225344855152483302383633),(1388,124259244089522),(1402,792320313167227029267520266281),(1403,855785096552456355),(1417,2292130184724847454198364400459796),(1421,2150175607069896720337866078683142),(1422,9150431803264070909976),(1431,7859159753297432559769),(1433,136903493230745),(1434,136903493427353),(1439,11437373172956122243097),(1468,92362533871653),(1495,9298280537558256238664),(1497,693275741660924309344107044884),(1507,16912449621),(1508,14228103268),(1512,255041944922841808748360679444),(1513,742796666782169733297973993489),(1514,732894658104826098746225098777),(1525,16980344941),(1528,105564995911839),(1532,1121496924676415511),(1541,614076294861681134167680811156),(1561,75262569062026832405233688),(1568,1121496924677243028),(1570,100059920670745),(1576,139104060399829),(1584,136903694753975),(1585,136903627808966),(1588,18777536198219978401174215792364224537),(1595,16783288479585856710620094892066676758),(1598,128106527785063),(1602,89464679944441726964629529),(1604,16980222140),(1608,139102919499964),(1610,911162558709727160407928733737),(1632,1121517267924459668),(1633,1121514519010910377),(1640,139103053717600),(1646,138547122937921),(1648,864783497632882741),(1674,309519165960682791220285775897),(1677,8539518425368019362344575426658329),(1693,871548476862218111511356252177),(1701,15237474524030059487254),(1718,13422633001),(1725,138549740216360),(1727,16912908412),(1731,138555109081197),(1732,12080586852),(1733,1474681),(1744,1121499673456353443),(1745,1135012122008674428),(1746,138550545711205),(1750,26296534919090384597655577),(1760,824258248618221716),(1763,65289853472984818926297241),(1776,139103053717532),(1782,1736816),(1786,1139547059999383672),(1792,792315780876008606474164371481),(1793,792315780876008606474164346905),(1805,1139547059462307960),(1820,121510330073116),(1833,139104060350560),(1834,9335034389382376636596),(1835,14631403620),(1849,9150400305012298367096),(1864,96718788228421267818389545),(1890,1139513522411446420),(1899,9150431836807028220024),(1901,89464680079549716725309476),(1903,16711614553),(1910,846777347407683732),(1914,1116976274834137129),(1924,15906471981),(1939,9297983254902872915992),(1954,21269757553240968934262071898373619720),(1965,9335029899526711738549),(1973,139102516641888),(2000,139102852186212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2180910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x19840bf83fb167d 0x15b434f86111436 0x1d244f489a30cee 0x1d3c38a874b13fa) (w 0x6e44cf82d70862 0xf6c2474081878e 0x9c21280c10102 0x23946d68063188a)) (q (w 0xb5c03d8837007e 0x40c989a1133e 0x48c2f34081800a 0x21b40ef809d09ae) (w 0x179a04ec6550cee 0x33440298123091a 0x14e27981df0dfe 0x268c02f80b31981))) (q (q (w 0x156c34f8611013a 0x1c5404089890e6e 0x10c43a589fd0e9e 0x20dc0dc82d7188a) (w 0x1ec21280c1078e 0x144d0899f007e 0x6b202fc1930002 0x268c02f85a30b6a)) (q (w 0x156c34f8611013a 0x1c5404089890e6e 0x10c43a5874f13fa 0x20dc06081b9188a) (w 0xf1c212803f00f6 0x26844cf82d70002 0x262201fc193000a 0x240402988e51b5a)))) (q (q (q (w 0x8d4429856d06da 0x268c41b80c104c2 0xfc36786c5117a 0x144d0899f05ae) (w 0x621281930002 0x395a002cc911f41 0x1abc01fcc89051a 0x246c1f3800d00bf)) (q (w 0x13740fa407b8002 0x28e464481d68103 0x2764e883e7051a 0x268c1bf8a271791) (w 0x2ce000891b00f6 0x254a05ac07b02f5 0x19544cf8d150d4e 0x30613080b48177))) (q (q (w 0x346000891b06fe 0x1d840fe80f91791 0x448d8da10166 0x20da059c07b1346) (w 0x60405a8b350176 0x3406880b3075a 0x268c000891b06fe 0xa6c5e440b380f6)) (q (w 0x1f3c38a811912a6 0x448d837f0cee 0x267c00680b31106 0x47205dc07b1346) (w 0xef43ff85150b1a 0xacc34082fb0096 0x289c06183230652 0x3405d8181016a))))) (q (q (q (q (w 0x268c000891b06fe 0x304059888300f6 0x294000891b06fe 0x29609c811280f7) (w 0x652059c17711c9 0x17a03ec17900fa 0x246c03d89a307ce 0x3624000c1930002)) (q (w 0x46288a9680bf 0x434b88c680f7 0x2d4048897a816b 0x41203dc07b1cae) (w 0x10cc441817f0cc2 0x1a7c35181f70c22 0x19ac4cf8001118e 0x2462b88c6111ca))) (q (q (w 0x6641db80a900c5 0x2a61d68001118e 0x2a5a05dc2390e61 0x9940f08e571922) (w 0x19a060c07b0002 0x17e02f89a10002 0x254a033c001152d 0x60c2a380918122)) (q (w 0x446380671ed6 0x26844cf805f106e 0x19aa068c8830182 0x1ccc4a986e10176) (w 0x231c1ae803d0146 0x96c01ec99f0002 0x220c41b80b512f6 0x35b43358a7c8147)))) (q (q (q (w 0x220c00088c70e12 0x25ec01e81828177 0x20dc05d80b50146 0x220c06089a100be) (w 0x35c187403d81a2 0x25ec2b8895317aa 0xf44728c61016a 0x10944d0899f05aa)) (q (w 0xd740608b790152 0x4463805f106e 0xf60008d8b1106 0x268421280e700cd) (w 0x98453e405f807a 0x26841c48001118e 0xfc0604067807a 0x2f44048403f80f6))) (q (q (w 0x304320834b0216 0x2d44bd894b1312 0x33c01e89a10712 0x17c41b81830376) (w 0x4463803f00ce 0xf60008d8b0166 0x71a01fc1d30331 0x394c0f08e570286)) (q (w 0x26842bc808519a2 0xf448d8045106e 0x231c53f8001118e 0x684002405f8002) (w 0x3252002c0b512f6 0x1444798953034e 0x27a438a80051202 0x24c16e87490e9e)))))) (q (q (q (q (q (w 0x27ec59988e51106 0x17c36780b512f6 0x11441b89a1133e 0xf448d8001118e) (w 0x160008d8b007e 0xfe2f28a8102d5 0x12fc25d80390a31 0x15e46688e531e12)) (q (w 0x20dc4d08085152e 0x1400088c7008a 0x46c5803d1236 0x1460cf89a68073) (w 0x254c01a8beb1135 0x1c6c38a8edb11e6 0x2449a874d0e9e 0xe44cf86cf05ae))) (q (q (w 0x2de444189fb11ca 0x1a7c30880051666 0x11441b8a7f0aea 0x246c4d08001118e) (w 0xff44804009807a 0x242e58e9100a2 0x27ec59988e51106 0x231c022883714fe)) (q (w 0x1b3c00282d70002 0x246c01c89a1133e 0x7b43ec4005807a 0x141a383590d42) (w 0x246c00088c71342 0x40c0008d8b007a 0x1792000c001118e 0x4046a540058af2)))) (q (q (q (w 0x2004c2ff0196 0x1a1c00040358d1a 0xf602d891e8073 0x1ac2028c69500e5) (w 0x26d404a805b830e 0x26ba02fc073117a 0x1c246b686290042 0x1a5400040678002)) (q (w 0x1a1c01a805f00f7 0x74c7b540858002 0x24e346819c8123 0x24144ac40a389fe) (w 0x114431482dd0be6 0x26bc6c3856b040e 0x754605814b1076 0xf40618089001a))) (q (q (w 0x405182190242 0x114346883c8147 0xf400080a300e6 0x2a602280728147) (w 0x16e04a82e900b6 0x256042803d0146 0x20f2051c0f302a9 0x1a1c04a40b385d2)) (q (w 0x6fc47440958002 0x3b6c5d740b5935e 0x17cc3cd872117aa 0xdb428c88ed08a2) (w 0x26c403986510186 0x98434f804500ce 0x26d405981210ada 0xb4402d8035013e))))) (q (q (q (q (w 0x2541088085007a 0x19e00086870002 0x6c04ac6871111 0x21c440e804510d6) (w 0x19e000808500ce 0xd7c01a805f0165 0xe4033803d06b2 0x7340e782bc80bf)) (q (w 0x21c405688890036 0x2b40028888810b 0x1cc6708145010a 0x21c405688890036) (w 0x9c2002c06700be 0x1a4c10c405f838a 0x216349800080cf 0x144000409f8432))) (q (q (w 0x11c543816680a3 0x3c44da81c719a2 0x27c01a8051117a 0x2b60008687008f) (w 0x2ee34682010165 0x29e1fd80a701f5 0x442d585a90a31 0x3bd2060c56b0262)) (q (w 0x26d2065c34704c2 0x1b6006806d0606 0x109c0108d1b0e99 0x33e168821110de) (w 0x33a068c54118ed 0x35e11a88ed0362 0x1d140678053129d 0x32c00083fd1b5a)))) (q (q (q (w 0xf1c16880b30372 0x1462067c56d0d3e 0x3dac784831b150e 0x33c46d88ed1ca6) (w 0x862b686a30042 0x23b47b5831b0181 0x18c01089ef18fa 0x15b434f86a301ae)) (q (w 0x1b41e381b90196 0x2ec01a80b3004e 0x1404f80ad0002 0x944c640218316) (w 0x8d40318dad13de 0x6e44da88eb19a2 0x36b44c540c185a2 0x26c411a805300c6))) (q (q (w 0x15b434f8021016a 0x9c03682d10182 0x405d80350166 0x62c04f80ad000a) (w 0x3419089b48043 0xa3c13c86f280a7 0x2c4c39280cd17a6 0x1504068871907fe)) (q (w 0x8440dc8c850e8a 0x2d632883c705a2 0x2d44ac856b0349 0x13fc0008025131a) (w 0x33440df893d0196 0x394c146823500c6 0x6fc4da89af03da 0x2ec01080530166))))))) (q (q (q (q (q (q (w 0x2b401a809f0002 0x434380050316 0x6c03d8074800b 0x1404a80050043) (w 0x14a401f40058002 0x22a012ccd10ade 0x36c130403f8112 0x1cc12989bd00eb)) (q (w 0x27c00080470d2a 0x94548408b800a 0x784039803702ce 0x1aa404880530612) (w 0x8d403140259ca6 0x1141a7807301b2 0x94c02382e900b6 0x27c0458025000a))) (q (q (w 0x2a417440258316 0x94001807700ea 0x62c00282530116 0x58c7764005813e) (w 0x1a1c002402586d2 0x47c08d40058002 0x14000809f00a2 0x4fa01bc0010d0e)) (q (w 0x11e21d843903a2 0x10cc0ab82991ca9 0x3415289d080a7 0x269a029c05301c6) (w 0x1401b80530866 0x140bb81850072 0x16e01c805080a7 0x542023c04702fd)))) (q (q (q (w 0x27442208c891e12 0x11c0af805b03c6 0x11e0298037000a 0xdc02383e700a1) (w 0x160008687000a 0xde17c80b70749 0xc040a3807d08c5 0x15cc0418517165e)) (q (w 0x11e04480f103aa 0x65409e8147007d 0x145c2b98023008e 0xc7c078808303aa) (w 0x34ec36f40238112 0x6ba01fc4770a72 0x41c4ad40478ae6 0x56c04d8af5102a))) (q (q (w 0xd344da89b100c6 0x3b6c02a405391da 0x7943a6895b0e36 0xd3402980b70b96) (w 0x20d410882d111da 0x26d44d88cdd070a 0x68c0f4827a80a7 0xbdc02c804703de)) (q (w 0xfa023c0f11b82 0x12cc02080190b1a 0x19405082910be6 0x1ca43ca878f003a) (w 0x1eb43da8153045a 0xdcc07787ab0f6e 0x5c4023895b18fa 0x250403c80b700c6))))) (q (q (q (q (w 0x33742ba821105a2 0xe1419b8835075a 0x26c43288a2f0c22 0x370401d82f7136a) (w 0x3c4000800500a6 0x5b404781408033 0x14540a984f503b2 0x9ec0f7804b003a)) (q (w 0x3c9c00c81731b46 0xbdc01d8dc100e2 0x15d41c2833700a6 0x405e89b5106a) (w 0xe5c6bf80f1000a 0x1a1c01a883d013e 0x660008d7b0002 0x233c00686871369))) (q (q (w 0x764908001008a 0x1d4c3d780a71449 0xee168879b0f2e 0x15c42288e390a31) (w 0x18a4328808112b6 0x17ca01fc2111362 0x233c061803f0076 0x19441af82d1008a)) (q (w 0x337410889b10c52 0x7bc27980ae8077 0xe9c1a281f9017e 0xfec4ad822f006e) (w 0x289407682550726 0x1d4c3908323064e 0x29e43e283ad159a 0x1b3431685530d36)))) (q (q (q (w 0xb44108803b136a 0x67400080c3003a 0x140e18027024e 0x248402288cf06be) (w 0x81201bc0350032 0x7400c403b801a 0x31c4d8401d806a 0x204c4a08037003a)) (q (w 0x1400080351242 0xc4435401d8032 0x74438888b008a 0x38405140198032) (w 0xcec0b28010803b 0x52c35a8c0b044a 0x346f080c30046 0x2f2008c303005a))) (q (q (w 0x8e000805b0d0e 0x16c0118187134d 0x259407d40318032 0x4940c2866107f6) (w 0xc41e381bd05a2 0x8c000818b0d9e 0xde6f68031800a 0x16c01b86dd135d)) (q (w 0x434380311072 0xde0068df48063 0x2b541d981170811 0x1ebc218842f0ce6) (w 0x1e5c3a986e30f1e 0x81c2f9879b0f32 0x2c0a58c0b08a2 0x191c15284f51206)))))) (q (q (q (q (q (w 0x1b3c0e180370d6a 0x49c036832b0606 0x35410c80270d52 0x114039800d101e) (w 0xdc039403f807a 0x42426d4041808a 0x1d3c3838715025e 0x18c1d98a190e9a)) (q (w 0x11c411380c500be 0xa942c184f50d06 0xfc02086b50c8e 0x1b3c1af81c30a7a) (w 0xb740008629000a 0x49c03680110606 0x86401380190d52 0x34407893d01aa))) (q (q (w 0xc401e804500e6 0xfc29987a8808f 0x8640228073006e 0x5a01bc03d01aa) (w 0x5ac0468bf100fe 0x3c003805f0b16 0x1ad415284710936 0x244401b87cb0082)) (q (w 0x440168047052e 0x140368303001a 0x1cc1af8027024e 0x86400c86a9008a) (w 0x4314803101aa 0x1ca003c03d05ba 0x35410c8045009e 0x11142f9400f807a)))) (q (q (q (w 0x1d2c0178795018e 0x3c1e385cb1e8a 0xb7400382110ca2 0x6400086cf0c52) (w 0xf41af80050386 0x3470d40078062 0x130c293400f8606 0x42c4c58c6315b2)) (q (w 0x19ac4ab855118ee 0x7fc03140118002 0x70c013801113de 0x844168835f000a) (w 0x40228073001e 0x3445fc87448023 0x3d6c4c5895700c6 0x28d41b6855b0ae2))) (q (q (w 0x140e1801111d2 0x3c10882d106be 0x26bc000804500e6 0xf406a8219000e) (w 0x1e01c80310032 0xe400380211111 0x166c1e586aa800f 0x20d476b40118d8e)) (q (w 0x58402b8dc6802f 0x30c3ba857514b2 0x28dc08d8019800e 0x27c000800704a6) (w 0x9c191402180a2 0xbe12980db1866 0x20f44c781c30251 0xbc05b80630d1a))))) (q (q (q (q (w 0x94c66180db03d6 0x2922018c0c30d9e 0x1cdc700810b0362 0x26d441d80ab0792) (w 0xcac04f80210062 0x4002800704a6 0x14401e802305ae 0x400c80668043)) (q (w 0x94c01080030706 0x32200cc051000e 0xfec4f8898f03ce 0x3fc63487ab0ab6) (w 0x256c013862706e6 0x7ac346883d11da 0x6404980c30d4e 0x14401080030706))) (q (q (w 0x14000865105ae 0xf4011800704a6 0x43438007002a 0x400b80668033) (w 0x368400e4021830e 0xc2c1298b1d1866 0x13c10c401d830e 0x144010801d01aa)) (q (w 0x1a1c00c8007007a 0x5400340198002 0x3746fa81c0803b 0x86452380f11666) (w 0x1c1c08061010a 0xff44b9402180b6 0x3b14001895900c6 0x21410c80f11666)))) (q (q (q (w 0x7436782d70042 0x1c12980010702 0x8c1e38005037a 0x362010c05b0032) (w 0xc641d8003069e 0x1c1c0628bb30e6d 0xd3c1e38e030e9a 0x54567883b0006)) (q (w 0x94c01180190042 0xde02d8005000e 0x26405884e712d9 0x1a41d281750092) (w 0xa3c148816904ea 0x81c1318e7304ce 0xf6c01b8ec5064e 0x1d2c392803100c6))) (q (q (w 0x20ec1a780271c06 0xf1c1298acf0006 0xb5c0008651031e 0x6402d8021002a) (w 0xc60118005000e 0x13fc04386270fd5 0x25641a78664806f 0xdca001c0031076)) (q (w 0xcc41680298052 0xf1c001812b1b42 0xc92019c06304a6 0xa441680270da6) (w 0xcc005802f0eea 0xe0c320817d0f9a 0xc401b82190006 0x8400a865105ae)))))))) (q (q (q (q (q (w 0x1400382530002 0x16c00c8023078e 0x1d4c0d8842c8007 0x297c4da80110fa6) (w 0x641e381bd000e 0x4328800300b6 0x7416b80050d9e 0x1a3c0ce400b8046)) (q (w 0x26ec08d401189fe 0x400580110432 0x2e001805b000e 0x5c2ba88a302e5) (w 0x263a008c6930432 0x32408681730012 0x1d4c7008c45004a 0x31a43d587b707f6))) (q (q (w 0x256c2a8862706e6 0x8641c183c7107a 0x1a3416b8651006e 0x2c00a89bd0022) (w 0x1400380010006 0xe402d80190046 0x26a402d40038316 0x2cd402e40078006)) (q (w 0x16c003868d136a 0x2222004c0010006 0xe4004400b8036 0x1a8c2b88c7c8013) (w 0x57a008c37f0d42 0x60421c84410366 0x18c0ab8096802b 0x57c0e4843a802f)))) (q (q (q (w 0xdec00a82ef0c86 0x20ca00ac00b0302 0x7c3318b1b02fa 0x87c33882ab0bae) (w 0x1e3c26e868f00de 0x1f3c3e8882d0e2a 0x19dc2cd8acf0a66 0x1f5c41e86a30056)) (q (w 0x184c328883b1052 0x10c36b80b88033 0x1c4c49788031386 0x1bec4e287790e22) (w 0x1374085846900d6 0x184c409895b131e 0x1a4c00f817d0d1a 0x4b4492401b959e))) (q (q (w 0x394620401d9282 0x2bdc0cd87bf04be 0x2f1c4c1813901a6 0x1a34010c37b11da) (w 0x2b3c299801d0036 0x18c08d86a10d46 0xdec00c83ad07a2 0x2362011c0150016)) (q (w 0x7400d8021025a 0x1a843518acf0a66 0x5400c83bb0236 0x8c052800b06f6) (w 0x4e009800b002e 0x1a4c4da80111305 0x1c00982530d1a 0x14001800900b6))))) (q (q (q (w 0x46a004c0390002 0x2c00380090de2 0x4343800100b6 0xc4d489b08017) (w 0x46000868d00b6 0x7ea009c9a91369 0x16c00080031352 0x12c71c87fe802b)) (q (w 0x289c191832905f6 0x30c12d89b506fe 0x16c0c08085003e 0x27400240178006) (w 0x4a00cc05b0006 0xc02d800908e6 0x7c00c8bc68027 0x5fa00cc01700b6))) (q (q (w 0x23b409c819b0c0a 0x6ec4a5898f0f92 0xdfc3508edf009a 0x1c4da895b107a) (w 0x5400b80130032 0x16c0048003000a 0xb5400086290422 0x4346800b0022)) (q (w 0x1ec45f40058072 0xc1328c91005a 0x454b8da5000a 0x3400781f28007) (w 0xec0008687000a 0x1a80050006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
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
  intro h58 h63 h111 h114 h117 h120 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2180910 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z853 65),Z1558,Z2623⟩,⟨⟨(R Z298 u69 69),Z3992,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1051,Z1842,(R u121 Z2944 121)⟩,⟨⟨Z493,(R Z4059 u114 114),Z493,Z493⟩,(R u121 Z1276 121),Z2135,Z3424⟩,⟨⟨Z682,Z4137,Z682,Z682⟩,Z1434,Z2274,Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3942,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1600,Z2655⟩,⟨⟨(R u71 Z361 71),Z4009,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1121,(R u37 Z1873 37),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,(R Z1336 u122 122),(R (R Z2193 u41 41) u59 59),Z3515⟩,⟨⟨Z728,(R Z4155 u114 114),Z728,Z728⟩,Z1487,Z2359,Z3789⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,Z945,(R Z1658 u128 128),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨(R u65 Z428 65),Z4025,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1171 71),(R u101 Z1938 101),Z3277⟩,⟨⟨Z583,Z4099,Z583,Z583⟩,(R Z1391 u123 123),Z2232,Z3589⟩,⟨Z776,Z1511,Z2378,Z3862⟩⟩,⟨⟨⟨Z187,(R Z3976 u120 120),Z187,Z187⟩,Z1002,Z1756,Z2806⟩,⟨⟨Z472,Z4042,Z472,Z472⟩,Z1202,Z2031,Z3335⟩,⟨⟨Z629,Z4115,Z629,Z629⟩,Z1412,Z2255,Z3656⟩,⟨Z803,Z1536,Z2474,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3928 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z865,(R Z1579 u63 63),(R Z2641 u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3996,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1073 u69 69) u117 117),Z1847,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z500,Z4063,Z500,Z500⟩,Z1282,Z2147,Z3436⟩,⟨⟨Z694,(R Z4141 u114 114),Z694,Z694⟩,Z1438,(R u101 Z2311 101),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3946,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z913 u114 114),Z1628,Z2660⟩,⟨⟨(R u71 Z366 71),(R Z4013 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1128,(R u101 Z1890 101),Z3158⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,(R Z1340 u122 122),(R (R Z2217 u111 111) u123 123),Z3534⟩,⟨⟨(R u71 Z742 71),Z4159,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1498 u125 125),Z2366,Z3824⟩⟩,⟨⟨⟨Z159,Z3964,Z159,Z159⟩,Z958,(R u101 (R u65 Z1692 65) 101),Z2754⟩,⟨⟨Z443,Z4029,Z443,Z443⟩,Z1182,(R u37 (R u7 Z1962 7) 37),Z3281⟩,⟨⟨Z593,Z4103,Z593,Z593⟩,Z1396,Z2236,Z3614⟩,⟨Z787,Z1515,Z2389,Z3868⟩⟩,⟨⟨⟨Z247,Z3980,Z247,Z247⟩,Z1012,Z1773,(R Z2830 u63 63)⟩,⟨⟨Z478,(R Z4046 u120 120),Z478,Z478⟩,Z1219,Z2052,Z3353⟩,⟨⟨Z644,(R Z4125 u120 120),Z644,Z644⟩,Z1422,Z2259,Z3665⟩,⟨Z807,Z1540,(R (R Z2486 u111 111) u128 128),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,Z877,Z1586,Z2647⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1102,Z1856,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,Z1315,(R Z2164 u122 122),Z3463⟩,⟨⟨Z701,(R Z4146 u63 63),Z701,Z701⟩,Z1442,Z2333,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,Z1632,Z2664⟩,⟨⟨Z386,Z4017,Z386,Z386⟩,(R u7 Z1148 7),(R u37 Z1908 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z570,Z4088,Z570,Z570⟩,(R (R Z1364 u25 25) u59 59),(R (R Z2222 u111 111) u123 123),Z3566⟩,⟨⟨Z759,(R Z4163 u120 120),Z759,Z759⟩,Z1502,Z2370,Z3829⟩⟩,⟨⟨⟨Z164,Z3968,Z164,Z164⟩,Z969,Z1712,Z2766⟩,⟨⟨Z453,(R Z4033 u63 63),Z453,Z453⟩,Z1193,(R u101 (R u71 Z1988 71) 101),Z3317⟩,⟨⟨Z597,Z4107,Z597,Z597⟩,Z1401,Z2241,Z3618⟩,⟨Z794,Z1527,Z2439,Z3878⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3984,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1021,Z1814,Z2880⟩,⟨⟨Z482,Z4050,Z482,Z482⟩,(R Z1231 u120 120),(R Z2061 u120 120),Z3384⟩,⟨⟨(R Z651 u69 69),Z4129,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1426,Z2263,Z3712⟩,⟨Z811,Z1544,Z2560,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3938 u63 63),(R u1 Z42 1),(R u1 Z42 1)⟩,Z891,Z1594,Z2651⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1109,Z1867,Z3052⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,Z1325,(R Z2169 u122 122),Z3509⟩,⟨⟨(R u7 Z720 7),Z4151,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1469 u25 25) u61 61),Z2344,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3956 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z926,(R Z1654 u128 128),Z2681⟩,⟨⟨(R u65 Z415 65),Z4021,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),(R u101 Z1933 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z576,(R Z4095 u120 120),Z576,Z576⟩,Z1381,Z2228,Z3574⟩,⟨⟨Z770,(R Z4167 u63 63),Z770,Z770⟩,Z1507,Z2374,Z3854⟩⟩,⟨⟨⟨Z182,Z3972,Z182,Z182⟩,Z996,Z1734,Z2799⟩,⟨⟨Z465,Z4038,Z465,Z465⟩,Z1198,Z2022,Z3322⟩,⟨⟨Z609,Z4111,Z609,Z609⟩,Z1405,Z2251,Z3635⟩,⟨Z799,Z1532,Z2458,Z3896⟩⟩,⟨⟨⟨Z288,Z3988,Z288,Z288⟩,Z1028,Z1825,Z2884⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z3390⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,Z1430,Z2268,Z3721⟩,⟨(R u65 Z843 65),Z1550,(R (R Z2616 u49 49) u59 59),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),Z1559,Z2626⟩,⟨⟨(R u7 Z306 7),(R Z3993 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,Z1843,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,(R u121 Z1277 121),(R Z2139 u41 41),Z3432⟩,⟨⟨Z690,Z4138,Z690,Z690⟩,Z1435,Z2276,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3943,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,Z1605,Z2656⟩,⟨⟨(R u71 Z362 71),Z4010,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1123,(R u37 Z1879 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z544,(R Z4078 u63 63),Z544,Z544⟩,(R Z1337 u122 122),(R (R Z2194 u41 41) u59 59),Z3517⟩,⟨⟨(R u71 Z733 71),(R Z4156 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1490,Z2361,Z3791⟩⟩,⟨⟨⟨Z156,Z3961,Z156,Z156⟩,Z948,Z1659,(R (R Z2696 u114 114) u120 120)⟩,⟨⟨Z436,Z4026,Z436,Z436⟩,(R u71 Z1172 71),(R u101 Z1939 101),Z3278⟩,⟨⟨Z584,Z4100,Z584,Z584⟩,(R Z1392 u123 123),Z2233,Z3591⟩,⟨Z777,Z1512,Z2379,Z3863⟩⟩,⟨⟨⟨Z189,Z3977,Z189,Z189⟩,Z1007,(R Z1761 u114 114),Z2807⟩,⟨⟨Z473,Z4043,Z473,Z473⟩,Z1209,Z2033,Z3339⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,Z1413,Z2256,Z3660⟩,⟨Z804,Z1537,(R (R Z2482 u111 111) u128 128),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3931 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z871,Z1583,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z319 71),Z3997,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1075 u69 69) u117 117),Z1848,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z503,(R Z4064 u63 63),Z503,Z503⟩,Z1288,Z2150,Z3437⟩,⟨⟨Z697,(R Z4143 u120 120),Z697,Z697⟩,Z1439,(R (R Z2325 u111 111) u125 125),Z3760⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,(R Z915 u114 114),Z1629,Z2661⟩,⟨⟨(R u71 Z368 71),Z4014,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),(R u101 Z1891 101),(R Z3182 u61 61)⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3536⟩,⟨⟨(R u71 Z745 71),Z4160,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1499 u125 125),Z2367,Z3826⟩⟩,⟨⟨⟨Z160,Z3965,Z160,Z160⟩,Z961,(R u101 (R u65 Z1698 65) 101),Z2757⟩,⟨⟨Z446,(R Z4030 u120 120),Z446,Z446⟩,Z1183,(R u37 (R u7 Z1971 7) 37),Z3282⟩,⟨⟨Z594,Z4104,Z594,Z594⟩,Z1397,Z2238,Z3615⟩,⟨Z788,Z1516,(R Z2408 u63 63),Z3874⟩⟩,⟨⟨⟨Z261,Z3981,Z261,Z261⟩,Z1017,Z1787,Z2850⟩,⟨⟨Z479,Z4047,Z479,Z479⟩,Z1220,Z2055,Z3359⟩,⟨⟨(R Z646 u69 69),Z4126,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1423,Z2260,Z3675⟩,⟨Z808,Z1541,(R Z2487 u128 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,Z879,Z1588,Z2648⟩,⟨⟨(R u71 Z328 71),Z4001,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1103,Z1858,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z523,Z4069,Z523,Z523⟩,Z1317,(R Z2166 u122 122),Z3477⟩,⟨⟨Z703,(R Z4147 u114 114),Z703,Z703⟩,Z1445,Z2341,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,Z1633,Z2665⟩,⟨⟨Z387,Z4018,Z387,Z387⟩,(R u7 Z1149 7),(R u37 Z1912 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z571,Z4090,Z571,Z571⟩,(R (R Z1365 u25 25) u59 59),Z2223,Z3568⟩,⟨⟨Z762,(R (R Z4164 u63 63) u120 120),Z762,Z762⟩,Z1503,Z2371,Z3830⟩⟩,⟨⟨⟨Z178,Z3969,Z178,Z178⟩,Z970,Z1724,Z2768⟩,⟨⟨Z454,Z4034,Z454,Z454⟩,Z1194,(R u101 (R u71 Z1997 71) 101),Z3318⟩,⟨⟨Z598,(R Z4108 u114 114),Z598,Z598⟩,Z1402,Z2242,Z3619⟩,⟨Z795,Z1528,Z2446,Z3879⟩⟩,⟨⟨⟨Z284,Z3985,Z284,Z284⟩,Z1022,Z1817,Z2881⟩,⟨⟨Z483,Z4052,Z483,Z483⟩,(R Z1232 u120 120),(R u121 Z2093 121),Z3385⟩,⟨⟨Z652,(R Z4130 u63 63),Z652,Z652⟩,Z1427,Z2264,Z3715⟩,⟨(R u1 Z823 1),Z1545,(R Z2564 u49 49),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,Z892,Z1595,Z2652⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,Z1112,Z1868,(R Z3077 u59 59)⟩,⟨⟨Z535,(R Z4073 u114 114),Z535,Z535⟩,Z1326,Z2170,Z3510⟩,⟨⟨(R u7 Z722 7),(R Z4152 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1470 u25 25) u61 61),Z2345,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3957,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z928,(R Z1655 u128 128),Z2682⟩,⟨⟨(R u65 Z418 65),Z4022,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),(R u101 Z1934 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z577,(R Z4096 u120 120),Z577,Z577⟩,Z1384,Z2229,Z3575⟩,⟨Z771,Z1508,Z2375,Z3858⟩⟩,⟨⟨⟨Z184,Z3973,Z184,Z184⟩,Z997,Z1737,(R (R (R Z2800 u114 114) u117 117) u120 120)⟩,⟨⟨Z467,Z4039,Z467,Z467⟩,Z1199,Z2025,Z3328⟩,⟨⟨Z612,Z4112,Z612,Z612⟩,Z1406,Z2252,Z3651⟩,⟨Z800,Z1533,Z2459,Z3897⟩⟩,⟨⟨⟨Z290,Z3989,Z290,Z290⟩,Z1030,Z1831,Z2885⟩,⟨⟨Z487,Z4056,Z487,Z487⟩,(R u121 Z1270 121),(R u121 Z2106 121),Z3401⟩,⟨⟨Z675,(R Z4134 u114 114),Z675,Z675⟩,Z1431,Z2269,Z3722⟩,⟨(R u65 Z845 65),Z1553,(R (R Z2618 u49 49) u59 59),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3926,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,Z1564,Z2627⟩,⟨⟨(R u7 Z315 7),Z3994,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,Z1844,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z497,(R Z4061 u120 120),Z497,Z497⟩,(R u121 Z1279 121),Z2144,Z3433⟩,⟨⟨Z691,(R Z4139 u63 63),Z691,Z691⟩,Z1436,(R u37 Z2278 37),Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,Z1606,Z2658⟩,⟨⟨(R u71 Z363 71),(R Z4011 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1126,(R u37 Z1880 37),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z545,Z4079,Z545,Z545⟩,(R Z1338 u122 122),(R Z2195 u59 59),Z3528⟩,⟨⟨(R u71 Z736 71),(R (R Z4157 u63 63) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1495 u125 125),Z2362,Z3792⟩⟩,⟨⟨⟨Z157,Z3962,Z157,Z157⟩,Z950,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37)⟩,⟨⟨Z440,Z4027,Z440,Z440⟩,(R u71 Z1174 71),(R u101 Z1940 101),Z3279⟩,⟨⟨Z585,(R Z4101 u63 63),Z585,Z585⟩,(R Z1393 u123 123),Z2234,Z3610⟩,⟨Z778,Z1513,Z2381,Z3864⟩⟩,⟨⟨⟨Z190,Z3978,Z190,Z190⟩,Z1009,(R Z1763 u114 114),Z2810⟩,⟨⟨Z476,(R Z4044 u114 114),Z476,Z476⟩,Z1210,Z2048,Z3341⟩,⟨⟨Z632,(R Z4120 u114 114),Z632,Z632⟩,Z1414,Z2257,Z3661⟩,⟨Z805,Z1538,(R (R Z2484 u111 111) u128 128),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3932 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z875,Z1584,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z320 71),(R Z3998 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,Z1850,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,Z1305,Z2154,Z3439⟩,⟨⟨Z699,Z4144,Z699,Z699⟩,Z1440,Z2329,Z3761⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,(R Z916 u114 114),Z1630,Z2662⟩,⟨⟨(R u71 Z369 71),Z4015,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),(R u101 Z1898 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z567,Z4086,Z567,Z567⟩,Z1358,(R Z2220 u123 123),Z3540⟩,⟨⟨(R u71 Z748 71),(R Z4161 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1500,Z2368,Z3827⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,Z964,(R u101 (R u65 Z1703 65) 101),Z2764⟩,⟨⟨Z451,Z4031,Z451,Z451⟩,Z1187,(R u37 (R u7 Z1973 7) 37),Z3283⟩,⟨⟨Z595,Z4105,Z595,Z595⟩,Z1399,Z2239,Z3616⟩,⟨Z790,Z1517,Z2435,Z3875⟩⟩,⟨⟨⟨Z264,Z3982,Z264,Z264⟩,Z1018,Z1799,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z480,Z4048,Z480,Z480⟩,Z1222,(R Z2058 u120 120),Z3372⟩,⟨⟨(R Z647 u69 69),Z4127,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1424,Z2261,Z3696⟩,⟨Z809,Z1542,(R u121 Z2529 121),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z880,Z1589,Z2649⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1106,Z1860,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,Z1320,(R Z2167 u122 122),Z3479⟩,⟨⟨Z704,(R Z4149 u120 120),Z704,Z704⟩,Z1446,Z2342,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z922,Z1634,Z2666⟩,⟨⟨(R u1 Z389 1),Z4019,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1151,Z1931,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z572,(R Z4091 u114 114),Z572,Z572⟩,(R Z1366 u59 59),Z2224,Z3570⟩,⟨⟨Z764,Z4165,Z764,Z764⟩,Z1504,Z2372,Z3831⟩⟩,⟨⟨⟨Z179,Z3970,Z179,Z179⟩,Z992,Z1726,Z2771⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1195,(R u101 (R u71 Z2000 71) 101),Z3319⟩,⟨⟨Z602,Z4109,Z602,Z602⟩,Z1403,Z2243,Z3620⟩,⟨Z797,Z1530,Z2448,Z3881⟩⟩,⟨⟨⟨Z285,Z3986,Z285,Z285⟩,Z1023,Z1818,Z2882⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,(R Z1233 u120 120),(R u121 Z2096 121),Z3386⟩,⟨⟨Z659,(R Z4131 u63 63),Z659,Z659⟩,Z1428,Z2265,Z3716⟩,⟨(R (R Z833 u25 25) u49 49),Z1546,Z2594,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,Z1597,Z2653⟩,⟨⟨(R u7 Z335 7),Z4007,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1114,Z1869,Z3098⟩,⟨⟨Z538,(R Z4075 u120 120),Z538,Z538⟩,Z1328,Z2188,Z3512⟩,⟨⟨(R u7 Z723 7),(R Z4153 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1474,Z2356,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R Z1656 u128 128),Z2683⟩,⟨⟨(R u65 Z422 65),Z4023,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1167 71),(R u101 Z1936 101),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,(R Z1389 u123 123),Z2230,Z3577⟩,⟨Z774,Z1509,Z2376,Z3860⟩⟩,⟨⟨⟨Z185,(R Z3974 u114 114),Z185,Z185⟩,Z999,Z1749,(R (R (R Z2801 u114 114) u117 117) u120 120)⟩,⟨⟨Z469,Z4040,Z469,Z469⟩,Z1200,Z2028,Z3331⟩,⟨⟨Z626,(R Z4113 u63 63),Z626,Z626⟩,Z1408,Z2253,Z3652⟩,⟨Z801,Z1534,Z2460,Z3898⟩⟩,⟨⟨⟨Z293,Z3990,Z293,Z293⟩,Z1032,Z1836,(R u121 Z2942 121)⟩,⟨⟨Z488,Z4057,Z488,Z488⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z3410⟩,⟨⟨Z678,Z4135,Z678,Z678⟩,Z1432,Z2270,Z3724⟩,⟨(R u65 Z847 65),Z1554,(R Z2619 u59 59),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3927 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,Z1565,Z2632⟩,⟨⟨(R u7 Z316 7),(R Z3995 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1072 u69 69) u117 117),Z1845,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z499,Z4062,Z499,Z499⟩,(R u121 Z1280 121),Z2145,Z3434⟩,⟨⟨Z692,Z4140,Z692,Z692⟩,Z1437,(R u101 Z2307 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3945,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z912 u114 114),Z1627,Z2659⟩,⟨⟨(R u71 Z365 71),Z4012,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1127,(R u37 (R Z1888 u5 5) 37),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,(R Z1339 u122 122),Z2200,Z3531⟩,⟨⟨(R u71 Z739 71),(R Z4158 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1496 u125 125),Z2365,Z3823⟩⟩,⟨⟨⟨Z158,Z3963,Z158,Z158⟩,Z952,(R u37 (R u1 Z1672 1) 37),Z2753⟩,⟨⟨Z441,(R Z4028 u114 114),Z441,Z441⟩,(R u71 Z1175 71),Z1957,Z3280⟩,⟨⟨Z591,(R Z4102 u63 63),Z591,Z591⟩,Z1394,Z2235,Z3613⟩,⟨Z785,Z1514,Z2383,Z3866⟩⟩,⟨⟨⟨Z191,(R Z3979 u63 63),Z191,Z191⟩,Z1010,Z1765,Z2813⟩,⟨⟨Z477,Z4045,Z477,Z477⟩,Z1213,Z2050,Z3351⟩,⟨⟨Z635,(R Z4124 u120 120),Z635,Z635⟩,Z1421,Z2258,Z3663⟩,⟨Z806,Z1539,(R (R Z2485 u111 111) u128 128),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,Z1585,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z321 71),Z3999,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1098,Z1852,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,(R Z1309 u25 25),Z2156,Z3452⟩,⟨⟨Z700,Z4145,Z700,Z700⟩,Z1441,Z2332,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,Z1631,Z2663⟩,⟨⟨(R u71 Z370 71),(R Z4016 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z569,Z4087,Z569,Z569⟩,(R (R Z1363 u25 25) u59 59),(R (R Z2221 u111 111) u123 123),Z3564⟩,⟨⟨Z758,(R Z4162 u120 120),Z758,Z758⟩,Z1501,Z2369,Z3828⟩⟩,⟨⟨⟨Z163,Z3967,Z163,Z163⟩,Z966,(R u101 (R u65 Z1704 65) 101),Z2765⟩,⟨⟨Z452,Z4032,Z452,Z452⟩,Z1191,(R u37 (R u7 Z1974 7) 37),Z3284⟩,⟨⟨Z596,Z4106,Z596,Z596⟩,Z1400,Z2240,Z3617⟩,⟨Z791,Z1520,Z2437,Z3877⟩⟩,⟨⟨⟨Z267,Z3983,Z267,Z267⟩,Z1020,Z1813,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z481,(R Z4049 u63 63),Z481,Z481⟩,Z1225,(R Z2060 u120 120),Z3382⟩,⟨⟨(R Z649 u69 69),Z4128,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1425,Z2262,Z3708⟩,⟨Z810,Z1543,(R (R Z2537 u114 114) u117 117),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3937 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,Z1592,Z2650⟩,⟨⟨(R u71 Z331 71),Z4004,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1107,Z1866,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1322,(R Z2168 u122 122),Z3508⟩,⟨⟨(R u7 Z713 7),Z4150,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,Z2343,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3954 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z924,Z1635,Z2667⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4020,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u71 Z1161 71),(R u101 Z1932 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z573,(R Z4092 u114 114),Z573,Z573⟩,Z1378,Z2227,Z3572⟩,⟨⟨Z765,(R Z4166 u63 63),Z765,Z765⟩,Z1506,Z2373,Z3832⟩⟩,⟨⟨⟨Z181,Z3971,Z181,Z181⟩,Z995,Z1728,Z2772⟩,⟨⟨Z456,Z4037,Z456,Z456⟩,Z1197,Z2011,Z3321⟩,⟨⟨Z605,(R Z4110 u120 120),Z605,Z605⟩,Z1404,Z2250,Z3632⟩,⟨Z798,Z1531,Z2456,Z3895⟩⟩,⟨⟨⟨Z287,Z3987,Z287,Z287⟩,Z1025,Z1819,Z2883⟩,⟨⟨Z485,Z4054,Z485,Z485⟩,(R u121 Z1265 121),(R u121 Z2100 121),Z3388⟩,⟨⟨Z664,Z4132,Z664,Z664⟩,Z1429,Z2266,Z3719⟩,⟨(R u65 Z840 65),Z1547,(R (R Z2615 u49 49) u59 59),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3941,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1598,Z2654⟩,⟨⟨(R u7 Z341 7),Z4008,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,Z1870,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z540,Z4076,Z540,Z540⟩,Z1331,(R (R Z2191 u41 41) u59 59),Z3514⟩,⟨⟨(R u7 Z725 7),(R (R Z4154 u114 114) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1485,Z2358,Z3786⟩⟩,⟨⟨⟨Z141,(R Z3959 u63 63),Z141,Z141⟩,Z935,(R Z1657 u128 128),Z2693⟩,⟨⟨(R u65 Z424 65),Z4024,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1169 71),(R u101 Z1937 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z581,Z4098,Z581,Z581⟩,(R Z1390 u123 123),Z2231,Z3578⟩,⟨Z775,Z1510,Z2377,Z3861⟩⟩,⟨⟨⟨Z186,Z3975,Z186,Z186⟩,Z1000,Z1753,(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨Z470,Z4041,Z470,Z470⟩,Z1201,Z2029,Z3333⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,Z1411,Z2254,Z3654⟩,⟨Z802,Z1535,Z2461,Z3900⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3991,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1049 u5 5),Z1839,(R u121 Z2943 121)⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,(R u121 Z1274 121),Z2117,Z3413⟩,⟨⟨Z681,(R Z4136 u120 120),Z681,Z681⟩,Z1433,Z2271,Z3752⟩,⟨(R u65 Z849 65),Z1555,Z2621,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
