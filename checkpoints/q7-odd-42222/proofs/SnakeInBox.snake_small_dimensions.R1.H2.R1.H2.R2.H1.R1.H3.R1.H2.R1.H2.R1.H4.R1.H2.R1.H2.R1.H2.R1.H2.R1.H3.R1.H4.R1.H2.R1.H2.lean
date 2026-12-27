import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2487855 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7315529805) (lf 141304358887615) (lf 141839281831940)) (node (lf 10256777031044749778962) (lf 53332287234073) (lf 3227975) (lf 10256777031044749778962)) (node (lf 11342749829) (lf 1876069) (lf 3539327) (lf 11342749829)) (node (lf 1515577) (lf 69826572574827) (lf 1515577) (lf 1515577))) (node (node (lf 40134925950981) (lf 53331750363153) (lf 3285391) (lf 40134925950981)) (node (lf 1269907) (lf 999920078253867162) (lf 3424597) (lf 1269907)) (node (lf 89464347826474012186542088) (lf 9076870068535266394310) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 17114325167) (lf 111225898279995991730552880) (lf 17114325167) (lf 17114325167))) (node (node (lf 5435957257) (lf 46734814781461) (lf 3522835) (lf 5435957257)) (node (lf 14966579355) (lf 69825498701915) (lf 3514795) (lf 14966579355)) (node (lf 1433647) (lf 62129453998121) (lf 1433647) (lf 1433647)) (node (lf 125907571875973) (lf 1007667) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 1220755) (lf 122609976631495) (lf 3440941) (lf 1220755)) (node (lf 11208532131) (lf 53332555735073) (lf 3408241) (lf 11208532131)) (node (lf 3288670225) (lf 15906726115) (lf 3288670225) (lf 3288670225)) (node (lf 44535120437257) (lf 17114783959) (lf 44535120437257) (lf 44535120437257)))) (node (node (node (lf 10872832132) (lf 100344827939109294114897932) (lf 2105473) (lf 10872832132)) (node (lf 1253401) (lf 123709622509769) (lf 3424585) (lf 1253401)) (node (lf 1026913085091496068) (lf 107598678058756990325784612) (lf 1736788) (lf 1026913085091496068)) (node (lf 3825541145) (lf 69826438324327) (lf 3825541145) (lf 3825541145))) (node (node (lf 9740205152083120300036) (lf 1728595) (lf 3547567) (lf 9740205152083120300036)) (node (lf 14832378011) (lf 1567305453124927564) (lf 3408215) (lf 14832378011)) (node (lf 101716168319113) (lf 9076870068535266164902) (lf 101716168319113) (lf 101716168319113)) (node (lf 516129) (lf 9445818463007429755056) (lf 516129) (lf 516129))) (node (node (lf 10805715085) (lf 102762974726248130400632852) (lf 3375385) (lf 10805715085)) (node (lf 53328528793625) (lf 69825498701855) (lf 3424613) (lf 53328528793625)) (node (lf 11745452199) (lf 128108608659625) (lf 11745452199) (lf 11745452199)) (node (lf 1026932878649892996) (lf 2023651) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 14295441557) (lf 9076770979996205891734) (lf 3473719) (lf 14295441557)) (node (lf 15235113123) (lf 106390194929469984315408416) (lf 3539313) (lf 15235113123)) (node (lf 417811) (lf 1941613) (lf 417811) (lf 417811)) (node (lf 8560226109437932765320) (lf 17248919773) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 1409392645) (lf 13758931085) (lf 17249067249) (lf 1409392645)) (node (lf 84628054252200188107194376) (lf 1008925627905638600) (lf 3260747) (lf 84628054252200188107194376)) (node (lf 6912548903) (lf 1062977070778040516) (lf 1867876) (lf 6912548903)) (node (lf 1556634) (lf 132507192090855) (lf 1556634) (lf 1556634))) (node (node (lf 112159850864772) (lf 14430150867) (lf 3326221) (lf 112159850864772)) (node (lf 120957017735308) (lf 15101305045) (lf 3195229) (lf 120957017735308)) (node (lf 11745452195) (lf 57731273498697) (lf 11745452195) (lf 11745452195)) (node (lf 1613893) (lf 958547) (lf 1613893) (lf 1613893))) (node (node (lf 14161240211) (lf 972894631594852500) (lf 3522841) (lf 14161240211)) (node (lf 6509830169) (lf 123710025195735) (lf 3424615) (lf 6509830169)) (node (lf 16040452263) (lf 132506789388457) (lf 16040452263) (lf 16040452263)) (node (lf 179226167279687) (lf 7852564565) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 1220741) (lf 53332287348821) (lf 3375425) (lf 1220741)) (node (lf 55528088969251) (lf 7181475939) (lf 3219847) (lf 55528088969251)) (node (lf 1507476) (lf 16175177963) (lf 1507476) (lf 1507476)) (node (lf 181426532859980) (lf 1933532) (lf 181426532859980) (lf 181426532859980)))) (node (node (node (lf 11074183301) (lf 1712209) (lf 3195139) (lf 11074183301)) (node (lf 119309428072601) (lf 14967087323) (lf 3178833) (lf 119309428072601)) (node (lf 1384489) (lf 1892455) (lf 1384489) (lf 1384489)) (node (lf 516143) (lf 1974385) (lf 516143) (lf 516143))) (node (node (lf 1433759) (lf 14430134419) (lf 3260687) (lf 1433759)) (node (lf 10805829783) (lf 1810645) (lf 3408225) (lf 10805829783)) (node (lf 401445) (lf 57731273269289) (lf 401445) (lf 401445)) (node (lf 55531042021381) (lf 974931) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 46730922074117) (lf 103367511432038939215151174) (lf 3457321) (lf 46730922074117)) (node (lf 15100813465) (lf 1843297) (lf 3211631) (lf 15100813465)) (node (lf 401449) (lf 1925227) (lf 401449) (lf 401449)) (node (lf 14362935495) (lf 1040503) (lf 14362935495) (lf 14362935495))) (node (node (lf 2080579607) (lf 48934106505241) (lf 3506497) (lf 2080579607)) (node (lf 55528088969221) (lf 15369789603) (lf 3408255) (lf 55528088969221)) (node (lf 11437260579666500304918) (lf 15906676941) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 15705260236) (lf 115457138711704186634616894) (lf 15705260236) (lf 15705260236))))) (node (node (node (node (lf 1204357) (lf 6241755205) (lf 1153061708850118878) (lf 1204357)) (node (lf 118207768879251) (lf 123709622509781) (lf 3260743) (lf 118207768879251)) (node (lf 15369314469) (lf 107598678076773038304280644) (lf 1245208) (lf 15369314469)) (node (lf 466985) (lf 69826572574823) (lf 466985) (lf 466985))) (node (node (lf 22541666230281) (lf 62128917192721) (lf 3326211) (lf 22541666230281)) (node (lf 1794203) (lf 1810525) (lf 3473749) (lf 1794203)) (node (lf 89464347826477860678582280) (lf 9076870068535266394278) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114325151) (lf 111225898279994892218925104) (lf 17114325151) (lf 17114325151))) (node (node (lf 5436219409) (lf 51132995510293) (lf 3277077) (lf 5436219409)) (node (lf 14966841503) (lf 53332690034719) (lf 3539297) (lf 14966841503)) (node (lf 7449485359) (lf 13282160193960214593576) (lf 7449485359) (lf 7449485359)) (node (lf 125908377247941) (lf 811091) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 14295408787) (lf 9076798002144061571270) (lf 3359031) (lf 14295408787)) (node (lf 11476967587) (lf 106390194929471084095537232) (lf 3441009) (lf 11476967587)) (node (lf 7583703081) (lf 15906726059) (lf 7583703081) (lf 7583703081)) (node (lf 99135754527527676485877828) (lf 16577781975) (lf 99135754527527676485877828) (lf 99135754527527676485877828)))) (node (node (node (lf 1089541) (lf 14027432133) (lf 8658083953) (lf 1089541)) (node (lf 84628054252200188107210772) (lf 119311441666201) (lf 3457353) (lf 84628054252200188107210772)) (node (lf 1368103) (lf 107598678076771388835266596) (lf 1753174) (lf 1368103)) (node (lf 12416524441) (lf 69826438324271) (lf 12416524441) (lf 12416524441))) (node (node (lf 1155085) (lf 5839167571) (lf 3383707) (lf 1155085)) (node (lf 14832328853) (lf 15101305051) (lf 3424599) (lf 14832328853)) (node (lf 128105521160357) (lf 9076870067985174806694) (lf 128105521160357) (lf 128105521160357)) (node (lf 1056831) (lf 974965) (lf 1056831) (lf 1056831))) (node (node (lf 1204243) (lf 102762974708232082422267924) (lf 3408153) (lf 1204243)) (node (lf 6509830175) (lf 69825364451415) (lf 3457381) (lf 6509830175)) (node (lf 12819226795) (lf 132506789404873) (lf 12819226795) (lf 12819226795)) (node (lf 1026937276964839556) (lf 2023635) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 10268876933) (lf 9076798002144061472918) (lf 3506487) (lf 10268876933)) (node (lf 1017906985415508131) (lf 8302034753247350751392) (lf 3252619) (lf 1017906985415508131)) (node (lf 12416491669) (lf 7315742821) (lf 12416491669) (lf 12416491669)) (node (lf 8560262138234951729288) (lf 17181802716) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 11074084997) (lf 15906611405) (lf 17249067233) (lf 11074084997)) (node (lf 101715094462601) (lf 1008925627905638552) (lf 3342667) (lf 101715094462601)) (node (lf 6912598055) (lf 1062977070778040484) (lf 1884262) (lf 6912598055)) (node (lf 1392794) (lf 140203773485287) (lf 1392794) (lf 1392794))) (node (node (lf 148437157003280) (lf 14698586323) (lf 3162383) (lf 148437157003280)) (node (lf 120956615032972) (lf 15101305037) (lf 3277149) (lf 120956615032972)) (node (lf 15772016811) (lf 57731273498665) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 958515) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 945840594210685075) (lf 990909030104334484) (lf 3375401) (lf 945840594210685075)) (node (lf 6509830161) (lf 140202699612375) (lf 3457383) (lf 6509830161)) (node (lf 16040583343) (lf 128108474212521) (lf 16040583343) (lf 16040583343)) (node (lf 179227241021511) (lf 2023543) (lf 179227241021511) (lf 179227241021511))) (node (node (lf 1745045) (lf 48934106603593) (lf 3408193) (lf 1745045)) (node (lf 6778298403) (lf 6778806307) (lf 3416479) (lf 6778298403)) (node (lf 12349374612) (lf 15906726117) (lf 12349374612) (lf 12349374612)) (node (lf 1794253) (lf 2089087) (lf 1794253) (lf 1794253)))) (node (node (node (lf 13221798021) (lf 53331750395977) (lf 3227907) (lf 13221798021)) (node (lf 7969714099905612644488) (lf 14967070931) (lf 3211601) (lf 7969714099905612644488)) (node (lf 26940786647049) (lf 108203214782563847118798918) (lf 26940786647049) (lf 26940786647049)) (node (lf 516127) (lf 62129856946257) (lf 516127) (lf 516127))) (node (node (lf 11678236816) (lf 14698569875) (lf 3326223) (lf 11678236816)) (node (lf 12819112095) (lf 1810637) (lf 3440993) (lf 12819112095)) (node (lf 401421) (lf 62129454227529) (lf 401421) (lf 401421)) (node (lf 117111747322053) (lf 974899) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1243006692703223812) (lf 103367511432038939215151126) (lf 3506473) (lf 1243006692703223812)) (node (lf 15100813457) (lf 53332690051153) (lf 3285391) (lf 15100813457)) (node (lf 7583703081) (lf 7449976939) (lf 7583703081) (lf 7583703081)) (node (lf 15436677319) (lf 974951) (lf 15436677319) (lf 15436677319))) (node (node (lf 5838675991) (lf 53332287332425) (lf 3522881) (lf 5838675991)) (node (lf 6778298373) (lf 15772475619) (lf 3441023) (lf 6778298373)) (node (lf 11437512784544570687526) (lf 1080994218402152652) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1679437) (lf 115457138711704186097745982) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1335429) (lf 7315497029) (lf 1153061708850118846) (lf 1335429)) (node (lf 86871620378770) (lf 119311441764553) (lf 3342663) (lf 86871620378770)) (node (lf 125905424130181) (lf 107598678076773038304280612) (lf 1376296) (lf 125905424130181)) (node (lf 466969) (lf 62129856897071) (lf 466969) (lf 466969))) (node (node (lf 40134926016521) (lf 12396716465226405969936) (lf 3350935) (lf 40134926016521)) (node (lf 14698111123) (lf 53332555817045) (lf 3539285) (lf 14698111123)) (node (lf 89464347826477860678565896) (lf 8781695141208057757862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 139650795946142) (lf 9445818464107210014928) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 82209907429036952849055752) (lf 102762974726248130400632900) (lf 3211543) (lf 82209907429036952849055752)) (node (lf 1318945) (lf 69825498701911) (lf 3375461) (lf 1318945)) (node (lf 7449468967) (lf 132506789404901) (lf 7449468967) (lf 7449468967)) (node (lf 125908377182341) (lf 811059) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 10268876933) (lf 8191327264458147414166) (lf 3408183) (lf 10268876933)) (node (lf 15235063971) (lf 106390194929471084095537184) (lf 3457393) (lf 15235063971)) (node (lf 7583703057) (lf 16040943787) (lf 7583703057) (lf 7583703057)) (node (lf 99135754527527676485861384) (lf 8523833451) (lf 99135754527527676485861384) (lf 99135754527527676485861384)))) (node (node (node (lf 872488965) (lf 15906513101) (lf 8658083937) (lf 872488965)) (node (lf 84628054252196339615170568) (lf 123709622493385) (lf 3195211) (lf 84628054252196339615170568)) (node (lf 2751782947) (lf 107598678076773038304034852) (lf 139652339056726) (lf 2751782947)) (node (lf 12416516248) (lf 69826438291503) (lf 12416516248) (lf 12416516248))) (node (node (lf 1207006482650996740) (lf 6107603027) (lf 3227913) (lf 1207006482650996740)) (node (lf 87971266199692) (lf 14832853205) (lf 3490135) (lf 87971266199692)) (node (lf 1400875) (lf 1908841) (lf 1400875) (lf 1400875)) (node (lf 401441) (lf 1007733) (lf 401441) (lf 401441))) (node (node (lf 82814444134824463330082835) (lf 102762974726248130400518164) (lf 3424537) (lf 82814444134824463330082835)) (node (lf 2214797329) (lf 69825364418591) (lf 3539301) (lf 2214797329)) (node (lf 16040452267) (lf 132506789404841) (lf 16040452267) (lf 16040452267)) (node (lf 1630279) (lf 1859795) (lf 1630279) (lf 1630279))) (node (node (lf 117108257235077) (lf 9076798001593970114710) (lf 3522871) (lf 117108257235077)) (node (lf 1351717) (lf 1859683) (lf 3449251) (lf 1351717)) (node (lf 12349374612) (lf 7584194661) (lf 12349374612) (lf 12349374612)) (node (lf 8560262142083443769480) (lf 2097388) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11074117765) (lf 14832738445) (lf 17248952545) (lf 11074117765)) (node (lf 119309428007063) (lf 1008925627771322520) (lf 3391821) (lf 119309428007063)) (node (lf 127004935774371) (lf 1044961022799544484) (lf 1966192) (lf 127004935774371)) (node (lf 12752076954) (lf 1144046262788374702) (lf 12752076954) (lf 12752076954))) (node (node (lf 1302673) (lf 14295916691) (lf 3211535) (lf 1302673)) (node (lf 120957017686156) (lf 1843421) (lf 3277151) (lf 120957017686156)) (node (lf 15771984035) (lf 62129454243913) (lf 15771984035) (lf 15771984035)) (node (lf 55531042054213) (lf 1007735) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1220629) (lf 990910679573102740) (lf 3408169) (lf 1220629)) (node (lf 10805829785) (lf 1008928926708973726) (lf 3539303) (lf 10805829785)) (node (lf 1450033) (lf 132506789159081) (lf 1450033) (lf 1450033)) (node (lf 179227241136199) (lf 8523800679) (lf 179227241136199) (lf 179227241136199))) (node (node (lf 1237015) (lf 48934106603545) (lf 3440961) (lf 1237015)) (node (lf 2751766533) (lf 15504023779) (lf 3359103) (lf 2751766533)) (node (lf 1343636) (lf 16175177957) (lf 1343636) (lf 1343636)) (node (lf 1925325) (lf 69827243663455) (lf 1925325) (lf 1925325)))) (node (node (node (lf 1122313) (lf 62128917192781) (lf 3252619) (lf 1122313)) (node (lf 1269787) (lf 14967070875) (lf 3375445) (lf 1269787)) (node (lf 89462576903014139050622984) (lf 108203214782563847118798886) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1040447) (lf 111225898279995991999184944) (lf 1040447) (lf 1040447))) (node (node (lf 1187857) (lf 981902380739747986) (lf 3375377) (lf 1187857)) (node (lf 10671579287) (lf 1826911) (lf 3473761) (lf 10671579287)) (node (lf 892977) (lf 62129454227497) (lf 892977) (lf 892977)) (node (lf 125908377215173) (lf 1007715) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 10268876947) (lf 103367511405016791359471638) (lf 3522857) (lf 10268876947)) (node (lf 1008894837821472912) (lf 53332690051105) (lf 3342703) (lf 1008894837821472912)) (node (lf 401425) (lf 7315742819) (lf 401425) (lf 401425)) (node (lf 15436792007) (lf 974935) (lf 15436792007) (lf 15436792007))) (node (node (lf 5838659603) (lf 53332287332377) (lf 3547567) (lf 5838659603)) (node (lf 11342749859) (lf 15504007331) (lf 3473791) (lf 11342749859)) (node (lf 11437512784544570687510) (lf 1957999) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 5436448837) (lf 115457138711701987074490430) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 1335443) (lf 7315628109) (lf 1148553160883421374) (lf 1335443)) (node (lf 117658348609682) (lf 119311441764505) (lf 3408201) (lf 117658348609682)) (node (lf 15369281669) (lf 107598382910851810972958756) (lf 1638472) (lf 15369281669)) (node (lf 3825541145) (lf 69826572574767) (lf 3825541145) (lf 3825541145))) (node (node (lf 40134926082057) (lf 132506252353741) (lf 3482023) (lf 40134926082057)) (node (lf 10805797013) (lf 53332555767885) (lf 3359063) (lf 10805797013)) (node (lf 101716705222821) (lf 9076843046387410583718) (lf 101716705222821) (lf 101716705222821)) (node (lf 516145) (lf 8892402629997261095088) (lf 516145) (lf 516145))) (node (node (lf 9731940489) (lf 102762089264516544363790356) (lf 3227927) (lf 9731940489)) (node (lf 2214846489) (lf 53332690001951) (lf 3391845) (lf 2214846489)) (node (lf 16040468655) (lf 128108608659657) (lf 16040468655) (lf 16040468655)) (node (lf 954875284611965060) (lf 679987) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 1253525) (lf 9076798002144061571222) (lf 3424567) (lf 1253525)) (node (lf 11476983971) (lf 106390194929471083827036192) (lf 3482023) (lf 11476983971)) (node (lf 417827) (lf 1071986469458690218) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 8523833435) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 2483101701) (lf 15906480325) (lf 8657969249) (lf 2483101701)) (node (lf 84628054252200188107210760) (lf 119311307448473) (lf 3244363) (lf 84628054252200188107210760)) (node (lf 3154452519) (lf 130307497435301) (lf 1835104) (lf 3154452519)) (node (lf 1556650) (lf 13503521126143666995246) (lf 1556650) (lf 1556650))) (node (node (lf 13758472325) (lf 5704933395) (lf 3178765) (lf 13758472325)) (node (lf 120957017735316) (lf 1810651) (lf 3539287) (lf 120957017735316)) (node (lf 3154468899) (lf 62129454243941) (lf 3154468899) (lf 3154468899)) (node (lf 11806492702015035408416) (lf 958563) (lf 11806492702015035408416) (lf 11806492702015035408416))) (node (node (lf 10403111059) (lf 990910679573217428) (lf 3473689) (lf 10403111059)) (node (lf 53328528744465) (lf 12913153249393756520478) (lf 3359079) (lf 53328528744465)) (node (lf 12819226791) (lf 128108608430249) (lf 12819226791) (lf 12819226791)) (node (lf 56630687899719) (lf 16510632146) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 14295441557) (lf 1777753) (lf 3350935) (lf 14295441557)) (node (lf 2751766563) (lf 6913040483) (lf 3187075) (lf 2751766563)) (node (lf 1507492) (lf 7584194637) (lf 1507492) (lf 1507492)) (node (lf 8560262142083443753096) (lf 2097372) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 13221601413) (lf 15906480269) (lf 141304291786976) (lf 13221601413)) (node (lf 119309428007061) (lf 6376104027) (lf 3457357) (lf 119309428007061)) (node (lf 95668787273890) (lf 1062975421309026468) (lf 2080894) (lf 95668787273890)) (node (lf 1564735) (lf 1144045712696983726) (lf 1564735) (lf 1564735))) (node (node (lf 1433745) (lf 14698602707) (lf 3244303) (lf 1433745)) (node (lf 6375596055) (lf 14832804045) (lf 3375457) (lf 6375596055)) (node (lf 128654538793122) (lf 62129454243881) (lf 128654538793122) (lf 128654538793122)) (node (lf 55531042086981) (lf 974947) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 46730922074131) (lf 1761367) (lf 3424553) (lf 46730922074131)) (node (lf 10805780625) (lf 1144037465621479582) (lf 3228009) (lf 10805780625)) (node (lf 401455) (lf 1080992018976014504) (lf 401455) (lf 401455)) (node (lf 127008023060679) (lf 8523800663) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1677910035) (lf 53332287348761) (lf 3473729) (lf 1677910035)) (node (lf 6778331173) (lf 15772459235) (lf 3383707) (lf 6778331173)) (node (lf 3422871575) (lf 16175177933) (lf 3422871575) (lf 3422871575)) (node (lf 1925339) (lf 115457138711704186634747966) (lf 1925339) (lf 1925339)))) (node (node (node (lf 22541666164741) (lf 62128917192777) (lf 3260675) (lf 22541666164741)) (node (lf 1302683) (lf 14698569883) (lf 3391829) (lf 1302683)) (node (lf 89464347826477860678582308) (lf 108203214755541699262988326) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8523341871) (lf 111225898279995991998988336) (lf 8523341871) (lf 8523341871))) (node (node (lf 1140957193) (lf 1744981) (lf 3358995) (lf 1140957193)) (node (lf 12819095707) (lf 53332690034775) (lf 3490145) (lf 12819095707)) (node (lf 11068532859376584917004) (lf 57731139051561) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 117111478853765) (lf 1007699) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 10268876947) (lf 119311441748167) (lf 3391789) (lf 10268876947)) (node (lf 1335331) (lf 53332689952801) (lf 3375473) (lf 1335331)) (node (lf 925745) (lf 16040960235) (lf 925745) (lf 925745)) (node (lf 1646665) (lf 17114783975) (lf 1646665) (lf 1646665))) (node (node (lf 5838725143) (lf 48933972287513) (lf 3211591) (lf 5838725143)) (node (lf 15369281699) (lf 15772442787) (lf 3506559) (lf 15369281699)) (node (lf 11437512784544570589206) (lf 62129856929895) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6241787981) (lf 141304358953151) (lf 6241787981) (lf 6241787981))))))
set_option maxRecDepth 65536 in
private def p2487855 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146612d83c702f9 0x1fe03f82c70336 0x146e08983850639 0x147615782bb03f1) (w 0x91e12383b10499 0x60c18e83c502f5 0x6d4122424d8222 0x3f408080088763)) (q (w 0x1486231817c8a3f 0x7c420d84eb091d 0x1540ba45238002 0xaac15981f88a4b) (w 0x149e279849e8567 0xade15682b703f1 0x106a23dc42908f5 0x10d220dc001083a))) (q (q (w 0x4019841909e2 0x14a62768474883b 0x14ae00180070211 0x133a231c4f708c5) (w 0x14be262852d89ee 0x109601984250875 0x1cc0ba443b890a 0x12ae27684aa8a63)) (q (w 0x13b4233453389f6 0x3fc083800888cf 0x2f402780848a6b 0x134427684fa810b) (w 0x13d627b84f48a6f 0x1342236c42908d9 0x18c0b844d189da 0x14e627a84de80c7)))) (q (q (q (w 0x12fa29dc4f30971 0x14f623c84bf8982 0xfba29fc2b1049d 0x13c424645418572) (w 0x150e01981f1086a 0x137a2a2c38506fe 0x13d425b454789ee 0xa2e145850a8a93)) (q (w 0x1422264c4ed0991 0x14ec24f454b851e 0x11862768460893f 0x92a22fc4f308bd) (w 0x82c0e5453b8456 0x5ba0e5c1ed03d6 0x13cc26341ed81fa 0xc34263c4e10417))) (q (q (w 0x139c251454d8746 0xf8c13444a38996 0x136c241426983ae 0x132e1ba83128907) (w 0x133a2a7c14b0075 0x118425044cf8a8e 0x151e1f0850a88c3 0x6440c980bb0a9d)) (q (w 0x154616283f88a9f 0x154e15c8231049d 0x68e0d081a30075 0x9b22aac48d03e1) (w 0x13b4250426d83ae 0xeec1e083f88943 0xff41da83fa8aaf 0xfee115825a876b))))) (q (q (q (q (w 0xff6060829d05ad 0x6741c183370499 0xf34193424d87b2 0x54c0a6818e8ab3) (w 0xe8a1cac35f072a 0xc422adc1650446 0x71418a455d85ee 0x70c0fc41c5820a)) (q (w 0x6f41a383148387 0x8cc129455f85ea 0x129e27b84a68ac3 0x482156c2ad0ac1) (w 0x47a090c1110672 0x5ea2b0c3330222 0xc9a2b1c3db0222 0xbd41f181d7068e))) (q (q (w 0x159e294844c8acb 0xfaa0e0c1c10629 0x1242159c2f70566 0x4921f5c1f10842) (w 0xd2418940f581ea 0x9fc01380908843 0x15a60da82468923 0x15a22b5c1b50a75)) (q (w 0xf0c125456984f6 0x344045456d8612 0xcec186456f84fa 0x82c22a4571836a) (w 0x123e24781f08ae7 0x115a2bac21f05d1 0x14a609281af0a52 0xc4a29ec53d05d1)))) (q (q (q (w 0x13b422b4577868a 0x15e602a824888af 0x1482213c42708b1 0x10ae21583dd00f6) (w 0xc6a22cc07302e1 0xca290c1cf05de 0x10a42284435886a 0x1136276844c8853)) (q (w 0x114603d83dd02f9 0x15ee03c80770839 0xc0a2bec3bf0491 0x9cc0da824b0946) (w 0xd941d344a38456 0x160615c824e8aff 0xc122c1c36907e1 0xbbc19985610ae6))) (q (q (w 0x124e24981f08b0b 0x10b2286c3dd0a19 0x284057442d89d6 0x41608283128b0f) (w 0x9221b2c365026d 0x20c13345898456 0xf0c120830884cf 0x10e626d84388483)) (q (w 0x162e1f181d704d5 0x99613283cb04d5 0x1362120c2410489 0x7c41c7848d09e2) (w 0x9ae20c800083e3 0x96a20cc4390065 0xc8221cc22b00f6 0xd92246c3e303ae)))))) (q (q (q (q (q (w 0xf6c28d414d829a 0x1366207855a86cb 0x10e228dc3d10ae1 0xf44251443984ea) (w 0x1fe1ee807e8947 0x22adc3d10ad9 0x107c00044238846 0x107e21b80328003)) (q (w 0x112019c4330065 0x10fc0264045887a 0x136220804c8867 0x82221bc4950411) (w 0x13dc2194209892e 0x10f6273848a8867 0x139221fc4e709a5 0x139c104444189ce))) (q (q (w 0x122e26084ac8413 0x122221bc4f3086d 0x11f422e448989da 0x13623e804c88bb) (w 0x12c2019c4ef0065 0x13c4135447d89e2 0x1256278855484d7 0x111a240c4eb0901)) (q (w 0x13ac26b444789d6 0x626d8000892f 0x108a218c46f0861 0xf7421c442388de) (w 0x11be05280088873 0xc9619283c90651 0x94a194c46f0321 0x21a1e4c213041e)))) (q (q (q (w 0xc82027c0bd009e 0x492043c3df0726 0x83c0e340bd81ee 0xe8a237c3150626) (w 0x10ec0ea44ad82be 0x10ee22b84e283ab 0x15ea258c15b0745 0x1492260c10f021a)) (q (w 0x90c17444d381da 0xd0410f849103ca 0x98a248c27d004e 0x34424844d7879a) (w 0x136e10e85428923 0x22272c06102e1 0x922030c07100c2 0x1dc21944e7845e))) (q (q (w 0xd040924433845e 0x33c04844eb804e 0xb242a144ed8046 0x6d42ad44ef8582) (w 0x12040e944f1867e 0xe0c1fb44f3883e 0xf5c2a844f787aa 0x15561c084948aa3)) (q (w 0x15b6110821b09dd 0x15c615282a70925 0x56c1b6821f0a99 0x11340c484908a9b) (w 0x11e425f84750912 0x1246263839c8913 0x6ba263c4a70891 0x6240b180d10912))))) (q (q (q (q (w 0x163607b83048913 0x163e1bc837303f1 0xe722c8c37307e1 0x75c19545398a72) (w 0x9aa2cac5070b27 0x15522cbc24b0372 0x15561d1839d043a 0x8b611682970491)) (q (w 0x2de06380b70115 0xa5e1f584b30551 0x80e12482030495 0xfae0ff81fd048d) (w 0xa5a259c2a505c9 0x8b412482978406 0x155411184348b33 0x3b408f45558746))) (q (q (w 0x1676066841e8b37 0x13060bd84c102f9 0x3be077810d023d 0x3bc20d801f01e9) (w 0x3d61f1826c81df 0x23a136c0710011 0xfda064c0c900f2 0x3e42ad438b8716)) (q (w 0x156e10585270372 0x12042a182cd03a1 0xbcc20d42cd891e 0x50c08f42f3891e) (w 0xbc42c64143828a 0x8ee11d83ce828b 0xe74111821d0a89 0x9d42c445458746)))) (q (q (q (w 0x14ee13a853a8b13 0x45a2cfc48b08d5 0x5a4135415182a2 0xdb42c245a182ce) (w 0x3aa2c2c0f702b6 0xdac0a240eb826a 0xdae1e083f6828b 0x167e228859f0871)) (q (w 0x13aa2d1c0a10321 0x22a275c18902c6 0x12a2263c25b098e 0x8ac12482590a4e) (w 0x169e1b6839c8b4b 0xee61e383b90981 0x16a612d83bf0aa1 0xea41d28147072d))) (q (q (w 0xe5e1e1830a828f 0x9dc22883c704b5 0x88c26d425b80f6 0xea617d83ce874b) (w 0x150a1e1c07504c9 0x8ac12c44db87ce 0x136e1f284da8b57 0xb224fc49f0489)) (q (w 0x16a2217c033085e 0x11ac233848b09f6 0xe9410382e28b53 0xe041f385430aaa) (w 0x154406580d3070e 0x138c27d81af076a 0xc6a103c4750976 0x11ba1d2c4f7077a))))))) (q (q (q (q (q (q (w 0xe0c290446f85f2 0xe042a143d787ae 0xafc2a14387870e 0xe0c29c42c7858e) (w 0x1cc29f44bb89ee 0xfe42a482e48a43 0xf1e1e3825c8a73 0xee229fc5a10869)) (q (w 0x43420e43b9830e 0xf1418e441d821e 0xa4a2a4c5630222 0xbec246455583ae) (w 0xddc1f845ad8722 0xbd418845af8576 0xbc41794345868a 0x9c140809085e7))) (q (q (w 0x16c61b881f88503 0x624140437786ee 0x10342a8428181a2 0xbbc19783048aa3) (w 0x16d61b181368b67 0x132a2dbc14b026d 0x53420344cb8206 0x67c1c683f68b73)) (q (w 0x133c1ce419f87aa 0x16ee28f8172899f 0xba22dec23d079d 0x15722dfc22101a6) (w 0x16dc0c9455d86a6 0x1c00181f70652 0xb142cf4003814a 0x30c14d82d6814b)))) (q (q (q (w 0x1424118850a8537 0xca623a81ae85af 0x47a2b3c5670115 0x58c08f459f88ba) (w 0xbec04345b7866e 0xd161ba8344810f 0x15da2d6c34b0b59 0x5a4219457785ea)) (q (w 0xf5e19783d68867 0x11ba244c40f0911 0xf6c2a44005800a 0x96e1ee825a87b7) (w 0x1532237c3dd0a31 0x61c26043418682 0x3be0c380ee8983 0x3aa0c3c2c5040d))) (q (q (w 0x15c21940eb85fe 0xbfe07b8340840f 0xa820c3c40b030d 0x134c18442a18146) (w 0xf4425284cd0496 0x2f619f80bc8683 0x13ec219c5570ac5 0xc7c26a84d108da)) (q (w 0xbbc1ec81110666 0x134e2b9851a89a3 0x13561fb83810b31 0x17e02f80d90b0d) (w 0x164a133c23904cd 0xd8c0c7451986fa 0x152605181908a37 0x33e0678023011d))))) (q (q (q (q (w 0x2c22a6c0ff02e9 0x6d417f40b18146 0xad41f742ff87a2 0x12461c184908ae7) (w 0x156a273c05709cd 0x84c1f7455b80b2 0xedc0bd421387da 0x75c11e4593878a)) (q (w 0x16661af83cf0656 0x5e60bf83bb02f1 0x16ca0bfc0c5035d 0x4440bc43bb8922) (w 0x109606984248923 0x45a26bc4d70655 0x8d400440e781ce 0x170e07f81070b83))) (q (q (w 0x7222e2c2a30b05 0xb142d445c78036 0xb940ff82e68b53 0x172615c850883ff) (w 0x142c28385650a21 0xdb428a45658a26 0xdb419e858c8b97 0x173e19e83048b9b)) (q (w 0xeae1db83ab0b99 0xfc2150c2370541 0x8dc2c743b78546 0x45e07081168b9b) (w 0x9522bac40f0ae9 0xbe41e741bf837e 0x174611c83ce85f3 0x2cc05c804901b9)))) (q (q (q (w 0x10441f74049815e 0x2e61ec850c8167 0x196032805d0011 0x2206ec0cb035d) (w 0x7540f140198032 0x14e050805283ab 0x5ba0f1c0730aa5 0x660f681710032)) (q (w 0x914085859f0949 0xe44114825f0656 0xa8c28e82fb0752 0xddc1f8439184de) (w 0x6c2bb450d846e 0xd161a28375038e 0x15a22a9c0cb05c9 0x6d410585270482))) (q (q (w 0xbe01780b48483 0x12522bbc2c50b55 0x7fe17281ff054a 0x105a2cfc2af015d) (w 0x16ae1f883ef06ea 0x174e13582c90869 0xc722eac3d10a21 0x13ba2ebc3bd07ea)) (q (w 0x10341fb819f0712 0x12ce16084b28bb3 0x8f214dc29b0321 0x1a42c0429f853e) (w 0xfb428d851c8b03 0xf442b545db87de 0x115c2cd81748ad7 0x166e08881af08ea)))))) (q (q (q (q (q (w 0x24029c23900a5 0x8e60ba810701fe 0x174a2eac5d50a11 0x155c1c68021004a) (w 0xf6c090816702d2 0x14b427a845d0ac6 0xc2426284cd08c6 0x14442ea81b505de)) (q (w 0x9619c840d0a12 0x3b411c819d0a0a 0x6040ef829102ea 0x141a04ac095012e) (w 0x25628980950516 0x52c01880350349 0x2bc0c88193042a 0x48600480a1015a))) (q (q (w 0x8560ba810701fe 0xce623184f50865 0x10ce04c80970429 0x6b41b483b705c9) (w 0x5d40768561060a 0x12dc26282ef0666 0x14442ea833908a6 0xb1404b818104de)) (q (w 0x1414219819d081a 0x43c0f84095812a 0x25604a8512835b 0x6bc0a181610869) (w 0xa9c16e83f7092a 0xc2412083bd05e2 0xb040da820b081a 0x6e418441438592)))) (q (q (q (w 0x28c1d481f883e3 0xe44057850d0b5e 0x56407b82ff0a2a 0xcfc0da83e3081a) (w 0x14442ea81810a12 0xa2c2858507042a 0xa2e04a8099012e 0xbc61be810b0649)) (q (w 0x16c0e984830885 0x122c03e82490aee 0x119423585a90a4e 0x16c2d243918456) (w 0x423f844303a6 0x5f4086807d04d6 0x16c124410d82f6 0x427c84430a4e))) (q (q (w 0x4340b381690aae 0x5405a82a30722 0x59e11582c50016 0x8ac08681b90489) (w 0xfc410b8030821b 0x5dc1fd41d3816a 0x1284255811f021a 0xcf40c3845708ce)) (q (w 0x14741b383770a2a 0xdc0a981d30546 0x63c051809f034a 0x56407b82c50326) (w 0x42417e80e3021b 0x103418c817502ce 0x8542ea81538a22 0x9bc2a581df0112))))) (q (q (q (q (w 0x25404c80970302 0x67414582570522 0x6b41fb40958a0a 0xa9c15283bd0b26) (w 0xbfc0a282410612 0x25e0da820b01ee 0x5d417680ed0611 0x3840a84145879e)) (q (w 0x167a0a8c3270642 0x25428741678146 0x4221805a812b 0x91407880f9045e) (w 0x6d429382410ad2 0x16e05d81a48003 0x5c2041c08300a5 0x25604a80bb80ce))) (q (q (w 0x722078c1830a09 0xab40fc4017802e 0x105c1b8801702ef 0x2d42a085ab042e) (w 0x1a4147809907e2 0x25604a84590572 0x10920c3c159035d 0x17404141ad8196)) (q (w 0x20e02082e880bb 0x162c13483fd0535 0xaf41be84d6842b 0x42c1e0855707ee) (w 0x8be1f1817902fa 0x174120c53502e9 0x1d4117405d80ce 0x13d423181d70b16)))) (q (q (q (w 0x124403a823884d3 0x9ae07681748473 0xa2e0ce8025804a 0x166a07cc0f903e1) (w 0xc741c681ad02b2 0x16842b18469087e 0x74423f848501f2 0xce426884c50516)) (q (w 0x674088833305de 0xe3c0d684dc83e3 0x11ec0ac82ff035e 0xf940bd810f0682) (w 0x155c1da83bd077e 0x9ec0ce840d07f2 0x105a0bdc1b5067e 0xa8c0a283ef0a1a))) (q (q (w 0x13e40a2c20b0002 0x144c1f1817b0517 0xa460da833f04f6 0x6d4148814508c9) (w 0x144c1f1827b067e 0x3e419681ca828b 0x32c069841d0016 0x13e423d820b035e)) (q (w 0x5e41e281690a02 0x24c0ac817d045e 0x103410a817100ea 0x60c0ce850900ce) (w 0x2e0eb85d50a22 0x32e0e5801b03d5 0xcb41a585cb0b19 0x5c40ba80930196)))))))) (q (q (q (q (q (q (q (w 0x13ec1fc83bd042a 0x2c23284670416 0x144c0a2850703ae 0x19c206808903e2) (w 0x60c0ce850904ae 0x3e2005c5d50a22 0x7342d0831f0a5e 0x1d40408265088a)) (q (w 0x95c2b1849102d2 0x24e17783330222 0x47c10281610599 0xe2413583050612) (w 0x175c18e831f033e 0x82c213843f09f6 0x24c232846908ce 0x44419982ef004a))) (q (q (w 0x1444284819d0a26 0xb2416082bd0baa 0xb7c08781d4804b 0x121c0d7811f01a6) (w 0x56404b847308aa 0xcfc13d82c9033a 0x5d4076828b036a 0xcfc13d8257081a)) (q (w 0x46c0f24093836a 0xb7416d8143035e 0x109c21e847109f6 0x11a423184670002) (w 0xcfc0da809308ca 0x24e0ce840d04f6 0x84c085859906f5 0x56420b811f07da)))) (q (q (q (w 0x3b40a8832d0696 0x114c0ba83cd046e 0x141c0eb826904c6 0xc641f182670126) (w 0x175400582bd004a 0x254044805d0a22 0x6742848067081a 0x5740d7400b8306)) (q (w 0x2c282402581a6 0xd401880ac8017 0x2842d181a500b6 0xdcc1b380090266) (w 0x147407f810705ee 0xdf42d581750576 0x176162840d076a 0x5640d780c50241))) (q (q (w 0x60c20680ff020e 0x174280847b02ea 0xddc20b405d833a 0x2a4049c3ef07e2) (w 0x25e06b854f0146 0x158c289817b02a5 0x17428881830112 0xb142ab806704e2)) (q (w 0x2a6206819d012e 0x39407185610219 0x4c0848159017a 0x109c03a809b003a) (w 0x25c05484690b52 0x254044817501da 0x14440c1819d081a 0x4e033827100ba))))) (q (q (q (q (w 0x158407c81610a7d 0xbbc2b183db071a 0x11204bc19d0666 0x8400881610442) (w 0xbcc0878435035a 0xd742c984950926 0xc2418682a7054a 0xcfc0da800109e2)) (q (w 0x5fa000c20b0a4e 0x60c206815302b2 0x25c289800104e2 0x1444044817501da) (w 0x11ec27a806700ba 0x10fc27c820b08ba 0x11bc03e807f09fa 0x140423684ff0916))) (q (q (w 0x60c13882c50026 0x142c02e85d5033a 0x1414284800b00ce 0x2e0e683c28003) (w 0x13f4236843f0499 0x6741c183b50a02 0xcdc2eb84f68023 0x13ec234843f0222)) (q (w 0xabc2d8401388ce 0xf6a010c21307da 0xcdc27b80130a6e 0xf042b140458706) (w 0x127a009c013008a 0x11629c82e5077e 0x1761c384db07ed 0x69203ec2290761)))) (q (q (q (w 0x5a420e4037806e 0xae41198092812f 0x600080950b02 0x24e18383af0619) (w 0x42000c0010a1d 0x460c1819d0026 0x62c03384e50b75 0xba2000c0010027)) (q (w 0x10e06981af0086 0x132a04ac2c90aa5 0x87c25640a985ea 0x912072c33b06da) (w 0x3e626484a1072e 0x5c2054c34d0151 0x144a034c0690316 0xd2418a40ff8692))) (q (q (w 0x14b427a83a48213 0x428b410d8706 0x43e08885b68003 0x6f42af85c304a1) (w 0x46e16483868223 0x486153821d05d1 0x242058c2af0161 0x46c1fc401f803e)) (q (w 0xde41f8411b87ee 0x51600085028287 0xa82024c0850091 0xdc42bf4151855e) (w 0x10340c4818682a7 0x2f20aec14501a2 0x16bc1a2851102b2 0xb14285826503b6)))))) (q (q (q (q (q (w 0x130205ec1df057a 0x2f417385570442 0xa54047805900ea 0x40ef80270502) (w 0x344206827d0312 0x58617b851c817b 0x125401983e50715 0x5ee112849b0932)) (q (w 0x1540bfc18d02e1 0x8e42b2418b87d6 0x8c02a811d0216 0xc040c5817b09da) (w 0x149c25983990002 0x113422b80bd08e6 0x254238846309ea 0xb94162850b05d2))) (q (q (w 0x11d413e840d01a2 0x62e0a2818902ba 0x3e60fe820101f1 0xf8c0eb855901e9) (w 0xcb4199810b0a26 0x33c092811d00ea 0x144407c817b0046 0x12cc1cc818b0baa)) (q (w 0x113422b80bd0a0e 0x254238846309ea 0xb1428582bd05d2 0x9f420680d105ca) (w 0x5140c4815d08ea 0x7fc24d402382b2 0xb9c1fc822507ca 0xfc40a8837681eb)))) (q (q (q (w 0xaf4162850b01f3 0x3d61cc840d01ea 0x90c17985830615 0x3d4276805900ae) (w 0xa9c2d585d50a22 0x115c05e80230546 0x118c27a820b089a 0x574238847308ea)) (q (w 0x3440c4827d0966 0x61a011c145081a 0x62401184c308f6 0x14140a280d1081a) (w 0xd642d781f88047 0x15e0ab856d02a2 0x142c17482bd035e 0x103406882e5058a))) (q (q (w 0x5d40818510817b 0x91402a81b501eb 0x4761d683bf0492 0xea42ea807d0a21) (w 0x176428980a907c6 0x5442d781f9023a 0x1f6162850b057a 0x86c05e84730a4e)) (q (w 0x9f417282e90b7e 0x10340a280d10046 0x86c0d982088153 0x9408e853900fa) (w 0x149c0d7813b027a 0x130c25c84bd08f6 0x344011827d0152 0x5d203ec145081a))))) (q (q (q (q (w 0x28405580a98a3e 0x7e41f881530326 0xd540fd815106ee 0x554283850b02f6) (w 0x12cc1cc81af0086 0xb9416282bd012a 0x34420682e90432 0x14c05440bd84fa)) (q (w 0x23c02a807500a7 0x9f40bd80410122 0x64a020c40d01a2 0x7e40938153010a) (w 0x5440b8805302ea 0x7ec03ac3eb00aa 0x141c28583550082 0x11cc23a8527089a))) (q (q (w 0xaf41628219017a 0x12cc04a82e505d2 0x3441cc827d0002 0xa40644041881a) (w 0x9242478059085a 0xefc1f283e709b6 0xa608c827d075a 0x142c1ac815103f1)) (q (w 0x14e42a882bd09de 0x1034068827d0052 0x6dc02a80f48053 0xeb41df80450406) (w 0x6dc1a1404587f2 0xefc1fa82450636 0x1442054c3ad077a 0x10dc0d881b70aba)))) (q (q (q (w 0xfdc1be83a70432 0x7e42d685130152 0x125c0a881d106ee 0xb1420f850b0902) (w 0xa402282bd0592 0x4ec09e81570b5e 0x5542838355004a 0x11ec2148527035e)) (q (w 0x12dc26184b90a5a 0xe6413e807d0082 0x103406880230232 0xaf402b4029828a) (w 0x892020c2c50a16 0xcc24c85af00ea 0x104283835502ae 0xaf416282190a16))) (q (q (w 0x10c04a82e505d2 0x11ec29384bf035e 0xa428084f909fe 0x8c1cc827d0002) (w 0xa60a2840d01a2 0x16c01a80310161 0x5d40a58071034a 0x28c28f81910326)) (q (w 0x16bc1f883770006 0x61401180290546 0x4bc09f4023828a 0x1642188423005a) (w 0xfb4124849306d2 0xeb41df83e509ce 0xba4111805d0236 0x11c427a815f012a))))))) (q (q (q (q (q (q (w 0x12cc239852708be 0x34423c84bf0242 0xfba014c40d04fa 0x10340d780290546) (w 0x14540c2815f01a2 0x8e0a28023082e 0x5ea014c3ad0af9 0x10ba016c1e10236)) (q (w 0x674011400d801a 0xce2d084c08047 0x91c01483eb0059 0x149c226827d0122) (w 0x11c4239847509ea 0xb613e82e90966 0x14e425c85270051 0xd620682c9012a))) (q (q (w 0x594111853d035d 0x12fc04180908083 0x10e23a8479089a 0xb2022c44d0651) (w 0x34413e840d006a 0xb60218479097e 0x143a014c2970051 0x159c0d740238046)) (q (w 0x10e15d8142806b 0x1154231855b0065 0x16400f403388a6 0x15e2998556803f) (w 0x16616280a50872 0x8e1f9823f0045 0x6ba02dc3f30289 0x176068840d0272)))) (q (q (q (w 0x9f4068840d0059 0xe0407c8514805b 0xf941fc83f7057a 0x1dc007841b091e) (w 0xa94153808b0122 0xb427a844d0546 0x142c02e847108ea 0x9f403080df00b2)) (q (w 0x16c0c2840d01a2 0x5d402a8023033a 0x143c007c02301da 0xb606684348047) (w 0x16617783330b19 0xdda02dc51f0a09 0x10541f783ed0556 0xdd4159831080bb))) (q (q (w 0x51a038c41506a2 0x4140e381f5044e 0x10541ba80710566 0xcc419a85110a2a) (w 0x1c628981df065a 0xb3a03ac15f0b4d 0x13aa03bc2a90b12 0xf14260407d89a6)) (q (w 0x80c16580768107 0x1294115827504b2 0x31c2ce4077895e 0x462058010812b) (w 0x10aa051c2730ad5 0xb2052c49d078a 0x2c0be402d818e 0x14ea005c463021a))))) (q (q (q (q (w 0x11b429384510766 0xa2054c50109f2 0xa61f283e7077e 0xc0c03c82430115) (w 0x2dc116854280f3 0x2401781f88163 0xbe098813300ca 0x39a032c2d105d5)) (q (w 0x84400b40b78292 0x2f617a8108802f 0x32064c183021d 0x103c020400d807e) (w 0x10619783ba807f 0x2a073c1f70b31 0xf54008400b87aa 0xfe069803e8023))) (q (q (w 0x39a014c3ad0051 0x4c28140e785f6 0xbd42e8853481eb 0xdc0e9410587c6) (w 0x5d40578015013e 0x16d200ac067016a 0x59c0ba802f01c6 0x19c00a818f07e2)) (q (w 0x5615a80d900be 0xf6401183f30a06 0xde028829e805f 0x1f2028c0550051) (w 0x13403b405f81ee 0xcc07784b502d2 0x25420c84f308fa 0x2fc0d28141005a)))) (q (q (q (w 0x3340c78193013a 0x38c19e805f018e 0xda42ea8511006a 0xfc429a805500c2) (w 0xfcc11f816f02e2 0x634272822b0022 0x9d403d80890232 0xbc0b18189033a)) (q (w 0xb616c82b50816 0xbf4070805f0b29 0x1841b483950a22 0x5bc0b883f1020a) (w 0x142c15a83e30732 0x6340088513005a 0xbc08c808907e6 0xf64011401187b2))) (q (q (w 0x1142008c011005b 0xf6423184f506d6 0x18402d816c8067 0x13628281ed09ca) (w 0x8640d881e90a0d 0xe7c054832d00e2 0x57c27b84bb003a 0x8fc02a8029011a)) (q (w 0xb64008850507e6 0xfc41b484df093a 0xe0c0198449056a 0x9d4205819d0a26) (w 0x8c017818500f6 0x16cc288405b87b2 0x5d407681030baa 0x8fc1f8836900b6)))))) (q (q (q (q (q (w 0xad426280110a0a 0x67428983830066 0x8c01781850816 0x16e28581dd07b2) (w 0x144425180a50145 0x764192832d0692 0x135202fc50b0a0e 0x114401483f90766)) (q (w 0x12ac236852709f6 0x73412e84af0952 0x45402f834f064a 0x9d41ec805500c2) (w 0xa6285807b0456 0x168c0c9814b0b69 0x5d428f80fd0142 0xfc41b483950052))) (q (q (w 0x16c15a839907e6 0x61400885050816 0x8c16c819d005e 0x1440ba402987b2) (w 0x10427080ed0a4e 0xcbc1d68383073a 0x14440a8858e8083 0x13dc1da8041057a)) (q (w 0x163a020c3690706 0x1444144805180ca 0x1c419782190a0e 0x6bc1ce839f018a) (w 0x140427e847b0882 0xfc41b4815f0082 0x141420583f3047e 0x67401781850022)))) (q (q (q (w 0x144c1c1802905b2 0x1061ec8023056a 0xcbc03a800b09bd 0xaf40a8858f0a22) (w 0x102c27b83b50782 0x1442005c383033a 0x314197821900a2 0x11040d7839d073e)) (q (w 0x2c28084fd08f6 0x102c1f8815f0b06 0x9bc15a8383033a 0xbc0c285130082) (w 0x2e01483d90046 0x40c1e785cd0625 0x1061f182f50692 0x97c1bd820d05d5))) (q (q (w 0xf3c19580eb04c2 0x5d403082fd022a 0xad41f8804107c6 0x147c0b585868083) (w 0x14a020c2b50082 0x36c2a78085014e 0xad41f883950082 0x8c014800b009a)) (q (w 0x224008850507b2 0x2e1f98399005e 0x2c28a805d0045 0x2011c3d90023) (w 0x140c1f983d9002a 0x5600d80088003 0x5e2017c06d037d 0x1ec231803305e2))))) (q (q (q (q (w 0x1061e384508067 0x102022c045011d 0x10603d8463094e 0x200cc0630031) (w 0x73c2894051830a 0x9e41ec80410066 0x4600885088067 0x16e1eb8383099d)) (q (w 0x48c229819d0065 0x16c28983250216 0xd5c204836902c6 0xfbc1f883950a2a) (w 0x6240ec850b00ba 0x141419f8001004e 0x4415885110a0e 0x14a2008c3f30172))) (q (q (w 0x67402dc15901ee 0x144419f80270312 0x40688507081a 0x4628280110a1e) (w 0x154019812b02e9 0x7640d7803508e2 0x6740c0850704f2 0xce285800100f6)) (q (w 0x14c405780a10a3d 0x57c01980c500e6 0x102c28482b10032 0x4402e85150052) (w 0x114402b825a8023 0x67403d80198b52 0xb142068001030a 0xfcc05c80110a1e)))) (q (q (q (w 0x141c000850b04f2 0xc29a85308023 0x142415883f10b1e 0x4402e85150052) (w 0x3c2e485aa8007 0xfcc05c80030a1e 0xa0c29040038022 0x145400582d70a12)) (q (w 0x2e001825700ba 0x3e005802d0a11 0x176c1fe80f9082d 0x16c0cb85c90322) (w 0x3441f98511067e 0x144005850f081a 0x141c0008505004e 0x46001800f047e))) (q (q (w 0x634031853502dd 0x4044800f0022 0x1cc02480528023 0x4044823f0b92) (w 0x3c008800b0006 0x2e0dd81f88007 0x1ec13b82c50031 0x5bc2728534801f)) (q (w 0x6601185088023 0x14840c682350a3d 0x404484590a62 0x8e00c8003051a) (w 0x3c285828503c5 0x674011850f081a 0xc000818507b2 0x41c0ba40018032))))))))) (q (q (q (q (q (q (q (w 0x3e16981508007 0x6619e80f7023d 0x2ca011c4130ae5 0x16e2010c4110042) (w 0x6442a4809f05aa 0x63c1e780e9031e 0x5d428f818c804f 0x1184125402982e2)) (q (w 0x15ec07d81b9027e 0x36048808b001a 0x112c10385270b2d 0x144421a800d0892) (w 0xf411481fb0baa 0xec1e781f90b1e 0x3a409a83f10b06 0x9b405580df0262))) (q (q (w 0x8fc282805300aa 0x64404f809d0a92 0x182006c18f025a 0x6340b8816f01c6) (w 0x6640cd800d0232 0x63c285850f04fa 0x2240cb8191010a 0x8c0d481a70b46)) (q (w 0x1714174400d832e 0x32016c22309b2 0xcbc2a2400d8a8e 0x113c2c784410a22) (w 0x15bc1f88583057e 0xa402a80ab098e 0xf7c289819b00f6 0x152401b802707a6)))) (q (q (q (w 0x8fc04481910b46 0x95c0d481a70356 0x143c00682750456 0x65c01085150046) (w 0x9e11182e8801b 0x145a006c1850019 0x143a006c00d0002 0x33c04b402984fa)) (q (w 0x1ec228807f02f2 0xfc40b083128067 0xe1429280b08093 0xd3c09580750a26) (w 0xb0c20f4051865a 0x3ec079841b0a46 0xbbc19785b306ca 0xf74020405386da))) (q (q (w 0x7340eb850b0083 0x1440298513010e 0xb941ac852d001a 0xa8c28e803f09ce) (w 0x1340688121001a 0x1e42a240518232 0x15e15282ef065e 0x7409485250121)) (q (w 0xb941bf805280b7 0x15c016807509ce 0x57c0688121065e 0x7bc2aa81e8805b) (w 0x142a029c20d041e 0x734020835f091a 0x14c1bd8361010e 0x2240168513069e))))) (q (q (q (q (w 0x14542878029001a 0x144411f85d50a5a 0x20c2c6402d86d2 0x12029c33d0756) (w 0x5d41d18061065a 0x144415181030b06 0x110425f80e50aea 0x103c0d7847708f2)) (q (w 0x14540af80d1043e 0x8fc01180210a1e 0x16283827f001a 0x40c1a9858f0091) (w 0xb402883f08093 0x16c02485d50a22 0x82c2268441097e 0x11d423b84790a4e))) (q (q (w 0x6bc007847108e6 0x14006823f02be 0x34408c8029009a 0x143c0108515081e) (w 0x4ac065402d8046 0x1040ba81cd0206 0x1142388055003a 0x8fc0af81af006a)) (q (w 0x142c149807b001a 0x1454068840f005a 0x84026850f0052 0x46411f80890046) (w 0xbb428c4005800a 0x1634289810b073a 0x144402c8019067a 0xaec02185830baa)))) (q (q (q (w 0x68c01e8052805b 0x160c28d85d50a22 0x15e201ac3f10b22 0xee400881710baa) (w 0x141411f8089031a 0x7e401a82a3007e 0x1224283823f005a 0x82c293847108c6)) (q (w 0x11dc220845708e6 0x6bc23a844d003e 0x1454207800d02c6 0xa400285050042) (w 0xf84011850f01a2 0xcc285400f801e 0x129c226801f001e 0x6bc238847508c6))) (q (q (w 0x14540688163081e 0x8c010850f0052 0x6140028505001a 0x62002c0010a2e) (w 0x7dc1bd400d82b6 0x75c2de400f83e6 0x1082003c00705fa 0xa1c127401185ea)) (q (w 0xbd428940198462 0x8617d8512803f 0x144a011c3210a25 0xc8c2894029864e) (w 0xce1958512805b 0x144a01ac3470a25 0xf7c289403d87c6 0x1061c98512807f)))))) (q (q (q (q (q (w 0x144a021c1d70a25 0x2f4289404581ce 0x13608885128093 0x144a003c0070a25) (w 0xf41e740118022 0x1bc00c40518462 0xe03580028033 0xf3a029c45d0191)) (q (w 0xa3c0264055803e 0x15e209850e809b 0xb5202cc2b50a1d 0xa3c017405b85b2) (w 0x17620780e4805f 0xd5a00ac0e30029 0xa6402d405f8086 0x8d400a818e80c3))) (q (q (w 0xf3a00ac24f04aa 0x171c0ba40638042 0x9a032c2530792 0x6642c9402781a6) (w 0x14b423183650226 0xa74060805a80d7 0xcc02f802c80db 0x8401e837106be)) (q (w 0x41c01a81c0807b 0x1c61b684b080bf 0x142203ac15b0b4d 0xd9a03bc503000a) (w 0x13c04d4079816e 0xe841ad83a2809f 0x65203dc2e10ae2 0x16c0368039026e)))) (q (q (q (w 0x15e02b85168073 0x9a02dc01f00bd 0xcf403a4027881e 0x1b619e807080bf) (w 0x145a01ec3730079 0x104428b403f807e 0x1d6200851680e3 0x145a03ec3ff0a2d)) (q (w 0x10428b407f8342 0x20e20285168083 0x145a042c4030a2d 0x10ec02f4087880e) (w 0x8c085837d001a 0xdc0c840238052 0x11c0274029879e 0x31405a80af0062))) (q (q (w 0x3f40ba4031835e 0x6c04c816c806f 0xf2400b81c9016a 0x5e0398253049e) (w 0xfc02080790065 0x15c02c83ee8037 0x84021801a808f 0x142400280f4809f)) (q (w 0xfc020808280af 0x84c1af837a80b3 0xfc1e7405f87da 0x1452041c2ed05de) (w 0x45c0ba407180e2 0x30c030803d029e 0x161401f8059010a 0x140c1f683ef00ce))))) (q (q (q (q (w 0x84c1f6805f06f6 0xf61cc80470a22 0x1c0218039010d 0x2640d781e7032e) (w 0x85c10780b5018a 0x8641be804506f6 0x1b41ce810b003a 0x1174271800d024a)) (q (w 0x56426684c908f6 0xcf4023840f01ee 0x3c01f851106da 0x45c01940078732) (w 0x3601f807500fe 0x2dc071814d0065 0x8f4021800d031e 0x1c2e782ed0106))) (q (q (w 0x3dc0b881750a56 0xfc033851106da 0x1e1cc800f07d2 0x1474031804f0479) (w 0x5d41f8852b055e 0x19c2c2803f000e 0xbfc01e85030a0e 0x103c288850907a2)) (q (w 0x14c0114007808e 0x1741e683cb09d2 0x141c1ab801703b2 0x103c1cc851101ee) (w 0x65c00a40178032 0x24c266847b0062 0x9540ba81b10376 0x6400b828f005e)))) (q (q (q (w 0xae403983f10a06 0x103c19e836d000e 0x144407b8159008e 0xabc1bb8514800f) (w 0x5603883ef07da 0x1e00a80f1000d 0x1424044807302fd 0x1e2828007000a)) (q (w 0x5e1718027058d 0x6606b80d50075 0xd841e7807d031d 0x94c032800b06c6) (w 0x5d400781010b82 0x1cc1f783f1006e 0x3d400285090572 0x1e00380150732))) (q (q (w 0xfc01080410059 0x1e00080068017 0x5cc29a8235079d 0x132007c00700e6) (w 0x70a00ec00700de 0x1c00f83170036 0x8e08180068043 0x1a013c30f000d)) (q (w 0xdcc003402d86f2 0xc60e28006805f 0x1a019c58f000d 0x14d400340378386) (w 0xee02480068073 0x1a01ac035000d 0x44003401f803e 0xf607f80068023))))))) (q (q (q (q (w 0x1a001c003000d 0x904003404380aa 0x12602d8006808b 0x1a026c2f9000d) (w 0x13400440078a9a 0x10403c800a809b 0x8cc11d804c8017 0x4401d802f006e)) (q (w 0x7c01e80310046 0x440c6800e8023 0x3e000803f003e 0x4600f802f0035) (w 0x8200dc2330085 0x5dc11a8039005a 0x6c01b806f04a6 0x3c0348011007e))) (q (q (w 0x8600f80508037 0x76400d8011056d 0x7403480010042 0x341f6400f801e) (w 0x8ec0ec80290066 0xc0ba80090ba2 0x1c01f800f003e 0xfc4005851c8007)) (q (w 0x15a005c001003e 0x8ec019400d801e 0xd4024800b0012 0x1c006803f003e) (w 0x4002850300ce 0x19c001800f0a12 0x142400680050a06 0x11a001c001001e)))) (q (q (q (w 0x8d402240058002 0x2401382528013 0x1cc15c817507e2 0x2e0cd80dc8013) (w 0x224006c00900ed 0x260048508801f 0xa007c00f0101 0x9c40044011866e)) (q (w 0x761ed80028037 0xa00fc4910005 0x4c00640218192 0xe03580028027) (w 0x32004c07b0011 0x64006402380ce 0x3605d800c8033 0x5a00ac0010029))) (q (q (w 0x4fc00d836f0736 0x2b4223802b001e 0xd640d68009083e 0x9400f801d0032) (w 0x4b409b800b035e 0x11d4271819700fe 0x14b4001845f097e 0x115c0c8819308c6)) (q (w 0x284229845508b6 0xe400880210096 0x5d4282818101da 0x8c009800d000e) (w 0x400a815f081e 0xa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2487855 : (runProg 5 (evenMask 217) (s2487855,get4 s2487855 0) p2487855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h30 h32 h33 h60 h91 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u22 Z1502 22) 30) 32)
  have u26 := (R u32 (R u30 (R u22 Z1511 22) 30) 32)
  have u14 := (R u32 (R u30 (R u22 Z1514 22) 30) 32)
  have u62 := (R u32 (R u30 (R u22 Z1515 22) 30) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u78 := (R (R (R Z3977 u14 14) u60 60) u124 124)
  have u90 := (R (R (R Z4031 u26 26) u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u93 := (R (R (R Z4062 u29 29) u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u126 := (R (R (R Z4165 u60 60) u62 62) u124 124)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2979 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3138 93) 121) 126)
  have good : Claims4 f s2487855 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u37 Z1908 37),Z3246,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z515 u3 3),Z2241,Z3645,(R Z515 u3 3)⟩,⟨(R u90 Z904 90),Z2541,Z3886,(R u90 Z904 90)⟩,⟨Z1394,Z2808,Z1394,Z1394⟩⟩,⟨⟨Z157,Z2029,Z3324,Z157⟩,⟨(R u93 (R u78 Z631 78) 93),(R Z2325 u125 125),Z3710,(R u93 (R u78 Z631 78) 93)⟩,⟨Z994,Z2641,Z994,Z994⟩,⟨(R u93 Z1594 93),Z2884,(R u93 Z1594 93),(R u93 Z1594 93)⟩⟩,⟨⟨(R u7 Z341 7),Z2126,Z3410,(R u7 Z341 7)⟩,⟨(R u71 Z746 71),Z2385,Z3763,(R u71 Z746 71)⟩,⟨Z1129,Z2666,Z1129,Z1129⟩,⟨Z1754,(R u57 Z2925 57),Z1754,Z1754⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z2207,Z3530,(R u90 (R u78 Z472 78) 90)⟩,⟨(R u65 Z840 65),Z2450,Z3827,(R u65 Z840 65)⟩,⟨(R u32 Z1199 32),(R u101 Z2732 101),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1831,(R u121 Z3037 121),Z1831,Z1831⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1931,Z3264,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z546,Z2254,Z3654,Z546⟩,⟨(R Z913 u86 86),Z2565,(R (R Z4137 u60 60) u124 124),(R Z913 u86 86)⟩,⟨(R u32 Z1411 32),Z2817,(R u32 Z1411 32),(R u32 Z1411 32)⟩⟩,⟨⟨(R Z164 u3 3),Z2064,Z3339,(R Z164 u3 3)⟩,⟨(R u78 Z682 78),(R (R Z2353 u14 14) u62 62),Z3718,(R u78 Z682 78)⟩,⟨Z1010,Z2645,Z1010,Z1010⟩,⟨(R u32 (R u30 Z1609 30) 32),Z2911,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩⟩,⟨⟨(R u71 Z362 71),Z2140,Z3432,(R u71 Z362 71)⟩,⟨Z765,Z2392,Z3778,Z765⟩,⟨(R u71 Z1167 71),Z2677,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1761 u97 97),(R u121 Z2936 121),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u78 Z479 78),Z2220,Z3577,(R u78 Z479 78)⟩,⟨(R u65 Z856 65),Z2461,Z3832,(R u65 Z856 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2753,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1867,(R u126 Z3198 126),Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u101 Z1938 101),(R u126 Z3292 126),(R u1 Z40 1)⟩,⟨Z572,(R Z2270 u124 124),Z3666,Z572⟩,⟨(R u27 Z926 27),(R Z2588 u122 122),(R (R Z4155 u60 60) u124 124),(R u27 Z926 27)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2833,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u121 Z2093 121),Z3380,(R (R Z296 u69 69) u86 86)⟩,⟨(R (R u78 Z702 78) u94 94),(R u126 Z2367 126),Z3743,(R (R u78 Z702 78) u94 94)⟩,⟨(R u93 Z1060 93),Z2650,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1712,(R u57 Z2917 57),Z1712,Z1712⟩⟩,⟨⟨(R u65 Z431 65),(R Z2167 u122 122),Z3439,(R u65 Z431 65)⟩,⟨(R u32 Z777 32),Z2409,Z3787,(R u32 Z777 32)⟩,⟨(R u71 Z1174 71),Z2686,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2954 57),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u90 (R u78 Z483 78) 90),Z2224,Z3614,(R u90 (R u78 Z483 78) 90)⟩,⟨Z868,(R u57 Z2493 57),Z3868,Z868⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u126 Z2781 126),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2011,Z3319,(R u65 Z69 65)⟩,⟨Z591,(R u101 Z2304 101),Z3689,Z591⟩,⟨Z970,Z2594,Z970,Z970⟩,⟨(R u32 (R u27 Z1558 27) 32),Z2859,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2106 121),Z3386,(R u71 Z330 71)⟩,⟨(R u71 Z736 71),(R u126 (R u78 Z2374 78) 126),Z3759,(R u71 Z736 71)⟩,⟨(R u30 (R u22 Z1087 22) 30),Z2657,(R u30 (R u22 Z1087 22) 30),(R u30 (R u22 Z1087 22) 30)⟩,⟨Z1732,(R u57 Z2921 57),Z1732,Z1732⟩⟩,⟨⟨Z455,Z2191,Z3512,Z455⟩,⟨(R u78 Z797 78),Z2435,Z3820,(R u78 Z797 78)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2700,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 (R u27 Z3012 27) 57),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u27 Z499 27),Z2232,Z3618,(R u27 Z499 27)⟩,⟨Z880,(R u121 Z2523 121),Z3882,Z880⟩,⟨(R u27 Z1362 27),(R u126 Z2796 126),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3234,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 Z1910 37),(R Z3258 u125 125),(R u65 Z21 65)⟩,⟨Z523,Z2250,Z3647,Z523⟩,⟨(R u90 Z905 90),Z2562,(R (R Z3957 u60 60) u124 124),(R u90 Z905 90)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2811,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨Z158,Z2031,Z3327,Z158⟩,⟨(R u93 (R u78 Z635 78) 93),Z2329,Z3712,(R u93 (R u78 Z635 78) 93)⟩,⟨Z995,Z2642,Z995,Z995⟩,⟨(R u93 Z1595 93),Z2885,(R u93 Z1595 93),(R u93 Z1595 93)⟩⟩,⟨⟨(R u7 Z344 7),Z2135,Z3417,(R u7 Z344 7)⟩,⟨(R u71 Z751 71),Z2386,Z3764,(R u71 Z751 71)⟩,⟨(R u7 Z1139 7),(R Z2673 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1755,(R u57 Z2926 57),Z1755,Z1755⟩⟩,⟨⟨(R u90 Z476 90),Z2217,Z3572,(R u90 Z476 90)⟩,⟨(R u65 Z843 65),Z2456,Z3828,(R u65 Z843 65)⟩,⟨(R u32 Z1200 32),(R u101 Z2736 101),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1839,(R u121 Z3039 121),Z1839,Z1839⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1932 101),(R u32 Z3273 32),Z35⟩,⟨Z569,Z2258,Z3656,Z569⟩,⟨Z917,Z2566,(R (R Z4144 u60 60) u124 124),Z917⟩,⟨(R u90 Z1434 90),Z2821,(R u90 Z1434 90),(R u90 Z1434 90)⟩⟩,⟨⟨Z247,(R u57 Z2067 57),Z3341,Z247⟩,⟨(R u78 Z685 78),(R u126 Z2358 126),Z3719,(R u78 Z685 78)⟩,⟨Z1011,Z2646,Z1011,Z1011⟩,⟨(R u32 (R u30 Z1610 30) 32),(R u57 Z2914 57),(R u32 (R u30 Z1610 30) 32),(R u32 (R u30 Z1610 30) 32)⟩⟩,⟨⟨Z387,Z2141,Z3433,Z387⟩,⟨(R u32 Z768 32),Z2394,Z3780,(R u32 Z768 32)⟩,⟨(R u71 Z1169 71),Z2679,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1763 u97 97),(R u121 Z2937 121),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u90 Z480 90),Z2221,Z3578,(R u90 Z480 90)⟩,⟨(R Z859 u89 89),Z2483,Z3854,(R Z859 u89 89)⟩,⟨(R u90 Z1328 90),(R u22 Z2760 22),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z1868,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1939 101),(R u126 Z3293 126),(R u65 Z64 65)⟩,⟨Z580,(R Z2272 u124 124),Z3670,Z580⟩,⟨(R u27 Z935 27),(R Z2589 u122 122),(R (R Z4159 u60 60) u124 124),(R u27 Z935 27)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2843,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z2096 121),Z3382,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R u78 Z703 78) u94 94),(R u126 Z2369 126),Z3746,(R (R u78 Z703 78) u94 94)⟩,⟨(R u93 Z1064 93),Z2651,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1723,(R u57 Z2918 57),Z1723,Z1723⟩⟩,⟨⟨(R Z436 u89 89),(R Z2168 u122 122),Z3508,(R Z436 u89 89)⟩,⟨(R u32 Z778 32),Z2420,Z3789,(R u32 Z778 32)⟩,⟨(R u71 Z1175 71),Z2689,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z2999,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u90 (R u78 Z485 78) 90),Z2225,Z3615,(R u90 (R u78 Z485 78) 90)⟩,⟨(R u22 Z871 22),(R u57 Z2497 57),Z3875,(R u22 Z871 22)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u126 Z2784 126),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u101 Z1891 101),Z3211,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2022,Z3321,(R u65 Z71 65)⟩,⟨Z594,(R u101 Z2313 101),Z3690,Z594⟩,⟨Z982,Z2615,Z982,Z982⟩,⟨(R u32 (R u27 Z1559 27) 32),Z2862,(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z2109 121),Z3390,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z739 71),(R u126 (R u78 Z2375 78) 126),Z3760,(R u71 Z739 71)⟩,⟨(R u30 (R u22 Z1090 22) 30),Z2659,(R u30 (R u22 Z1090 22) 30),(R u30 (R u22 Z1090 22) 30)⟩,⟨Z1749,(R u57 Z2922 57),Z1749,Z1749⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z2193,Z3514,(R (R Z461 u14 14) u26 26)⟩,⟨(R u78 Z799 78),Z2437,Z3823,(R u78 Z799 78)⟩,⟨(R u22 Z1195 22),(R u37 Z2703 37),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 (R u27 Z3014 27) 57),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u27 Z503 27),Z2234,Z3619,(R u27 Z503 27)⟩,⟨(R u22 Z883 22),(R u121 Z2525 121),Z3883,(R u22 Z883 22)⟩,⟨(R u27 Z1363 27),(R Z2802 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z1905,Z3235,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z1911 37),(R Z3259 u125 125),(R u65 Z22 65)⟩,⟨(R (R Z540 u67 67) u91 91),Z2251,Z3651,(R (R Z540 u67 67) u91 91)⟩,⟨Z906,Z2563,(R (R Z3996 u60 60) u124 124),Z906⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2813,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨Z160,(R Z2034 u39 39),Z3328,Z160⟩,⟨(R u93 Z644 93),Z2330,Z3715,(R u93 Z644 93)⟩,⟨Z996,Z2643,Z996,Z996⟩,⟨(R (R Z1604 u91 91) u96 96),Z2906,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨Z360,Z2138,Z3424,Z360⟩,⟨Z758,Z2388,Z3775,Z758⟩,⟨(R u7 Z1148 7),Z2674,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1758,(R u57 Z2927 57),Z1758,Z1758⟩⟩,⟨⟨(R u78 Z477 78),Z2218,Z3574,(R u78 Z477 78)⟩,⟨(R u65 Z847 65),Z2458,Z3829,(R u65 Z847 65)⟩,⟨(R u32 Z1202 32),(R u101 Z2742 101),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1844,(R u57 Z3116 57),Z1844,Z1844⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1934 101),(R u32 Z3274 32),(R u1 Z36 1)⟩,⟨Z570,Z2260,Z3663,Z570⟩,⟨(R u27 Z919 27),Z2567,Z4146,(R u27 Z919 27)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z2824,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u57 Z2070 57),Z3353,(R (R Z269 u5 5) u14 14)⟩,⟨(R (R u78 Z699 78) u94 94),(R u126 Z2361 126),Z3722,(R (R u78 Z699 78) u94 94)⟩,⟨Z1023,Z2647,Z1023,Z1023⟩,⟨(R u32 (R u30 Z1620 30) 32),(R u57 Z2915 57),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩⟩,⟨⟨Z410,Z2143,Z3434,Z410⟩,⟨(R u32 Z775 32),Z2401,Z3783,(R u32 Z775 32)⟩,⟨(R u71 Z1171 71),Z2680,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1765,(R u121 Z2942 121),Z1765,Z1765⟩⟩,⟨⟨Z481,Z2222,Z3579,Z481⟩,⟨Z864,Z2488,Z3861,Z864⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u94 94),(R u22 Z2766 22),(R (R u90 (R Z1335 u89 89) 90) u94 94),(R (R u90 (R Z1335 u89 89) 90) u94 94)⟩,⟨Z1869,(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1940 101),(R u126 Z3304 126),(R u65 Z67 65)⟩,⟨Z582,(R Z2275 u124 124),Z3672,Z582⟩,⟨Z947,(R Z2591 u122 122),(R (R Z4162 u60 60) u124 124),Z947⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z2856 u103 103),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z2100 121),Z3384,(R u71 Z320 71)⟩,⟨(R (R u78 Z704 78) u94 94),(R u126 (R u78 Z2371 78) 126),Z3754,(R (R u78 Z704 78) u94 94)⟩,⟨(R u93 Z1067 93),Z2653,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1726,(R u57 Z2919 57),Z1726,Z1726⟩⟩,⟨⟨Z440,(R Z2169 u122 122),Z3509,Z440⟩,⟨(R u78 Z785 78),(R Z2430 u103 103),Z3792,(R u78 Z785 78)⟩,⟨Z1182,Z2692,Z1182,Z1182⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z3010 57),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z493,Z2227,Z3616,Z493⟩,⟨(R u22 Z876 22),(R u121 Z2516 121),Z3880,(R u22 Z876 22)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u126 Z2790 126),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u101 Z1892 101),Z3225,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨Z141,Z2025,Z3322,Z141⟩,⟨Z599,(R u101 Z2317 101),Z3707,Z599⟩,⟨Z991,Z2616,Z991,Z991⟩,⟨(R u32 (R u27 Z1560 27) 32),Z2881,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨Z334,(R Z2112 u97 97),Z3392,Z334⟩,⟨(R u71 Z742 71),Z2382,Z3761,(R u71 Z742 71)⟩,⟨(R u30 (R u22 Z1091 22) 30),Z2660,(R u30 (R u22 Z1091 22) 30),(R u30 (R u22 Z1091 22) 30)⟩,⟨Z1752,(R u57 Z2923 57),Z1752,Z1752⟩⟩,⟨⟨(R u78 Z467 78),Z2194,Z3515,(R u78 Z467 78)⟩,⟨(R Z809 u96 96),Z2439,Z3825,(R Z809 u96 96)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R u37 Z2706 37),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 (R u27 Z3015 27) 57),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u27 Z509 27),Z2236,Z3620,(R u27 Z509 27)⟩,⟨(R u90 Z892 90),(R u121 Z2529 121),Z3884,(R u90 Z892 90)⟩,⟨(R u27 Z1364 27),Z2806,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z1906 37),Z3236,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u37 Z1913 37),(R Z3263 u125 125),(R u65 Z31 65)⟩,⟨(R (R Z545 u67 67) u91 91),Z2253,Z3653,(R (R Z545 u67 67) u91 91)⟩,⟨(R u90 Z910 90),Z2564,(R (R Z4111 u60 60) u124 124),(R u90 Z910 90)⟩,⟨(R u27 Z1402 27),Z2815,(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨Z161,Z2051,Z3335,Z161⟩,⟨(R u78 Z679 78),Z2340,Z3716,(R u78 Z679 78)⟩,⟨Z1007,Z2644,Z1007,Z1007⟩,⟨(R u32 (R u30 Z1608 30) 32),Z2908,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩⟩,⟨⟨(R u71 Z361 71),Z2139,Z3425,(R u71 Z361 71)⟩,⟨(R u32 Z764 32),Z2389,Z3776,(R u32 Z764 32)⟩,⟨(R u71 Z1165 71),Z2676,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1760 u97 97),(R u57 Z2928 57),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z2219,Z3575,(R u90 (R u78 Z478 78) 90)⟩,⟨(R u65 Z849 65),Z2460,Z3830,(R u65 Z849 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z2748 u125 125),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z1866,(R u57 Z3117 57),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1937 101),(R u32 Z3284 32),(R u1 Z38 1)⟩,⟨Z571,Z2264,Z3665,Z571⟩,⟨(R u27 Z922 27),Z2586,(R (R Z4150 u60 60) u124 124),(R u27 Z922 27)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z2829 u39 39),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩⟩,⟨⟨(R u78 Z291 78),(R u57 Z2074 57),Z3372,(R u78 Z291 78)⟩,⟨(R (R u78 Z701 78) u94 94),(R u126 (R u78 Z2365 78) 126),Z3724,(R (R u78 Z701 78) u94 94)⟩,⟨(R u22 Z1024 22),Z2648,(R u22 Z1024 22),(R u22 Z1024 22)⟩,⟨(R u32 Z1631 32),(R u57 Z2916 57),(R u32 Z1631 32),(R u32 Z1631 32)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2166 u122 122),Z3436,(R u65 Z424 65)⟩,⟨Z776,(R Z2404 u39 39),Z3784,Z776⟩,⟨(R u71 Z1172 71),Z2683,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1773,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z1773,Z1773⟩⟩,⟨⟨(R u90 Z482 90),Z2223,Z3613,(R u90 Z482 90)⟩,⟨(R u22 Z865 22),(R u57 Z2490 57),Z3866,(R u22 Z865 22)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u22 Z2769 22),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z1870,(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1941 101),(R (R Z3315 u96 96) u124 124),(R u65 Z68 65)⟩,⟨Z588,(R u37 Z2278 37),Z3675,Z588⟩,⟨(R (R Z964 u67 67) u91 91),(R Z2592 u122 122),(R (R Z4166 u60 60) u124 124),(R (R Z964 u67 67) u91 91)⟩,⟨Z1553,(R Z2858 u103 103),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z2102 121),Z3385,(R u71 Z321 71)⟩,⟨(R u7 Z723 7),(R u126 Z2372 126),Z3758,(R u7 Z723 7)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2654,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z1729,(R u57 Z2920 57),Z1729,Z1729⟩⟩,⟨⟨Z444,Z2170,Z3510,Z444⟩,⟨(R u78 Z795 78),(R Z2432 u103 103),Z3795,(R u78 Z795 78)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z2699 u124 124),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z1799,(R u57 Z3011 57),Z1799,Z1799⟩⟩,⟨⟨(R u27 Z496 27),Z2230,Z3617,(R u27 Z496 27)⟩,⟨(R u22 Z877 22),(R u121 Z2519 121),Z3881,(R u22 Z877 22)⟩,⟨(R u27 Z1355 27),(R u126 Z2793 126),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u101 Z1901 101),Z3233,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨Z155,Z2028,Z3323,Z155⟩,⟨(R u93 (R u78 Z628 78) 93),(R u101 Z2320 101),Z3708,(R u93 (R u78 Z628 78) 93)⟩,⟨Z992,Z2618,Z992,Z992⟩,⟨(R u32 Z1562 32),Z2883,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u7 Z335 7),Z2117,Z3401,(R u7 Z335 7)⟩,⟨(R u71 Z745 71),Z2383,Z3762,(R u71 Z745 71)⟩,⟨(R u22 Z1099 22),Z2663,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1753,(R u57 Z2924 57),Z1753,Z1753⟩⟩,⟨⟨(R u90 Z469 90),Z2198,Z3528,(R u90 Z469 90)⟩,⟨Z811,Z2444,Z3826,Z811⟩,⟨(R u32 (R u22 Z1197 22) 32),(R u101 Z2729 101),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z1818,(R u121 Z3036 121),Z1818,Z1818⟩⟩,⟨⟨(R u27 Z512 27),Z2238,Z3644,(R u27 Z512 27)⟩,⟨(R u90 Z899 90),(R u121 Z2532 121),Z3885,(R u90 Z899 90)⟩,⟨(R u27 Z1366 27),Z2807,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u37 Z1907 37),Z3244,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2487855 ok2487855)
