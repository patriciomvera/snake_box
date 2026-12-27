import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2482337 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15034138710) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102266259726498) (lf 990910679573102740) (lf 3219847)) (node (lf 1433745) (lf 11437512780695877238806) (lf 123709890863261) (lf 3244363)) (node (lf 7896026205551422750854) (lf 869299194305118384) (lf 9076870068535266394278) (lf 1835015)) (node (lf 7084274890716363292816) (lf 12175328519692063703106) (lf 7449976913) (lf 17047142454))) (node (node (lf 78582687194285503361908741) (lf 12819243183) (lf 1777753) (lf 3244303)) (node (lf 82814444134824463330082835) (lf 12953526441) (lf 123710025212121) (lf 3375461)) (node (lf 32437673631771) (lf 46734143692805) (lf 7047258185) (lf 10201194520)) (node (lf 11342749859) (lf 15906480325) (lf 2056419) (lf 15302393956))) (node (node (lf 1368199) (lf 106114751733905) (lf 119311441666201) (lf 3211559)) (node (lf 46730922074117) (lf 139101174472891) (lf 7181475939) (lf 3359091)) (node (lf 8117414157133615890572) (lf 8412634141899923931268) (lf 128108407095464) (lf 10469629980)) (node (lf 88859811120685952352403462) (lf 12396576851988690042896) (lf 17114783927) (lf 2064451))) (node (node (lf 110512261243017) (lf 12550824083) (lf 14967070875) (lf 3359035)) (node (lf 47830433718291) (lf 140200686117047) (lf 130307766132933) (lf 10470088732)) (node (lf 18144022470681) (lf 99135754527527676485861384) (lf 893029) (lf 15033761832)) (node (lf 10920940892388331929608) (lf 8043744303020015894674) (lf 16846250171) (lf 1835087)))) (node (node (node (node (lf 1597573) (lf 17047404630) (lf 1597573) (lf 1597573)) (lf 7315169293) (lf 103367511432038939215151126) (lf 3326211)) (node (lf 3288473609) (lf 105015642742935) (lf 8265136760400524181660) (lf 3391829)) (node (lf 10330573015638421454868) (lf 869298094524989600) (lf 9076870067985174806694) (lf 15436144742)) (node (lf 11208532131) (lf 1794243) (lf 974931) (lf 116560715481146))) (node (node (lf 10000375941) (lf 16040452267) (lf 5973401673) (lf 3522835)) (node (lf 14161191059) (lf 94905178124558541550665770) (lf 123710025179297) (lf 3506533)) (node (lf 837756402579759250) (lf 97926090784102505085681668) (lf 57731139051561) (lf 15033630744)) (node (lf 15369314469) (lf 15906480269) (lf 1859763) (lf 13423370312))) (node (node (lf 40133852209157) (lf 3691405347) (lf 123709622395033) (lf 3424553)) (node (lf 10537312403) (lf 12953559197) (lf 15504023779) (lf 3424633)) (node (lf 4228112407) (lf 98530627489893313900199942) (lf 16040960235) (lf 15033663516)) (node (lf 100617059377319) (lf 941365585509941392) (lf 1144050110474928310) (lf 13422420040))) (node (node (lf 7379454317793297612932) (lf 12416491669) (lf 1810525) (lf 3350935)) (node (lf 47832447049751) (lf 140200551866543) (lf 1062977070778040516) (lf 12483354682)) (node (lf 106113677910173) (lf 128107132035271) (lf 139104127590605) (lf 17047027752)) (node (lf 128104984289447) (lf 12544200349672429731908) (lf 139105000063164) (lf 15435874383)))) (node (node (node (node (lf 1597587) (lf 2080992) (lf 1597587) (lf 1597587)) (lf 11068532865973654683660) (lf 119311441649815) (lf 3514795)) (node (lf 10805715081) (lf 9076626847213796245654) (lf 1576312102422429726) (lf 3359063)) (node (lf 88520954929301) (lf 680003) (lf 57731273498665) (lf 2080903)) (node (lf 1351717) (lf 1679437) (lf 811091) (lf 1572931))) (node (node (lf 13221798021) (lf 1450033) (lf 48933972287513) (lf 3473689)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 1013431976714764496) (lf 3539303)) (node (lf 1286173) (lf 125907840344261) (lf 7047028777) (lf 17046896664)) (node (lf 1368103) (lf 909391) (lf 974951) (lf 14228676692))) (node (node (lf 40134926082057) (lf 1499315) (lf 6376104027) (lf 3244331)) (node (lf 117108257235077) (lf 1564735) (lf 15504007331) (lf 3539321)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 16040943843) (lf 17046929436)) (node (lf 127005875364007) (lf 5704933395) (lf 8255135803) (lf 125357748158536))) (node (node (lf 9887797112474236461060) (lf 101167016476820) (lf 139103322218715) (lf 3342661)) (node (lf 100615985504407) (lf 7084410014100092207262) (lf 1892455) (lf 1105987)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 7449960551) (lf 12214460470)) (node (lf 8560081976655523119240) (lf 121510330785941) (lf 140204310257855) (lf 2080847)))) (node (node (node (node (lf 2483101701) (lf 16913317990) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 9076798002144061571222) (lf 3211529)) (node (lf 14027071633) (lf 12416639129) (lf 140202833862815) (lf 3539287)) (node (lf 7969822190145161576596) (lf 1728707) (lf 7047274569) (lf 12886147096)) (node (lf 2751766533) (lf 14027432133) (lf 2056439) (lf 1695936))) (node (node (lf 319495) (lf 401449) (lf 119311441764553) (lf 3178785)) (node (lf 46730922074131) (lf 1548349) (lf 1013431976446263456) (lf 3342703)) (node (lf 85837127663781805736230924) (lf 125907571875973) (lf 128108474212521) (lf 12886179868)) (node (lf 56628540153895) (lf 1958095) (lf 7986798647) (lf 1835203))) (node (node (lf 110512261111941) (lf 12550856883) (lf 16846135515) (lf 3408183)) (node (lf 14295408773) (lf 106115691405495) (lf 13134568226422340206628) (lf 3383707)) (node (lf 12819095703) (lf 40136939708425) (lf 7315742821) (lf 109962437656616)) (node (lf 8486322024707295297670) (lf 14295916691) (lf 16980598971) (lf 14227767375))) (node (node (lf 647199) (lf 30239992635415) (lf 123709890928845) (lf 3408201)) (node (lf 118209782210711) (lf 106115691421857) (lf 108203214782563847118569510) (lf 1695879)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 140203773485231) (lf 15033876534)) (node (lf 3959808043) (lf 990910679573217476) (lf 1148555359906676926) (lf 125358553464916))))) (node (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 128654538793122) (lf 1761367) (lf 3227907)) (node (lf 1433759) (lf 11437512784544503480342) (lf 139103322218653) (lf 3342667)) (node (lf 1253401) (lf 869299194305118368) (lf 8781695141208057757862) (lf 1835143)) (node (lf 8264866511433774596240) (lf 1679555) (lf 909393) (lf 12886425658))) (node (node (lf 10000343173) (lf 16040468655) (lf 48934106603593) (lf 3260687)) (node (lf 10134659219) (lf 12953526425) (lf 123710025212113) (lf 3391845)) (node (lf 32437539397651) (lf 55530236715013) (lf 7047258153) (lf 13892780056)) (node (lf 125905424130211) (lf 13758931085) (lf 2056403) (lf 15436611686))) (node (node (lf 1630343) (lf 97318457376912) (lf 123709622493385) (lf 3326247)) (node (lf 46731190509573) (lf 12685107357) (lf 6778806307) (lf 3252619)) (node (lf 1302559) (lf 8412670172895966150788) (lf 1925227) (lf 13892812828)) (node (lf 96218610196643) (lf 123709085556937) (lf 16577781975) (lf 2064579))) (node (node (lf 6198790635083801870468) (lf 12685090995) (lf 14698569883) (lf 3440955)) (node (lf 30238650343447) (lf 140200686117039) (lf 130307766132901) (lf 11274616839)) (node (lf 18143888220177) (lf 114912455614661) (lf 893005) (lf 125355600674856)) (node (lf 10920940892388331913224) (lf 1744981) (lf 139105067180221) (lf 1835215)))) (node (node (node (node (lf 1204359) (lf 15302656100) (lf 1204359) (lf 1204359)) (lf 11068316686594471133196) (lf 103367511405016791359471638) (lf 3391749)) (node (lf 5435957257) (lf 7010591510958326464662) (lf 9298154428528259072156) (lf 3473749)) (node (lf 10330573011789929414664) (lf 1597507) (lf 1908841) (lf 2064391)) (node (lf 11476983971) (lf 1925315) (lf 974899) (lf 15033909306))) (node (node (lf 13221601413) (lf 12819226791) (lf 48934106505241) (lf 3277079)) (node (lf 10403111059) (lf 94905178124558541550665754) (lf 123710025113761) (lf 3539301)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 860233) (lf 125354526933016)) (node (lf 125905424130181) (lf 663631) (lf 1728691) (lf 1597519))) (node (node (lf 40134925950981) (lf 3691405331) (lf 977398781112287384) (lf 3457321)) (node (lf 14295408787) (lf 16980123837) (lf 15772459235) (lf 3449251)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 15906726115) (lf 125354795368476)) (node (lf 127005338443943) (lf 1728595) (lf 206716105719896) (lf 116561655005256))) (node (node (lf 1946296333) (lf 12684927125) (lf 51133398294557) (lf 3547567)) (node (lf 84023517438318590189256710) (lf 140200551866527) (lf 1062977070778040484) (lf 1572871)) (node (lf 106113677910169) (lf 119311039013061) (lf 130307833233612) (lf 12886392886)) (node (lf 128105521160357) (lf 12544200349672429731860) (lf 139104999932092) (lf 15436734566)))) (node (node (node (node (lf 1597603) (lf 126459138850916) (lf 1597603) (lf 1597603)) (lf 11068532865974057336844) (lf 122609976533143) (lf 3522821)) (node (lf 11879456905) (lf 9076653869361651826838) (lf 140202833862875) (lf 3408215)) (node (lf 119307280507029) (lf 811075) (lf 860263) (lf 85772107743256)) (node (lf 2751766563) (lf 6241755205) (lf 811059) (lf 1597632))) (node (node (lf 1105927) (lf 3288719401) (lf 5973385241) (lf 3490073)) (node (lf 7748434236364146507923) (lf 9224227824150619963546) (lf 8302034753247350751392) (lf 3441003)) (node (lf 51129237020685) (lf 112713432342661) (lf 128108608659657) (lf 92369446043676)) (node (lf 30239321546787) (lf 1712335) (lf 974935) (lf 14362001475))) (node (node (lf 79791760533807327459983364) (lf 1532083) (lf 104576584825608357357961242) (lf 3440941)) (node (lf 14295441557) (lf 34638576148527) (lf 8634112179769926238370) (lf 3187075)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 16040943787) (lf 12886278184)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 17114833147) (lf 126457259802696))) (node (node (lf 112160656171140) (lf 103366039732372) (lf 123709890977949) (lf 3211591)) (node (lf 118208171548823) (lf 9371806279240076607646) (lf 108203214782563847118798918) (lf 1597575)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 7449927727) (lf 13893025846)) (node (lf 8560118005452542083208) (lf 117112149942421) (lf 1148555360443678942) (lf 2080975)))) (node (node (node (node (lf 4630585349) (lf 17047535718) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 9076770979996205891734) (lf 3244301)) (node (lf 14027202705) (lf 106115288719529) (lf 140202699612375) (lf 3359067)) (node (lf 7969822186296669536392) (lf 1859779) (lf 7047274537) (lf 10201096216)) (node (lf 6778331173) (lf 14832771277) (lf 2023651) (lf 14228652116))) (node (node (lf 581639) (lf 401425) (lf 119311441764505) (lf 3277089)) (node (lf 46731190509587) (lf 4094124061) (lf 1013430876934635680) (lf 3408241)) (node (lf 6936696433977169445004) (lf 125908377247941) (lf 128108541542600) (lf 10469531676)) (node (lf 56628540137507) (lf 1712209) (lf 7986667575) (lf 15301640259))) (node (node (lf 92919001391241) (lf 12282388643) (lf 14832853147) (lf 3424567)) (node (lf 7822122132367603810436) (lf 140200686117051) (lf 13134550210374361710628) (lf 10200743943)) (node (lf 14966579351) (lf 99135754527527676485877828) (lf 893035) (lf 13892911144)) (node (lf 1384489) (lf 14698602707) (lf 17114816747) (lf 14228774996))) (node (node (lf 647215) (lf 11437260579116744491030) (lf 139103322218709) (lf 3457353)) (node (lf 6715326495144419672198) (lf 106115557171377) (lf 131407277777063) (lf 14227767303)) (node (lf 123705863905425) (lf 647245) (lf 140203773452463) (lf 125356540198966)) (node (lf 3959775267) (lf 990910679573217428) (lf 1148553160883421374) (lf 126458065109076))))) (node (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 128655344124075) (lf 48934106488855) (lf 3252619)) (node (lf 927837191354318982) (lf 93696104730988573316399126) (lf 139103053717709) (lf 3211601)) (node (lf 13745439023113) (lf 869299194305052832) (lf 9076843046387410583718) (lf 15301640199)) (node (lf 1335331) (lf 1794253) (lf 13577299093589848621104) (lf 13087752250))) (node (node (lf 11074084997) (lf 11745452199) (lf 5973401685) (lf 3440913)) (node (lf 10403094675) (lf 12416524441) (lf 123710025212065) (lf 3424613)) (node (lf 50031738724379) (lf 55531042086981) (lf 7047258185) (lf 116558433779736)) (node (lf 15369281699) (lf 15906611405) (lf 2056371) (lf 2064576))) (node (node (lf 1122313) (lf 1466419) (lf 123709622493337) (lf 3375401)) (node (lf 10268876947) (lf 16980091067) (lf 7181492323) (lf 3375481)) (node (lf 2214846487) (lf 1630279) (lf 7315742763) (lf 116558702215196)) (node (lf 100616656707747) (lf 123709085556881) (lf 16577781943) (lf 2080835))) (node (node (lf 7379382255801213173892) (lf 12685041829) (lf 16846119067) (lf 3244349)) (node (lf 47832447000599) (lf 140200686117023) (lf 128108474179749) (lf 11275395112)) (node (lf 1297054836638056464) (lf 119310502125765) (lf 7315693645) (lf 126455112319016)) (node (lf 97318121824421) (lf 51132995625029) (lf 139104127525053) (lf 15301640271)))) (node (node (node (node (lf 1335431) (lf 15436873830) (lf 1335431) (lf 1335431)) (lf 11068532865974057386020) (lf 103367511432038939215052822) (lf 3416479)) (node (lf 82209907429036952849055752) (lf 9076653869361651925158) (lf 1826911) (lf 3490133)) (node (lf 10330573015638421454856) (lf 565315) (lf 7047274597) (lf 2064519)) (node (lf 12013854883) (lf 1925339) (lf 1007715) (lf 16912957498))) (node (node (lf 11074183301) (lf 16040452263) (lf 5973401625) (lf 3375385)) (node (lf 14161207443) (lf 7010609527555859234970) (lf 123709890961569) (lf 3359079)) (node (lf 981886983952629915) (lf 97926681115943859833552900) (lf 860201) (lf 126454038577176)) (node (lf 15369281669) (lf 647239) (lf 1126035161941164210) (lf 1695939))) (node (node (lf 22541666230281) (lf 3959840803) (lf 1008925627771322520) (lf 3506473)) (node (lf 10537345173) (lf 16980091037) (lf 15369789603) (lf 3473785)) (node (lf 10805829783) (lf 127008023060679) (lf 16846266603) (lf 126454307012636)) (node (lf 127005875314855) (lf 5839167571) (lf 2056315) (lf 117661166649416))) (node (node (lf 1946263557) (lf 103366442500260) (lf 51132995575837) (lf 3178821)) (node (lf 100615582834835) (lf 140200551833775) (lf 1044961022799544484) (lf 1572999)) (node (lf 123705863954585) (lf 119311039013001) (lf 138554371817676) (lf 13087719478)) (node (lf 6789194545579406164104) (lf 12544182333624451366932) (lf 139104060407996) (lf 2064463)))) (node (node (node (node (lf 873787397950718084) (lf 16913301604) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 9076798002144061571270) (lf 3547567)) (node (lf 14026940553) (lf 12953526455) (lf 140202833862871) (lf 3473751)) (node (lf 119307817394325) (lf 1614019) (lf 7047274569) (lf 92369177608216)) (node (lf 55528088969251) (lf 5167947789) (lf 679987) (lf 13423345736))) (node (node (lf 73735) (lf 3288719401) (lf 5973286937) (lf 3522841)) (node (lf 1220629) (lf 9224218816401005428890) (lf 1013431976714764448) (lf 3211631)) (node (lf 85837127663781805736280084) (lf 125908377215173) (lf 128108608659625) (lf 100066027552796)) (node (lf 56627600613411) (lf 1695943) (lf 974903) (lf 14362894422))) (node (node (lf 84122371432581) (lf 1466531) (lf 14967087323) (lf 3522861)) (node (lf 10537312389) (lf 34638576148511) (lf 1876069) (lf 3219847)) (node (lf 12819095707) (lf 1646665) (lf 9224444023324234498218) (lf 11274838056)) (node (lf 8486285992611741450374) (lf 14430150867) (lf 16980599019) (lf 16913072200))) (node (node (lf 385041) (lf 103366442385556) (lf 139103053766869) (lf 3227975)) (node (lf 118209782161559) (lf 106115691421881) (lf 108203214782563847118798886) (lf 13422878792)) (node (lf 106113677893777) (lf 8560262138234951729288) (lf 13503516619794991923246) (lf 116560447045686)) (node (lf 8560118009301034123400) (lf 119311307415701) (lf 1148555360443678910) (lf 117661971955796)))) (node (node (node (node (lf 2483200005) (lf 2081020) (lf 2483200005) (lf 2483200005)) (lf 11879702699) (lf 9076798002144061472918) (lf 3162383)) (node (lf 7674638256168252833928) (lf 106115288719513) (lf 8265145767599913156766) (lf 3211615)) (node (lf 7969822190145161576584) (lf 1613893) (lf 57731273269289) (lf 13087473688)) (node (lf 55528088969221) (lf 15906513101) (lf 2023635) (lf 14362869846))) (node (node (lf 1122439) (lf 3288670225) (lf 123709622509769) (lf 3359011)) (node (lf 15944596496389) (lf 173726931304476) (lf 1859683) (lf 3457393)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 128108541542568) (lf 13087506460)) (node (lf 56628540203047) (lf 5436448841) (lf 17114783975) (lf 15435874371))) (node (node (lf 110511187435657) (lf 12282388627) (lf 14967070931) (lf 3473719)) (node (lf 1237015) (lf 106115691372719) (lf 13134568226422339960868) (lf 10201653272)) (node (lf 14966841503) (lf 99135754527523827993837576) (lf 7315742821) (lf 116559507521576)) (node (lf 10920940892388331929636) (lf 14430134419) (lf 17114816731) (lf 14362001487))) (node (node (lf 9961593105864873607174) (lf 11437512784544503578662) (lf 123709890928797) (lf 3490121)) (node (lf 7895918115861830975622) (lf 106115557171361) (lf 128108608413863) (lf 14228185172)) (node (lf 123708011454617) (lf 745551) (lf 1076488969238724782) (lf 126456051843126)) (node (lf 7181131819) (lf 972894631594852500) (lf 3162371) (lf 16913170516))))) (node (node (node (node (node (lf 1335429) (lf 16913186902) (lf 1335429) (lf 1335429)) (lf 7315267627) (lf 103367511432038939215151174) (lf 3260675)) (node (lf 1187857) (lf 105015642841255) (lf 139103053652125) (lf 3375445)) (node (lf 48929945346057) (lf 869299194036617376) (lf 9076870068535266164902) (lf 15301927012)) (node (lf 87650737709102135901454371) (lf 1925325) (lf 974947) (lf 13893058618))) (node (node (lf 13221568645) (lf 12819226795) (lf 48934106603545) (lf 3358995)) (node (lf 12013707411) (lf 106115288604825) (lf 123710025179345) (lf 3457381)) (node (lf 50031738707987) (lf 55531042021381) (lf 7047258153) (lf 117657945423896)) (node (lf 11342749829) (lf 14832738445) (lf 1859795) (lf 2080960))) (node (node (lf 22541666164741) (lf 3959873587) (lf 119311307448473) (lf 3408169)) (node (lf 117108257235091) (lf 139100906021021) (lf 6913024035) (lf 3408249)) (node (lf 4228128799) (lf 56630687899719) (lf 109412288176133265261609002) (lf 117658213859356)) (node (lf 127004935774371) (lf 123709085524113) (lf 16577650871) (lf 2080963))) (node (node (lf 7379454313395251101828) (lf 12685041813) (lf 9224371956933029675162) (lf 3211583)) (node (lf 47832446984211) (lf 140200551866551) (lf 130307497435301) (lf 12214919222)) (node (lf 1297054836638023696) (lf 110514274869385) (lf 139104127639781) (lf 16912810024)) (node (lf 128104447402149) (lf 46734814781461) (lf 139105000063196) (lf 15302516836)))) (node (node (node (node (lf 1335443) (lf 2064608) (lf 1335443) (lf 1335443)) (lf 11068532865974057385996) (lf 122610110881943) (lf 3482023)) (node (lf 11879456909) (lf 9076653869361651925142) (lf 52232909938719) (lf 3539285)) (node (lf 10330573015638421438472) (lf 581699) (lf 57731273498697) (lf 2080775)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 1007699) (lf 17047175226))) (node (node (lf 13221666949) (lf 16040583343) (lf 5973385289) (lf 3408153)) (node (lf 12013756563) (lf 9224227824150620029098) (lf 123709890896033) (lf 3457383)) (node (lf 981886983952621714) (lf 117111747322053) (lf 7047028777) (lf 16912678936)) (node (lf 1026913085091496068) (lf 778319) (lf 2023543) (lf 14227767363))) (node (node (lf 40134926016521) (lf 3959840787) (lf 1794139) (lf 3522857)) (node (lf 10268876933) (lf 1135012671898730652) (lf 15772475619) (lf 3506553)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 15906726059) (lf 16912711708)) (node (lf 127005875298467) (lf 6107603027) (lf 8255266875) (lf 15034024008))) (node (node (lf 5167620109) (lf 103366442500244) (lf 123709890978005) (lf 3227973)) (node (lf 118207768879251) (lf 140200551833759) (lf 1062975421309026468) (lf 1597447)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 1957999) (lf 109963377180726)) (node (lf 8560118009301034123428) (lf 12544200349672429617172) (lf 140204578693311) (lf 2064591)))) (node (node (node (node (lf 1089541) (lf 17047519332) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 8191327264458147414166) (lf 3383707)) (node (lf 11879587985) (lf 12416639145) (lf 123710025162911) (lf 3490135)) (node (lf 6789122479188201341064) (lf 1630403) (lf 7047274537) (lf 100065759117336)) (node (lf 6778298403) (lf 7315496973) (lf 13651140118577370775602) (lf 1572943))) (node (node (lf 188423) (lf 3288670225) (lf 123709622509781) (lf 3522845)) (node (lf 15944596496403) (lf 9224227823600260169882) (lf 1013431976714698912) (lf 3285391)) (node (lf 85837127663780156267462668) (lf 117111478853765) (lf 128108608430249) (lf 102265050841116)) (node (lf 30239724216359) (lf 1827023) (lf 7986798679) (lf 1835075))) (node (node (lf 92919001325701) (lf 1466515) (lf 14832853203) (lf 3359031)) (node (lf 14295474325) (lf 1432179320012783646) (lf 13134568226422340206660) (lf 3416479)) (node (lf 14966579355) (lf 44535120453701) (lf 1941613) (lf 13087604776)) (node (lf 8486322024707362447494) (lf 14698586323) (lf 16980599003) (lf 17047289928))) (node (node (lf 647185) (lf 1499191) (lf 139103053766813) (lf 3342663)) (node (lf 118209782145171) (lf 106115691421873) (lf 108203214755541699262988326) (lf 1105999)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 140203773485287) (lf 117659958689846)) (node (lf 8560118009301034107016) (lf 121510330671253) (lf 1148555360443547838) (lf 15034122324)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 9076798001593970114710) (lf 3211535)) (node (lf 1204243) (lf 101717107875993) (lf 9371950412022486253726) (lf 3514795)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 860261) (lf 109961363914776)) (node (lf 6778298373) (lf 14832738501) (lf 2023603) (lf 1835200))) (node (node (lf 1237127) (lf 106114751783081) (lf 123709622509721) (lf 3391779)) (node (lf 46731190542357) (lf 12953559227) (lf 6913040483) (lf 3482023)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 128108541313192) (lf 109961632350236)) (node (lf 88859811084653856798556166) (lf 5436416017) (lf 17114783959) (lf 15436636262))) (node (node (lf 110512261177481) (lf 12550824099) (lf 16846151899) (lf 3522871)) (node (lf 30238247673875) (lf 106115691372703) (lf 130307497681093) (lf 10469212167)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 7315693645) (lf 117659019165736)) (node (lf 10920940888539839889416) (lf 14698569875) (lf 17114816699) (lf 14362992726))) (node (node (lf 1302673) (lf 11437512784544503578646) (lf 139103322218701) (lf 3195211)) (node (lf 7896026205551489900678) (lf 106115557105825) (lf 9076870068535266394310) (lf 14362402902)) (node (lf 123708011454609) (lf 876623) (lf 1144045712696787118) (lf 16912924726)) (node (lf 10994736881380318601250) (lf 990909030104334484) (lf 3195139) (lf 17047388244))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x31406781a10029 0x204a40fc26d04de 0xfe2410c51f0a26 0x15cc27a4823866a) (w 0x164c13e4573837a 0x52412c1b909ea 0x69c00a438b8716 0x17741c748278342)) (q (w 0x195c13f48298bb6 0x1b1a415c61701d2 0xb2c2f4482d8dae 0x180c3618680905f) (w 0xbc2418c0010702 0xe3a419c07f0102 0x1a2241ac47108fe 0x37413f48378dae))) (q (q (w 0x11d4242838e9073 0x20f61ed841e9077 0x180a41fc6bf0d4d 0x187a420c0010c0a) (w 0x403e85ff0daa 0x1b409181211087 0x6ba09ac139026a 0x195a09cc005001e)) (q (w 0x1b6435648458db2 0xb2c15083008d5b 0x212642286c4908f 0xfb2346c6110d19) (w 0x5fc042484b863a 0x164c140484d82de 0x432427c5b909ea 0x165a428c15f008a)))) (q (q (q (w 0xf641fd48538d82 0xf5420a4855818e 0x216621687cc90af 0xe3a42dc1b909e9) (w 0x1b2c32d485d8ad2 0x217e1ea84188cb7 0x1402430c6ad0d89 0x1b22431c4c90a6a)) (q (w 0x32c41346c98d96 0x197a432c26d04de 0x32c137465f8c2a 0x174c2f4486784ae) (w 0xa440ac80fc90d3 0x1b5433f486b851a 0x21b603e83810c3e 0x18b632b86d90c59))) (q (q (w 0x21be069859f04dd 0x1912438c1570255 0x159c42e4873908a 0x174c24985e710bb) (w 0x21de2df85f290eb 0x14e415281a903e5 0xa8c152875290f3 0x21f6069840090f7)) (q (w 0x1ba63c286e90029 0x2ca352c6cb0d49 0x31c00a40b387b2 0x1ec63d880148f0b) (w 0xfb443fc8370d8d 0x7c629c81f09103 0x9ba441c6c70b95 0x221e12b8885818a))))) (q (q (q (q (w 0x1062059c0cb0165 0xf341f648898b7e 0xff2446c4251117 0x1e162d384cd0f0a) (w 0x17a42f685d51075 0x22461eb83fa911f 0x1e32449c25504d9 0xb6c15848958576)) (q (w 0x22660d0826c912f 0x1a8a40fc2a5103d 0x8fc042489b8dae 0x20b641686a2913b) (w 0x227e34486d70d75 0xa2a31bc6150c6d 0x53c04248a185ba 0xa4a452c2211147))) (q (q (w 0x228416e82938b3e 0x1afc34548a18392 0x17042fa48a78d4e 0x143426d48a985c2) (w 0xcd427648ab897e 0x22be1ec83fc915b 0x22c61a685c30835 0x179a459c60f0d99)) (q (w 0x7340f948b58ba6 0xe841cf85e6916f 0x155c23485e69173 0x22f60e480849177) (w 0x21245fc2d9051d 0xc0c460c2e305ca 0x17542eb838e9187 0x231e1e184ba918b)))) (q (q (q (w 0x9bc13680c9104d 0x232e064826e9193 0x82c109854503fd 0xb1e16385ea8417) (w 0x151624a85bf0bed 0xbae17482eb0109 0x9c2466c5d30bed 0xb3446448cf8352)) (q (w 0x234633f83809193 0x1e7a469c3cb0831 0x10220b8c17102e6 0x5540944173879a) (w 0xd4c29b834e91ab 0x236625f84d891af 0xf962cb83e509ad 0x236e04b82230109))) (q (q (w 0x23763a2842f0e7d 0x1ce43a782e11199 0x16d43a38735092a 0x23363a885af0b66) (w 0x12d41e3847b11b9 0xb94042817f0972 0x174c2f985f7045e 0x1b8424a87390e9e)) (q (w 0x1d242df84210e86 0x237e16585ea91bb 0x1ce43a788e188f6 0x1d1c3a484250e8a) (w 0xfe2471c5cb11ba 0x20a423c88e5865e 0x1cfc3a288e30b46 0x1d1c21484250e92)))))) (q (q (q (q (q (w 0x10843a1873d11ba 0x1d2446687510b96 0x233641d88e49053 0x1d3246ec0d107f9) (w 0x3c404248e38a26 0x239e2bb875091cb 0x13fc474c5bd0ea1 0x20a428584cf11ce)) (q (w 0x802471c82911c6 0x15540e381cb05b6 0x15dc2b385010bea 0x17da473c5d30992) (w 0x17ac43a84b505f2 0x1d442e988e7106a 0x1d3447487390e9e 0x14b4289874b0e66))) (q (q (w 0x142c3a1873d0a3e 0x12da473c8290e92 0xb9417c8085078e 0x23a42f985f70af6) (w 0x21d4289874d0e72 0x1d0c39e86e10bd6 0x21d62e988290e92 0x20a443a851f0e95)) (q (w 0x1d0c39e88350ea2 0x159c27448758e92 0xd4c267851f0e96 0x1b8443a88e306ca) (w 0x10f428587430e7a 0x1d3c414874911ce 0x6ac19e84ec86cb 0xd94295873e90eb)))) (q (q (q (w 0x14cc27643659052 0x21a2414c4c9066a 0xcec1fc48e38596 0x54404b808491cf) (w 0x23ae0d581f291d3 0x5e412082a7060d 0x1a4636c869091db 0x23be28881b903b9)) (q (w 0x23c62dc81b904f9 0x170c1a685330a09 0x175441a48f38992 0x17aa47ac5ed0bd2) (w 0x23d442e85d708e2 0x3d4148485d8596 0xe84013833e91ef 0x6ac0f984eb09da))) (q (q (w 0x24c04248f990ea 0x209c0f981ef0442 0xce619c84ec91f7 0x23f60db82d304f9) (w 0x17fc300861f00fa 0x37c07185b50002 0x6640f148ff848e 0x240e0e2828c9203)) (q (w 0x23142ea85a31199 0x23362e987c70fe6 0x20d40be8449118d 0x231e28c85ca906b) (w 0x13aa482c5b1085e 0x20d439849078a6a 0xa3a484c4331022 0xc7c445490b81ea))))) (q (q (q (q (w 0x136c2c883ec921b 0x12fc2b084d8921f 0xc7c29084dc9223 0x244e07a841a8a43) (w 0x191a48ac4bf09ad 0x1a8c48749179136 0x161c26d49198d12 0xfb248dc19b0b96)) (q (w 0x183c2e5868b0b12 0x1502353c91b0d4e 0x1574418491b89aa 0x247e16587a6923b) (w 0xa843d349218ba6 0x1694490826d1247 0x172a492c91b0ba6 0xa4436387810b6a))) (q (q (w 0x79c48c80a30c1a 0x24940c88269104e 0x16942cc80b51236 0x174c28587110f8e) (w 0x9cc0f5854084d3 0x9a426a85a504de 0x9a6340838083d7 0xfa4301846b0c0a)) (q (w 0x164426084c30002 0x246426d80c30176 0x1e02301c6a30d12 0x247c0f546058b6a) (w 0xc7c1aa85d3085e 0xf4448e83e483d7 0x16242c88595079e 0xfb41f7819f032e)))) (q (q (q (w 0x1b0434486a30c06 0x1b1436386170c1a 0x3dc07c88fa87cb 0x20240e68291051a) (w 0x16d42d9881b0f02 0x2d41f285cb120a 0x166446482710ea2 0x1c3c3f885cd0b4a)) (q (w 0x23141c887110f8a 0xc7c2e987c70fe6 0x174c491842f03d6 0x180e07b829083d7) (w 0x1e0440481cd052e 0x24142da85b31036 0x10bc2d285990b96 0x23ee2b084dc8d03))) (q (q (w 0x1a04363860d0d46 0x1c440f58191104e 0x7ae18f85d30f8e 0x1834351819b11f5) (w 0xc7c2da85cb0d8e 0x174c0f58769085e 0x1cc405f87508d03 0x9c41398299059a)) (q (w 0x23ee2e985a5016a 0xb343a883e50d4d 0x1f1438787f10b9a 0x1f1c3f988c50722) (w 0xa543d343e58ba6 0x23ec1f2826d0d4f 0x1da4217831f0b4a 0x174c340878103d6))))))) (q (q (q (q (q (q (w 0x136c45383ec83d7 0x1b1c2e585870b12 0x9ba1f2c9190c1a 0x2d42e985a50d4e) (w 0x7ac0c883e5123e 0x1a043c0842f063e 0x7820f5c5250ba6 0x23d4408468190e6)) (q (w 0x7ac40b85690d4f 0x174c3e387f3118a 0x13ba0f5c5d3123e 0xa8413648738746) (w 0x24662d288fb8352 0x2042324c6cb0c91 0x1b2e3e387f310ba 0x1f1c353485d8ba6))) (q (q (w 0x172a48dc5d30fe6 0x155c26c85871212 0x1fcc46285d51236 0x174c0f587d70f8e) (w 0x191c30686a30596 0x191e325860f0d9a 0x9fc0af82d10605 0x21ac3c080e50212)) (q (w 0x13640d78593001e 0xfac23485ed0aae 0x195c34486a30c66 0x1b3c30b860d0c22) (w 0xf342e586c50d8e 0x1c442cc88090b66 0x64442e881703b6 0x1694137802d016a)))) (q (q (q (w 0x174c39884330596 0x88c11783008c23 0x14f41a685090afe 0x17542e985a10b32) (w 0x7ac3eb87f30c22 0x174c0d8885d03b6 0x21fc1f546338596 0x1a262d983cd0b96)) (q (w 0x175431988351021 0x1f5c3e387f3118a 0x205c32381dd03d6 0x18ce2e9819110ba) (w 0x20d61ce839b0bd9 0x1f1c3f982cb0d4d 0x23bc3c046a78ba6 0xd34208881b0522))) (q (q (w 0x15fa208c5a50b32 0x45428083090446 0xde4208861106a6 0x18cc35383a106e6) (w 0x16942d0859904de 0x7ac3eb87110baa 0x7740d881e3008a 0x64442e88170c8e)) (q (w 0x1fcc46282cb106a 0xe0208ac5d30f8e 0x28409385970982 0x19fc00080b907a2) (w 0x1f430f86010bfe 0x1b0447f827f05aa 0x1b1430b86270cae 0x13402384330b96))))) (q (q (q (q (w 0x91c2da81b70366 0xa5415187810e62 0x49e3e2870f0fe2 0x191c0f181dd022a) (w 0xe442ec878f0b9a 0x205c3e387f3118a 0x8e40c885d310ba 0x174c42e88170a4e)) (q (w 0x78c09381dc822b 0x172c366860f0c96 0x10cc14a87810b6a 0x8e40cd82a30e62) (w 0x17342d2811504da 0x23141c885d90f1e 0x149c16587c70fe6 0x4562e9885d102e))) (q (q (w 0x2042093c82d11b1 0x23621bcc30902fe 0x158430684118d46 0xde404245978d8e) (w 0xa4414781e505be 0x28c3f985991142 0x1f1c388826d104e 0x4543b482a104de)) (q (w 0xde616585a50ba6 0x211c0a7822b05e5 0x79415082cb0612 0x206c410841083cb) (w 0x23d4280860d0aae 0x43c0c1822f0c5e 0x17c0af814f05e6 0x7d41848847008a)))) (q (q (q (w 0x7943f985a10b32 0x1f5c40f87310866 0x64413780b503d6 0x205c3e387111192) (w 0xa8413683791232 0x4543b485a50596 0x206a208c5d30bb2 0x158428085cb024e)) (q (w 0x104411f857f0a3e 0x1fcc2ea85a10b32 0x10cc3c085b503ca 0x1c440c8881f0e62) (w 0xde448c88170f8e 0x169416582a104da 0x174c2ec81150ed2 0x172c2cb881a824f))) (q (q (w 0x16d4093850b0a6e 0x6441bc87810866 0x2464398826d102e 0x4543b4881f0542) (w 0x1c443e385a50596 0x4562e981eb0fae 0x812093c1cd0519 0x1b142e541e5843a)) (q (w 0xde642485ca83d7 0x1e9a208c51f0b95 0x192a08ac5d3022a 0x22cc325457f8c1e) (w 0x55e0ab812e8b2f 0x20c0ae82430609 0x10dc25b849f00fe 0x57c3f987a71022)))))) (q (q (q (q (q (w 0x223c41a83a107f2 0x20ec46285d70b46 0x17543e381150ffe 0xfe2300c5d30fe6) (w 0x1802306c4bb0732 0x18060ed85d3123e 0x172a306c5a30c19 0x1f5c40485310b66)) (q (w 0x183e2108443086e 0x174c30089230ed1 0x12dc0ae849e8c03 0x175c2f1839d0606) (w 0x57c30684370c02 0x4543ff85d51076 0x174c3e387f3118a 0x178c165888e8bc7))) (q (q (w 0x1fcc08a87ff1022 0x174c3d385d30f8e 0xb2c069826e8bc7 0xfec22288108c03) (w 0x1ffc41d85a301a6 0x1fcc2ea87c7022a 0xa84432460d8ba6 0x187c03e46118b4a)) (q (w 0x185630a86348c2f 0x183c02886d1021e 0x1f5c3d386110ed2 0xffc2108443016a) (w 0x248444783a107f2 0x20ec46287110b46 0x17543e381150ffe 0x183439885e30fe6)))) (q (q (q (w 0x9fa2f1c5d31022 0x21aa306c0e50b76 0xc7c48a460f838a 0x38c06f88428c23) (w 0x131426388308c3f 0xfb445384d68c5f 0x18ce1e68423063e 0x9d231ac5990519)) (q (w 0x16ac1fe46478592 0x16ac139464b84e2 0x8ac451465787fa 0xfe233fc291051e) (w 0x245c26c46a38b3a 0x1a9e25f851111de 0x9d21c0c6830701 0x1ab432246838542))) (q (q (w 0x207e14d88a08d83 0x20862de84d10b59 0x42a413c87f07d1 0x1b0c337483b81be) (w 0x1b4c2fe80008cdf 0x211e2a982028bfb 0x23aa42ec5c70b59 0xf34205405980b2)) (q (w 0x17ec2cc85f890cb 0x17e602d809c8b33 0x4722fdc6910d89 0xf1c25c487f81ea) (w 0xbb41778084911f 0x2276120889c9143 0x23c2451c5a30be5 0x1fac2cc88b385a2))))) (q (q (q (q (w 0xee41db87730eb6 0xb7c16e8084918b 0x115c22a841485bb 0x23260ac808488af) (w 0x22f2475c0ed022d 0x22f6147828d01e2 0x1062477c3cd07d5 0xf9c26d40ef81de)) (q (w 0x4c424543e78b22 0xd0e18a83428917 0x1dde2d985b50eed 0xab247ac4330e51) (w 0x188a156c2b30b4a 0x167420e42b38d6e 0xecc25c4417882e 0x15dc2fa441d876e))) (q (q (w 0x20403f82f28c47 0x1874369863891ff 0xb6c2cc463980fa 0x24562cf82ae9213) (w 0x17d248bc5250b95 0x17842a4854f122a 0x2466030811e922b 0x17da48dc0f5082d)) (q (w 0x17da22cc45908aa 0x3e4147491d8b4a 0x10cc39340f98b8e 0x17841574921884a) (w 0x214e36c88528bc3 0xa3a491c5310b95 0x13340c7492581ee 0x229604b88a4924f)))) (q (q (q (w 0x1372330c6d90cc1 0x77a494c6cd107e 0x17fc000492b8372 0x24b62cd84ee8bff) (w 0x1022159c2b300f9 0x13fa497c3cd01ca 0x13d2498c5c3069a 0x8a442344f5897e)) (q (w 0x1a601e8068908f 0xd3a1a8c31706a1 0xc5c1a9434f862e 0x12761db849c86a7) (w 0x134a24fc3b7093d 0xc541a044d38636 0xf8618c83e08683 0x74a0ecc04103b1))) (q (q (w 0xee42be41d38082 0x75602081d48afb 0x3fa0ebc04103ad 0xfc07d40ff807e) (w 0x40601f810081f7 0xf2207ec03f01f9 0xf403243c98766 0x18e01e806280cb)) (q (w 0xcfa033c03d00cd 0xedc474433f862a 0x236e1dc88da91d3 0xf02075c03701d5) (w 0xec1a443c18756 0xd2e01d834a8693 0xca2029c03500a5 0xc341964329861a)))))))) (q (q (q (q (q (q (q (w 0x12461d78490865b 0xcaa2bac3b10ae9 0xe40df432b861a 0x70601c81c0837f) (w 0x235a43cc06110f1 0x143446c48d7862e 0x15ce2dc857291b3 0x1e12497c427125d)) (q (w 0x109434447858636 0x18be189862e8d13 0x187a47cc00911f1 0xa7c45e461f806e) (w 0x4d615d8134917b 0x2304c6090001 0x182c01040018c0e 0x8630980208c0f))) (q (q (w 0x1f2305c62100f9 0x1894046407d8c3a 0x184e31380a0811b 0x61a050c6290141) (w 0x18f40c3461d8c7e 0x114e34d8452830f 0x184a2a3c6b30a8d 0x1b640c346138db2)) (q (w 0x114e36c8452830f 0x1aba310c6bf0cf5 0x1afc35e46258d7e 0x18a634f867c8c4f) (w 0x181a31ec69f0d2d 0x1b5c30e46078dae 0x18fe33586548c3b 0x82327c66b0c9d)))) (q (q (q (w 0x19ac05040218cd6 0x1f6369807c8143 0x23422ffc6d50bfd 0x1b0c33a46558daa) (w 0x635b80008cd7 0x1822321c6690c85 0xc6c00a46098cd2 0xc5618a80148637)) (q (w 0x521c1c3830029 0xc2c00a43198632 0xc5e18b80148617 0x521c4c3890029) (w 0x1eac00a46698dde 0x19ee3d680148ceb 0x5233ec7a90029 0x1f1c00a46978eae))) (q (q (w 0x1a7e39e80148d37 0x52357c7bf0029 0x1e4c00a46b38f6a 0x1af63b680148d6f) (w 0x5235fc71d0029 0x1ee400a46c38f86 0x46008838e802b 0xe3a004c009071d)) (q (w 0x1bcc1c740138026 0xd261878348871f 0xd221a5c30f0695 0xeb41a54349875a) (w 0x19ee37c867a8697 0xd3a1a8c3b506a1 0xed41a9434f876a 0xc2e378830a86a7))))) (q (q (q (q (w 0x19a218bc043062d 0x1bdc33a46698066 0xe3e37c838e8ceb 0x19f2369c3b511ad) (w 0x1b9434b467d8dea 0x1a6e388869a8d2f 0x1aba34fc6e10d3d 0x1bfc35946af8e12)) (q (w 0x1b5637e87b08d67 0x1af235bc6ed0d6d 0x1b7435f46bd8dce 0x1b0e38686c28d7f) (w 0x24ba00ac7030029 0x4436a46d78b76 0x140c2cd85068db3 0x141e2d583fe8a07))) (q (q (w 0x47c08b843b0201 0x1b962ef88968dc3 0x1bbe1d283a107fd 0xd42378c4cb0b59) (w 0x1bce20b84190b86 0x1bd639484350f9d 0x1be621484350e4d 0x1be637c88590e3d)) (q (w 0x1bf639884350fad 0x1edc3f087011085 0x1cf62d183fa8e3b 0x1d5e0a980ab0201) (w 0x90a3b6c19b03c5 0xe8419f479380fe 0x24423d4c4ed09d6 0x64c0ef47ab8336)))) (q (q (q (w 0x8cc0f047ad8366 0x187a3d8c61f036e 0x181a3dac1b70366 0x1b4190804b0332) (w 0x4c36c404b8186 0x4c008869e8c0f 0x4c00886e88db3 0x1efe12b88ca8f73)) (q (w 0x14823e1c2550d85 0x2435b47c78ac2 0xfaa42cc0130022 0x1ac109489787a2) (w 0x37c30948cb846e 0x131c0c3461387a2 0x13430f418783f6 0x78a468c10f0212))) (q (q (w 0x1ee2297c0510a5e 0x19ac1a547b98012 0x88c2be48d78c16 0x24be0d683389223) (w 0x1af2499c22b03a9 0x1dcc00980090022 0x24de05180fc926b 0x24e6146829102b2)) (q (w 0x136249dc5490af9 0x1aac26d493d8336 0x24fe44d867889b7 0x250601b80350215) (w 0x216236cc0090db1 0x11ac1f548598f32 0x251616685ea9287 0x1362303c0090c0d)))))) (q (q (q (q (q (w 0x1a5a2acc5590982 0x1d6c00480130022 0x13741928654928f 0x18e40b249498ab2) (w 0xfb41c9832a82cb 0x19b42ff83d107d6 0xfaa03ec07d0c2e 0xfb2228c3cf08a2)) (q (w 0x114a30bc311061a 0xf3c092846b08a2 0xfac1c983ec88a7 0x252e11c81e08c73) (w 0x7e023801f03c5 0x15624a6c19b03b9 0xc6c2d6494f8336 0xa5413749518632))) (q (q (w 0xb3439c495384a2 0x131c27b49558596 0x77400c81e092af 0x94414a826c8033) (w 0x6560ca84d892b3 0x43a4adc5b302e5 0x181a4aec04d02c6 0x178c2f546078fb6)) (q (w 0x2400886c292bf 0x19524b0c7ef0026 0x157e2ac89490abe 0xe024a4c2d504fd) (w 0x163c2e785d10c72 0x1c61cb807092c7 0x9fa1cbc4cd09dd 0x7724b2c27d0f6a)))) (q (q (q (w 0x24024b3c1930366 0x259c4208901808e 0x25ae2b884f292d3 0x212a4b6c3db0b59) (w 0x185c436484b816a 0x14cc27549419282 0x130c0ca496f8992 0x7e00f832a832b)) (q (w 0xc36188830d07d1 0x524b8c2570d79 0x25ce3a480c901aa 0x14023e5c4350f95) (w 0x25d62e284d1039e 0x1b7e36f873b10d9 0x1cee13484c31081 0x25224bbc59109ed))) (q (q (w 0x23f24a4c24701c6 0x130426b48fd848e 0x86410b81dc92f3 0x1d3406486ae842f) (w 0xf7c12b85ac8433 0xb54169860a92f7 0x23be21388ee85ab 0x862213c4271115)) (q (w 0xfa210cc74d01aa 0x74a445c4d70b22 0x169c1fe497d845a 0xa0a4bfc33509da) (w 0x2606072842d06f2 0x260e124824b0bfd 0x66c11c85610d4d 0x9a4247860a930b))))) (q (q (q (q (w 0x94414c8290891f 0xa3c0e888e4930f 0x239614e82dd051a 0x262602380bd021d) (w 0x262e1fd802f0681 0x13e44c6c6250cb9 0x3ea4c7c1b911e2 0x96445f4991829a)) (q (w 0x264e01680da917f 0x13cc2c0c58106b5 0x1a1c34586ad0c42 0x16dc1a38633084e) (w 0x109e18f84bf0862 0x18ce112818b0405 0x26562ff86730691 0x16241e683d109ee))) (q (q (w 0x52431580ea932f 0x6140827d0002 0xff2075c33d0629 0x6a4341462b888e) (w 0x266e2d583fa9333 0x3aa4cec4c90a09 0x9c4325825704aa 0x267e2a485e681d7)) (q (w 0x268612a82970c1d 0x14ba4d1c2cb11f5 0xfa24d2c6ab0c9e 0x1a4a4d3c4d7114e) (w 0xf341f58407106e 0xa04316810a9353 0x26ae12083088c5b 0x25924d6c031067d)))) (q (q (q (w 0x13ca4d7c5950b12 0xcdc46e49b18d5a 0x26ce23a83fa91bb 0xfe24dac59109e5) (w 0xf3420349b787aa 0x26ee06983fa9373 0x26f608f80a30201 0x3ea4d6c9ad09d1)) (q (w 0x247414749bf8146 0x270605a83fa923b 0x270e011802d03e5 0x5460a681511239) (w 0xff248ec83707d1 0x13340ec49c58b3a 0x24fc1ad49c78992 0x3042ff493f89ae))) (q (q (w 0x21924e4c10b0172 0x272e2dc80e5068e 0x13da4e6c5950815 0x197c31282810b26) (w 0x273e2dc86990d2a 0x1644140898d09ed 0xd1c4e7840b0b2a 0x16562dc80e50856)) (q (w 0x210a4e7c15b01f5 0x1242421c1b70366 0x218427c44918d3a 0x27461a389050d3b) (w 0x172a4e9c6c51209 0x275e46c89d5905a 0xc0c180815111b5 0x24c20a8c2e10b82))))))) (q (q (q (q (q (q (w 0x276626488f312fa 0x5a60ba81690109 0x5d608f814d0235 0x17d245bc29f116d) (w 0x13624edc57b05c6 0x10bc1f249dd905a 0x171447249df863e 0x27862cb85ca91cb)) (q (w 0x16f44ed49e383ba 0x1cee260873a93b7 0x172a4f2c1b103d9 0x27762c5859313ba) (w 0xfb61f6859109ad 0xc5c01f85bf1079 0xaaa1c4c3890d66 0xa8c442483d8576))) (q (q (w 0x694449488584ae 0x21ce1d488729127 0xee42df88a3083d 0x25b2451c3b5076e) (w 0xa2a4b6c5dd0b7e 0x1d0c36c428b8526 0x68c18b85048527 0x180a36cc4c90356)) (q (w 0x24c0f9460384ba 0x96c18b474383de 0x27a6013834293cf 0x27ae08c80230239) (w 0x27b612d81cf0521 0x7da0a9c15301f9 0xedc2f949ef80be 0x95c35b49f18772)))) (q (q (q (w 0x32c18a418d831a 0xd0a4f9c3fb07f2 0xe3424449f58742 0x226612a889893ef) (w 0x27e60d081a70d35 0x54a4fdc1ab03ed 0x73414840ab8156 0x25de4bb840a82a7)) (q (w 0x27f61ec80a307fd 0x183a481c25b1205 0x940fa425b84b6 0x644138460f83de) (w 0xfc020829093ff 0xfec1cf83409403 0x69c18c439f87fa 0x16ac1384a038342))) (q (q (w 0x13ca502c3d91406 0x1a8449f86ad0b06 0x160e18f84bf0c22 0x17d42f9815d0939) (w 0x18f631e86a8893b 0x5a24fbc38713ed 0x5a6184830105c6 0x151e2b881fd0a8d)) (q (w 0x96a2b8c02f067d 0x13240ec425b801e 0xbc0fb84ed043e 0x281e00380231386) (w 0x1052504c5490ad9 0x1940f94a0b8b56 0x3e404240658e86 0x10c1a74a0d85ba))))) (q (q (q (q (w 0x21ae500886a869f 0x2672507c5670bd1 0x14e402c499d8a6a 0xb6412c828c80b3) (w 0x27be12089ee9423 0x284e0e685c51339 0x1a4435689b50815 0x285628a8347136b)) (q (w 0x103e209840f06e1 0x472209c51d0b29 0x1fc02d8a178202 0x104e0dc84129433) (w 0xff250dc1af04e5 0x2540314a1d866a 0x5d60ba8100943f 0x33c510c1a704e1))) (q (q (w 0x127e22a849e9447 0x19dc1c0834912d5 0x25ae1e783d10c12 0xd4a1a8c04306a1) (w 0x10c36943538086 0x1ee63c387b88da7 0x256a301c5c70c05 0x171c489495b884a)) (q (w 0x143e28786109227 0x61a308c24b0c25 0x14cc4ec4187849a 0x184e21189ca849b) (w 0x1b6212dc00d04b5 0x16447c46d98a6a 0x19fe500867e80b3 0x109a36fc7410dbd)))) (q (q (q (w 0x3c4d044278a2a 0x23e62db89b48e83 0x123a229c5d108a5 0x16e44c7448f875e) (w 0x26062dd8980931f 0x26ba412c5b91049 0xe442149a18622 0x160e28a85829087)) (q (w 0x1f24cbc591132d 0x2e4308407d8c2e 0x1d0600687408c23 0x45a188c311132d) (w 0x1db24cbc2a700b6 0xa7414745298a52 0x12fc4ea893c8edb 0x3be1ee80ee935f))) (q (q (w 0xc0c11080931191 0x1782464c03d0612 0x16842fb45e18a9e 0x25c612a8970936b) (w 0xfb24e5c1a504e5 0x141a4eac31f085e 0x178c46f49d9867a 0x225e05c8896944b)) (q (w 0x17aa513c25304dd 0x22aa514c5e9074a 0x64426c4a2b905a 0xf0634283c0945b) (w 0x1a162c9858704f9 0x28be1e680e50815 0x9ee141858b04f5 0x27c2141c2a11131)))))) (q (q (q (q (q (w 0x37c1404a318b7a 0xee4484424b8496 0x10cc3914a33876e 0x17044f84a358fb6) (w 0x10760be841c946f 0x28cc46282470f0d 0x24a42e548c58ee6 0x28d2494c42f063e)) (q (w 0x1076258841d08f6 0x228c2d082890a11 0x1dcc3ef8599146e 0x16d42d987f30fd6) (w 0xedc1dc85af0b62 0x264c4a948a3876a 0x172a4c9c2cb12b2 0x6e413d4a339146))) (q (q (w 0x28de0c889e2946b 0x242a101c203055d 0x3b4148490b8b8e 0x94414c82709473) (w 0x62e0c581d29477 0xc620e9c0cf04e9 0x6940d68a3d87b2 0x29064f887f2947f)) (q (w 0x290652085c10fe5 0x1fbc52085d30fe5 0x108420e87e29483 0x28921d9c3b3076e) (w 0x10763f7879908f6 0x2312521c1150fdd 0x211452187f31462 0x10743ed8a330d8a)))) (q (q (q (w 0xecc520852d03b6 0xece3f187ef0f32 0x101a462c8430501 0xecc3ad4a31868e) (w 0x132429a84fe8767 0xed61d983b50772 0x19ec3adc1a703a5 0x1fbc1658283110a)) (q (w 0x19da1d9c3b3054e 0xee42cc46778c12 0x1c8a33dc7f3076e 0x91c3ef860d0766) (w 0x27c43c387730b7e 0x1fcc2e9890905c2 0xedc1dc867b05a2 0x1e6436288450fde))) (q (q (w 0xee612889a2876f 0x1e6220ec41d0fc5 0x10cc2e543b38766 0xedc1d987230cf7) (w 0x1fca1d9c41d0fb6 0x1fac3f383b50b7a 0x228c1d985130a3e 0xed619a84008767)) (q (w 0x1362031c09100c5 0x10e441143b78a46 0x117e22f85ac883b 0x132436c805900c9) (w 0xfe401783fa80b3 0x16629a80588e47 0x4ec0a0845b025d 0x2161d98084825f))))) (q (q (q (q (w 0x213222dc3b31185 0xecc33f47738766 0x1e1e1d988bc8cff 0xbaa3ccc3b31181) (w 0xecc45042eb8766 0x1f7e1d988a48fb7 0x4a16ec3b305b9 0xecc00840138766)) (q (w 0x261d980088023 0x28323f1c3b311c9 0xecc0b447e78766 0x1fae1d9889c82d3) (w 0x10721d9c3b31191 0x273c20a441d87aa 0x1fce2db88068fdf 0x1d120a4c1490219))) (q (q (w 0x22a23a2c7f70906 0x4c33e415182a2 0x227626685ac909b 0x22d2450c5771151) (w 0x1aba451c4850ad2 0x229600880130012 0xe3c00880130629 0x230619e833b117b)) (q (w 0x4400480130029 0x4400986b29187 0x176c45046b38012 0x232612e89e69143) (w 0x2672472c3dd0b59 0x1f42484c1cd1192 0x230a4e7c52b0a3e 0x24242d64485890a)))) (q (q (q (w 0x242629a84c910ea 0x23224f3c5db0de1 0x16a40e685050c1e 0x27c62b384ee8c1f) (w 0x14220a8c5d302a1 0x1402506c577099e 0x1f2a369c5090da6 0xb40f647cb8866)) (q (w 0x15c4f5811b0fbe 0x270c3ef8116805b 0x73414582910c1e 0x212145c057053e) (w 0x12342cc460f80ba 0x2302519c2d10ade 0x1f6c3c346f18de2 0x16c0424a419402))) (q (q (w 0x290e08c811f01e6 0x13b235fc0110d7d 0x126c2f943318662 0x9c1cf449b8bba) (w 0x5e40b58084804f 0x188e2ed862282d7 0xa2c4ce88c90521 0x1afa145c29f039a)) (q (w 0x13b235fc0090026 0x3644a8402f805e 0x69c1cf499d8196 0x17642f44a4584e2) (w 0x29260128066948f 0x292e03f814f022e 0x235a4f6c5c513d9 0x33c35b48d7875a))))))))) (q (q (q (q (q (q (q (q (w 0x55409d4a4d818a 0xf4307412f825e 0xdc01d840c8277 0x183e4998986806f) (w 0x1ada499c0cf04e1 0x52527c1a1034e 0x244a528c1a1034e 0x19fa464c5ab1192)) (q (w 0x244e08d81190122 0x9b2529c5c701ea 0x118c1f04a55858a 0x2966265855494af) (w 0xdd2360c6c109f1 0x296e03083350a72 0x171429a86d9116d 0x3b408d48b7839a))) (q (q (w 0xc541fe4a5d818a 0x288c01f81a11406 0x297e069811b04e2 0xe7a310c6210d99) (w 0x9c40d081a9147a 0x18402b803d01a6 0xf452e8a5e807b 0xff251ec251053e)) (q (w 0x22aa52ec39f0062 0xc7c51548ab863e 0x69434b4905920a 0x39c4214a2b835a) (w 0x25f2530c27d04fe 0x298e28284ff0312 0x289a33bc6770695 0x1212161c0cd0586)))) (q (q (q (w 0x167c505448588ea 0x6940d686ae9417 0x299600c8052944f 0x4aa533c1b909e9) (w 0xe842b54a6982aa 0xabc53482b494d7 0x221c3ad86b694d3 0x26da536c2a51132)) (q (w 0x6a4522498b9316 0x297c1ec8a4584e2 0x13b201ec0d3007a 0xf5c4d94a5f8a6a) (w 0x27c626589f09367 0x9c2537c8870029 0x1e12538c257018a 0x28fc1fe40d181a2))) (q (q (w 0x195e19a8657147f 0x28fe19a8a3f1051 0x221c4fc81d30d35 0x9d2539c2a51132) (w 0x29de0678a75835a 0x1b0a163c5d9058d 0x3dc20c4a7981aa 0x94c52a40f787ba)) (q (w 0x295653c874e87bb 0xfaa093c5c5024d 0x28aa53cc3cd084a 0xc4c2794a2b8352) (w 0xc941f4430f861e 0x6843614a7b88da 0x134451189508343 0x11244474a7d8b42))))) (q (q (q (q (w 0x12401084da911f 0xd0a010c06d033e 0x93c42940499172 0xe436081e089b7) (w 0x78201ac03b006a 0x32452a403980a2 0x120c16346c18e9e 0x2956314835c858f)) (q (w 0x213600880091099 0x1400780a51435 0x153c12982b514d2 0x108c48642b58ad6) (w 0x134e2a584d2921b 0xa3247bc5c711ed 0x3744324a1b8b8a 0x33c06286c294d3))) (q (q (w 0x2a0629681e094ff 0x62a4b8c25112e1 0xb2c141418b844a 0xa0e2de8a0c844b) (w 0x126a311c5bd0c45 0x11ec242449b8b7e 0x3de2e380f6890b 0x288a4cbc179132d)) (q (w 0x111c46e4a0d854a 0x235e01d88d691bb 0x223a511c4c914bd 0xa7c520488f82f6) (w 0x297e2888a669483 0x151a503c1ab140d 0x16dc50a45478b9e 0xa2e29a828a8b9f)))) (q (q (q (w 0xb2484c5c51211 0x564525402d8006 0xc4e189873a942b 0x26ba01ec2a50079) (w 0x166c53e45118a22 0x8619180208e77 0x25aa191c5bb14c1 0x1704520496b8b12)) (q (w 0x29062dc8a5e935f 0xa2a2a3c55b0a8d 0x16c4288428b8b8a 0x156e29289288a23) (w 0x8239dc2a50e75 0xf344b54021817a 0x2400989509253 0x292e0588a5692d7))) (q (q (w 0x54e14b85c502a5 0x1ae252bc297024d 0x69c0d046438c86 0x33c0d682708343) (w 0x18402b839e8d73 0x297e46083f8873f 0x25fa018c0310629 0xcd429c88ad01a2)) (q (w 0x25fe39189f281a3 0x211434889cd0c19 0x32c00a49cd81ca 0x175c52f4a6181b2) (w 0x27fa52fc5a30baa 0xcbc45e49ff9272 0x187a197c72307f2 0x9f413f81bd0376)))))) (q (q (q (q (q (w 0x6f64d886c48377 0x1c8e12882991215 0x18ca45ec9ad09d5 0x6b413946338aa6) (w 0x21c62308870935b 0x26c62e985df0f19 0x12063a78481101d 0x61e0c981b5030d)) (q (w 0x25aa0dac5231299 0x1164244494d8022 0x11662a285bf1452 0x2532244c3cf07d5) (w 0x8a42be4545871e 0x15242a242298aa6 0x17aa4a6ca290bd2 0x20b44ea445988b2))) (q (q (w 0x1eaa416c5250b96 0x22ec1f745178a2e 0x1eae292831f13aa 0x27320a7c14f05e1) (w 0x2440fa48bb8b76 0x79c1b941f58fbe 0x172a1b9c2710522 0x226c3d5486190c2)) (q (w 0x14942e586c7106e 0x172c424860c8f57 0x27362b089dc92d7 0x35606a80c90d35) (w 0x2492533c3a50ad9 0x51c0a4492584ba 0x94414a828c828f 0xd1c28c84f68293)))) (q (q (q (w 0x17742334a7d8b66 0x2a160a680fc9507 0x20a40d281ad062d 0x94414b8a20950f) (w 0x6b40d283189443 0x1e840cd87529513 0x5d60ba811a9517 0x140148101132d)) (q (w 0x6d611c81b48053 0x256c20380e70ced 0x2432546c425079a 0x257c3d248a7914e) (w 0x17642f54a8f84d6 0xe141c6856a9523 0x1e9423d879e9527 0x10d448b4a8f951e))) (q (q (w 0x94414b88ce922f 0xfac2c883b6919f 0x291a54ac8371136 0x96450d42c18582) (w 0x23e4519840c84b3 0x22ee07286911176 0x231201cc51d0071 0x19ca462c2471292)) (q (w 0x235c1a5804d1392 0x6cc0dc81b70296 0x185442282810c1a 0x1a4420586d70da2) (w 0xd2e07283cd0d8a 0x78246bc0e710c9 0xe5426e423d847a 0x15121cac5650426))))) (q (q (q (q (w 0x23e64d983fb0b3a 0x4418a831907f1 0x26ce1c780130012 0x1e8c3d0842d0a21) (w 0x27263ce87530e32 0x296c43a81a3062d 0x2642068c0d10a72 0x2912088c1110146)) (q (w 0xd0a4c8c2570196 0x55a015c02b0746 0x664418415788c2 0x132448343438326) (w 0x14641a388ba8747 0x38433b44618b62 0x1ec233bc409080e 0x95410c47b18f5a))) (q (q (w 0x1aba10cc27504da 0xa3a45dc275019e 0x94400780ed0c1e 0x314475460f8532) (w 0x33c024837091d7 0x286e06c86ae920f 0xc2418182df0fd5 0xb2c0a8881a9467)) (q (w 0x1e8c14a87091032 0x291e0be880c948b 0x60e0c180830485 0x22ea52dc5e31031) (w 0x289a45dca271126 0x204c3a682190f7e 0x2a5e06c82748433 0x219c44c86af034e)))) (q (q (q (w 0x25c4708182834f 0x35c06983011032 0x60e0d3830314b6 0xffc1fe84ad1019) (w 0x9bc2d582550062 0x1c24433818304ea 0x291c18141838606 0x6541038966895b)) (q (w 0x1ed426182490c3a 0x226c4ae810911a2 0x1b1c19386150c9e 0x149c2e583e50da2) (w 0x2fc0cd85b50866 0x1dcc0bb82150e9a 0x1c24256872d101a 0x29143be87e90f7a))) (q (q (w 0x60c3fd830302be 0x5bc40642078eca 0x1c2418183010fd6 0x94c47d4207840e) (w 0x26244b388d08493 0x172c36886150c9e 0x8c411f87650a5a 0x16d43f487bd0602)) (q (w 0x57c3848773042a 0x1df44068433017e 0x60c3fd8303148a 0x22ea0c1c2070432) (w 0x60c39684ad910a 0x204a0c1c2071026 0x28543704207895a 0x954357802511ba))))))) (q (q (q (q (q (q (w 0x34c13a826f0b56 0x45a0d3ca45034e 0x9bc01282451072 0x1aba256c0cf04ea) (w 0x7aa30ec8990eb6 0x12b408f88450842 0x16d40678275004a 0x223c24a881a804b)) (q (w 0x47407981eb810a 0x8c411081e3008a 0x10bc18488050fa6 0x1b142e58421084a) (w 0x12b60be87090c8a 0x8843c9870903d5 0x20143e9817d0612 0x9fa0f5c425085e))) (q (q (w 0x11408e80dd139a 0x1124184823103c6 0x1b4418f864f0fa6 0x21140f585cb07ca) (w 0x95413780b5095a 0x940d386af0ff6 0x16d4293880d02fa 0x60c1688a450efa)) (q (w 0x221430e87650336 0x24c50b4025840e 0x9439641a780fe 0x7ae50d8274804b) (w 0x22940aa83a9027d 0x175c2ea85d305e6 0xc2446f85ed0442 0x29140bb82c70906)))) (q (q (q (w 0x2292103c8190306 0x12dc2eb85d5106a 0x2a5436342f391be 0x12b621980bf0b96) (w 0x1d9423487fb0336 0x237c47085570a3e 0xb942e988690fd6 0x60c38483091036)) (q (w 0x29143be80250b6a 0x2034103874d1032 0x1dcc171881a840f 0x20340c18709040e) (w 0x175c2ea88a4840f 0x1b8645387c68c3b 0x107c0f6815d0fd5 0x9f440280dd0362))) (q (q (w 0x1b14422860d04fe 0xd443e585b50b96 0x281c011850b0a72 0x9142d582570d5e) (w 0x1c2447d81a91332 0x60c1688a450efa 0x81c4098893004a 0x210c0b088d08e13)) (q (w 0x259c48081dd036e 0x644513809f0472 0x1df44ae87e90f7a 0x5c357475b948a) (w 0x9b4122825712ca 0x1854327895d0eb6 0x172c36286d1108a 0x1ef42da84330a5a))))) (q (q (q (q (w 0x1df405f88930fd2 0x1c24357c765148a 0x940c182d10ff6 0x1c2610382191026) (w 0x224c4338a2703d5 0x81c409870903d7 0x167c47d86ae8e13 0x940c182d10e12)) (q (w 0x204c0f587fb0432 0x166c4da4025840e 0x9416588188307 0x38c0b08108804b) (w 0x81e091861083d7 0x211447e860b1082 0x187450788a48433 0x1872308c47f08e2))) (q (q (w 0x184446f85ed0ad2 0x12b2308c8190596 0x238446f87fb08d2 0x1cb429685610bc6) (w 0x29143be85b50546 0x206430888130336 0x9601282a10eca 0x50409f80c902ad)) (q (w 0x237c2f6861d0752 0x5dc163848305e6 0x206416580250e9a 0x8e44804025901a) (w 0x2ce12b80b2827f 0xfea012c0250f45 0x27ea0a0c3d50876 0x110443f405780ae)))) (q (q (q (w 0xb1e049811682af 0xbce16d891510d1 0x6fa1d4c04503d9 0x1834072828105a6) (w 0x97c43882b0837f 0x984438425f801e 0x97c42382af055a 0x97e2ef85f50bee)) (q (w 0x2802130c6430ae9 0x1b9c0018971052a 0xc00586b6855b 0x1c42156c2ad001a) (w 0xab637382ad0b82 0x24aa157c0d30281 0x45446f44ad80a2 0x17cc2d5894c8c1b))) (q (q (w 0x4542df8389083e 0xc01f800b0d36 0xfe37f8043001a 0x2264f1808903bd) (w 0x2c34d8495007d 0xfe37f800d0006 0xc0058a250d6d 0x18463868389801a)) (q (w 0x1876219846113a5 0x5430884830e19 0x184600680030016 0x28b2321c8df0dd9) (w 0xa8c19282750626 0x20dc44d86dd07d2 0x2d405d80bf0186 0xcc2e586890d8e)))))) (q (q (q (q (q (w 0x1a7c15685b50dee 0xc005800d0c22 0x11c423f838e8067 0xc0058389002a) (w 0x214c3624389801a 0x16d401985cb0ba2 0xab412383cd084a 0x159c3748707097e)) (q (w 0x238c01f82f30aae 0x11ec36a84690596 0xa0c01285130e06 0x34001800b0d36) (w 0x1adc1c480430082 0x190c001800b001a 0x1b92001c3890baa 0x1c32005c253057e))) (q (q (w 0x13c42e440038006 0xce278853e801b 0x14ea01fc4f106a1 0x13c429e404189e2) (w 0xa0e27883528087 0x92156c4c90049 0x13fc01242f3899e 0xd4e282802486a3)) (q (w 0x921c4c5010049 0x1424012438f8a06 0x76627881d88993 0x752267c4f10af9) (w 0x13c40eb41d589e2 0x13fe299802483af 0x92280c5c50049 0x14d401245038a6e)))) (q (q (q (w 0x14262e180248a0b 0x92299c5bd0049 0x134401241cd839a 0x14d62bb802489a3) (w 0x9229bc57b0049 0xd3401244fb89f6 0x73e0e78024869b 0x920e3c1c70049)) (q (w 0x72c01244fd89fa 0x7460e880248397 0x9229dc8b10049 0x20a4012453d91e6) (w 0x15de41080248a7f 0x922bdc9750049 0x1f8c012457d92de 0x93612680248b7b))) (q (q (w 0x922e1c9310049 0x1b6401245c593b6 0x16602c80248b93 0x92308c6d30049) (w 0x2424012428b8516 0x1a7e45080248c87 0x92311c6230049 0x27b401246af90c6)) (q (w 0x1b6653180248da7 0x9236ec8b70049 0x28fc01246e59446 0x1ba650980248dcf) (w 0x92093c1270049 0x54c01246ed94ae 0x1bde39d802482a7 0x24ea269c4f109a5))))) (q (q (q (q (w 0x2a1c01246ff89e2 0x1c1e27889c88e07 0x921d1c3a30049 0x13c4114402584b2) (w 0x966278860e8453 0x106a278c4f11221 0xb14548441b8fde 0x1443d8810a8c1f)) (q (w 0x1c26327861512ba 0x27aa386c34912ad 0x1c4646480f5053a 0x231a396c19b0ab5) (w 0xc042473b8852 0x1d360018784810b 0x23a222dc00308b5 0xc46d475b8006))) (q (q (w 0x1dce00187868ecb 0xbaa3bec0030f31 0xc3ed42eb8006 0x1e1e00187de8f0b) (w 0x1bca16ec00305b9 0xc1c146f38006 0xc6600183188707 0xc6a1c5c0030715)) (q (w 0xc18a431b8006 0x1e660018950862b 0x16f2075c00301d5 0xc3f345bd8006) (w 0x1ec600189f28f47 0x5a23dec0031405 0xc3f541698006 0x1f6e001899c8fa7)))) (q (q (q (w 0x290a145c0030515 0xc0b547df8006 0x546001815082d7 0x195a3f1c0031409) (w 0xc37346578006 0x1bde00186f68dcf 0x7d23f3c00312fd 0xc06841f58006)) (q (w 0xc6001803081a3 0x28ca3f4c0031511 0x14242d640038006 0xa8c30047eb87aa) (w 0x90612085f88c03 0x87c0a680970109 0x1ab44bb45f98606 0x18f428747ef8d22))) (q (q (w 0x1fee1a385b710ca 0x17da078c0f10109 0x159c45a48058efa 0x42c0b1861e901b) (w 0x111c068410f821e 0x204e0d189f081a3 0x248a197c485065d 0x1f3c37a852f0b2e)) (q (w 0x54440848198e52 0xa8440782cb1037 0x36419b864a9043 0x1fdc433801514a2) (w 0x172c33d84210dea 0x294454b46f58e52 0x2942414c867002a 0xb2c137827504ae)))))))) (q (q (q (q (q (q (q (w 0x20c241ac2a1101e 0x27c2c884c31286 0x644528855909b2 0xc9438087b70fc2) (w 0x11622acc3ed064e 0xaa4408880105a2 0x7f42a382bb037e 0x1824418864112c6)) (q (w 0x1c043db87e10bfe 0x23d42da8131101e 0x20dc33088450d92 0x1ca436282070d8e) (w 0xc4c26c81970fee 0x9142d28453040e 0x15641ee826d0f16 0x1f841f68325064e))) (q (q (w 0x25cc05a81db0e02 0x20a43fb88f5106a 0x1b1c44d88370d8a 0x16d4394851f0dea) (w 0xa8411288210ef2 0x6fe2b0880f0596 0x106c34886131001 0x1f3c226803f0d8a)) (q (w 0x142c28285390dea 0x16ac12b80db140e 0x6fc40588fb0b3e 0x20d44b981310e52) (w 0xa8411288290fee 0x1de42da880f0596 0x33c53741bf9042 0x89441a81bf040f)))) (q (q (q (w 0x1e7c40782cb0542 0xf7644085ca837f 0x106e14c82510d71 0x22a42bb89850ef1) (w 0x159c2a4880b1022 0x17ac2f4848507e2 0x6fc3b08a6104aa 0x1136407879f0596)) (q (w 0x14ec3f5825701f5 0xb9424e83d50872 0x206440886230a66 0x8e42a4854b0b6a) (w 0x1de440589850336 0x11d43b0844d12a6 0x17ac2428567037e 0x203c3cf82cb0bd2))) (q (q (w 0xd3c2a086d888eb 0x6bc1fe88dd0876 0x9d42d582550062 0xa8c442860110de) (w 0x159c405898508ea 0x17ac2f484850a96 0xb2c22689530ef2 0x6fc3b0880f0f3e)) (q (w 0x6bc2e98810835f 0x183440741af901e 0x10ee0d787f70f3e 0x224c00a820714e9) (w 0x203c16582a3110a 0x116c047812e802b 0x5c416181690c46 0x1de44fb8985019a))))) (q (q (q (q (w 0x21a40a88a290ad6 0x6fc3b08811022a 0xa8c21d81af0fee 0x202c40782cb110a) (w 0x116200ac79f002a 0x1e7c1658811022a 0x23e0d787f7101e 0x85416885d90405)) (q (w 0x86438e89a10f16 0x7ac4b3890107d6 0x1854327883712ba 0x1b1436886c7108a) (w 0x1edc3f085b50cf6 0x206a097c0bf0e02 0x4bc0a8c779052a 0x1e7c165874913ee))) (q (q (w 0x10ec234852d101e 0x1ca40d787f711ea 0x6fc3b08239002a 0x4be12b809f001e) (w 0x5a62b388e31021 0x32446182730272 0x95c097848708ee 0x10ec407879f0596)) (q (w 0x1c4106412f837e 0x231415e81ff0416 0x78c0db804d0f6a 0x24044b385b513c6) (w 0x66c0b4880a80e3 0x186c328866500e2 0x259c48088971082 0x211431f864f106e)))) (q (q (q (w 0x19ec36286d10d8e 0x1c043db87e10b6a 0x23d4234852d0f3e 0x5439481af0fee) (w 0x4c40df87610472 0x121c23b88c30a86 0xb2c0a8843b101e 0x23a038c80f0f3e)) (q (w 0x24041f589a105a2 0x1854327883712ba 0x1b1436886c7108a 0x1a242da88010cf6) (w 0x1d244c980bf0ef2 0x23d411c812f00e2 0x10ec23480150e52 0x1d8440787e10a5a))) (q (q (w 0x6bc3fb879f037e 0x1c64d28520802b 0x1b9a047c19b0f8d 0x9c2097c7030196) (w 0xc41fe415187ea 0x6be15685ac82d3 0xce20dbc4cd0635 0xa5413841bf8a72)) (q (w 0x13430541ff84a2 0x28e2101c96903c2 0xd1452a420784ba 0xcd4223874c8417) (w 0xeb41d884f2842b 0xaf62148a308433 0x1cea161c435118d 0x86215ec2bd0bf6)))))) (q (q (q (q (q (w 0x1a4435684070b22 0x13e44c682808433 0xd7c31085ca8637 0xd7e298843500a2) (w 0xec6284834d06a5 0x4c00880090ce9 0x101e221801487eb 0x520bbc1770029)) (q (w 0x111400a443b88f6 0x111625080148887 0x52226c4830029 0xf0c00a445988fa) (w 0x116e23f80148787 0x5223ac4790029 0x124c00a4479892a 0x11f624c801488f7))) (q (q (w 0x5223fc4970029 0x129400a44838946 0xf1e1e38014890b 0x52249c4ab0029) (w 0x12bc00a43c5878a 0x125e2538014892b 0x52224c4490029 0x10fc00a443d887a)) (q (w 0x10de21b8014887f 0x5224cc4a90029 0x11bc00a417d82fa 0x11c6238801488df) (w 0x52239c4730029 0x5b400a416f82de 0x5fe0bf801482db 0x520bdc17b0029)))) (q (q (q (w 0x12c400a449d8976 0x128e25a80148943 0x52252c4b70029 0x12e400a44a78966) (w 0x12a621d8744802b 0xa255c4071199 0x5e412040038536 0x12be2db873a8483)) (q (w 0x12b2197c407065d 0x16dc15e44ad8a3a 0x11862158460857b 0x2a320ddc5b90375) (w 0x5f424e44b18b76 0x10ec2f544b38892 0x17ca255c4ab096b 0x11c41fa44b788f2))) (q (q (w 0xc221fac5eb1452 0x1c841518885034e 0x1f7421289a9017e 0x111423c84850b6a) (w 0x1b7c2f9877d0ee2 0x11342a486230d3e 0x237c29983f508d2 0xeb43f8811510d2)) (q (w 0x1ec03c8077075e 0xb2c1bf837d06f6 0x1e5c16584ab0fb2 0x17a42b383f480ef) (w 0x247203cc7f10ba6 0xd6c49f86790b22 0x1e43f28525063e 0x11a421d87d9085e))))) (q (q (q (q (w 0xeac2f485eb0aae 0x174c03b87c9075a 0xb2c3cb40778fe2 0x1b14257407780ee) (w 0x1ee289807680f3 0xd6e03b85b70b95 0x1f6421d88df0f2d 0x8621bdc5d3084a)) (q (w 0x8662db83af075a 0xdec10c86c506b5 0x1fc403b87dd00f6 0x1ee21d8a2480ef) (w 0x11e41fa854910ed 0x1dc3f885e311c6 0x297c53540778596 0x8662f585ed0baa))) (q (q (w 0x128203bc0770f2d 0x287a04cc4a30132 0xdbc0d481ad01a6 0xcd429f86e706ea) (w 0x4be27f8407025e 0x4621adc3d51315 0xf1c1bb437b82fa 0x110423f80850276)) (q (w 0xdfe0d48a7086fb 0x1bb40e682f703dd 0x94428281a911f6 0xd3421e836e8757) (w 0xb9423e8598875b 0x1de03b87ec875f 0xfd61e3817f0029 0x1e8c16e81c90291)))) (q (q (q (w 0xc1c07987d28883 0x10f4030817d023a 0x1d6c37f85988973 0x238c1808303047e) (w 0x16b225dc2a10596 0x117a231c46308ca 0xf1c1b8445d88ba 0x164c13c84f688bf)) (q (w 0x1196041879284f3 0x52228ec2cb12b1 0x14ac3ac453b8362 0x734301834e8ab3) (w 0x10bc2e545778dd2 0x6260c481d48bb3 0x187a09ac0770269 0x1dc31741d580ee))) (q (q (w 0x17ee03b860a8bdb 0x1ed2134c07704d1 0x1dc159460180ee 0xe0603b83808567) (w 0x2502305c0770ca9 0x1dc2af461380ee 0x186e03b886c8abf 0x259203ec07700f9)) (q (w 0x1dc0b2461f80ee 0xb5603b82d482cb 0x24a2310c0771085 0x1dc191462f80ee) (w 0xc4e03b83128647 0x20c20ddc0770375 0x1dc1a1464180ee 0x194603b87088687))))))) (q (q (q (q (q (q (w 0x80a087c077021d 0x3b44c3407780ee 0x195640685448407 0x19962f188a30876) (w 0x5060a0885502e9 0x9a233ac5d311bd 0x16fc4f342698cde 0x94428085ac8cf3)) (q (w 0x1b7e16487be8d73 0x1b9e1eb846f1045 0x297408f80270c95 0x462013c0d30546) (w 0x242a376c0d30546 0x474388805d05ba 0x1bd607a829d02fa 0xd3420b81d106f9))) (q (q (w 0xdf622480f50a7a 0x17aa380c4710c0d 0x10b43fa47038952 0x16fc23c85f68e13) (w 0x8cc11b81d48e23 0x12b401c87ad0332 0x1ff238ec1b900a2 0x140410147218596)) (q (w 0x17ac51487008407 0x5fc04247018ba6 0xd3422b472982de 0xd342a0473b8a12) (w 0x236425e86b88a83 0x11e420a474589b2 0x56e0ad84a28e93 0x5bc4c987d30271)))) (q (q (q (w 0x2564180830302ee 0x12ec3ae474d852a 0x12ee3808623130a 0xc0c3adc16f0fa5) (w 0x1dd23b0c2a10602 0x1c0425d85491152 0x1ff43ff85e311c6 0x48c09286408977)) (q (w 0x186c41586a08ee3 0x20f42c685d1127a 0x1b40fd81f90ee2 0x194c109820d00de) (w 0xaec123819b0cc6 0x6c07483228ca7 0x1a940f1827f09ba 0x1fd432986490cb6))) (q (q (w 0x150c2a485f308f2 0x178c47187010e06 0x16d44c285330ffa 0x1df43ba8087048e) (w 0x1bec3d787ff05c2 0x12ec168851f0ac2 0x1fe43cd82390336 0xb740bf80028647)) (q (w 0x1f4c0bf83088007 0xa843ff82e50efa 0x1e6c25d83230eba 0x1c843cd43238ff2) (w 0x2d409a43238646 0x279414244bb84e2 0x47408f80dd04d6 0xa1616882f905ee))))) (q (q (q (q (w 0xb1416d85e10e01 0x94c3fe879b0582 0xb0619187890ffe 0x5217cc45b0bcd) (w 0x192625183238736 0x520ddc0870375 0x181a23fc16f08fe 0x17a2329c47108b6)) (q (w 0x1b5232dc5e3058a 0x198e449888714ee 0xb2c47185670e01 0xb043ff87fd0f36) (w 0x178c25489448583 0xd1c0de46a58262 0x1b720dec519095e 0xdd2145c28b01da))) (q (q (w 0x179a1bac3770732 0xa941bf43998876 0x29cc48f881c86ff 0x34c22180ea8dab) (w 0x1bee165881c8dbb 0x135c06180bb0625 0x20dc44d888a8e03 0x1c860cb86408e07)) (q (w 0xf3c1e880c307ce 0x20dc44d83e907de 0x11ac236838087cf 0x7405d83e90c12) (w 0x13744bc85910986 0x149418f84d713aa 0x1574390401d885e 0x160428743818aca)))) (q (q (q (w 0x1ab444d862909e6 0xc7c36286c70d9e 0x191a236c347097e 0x1b7c44c89f901aa) (w 0x1e9c06ac2c90542 0x11a4306881c89e7 0x13cc3a880bf07de 0x1b5439887a7106e)) (q (w 0x1046302841089e7 0x13ce27985818d8e 0x10f41d684830829 0x7621d6c509069a) (w 0x270c0fb8605843e 0x9b4053869b0046 0xeb446c81910d06 0x155c112831d0542))) (q (q (w 0xf2c44d82cb0bd2 0x20dc477880907d6 0x11a406a8751017e 0x13cc18f87d711be) (w 0x1b5439887a7022a 0x13640cb862e8047 0x1ab4011850b0a06 0xfac18984110d8a)) (q (w 0x20dc44d88970912 0xc9c19287c50e1e 0x155c279831f0fae 0x237c23482cb0bd2) (w 0x3543a880bf022a 0x160436a87310f4e 0x1b2c3d34023903a 0x10cc011881d102e)))))) (q (q (q (q (q (w 0x1a6a011c6d50e62 0x219c44c89f9152e 0x1e9c15086fb014f 0x29a011c0230ffe) (w 0x1102053c2a10596 0xc3a640d58b8e 0x1b5405382cb0772 0xe40e87a70046)) (q (w 0x1f9c1ff84070681 0x3e002800f0196 0x8f2011c5391159 0x274042404d809a) (w 0x29e0b5811e813b 0x2dc08681610c41 0x43e0d9810f0c02 0x17ec0ea866b0e19))) (q (q (w 0x16120b0c0e501c6 0x8e401c423d8aea 0xeb612b88e48683 0xe0e06580d90705) (w 0xee60308447023d 0x104616282cb0f05 0x6fa220c2ad09d5 0xa8438a41ab8356)) (q (w 0x24620dfc87b0e32 0x10ec42a44f38892 0x71c1d845758886 0xcdc18c43b189a2) (w 0xbac388433787b2 0x5ec1e3801489a3 0xbac117814e8b03 0xbae2f985f70f0a)))) (q (q (q (w 0x212300c3d90631 0x1d220b6c17b02da 0x183621b83d50b7e 0x9444d782e111d9) (w 0x184224811c8c8f 0x191e32380028d07 0x1a6e0be8443023d 0x294a36ac6470f39)) (q (w 0x1c8c36a46df887e 0x5ec143867e8df7 0x3d414f89eb005a 0x1b5421f86fb0b8e) (w 0x16c0bd811c805b 0x57401f891a850f 0xa1c33f80850d06 0x232447b81c9039a))) (q (q (w 0x3d414f843f005a 0xb637d86d50b8e 0xaaa0a9c25102a5 0x186a0aec5930b1a) (w 0x1242090c1250242 0x49631c84510c16 0xa1e2d5859d0ee5 0xaae14c82511225)) (q (w 0x117c08e834514d1 0x5ee042813b02f6 0x114614c82510dbd 0x1292248c34f0991) (w 0x422c6c47b08e2 0x119a30dc5690ace 0x1ca4183446388c6 0x19fe29c81f688cf))))) (q (q (q (q (w 0x8a1bdc44306f5 0x140c1d846d5899a 0x1f9c19b84008763 0x34c12d87da866f) (w 0x94414b87bd04e2 0x96e1ea83d90b3a 0x73236fc437136d 0x5a227ac1b109ea)) (q (w 0x5a61ea85c7124a 0x12722fcc5f90601 0xb7404d8581093e 0xc0c18482e105be) (w 0xb760be84490dea 0x1740bd884b023d 0x5ee1e684490102 0x6ba0abc13b02ad))) (q (q (w 0xb2c4a942df8bc6 0x16d428d885a893f 0x16d428d88610deb 0xaf624682bc8df7) (w 0x13ba386c7e904e5 0x43a387c2ad0ada 0x23f41408165017a 0x1b1442282471292)) (q (w 0x1b4430a810d0216 0x43e2a984c8817b 0x19fa0b2c44d0bd5 0xee233fc2a500c2) (w 0x25121dcc0d3054a 0x29945404721889a 0x1b9e20386e68e93 0xfea268c3c709a1)))) (q (q (q (w 0x29a3a6c3d5086e 0x29e15180d300ba 0xb2c21d85d50bd5 0x11240be811e8ebb) (w 0x1c441fa877c8eeb 0x283a3bcc43d08f2 0x15241c747858baa 0x68e0d186d4871f)) (q (w 0xcc0e7810f124d 0xcd419e838b069e 0x1fa427584ef1182 0x16741ea83d907ae) (w 0xe62087c2510b4e 0x139c1ff47898bc6 0x1b1416144e7951e 0x98c2d6800d08c2))) (q (q (w 0x16543a981b100ca 0x110c3ce87190826 0x14ac2da8277086e 0x3644883d70f2a) (w 0x6362d6818d06a5 0xd3c0c685330f4d 0x138426f800d086e 0x178c1ff8891067a)) (q (w 0x159c2b4885907ae 0x249c1148598801b 0x165454181b111aa 0x1e743d3853308f6) (w 0x63638c87950a56 0x16b40c6896d0f4d 0x36413386b7099a 0x178c16280d30196)))))))))) (q (q (q (q (q (w 0x139c00683e30d4a 0x159c2b4885907ae 0x15a442c86e70bca 0x4da006c7890ace) (w 0x65c2b282090ee2 0x20fc455850f033e 0xfbc347868b0c6e 0xfa209bc31f085e)) (q (w 0xf9a0c6c3cf08d6 0x20dc292831f061a 0x215a104c5650aba 0x3a42fd4263886e) (w 0xb943e940e99082 0x1df2161c3030612 0xb0c3ad830102fe 0x25543a882a10587))) (q (q (w 0x5f4181430d8e9e 0x2121e7c2cb0546 0xc2447f81590442 0xfd440243e78606) (w 0x133633585fa88c3 0x216c42784c703a9 0x6e42dc88450d5a 0x15dc0e6805889bf)) (q (w 0x13861b184a080b3 0xa4a273c4c50a8d 0x12022a3c961089a 0x1182240c54708b6) (w 0xc5a230c5dd08f6 0xc5e00980090022 0xe22239c4730901 0x14242a484c90a82)))) (q (q (q (w 0xf54013454185e6 0x59a013c43f02fa 0x6ba0b3c2b30c76 0x9ba0d7c5330ba6) (w 0xffa159c26d151e 0x1b52052c0b1014a 0xf64300834f0b92 0x101c411454787aa)) (q (w 0x159632781b48abb 0xce60d684ff0671 0x15de238845b0d7d 0x1d0a2dcc4f503d9) (w 0xcc22e4c1cd0a06 0x1e142bb43318352 0x14ac2ec45e592be 0x6cc34884b08bb3))) (q (q (w 0x172c4f180c30d8a 0x1c9c490848d0d12 0x1c7c29987790be6 0x66c11c872d130a) (w 0x16d428f86db0e36 0xb0a0d9c8a90e2e 0x1c640d98715037e 0x15dc39287130a92)) (q (w 0x594395855708d2 0x17942f485eb096a 0x1c620b2c5e30e62 0x1a220b2c1650596) (w 0x9544e541b388d2 0x12c60b2872e8587 0x15de01c80191329 0x19ec3fc860d102d))))) (q (q (q (q (w 0x8e42bb857f0d9a 0x92c14080e51006 0x1eec0dc851b0b6a 0xd1426385930e0a) (w 0x10b430688028bcb 0x19ec2e587f9102e 0xd142f288450d8a 0x200a2f2c51b0b6a)) (q (w 0x197c388828101ca 0x205c2f186b105a2 0x164c2f284f9131e 0x17960dc851b0b6a) (w 0x1b142da842d0b95 0xb2c10c463b8d5a 0x18ec40184370dbe 0x1b1433d87f90876))) (q (q (w 0x1e842f286f50d5a 0x261428d85b5102a 0x16d44f042198962 0x6e41a045e58a36) (w 0x1f3430687d68683 0x1994404466b807e 0x208c20e86a30b56 0x19ac19a86e7080e)) (q (w 0x13321a0c43b0682 0x15dc1a480e3046a 0x13e442784c70076 0x1ab4125830f0dea) (w 0x6e402685b5108a 0x5c26f403b8a36 0xcc11a81910f52 0xd5401c84ad097a)))) (w 0x1ab401d830f0dea 0x16d41a085cb0d8a 0x1794026821903b6 0x13628d84b10372))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776133339972999802994985281808532812906500),(1,2080937),(4,128657491853445),(5,140200686084250),(6,9335083942722575769655),(7,8412706206641659936915),(8,128657491853459),(9,128657491853475),(10,122060287901856),(12,10920940892388331929605),(14,7221379650771432484256134839115782),(15,53839737680053527868128533549515350041),(16,31435797993676145474871301),(17,8449626716386238996644),(18,7010605022307299934310),(19,8412683688642851905689),(20,4340913555048982131126227610738821),(21,125358554259597),(22,100616656592982),(23,8560320698771720806533),(24,108312969625746),(25,128106527785063),(26,35667370430758766072111111),(27,12618104422856315822087),(28,89464311009550906924777497),(29,8377368060060657286243595598503961),(30,7969952816526265753753),(31,13423403111),(32,128108407095399),(33,128108406833255),(36,9335178526562430001284),(37,15384967403577018654725),(38,626443603118295390369599643689),(41,9740205143287027277828),(43,70126146975193350909665413),(44,609135717711106425202534449254),(49,756693258285949060),(50,574464631308560197744541761668),(51,900812294115631236),(52,900812294652502148),(56,267425576998862690459324809241),(59,3300651857814417951957991792644616414795284486),(60,226506308247625),(61,16980287681),(62,3791262811320206446174112008655151160988057604),(66,11678236816),(68,732896170405942860942269513745),(70,126940162754778232313184264),(71,1603336998385950761),(76,122060556402833),(78,62870636657588969543925896),(80,130869245464505973024653331),(82,990909029164474515),(83,65289853477495015354867857),(85,117658147291287),(89,117108324352147),(94,4203851097823055883895702097838971839959859206),(104,69219342060636069860417682),(106,64986884076261718724255888),(116,14456693229382109350876470473903882244),(117,8449581680388824400020),(119,9076798002144061104275),(120,824254399589310608),(123,999917878961954963),(124,7932955736791659724959),(125,819742003801809042),(126,963857191877664914),(127,963870386419859607),(128,963870386419851410),(135,8707894644217726034088),(136,100066363891861),(138,16980598869),(144,2150123604822501389363800002658310),(146,6896281737245131670415812564598804),(147,7010591510958326489190),(151,125908377215078),(154,386576056282922745696479318973018689110022),(155,1182079708640664092088310837841272191609634822),(156,125355601207443),(157,905319193217540233),(159,1333122667057979397),(160,544758907138968248728580948104),(163,10330573032681254363144),(164,1107991623957405862),(167,7084410014100092207265),(168,8006846303024820142244),(169,100616656568422),(171,532374972204375226847826526361),(173,990910676016029847),(174,11585001168741595570202),(176,267898183850559455327238934565401592238895234302394372),(178,16979787800),(179,1697249090063267135494),(180,4381532852987964011080773908316308),(181,106114550341785),(182,11678261401),(183,12953329823),(184,10805813401),(185,103367511432038939215175702),(186,534854781291855219797137703048),(187,12953329821),(189,3813890246368334787164572014708374904375009365),(190,12953329817),(191,12953329809),(193,140202968072382),(195,1860043274912604195),(196,783718705347731559),(197,100067035119783),(198,12544195846072802246685),(202,13134568226422339739683),(208,138549807849618),(209,1031441426146468003),(211,4381530368342878068671140659871889),(213,1031448572972048517),(215,9408979014205771759718),(217,995352698092691476),(218,162734499242022),(219,125909316288644),(221,6287906010875685696251216376569860),(222,4353927053985891147849),(223,12415467544),(224,10847144912193109418018),(227,92919941062758),(229,96218610196582),(230,100616656707686),(231,100616522457190),(232,100617059360870),(233,846777896022515845),(234,163424709612943488351884935172),(235,819750800968704103),(236,819750800901554279),(242,128655344148651),(245,84628054247696038992486420),(248,69218419556781605782847624),(250,70124745022639900491784337),(255,106115154346132),(257,824250001542766694),(259,9076626847212990832787),(260,8458034706180082322228382366146566),(261,129664636426233060046438408),(266,8449631219985866236036),(267,10920972448372451778596),(268,8412399905234968043561),(274,139101174309027),(276,16040419431),(286,7464832938897479922142870482845742),(288,7674714822310257369228),(292,1031430430157922473),(293,11437512780695071825939),(294,69218936178212807294337126),(300,9076622335366153789543),(301,1126017018992451753),(303,9408947467566427103388),(304,1328622920084013102),(305,1108007568553976006),(308,1463728159052103746),(316,886400735277397584968231051287),(317,1396149973036613654),(321,14362927207),(322,3456909541808766084312813264041275620852162610),(323,7785381783651287769232),(325,8449433037409784758374),(329,1053962173263609884),(341,9076770962400194248852),(342,15369789542),(343,120960709206169),(345,959372286364156082),(346,5071189253408354293524805956468892),(350,1004359347591594057),(352,1736788),(353,125906699182228),(355,55617118570335098304102545),(362,14610105065593773359110),(366,7416460415725764796569),(367,9335160512713541959782),(373,77078245480477031673372816),(377,15772442726),(380,139105000063181),(389,89070240825411),(390,106114214756380),(392,59485062437015105915108400262820184068),(393,30529029805961730265759748),(394,108312768168068),(395,128657491853511),(396,116009349562500),(397,2393596711475411548228010010525718),(401,999920627808313504),(404,11953868503918762827780),(405,11953940561512800755716),(406,11953940565911115702276),(407,9335106463470901149897),(408,8560320698774472695977),(411,8117540287063193305236),(412,1031448572971753574),(415,954875284611965060),(417,262470491963644306756775067654),(420,179226167279687),(421,4203851097823481878875399682963338270123171846),(422,118210990497894),(423,14362935495),(424,9076870068534930620518),(425,9076843043636752203878),(429,68916889258322026468835528),(431,4353791929502516191257),(434,25234210844),(441,2743274807749414663736141952542630974346920072),(442,8560262140434176327816),(444,170981977817176),(445,7859182271293690134676),(446,70126147114818684193022054),(447,125905424031891),(448,269901457261869360499969277956),(449,117111747002517),(452,9076870068534930358374),(453,129203489095812),(455,8744815164407397269606),(458,881503981245039526145455161380),(459,1062975419295498403),(460,139105000063189),(463,564565947767651419570452988041),(465,1062975417483559014),(468,6789194545579406163977),(469,8449478081654409207910),(470,1126035161941205139),(471,140203706032287),(472,968384432145981542),(473,7121289990347640987785),(474,8449599696438547783828),(475,13134568224772870971428),(476,959377232891216025),(480,1765455589251022864),(481,14027432137),(482,14027432081),(483,14027399313),(484,114912656949392),(487,139101174481049),(494,35667148997762394196836372),(496,981902380739747986),(498,31435797948646748888268820),(499,628931877564583127919201878167),(502,7221379650771543236786418746949652),(506,999917878022512785),(515,14564368585),(519,67405547480326508163293320),(520,16980090938),(521,3800421132487614603289),(523,999917878962077846),(525,125906363555973),(526,1031445275377049801),(531,31133566489239492302675988),(539,14564384981),(541,16980353237),(542,14564384969),(543,14564384921),(544,1062977070777532518),(545,14564368537),(546,14967087321),(548,14564270233),(550,16980353181),(552,118209782161556),(553,1022641234502095135462077472788),(555,9076793500193768792262),(556,14832803997),(557,16980353229),(558,1108009768114151602),(559,7969898772232433442952),(560,9408947483511224869057),(561,619044376919524678538777739442),(562,11879645343),(563,869299194036617390),(566,7646760605861822893744479353348169),(567,14832853205),(568,16980353243),(569,128657692794908),(570,14832804045),(572,17114587351),(573,17114587355),(574,17114587295),(575,972895730972237983),(576,128657693294620),(577,14967087313),(578,14967087265),(580,12544200351321898524692),(581,9298154428528259072029),(583,8032096675049588280127517135863814),(584,74357719574409956944035942),(585,14966988961),(586,14832771233),(587,14967054545),(588,14967054497),(589,140203706245335),(590,120960776274080),(591,139101174423700),(592,122060556402896),(593,122060556402848),(594,122060556337312),(595,999920078052524192),(596,139103052660764),(597,139102516748476),(598,89464311009554755215458329),(599,206715098947657),(600,1245208),(601,990906280721260697),(602,139104999874748),(603,1148555360443678935),(604,64987179264703143416766617),(605,25943705973490087903211313282604797894282937761798),(612,9076870065234516426854),(615,131407344418919),(616,9408965495710241333435),(617,1067478471247413351),(621,124826092412243085021896723),(624,8191345279405808738501),(627,230904623325243),(632,131407344443495),(633,7416419872882147139732),(634,886420382720331309042683936869),(637,131407277252710),(638,128106460668006),(639,128108474212454),(640,16577388646),(641,128106594902118),(642,128108473950310),(643,990909029164671124),(644,16577650790),(647,13134568225872584286281),(648,486445391383560233),(651,195719982784553),(654,139101174423716),(656,13134568224771998818340),(660,10920927395333814951944),(663,10920801280799883427865),(665,17114783846),(666,140203773485158),(667,140203772993638),(669,1107991623957405735),(670,1031442525658071142),(671,1031441426146426982),(672,71637525808820345906708582),(674,9224480051020600803506),(675,4990039803419388945244282319568998),(684,109962437926952),(685,4353918045686252249124),(686,1031445275242807497),(687,973128469113632278444939690020),(690,238051045744678),(696,954875284611965077),(697,13208337187768711438383),(698,139102516355219),(701,1071984266945257574),(702,1062975419631042662),(703,3481897),(704,999917878022185105),(705,292186494068963530994658910278),(710,1148557007898935456),(714,31435871731112846156939289),(715,3088681),(716,140203706269886),(732,487314925386803696189880390172477259317349),(734,7121267469050499432550),(737,8781695138458540515430),(738,1148555356886392934),(740,60755311661705892692369510),(743,124825649622825824359620630),(748,206716105564233),(752,8744815141316982169778),(753,2072827),(754,1337625720083898409),(758,31133492715769044853112836),(764,7121298999747529728151),(765,1783450743219552262),(766,14351864145614343290884),(767,14499438098204019703812),(768,117112149655684),(769,968375087236694163),(770,819752450168995943),(771,1053962173800874068),(772,15089733908562725355524),(773,1769972933713297474),(774,140202162692294),(775,16980345019),(776,74357719574409954863661158),(777,3791507817615253964057754444230164371015368720),(778,3547417),(779,1531272257522393108),(781,1139541013222342803),(782,77072821421571695779962905),(783,51509978324425546537373823031492870148),(784,163424709428498568361369796612),(785,140203504681062),(786,3481959),(787,3481969),(788,3514697),(789,7859258841836089974932),(790,2393542227302386202213211216969736),(791,3991974965117418985082538755479856008296185860),(793,16040419495),(794,9261121310098747441318),(795,3547421),(796,12544182333624451440660),(797,1616849446669574169),(798,2924887),(799,3547437),(800,262470491963644302907209203716),(801,75566313294082264026914918),(803,106115154387097),(804,122060287877280),(805,7969952814327645110420),(807,3547433),(808,589386341256043426941300582544118324035588),(809,1139539363417981012),(810,5172640922157994915969512131625138),(811,8449581680389965447316),(813,16980476091),(815,3547447),(816,3383611),(817,8449563652246419480660),(820,89070240825351),(823,3252549),(826,140204712886465),(827,31240913380765589101129951235070679341565734862852),(828,9408897949412814897330),(829,1693418338057363481),(830,900808995714924616),(831,8449514106052442095769),(832,11474343214599618478088),(833,7416419872882147139734),(834,1396170314471628838),(836,468424944620576788),(838,3514709),(840,3383639),(843,756693807639068712),(845,7859182271293690118280),(846,113945612425733335698423846),(847,1148547110549250150),(849,1112510068736827588),(850,16979828820),(851,32644797613767974040444964),(854,3383655),(855,9076870066881837711462),(857,1053962173935091798),(859,105563989098628),(860,1126024165750923366),(862,819744202422255670),(864,138549337956380),(865,138549337931908),(868,3449209),(869,139654957146305),(873,828762947690086502),(875,12617996332616766644249),(876,609136625364764877852272533606),(878,1031441425005576345),(879,120960709206212),(880,3726634162791054082068),(882,1031432078150107238),(883,125908779966665),(884,1031433178601300070),(886,7969952812676766965910),(887,1067470223769706644),(888,619044377030187124733630783666),(889,8191327264458147430550),(890,13208364209366475661353),(891,8375623543116809781350),(892,117661167190105),(893,4058747620859696308265),(894,139651399745625),(895,131407545745511),(896,484580037182980158207806243416839551098886),(897,1032474637598514425730978979908),(899,68916667789280908279644263),(900,963886874463207449),(902,8449559148646389416082),(903,76170960743384612085203046),(904,140204511518910),(910,6003850765341599181564842969604119),(912,16980590749),(913,118210252169369),(916,12953436321),(918,4353918045686252249129),(925,8154447287659701805158),(926,1130524467246309524),(928,9076761955202013356184),(930,881488873583373399122024112164),(932,6004246906456364983595830488530960),(934,120960709206164),(939,117659959255191),(942,139103993241793),(944,106115624304809),(946,131403519107230),(950,74356059205296692592320662),(952,2150123604822501335320604474130436),(953,74355948493304303560368272),(954,7416460413524660879496),(955,14362787959),(956,1148555358363001025),(958,140200686117008),(962,139103993372860),(963,12819243169),(964,16980476117),(972,9224480020230516654212),(980,70126147164364328548991108),(981,626473222096014846764411068436),(982,10920940896236622602248),(984,8117540287063797284996),(988,1053962173263855674),(993,138550478782596),(997,116561655046169),(1001,106114751733918),(1005,9224480039473044013205),(1007,534855083523274103454310801556),(1009,959382731456061588),(1011,990910679573217442),(1012,125908242702482),(1013,9224389968582357172326),(1015,8376927351593282970459234346778646),(1017,138552827371623),(1021,267426182052135883570458206230),(1033,9335110973116701286563),(1039,869295345141883030),(1042,886458763938104537795170590761),(1043,13909259411126936551492),(1046,841834894010688850359902347284),(1047,139105000063169),(1049,864796144299327633),(1051,3416405),(1053,84628054247692739853574152),(1054,94905178124557991190700058),(1055,3481957),(1056,14647012050793696116740),(1058,3383607),(1059,16040419490),(1060,3088695),(1062,1053962173263970376),(1063,886458763938104537794700689430),(1064,10330901836139807842326),(1065,15237560108916392214578),(1068,128657491853504),(1070,9224389968582155886770),(1071,9076798002144061595798),(1074,103367511405016791560798230),(1076,140204713017532),(1077,609131183648982553635815882898),(1081,1031448573240443021),(1082,8560320698775009304709),(1084,1031434826929193113),(1085,12416393256),(1086,990910679573102745),(1089,228706338275416),(1090,106115489800339),(1091,103366442295443),(1092,9408839395470833500310),(1094,1531271707766587412),(1097,125906699354275),(1098,138550947848221),(1099,12544200349672429264915),(1101,3416421),(1102,9224480048271284650147),(1103,3023189),(1105,1148557008570065101),(1111,972894630654935187),(1113,11437841569857289994281),(1116,139104999809221),(1118,71335183677961896250147016),(1119,9076667381809868628118),(1120,1053968221517553861),(1125,90673421238055629412868113),(1127,125906363687060),(1129,9076798002144061079635),(1130,860289793879400594),(1131,846786653429897556466059370515),(1134,959382182840967301),(1135,139104999932097),(1139,8449599696438547857613),(1141,6789226065828122878088),(1142,869299193029795985),(1144,11437445230550093021225),(1147,7932928714643804045465),(1148,5132068670473793295138974252548244),(1149,1031430430157848745),(1150,11437512782895236112425),(1153,9076653869361651851427),(1154,463926292661215268),(1155,344407298323782247456258678072709360033928),(1158,12544240881519320178708),(1159,7221379649562506678158901750562836),(1163,1693418337855938585),(1168,117657945448533),(1169,1693418336983523369),(1170,9076766462650938220691),(1171,8449410519962276364451),(1174,1112518865702125732),(1175,1044961022799585413),(1177,828760198978150533),(1178,1053962173263822902),(1179,963857191877664917),(1180,609131183648982553635815882901),(1182,13134568226422340206633),(1187,1053962173263708200),(1188,11437512782895235981337),(1189,1333122667058085896),(1190,76473782570679064679907506),(1191,1603340298196131881),(1193,106115490046100),(1194,16980090908),(1196,106115490046116),(1197,1540282755446382614),(1198,84628054184644544429195281),(1199,16980345020),(1200,138554170360012),(1203,10920940896237092413475),(1205,292185284589678529463749853209),(1213,1126035161941237907),(1214,1076460377775333538),(1216,3837314614587719729177),(1217,14499438109751106387972),(1218,56631627276329),(1224,65289853518031260963119251),(1225,76472380379407892016726162),(1227,7121204404911619604625),(1228,1031430430157774996),(1229,990910679572963476),(1231,1139548160719151324),(1233,1139536612759584937),(1235,2190757759251544686370865824809028),(1237,7121289990348245041297),(1238,1031427680707444869),(1240,17114816570),(1241,8634067138275356352716),(1244,103367511432038939215175750),(1245,990910679573217433),(1246,4381530368342877992108847482986632),(1247,819742003801809045),(1248,990910679573217301),(1249,8560118005452541960325),(1250,1112507869512106132),(1251,1031449121452834983),(1255,15302459497),(1256,292187098568775833106164293670),(1259,35667296643782474791059492),(1260,8449599694786998206597),(1262,3984965149813752881188),(1263,3837377677628094578708),(1265,35667148997742050480013348),(1268,1026937276964839561),(1271,70125113998062017867710609),(1272,1139539913710534820),(1274,1067478470241067140),(1278,990909029164441747),(1279,609131183648982553635815882789),(1283,70126146975196649444515973),(1284,138554506059980),(1285,999917878962077875),(1286,97867877523589),(1288,9076667381809868628134),(1290,495233748711197223085636001940),(1292,4381530368342878032642343640907921),(1294,8449581680390569533588),(1296,100616656552069),(1298,16980345025),(1300,139104999809212),(1301,125905155538984),(1303,846786653429897556466059370521),(1306,11437445230550092947478),(1307,49872543959127591890526246),(1309,100616321048724),(1310,972894629782691993),(1312,13208364209366676987945),(1316,900812295524974729),(1317,117661972979867),(1318,105563989155989),(1319,105564459016338),(1324,9224444023324234522794),(1331,138554371817693),(1334,105565734117529),(1336,101166076862611),(1340,1531274456680013844),(1341,102762421305909871135793181),(1342,13208332681419566948390),(1343,138549337989269),(1344,1333091880732508168),(1345,9408839397670125191322),(1346,963858841145106578),(1349,125357211844645),(1353,15906668763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482337,get4 s2482337 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482337 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab401d871d109d 0x6e42f286c5108a 0x1f042e5851b0962 0xee28d85b5009a) (w 0x13612286791039 0x193c14081071295 0xd1430641078cbe 0x41c35884f9103a)) (q (w 0xf5423a8961009a 0x1f543fe86e7083a 0x6e428d85b5100e 0xec21984350432) (w 0x183437e404d8962 0x41e21d841d007e 0x1a8c2d588a30ca9 0xcd4373855d1012))) (q (q (w 0x108421d81070df2 0x86402682c10bc6 0xee258803b0866 0x10b431d8379109d) (w 0x6e428d85b501ca 0x12201dc4b10076 0x1fa41fe40498666 0x13615180d30c96)) (q (w 0x41e1a3869d095d 0x8562d388dd0429 0x20c172846508cd 0x1ff44e887d48433) (w 0x179211ac4430892 0x1ff40f0830f884a 0x46408e80d3008a 0x1e94151817d0472)))) (q (q (q (w 0x6e401d8807046a 0xa02199c5b50a36 0x47c12380450d02 0x40400580c50f1a) (w 0x8d419980dd0eae 0x20740be82a30432 0x16d413b88070f4a 0xec0dc851b03b6)) (q (w 0xc3c0ee400b8472 0x15d416581910f36 0x6e428d888714e2 0x8d600582390076) (w 0x1ab427c8405109d 0x16d432285e5108a 0x47a187c1b90a36 0xf3a199c11d0146))) (q (q (w 0x1ab4412834185a2 0x2c28d8645108a 0x2202c03b0f3a 0x1b142c984c7108a) (w 0x11243e689230df6 0x6402283330842 0x1e740be840503c2 0x6e404f82350f66)) (q (w 0x8e401a803b0206 0x1a12000c51b0b6a 0x172c36288450682 0x6e428d85b50df6) (w 0x10843ce800b0076 0x11410c8101023a 0x1e74404840503c2 0x6e428d81db04ee))))) (q (q (q (q (w 0x8d600082390076 0x2d416081b30ce9 0x40408e81170886 0xec0ed82770432) (w 0x78402280010016 0x146c0dc8235061e 0x27443eb41b38472 0x16d422184490582)) (q (w 0x86601d81b90a36 0x4040ac8465060d 0x9dc0d98219023a 0x114000803b03b6) (w 0x6e411a830f03c2 0xe2a0d9c2390a36 0x133c2cf818f1266 0x60c2cc85f70452))) (q (q (w 0x20c0ac847d03ae 0x27443ca41838202 0x47422184490f36 0x6440d987a70306) (w 0xc3c0f081dd008a 0x76c2da8277046a 0x8e401d81b90a36 0x60e000800b0bc6)) (q (w 0x1a2431c846b0685 0x5d414080b501ce 0x1b1c2248845106e 0x1e542c984c50d8a) (w 0x109408386fb0b96 0x16d401a8277079a 0x5c439c87910002 0xc3c0f0804503ba)))) (q (q (q (w 0xec0c1817d0f3a 0x6ce11c851b0372 0x1e6c22180d302e9 0xc3c0f080450366) (w 0x40c1817d0f3a 0xec0dc851b04ee 0x3425a40018472 0xcac0c689548307)) (q (w 0x155c2b185e90686 0x19c43a4808b0b0a 0x39c2ff86090c32 0x211441b86270502) (w 0x131436286c70d9a 0x41c37d85cb0b26 0x259c0c1879b084a 0x76c3c88a8b036a))) (q (q (w 0x16d401a803b0206 0x7740f0800b0bc6 0x146c11c830f0032 0x401d82a30372) (w 0x2c151879c8017 0x1ac2000c03b0002 0x2e0dc8a410aca 0x2c40e86cb102d)) (q (w 0xd1418d400b8f4e 0x16fc444841501ba 0xcc45e87d08033 0x10bc0428549078e) (w 0x115c16080f30a8a 0xd1430684171416 0x1bd427c85cb097a 0x197442286250d8a)))))) (q (q (q (q (q (w 0x6e428d81db0b6a 0x5b425180150736 0x1c442df85f3045e 0x421f800b08f2) (w 0x13a43d040358076 0xfc1b483630ef2 0x106420b86ff0b4e 0x5401a8a3501ba)) (q (w 0x17cc168822f02da 0xec21f89b10e22 0x400584790b7e 0x1c4401a88b2820f) (w 0x41c12380190b46 0x10fc0dc851b0b6a 0x400584790076 0x168c1688710806b))) (q (q (w 0x11e40dc801911e2 0x1de426887828033 0x37400a8417007e 0xb441178a3502da) (w 0x91c4d887110be6 0x2904358865f0032 0x2c2df8479006a 0x421f851b0b6a)) (q (w 0xcf418a40018076 0x198c4428893009a 0xb43a9400b8546 0xc541fe40198ed6) (w 0x7bc0308040806b 0xe6c1e4403b83da 0x41e00a80418946 0xf4c05086990815)))) (q (q (q (w 0x2861278123016e 0x1a22091c5a90ded 0x8bc26741b3817e 0x2e605c883a83bb) (w 0x8cc42081470bf5 0x1eb40cc8a35046e 0x144256871d0072 0x52c16b40398372)) (q (w 0x91c27b83490dae 0x86c33386730b26 0x75411b8076828f 0x86c0a3828101c6) (w 0x6e412581990bfe 0x3941a440778326 0x1dc342827b09ee 0x6640c985ff0ce6))) (q (q (w 0x51a03bc1b90496 0x58451a82811306 0x77c0448217008e 0x4219803900ee) (w 0x193c30a86ad0d22 0x1b14422824b0da2 0x16d40dc851b0cf6 0x11e2df84b68073)) (q (w 0x226c1f585911279 0xafc2fc4077906e 0x22616c8a11117e 0xfe2071c13914e1) (w 0xc620a3c3a1074a 0xbe2d380a9005e 0x1cbc40384130fa9 0x304487414b8efe))))) (q (q (q (q (w 0x2ec1f540c1864e 0x11c442c416187a2 0x64e2f58a290f0a 0x128c3ca836d03e1) (w 0x1c640c0861d0b1a 0xb340d4812906fe 0x20c11687530f36 0x13c400081830102)) (q (w 0x15bc541876b0dfe 0x1e742ce85c10a66 0x64c38885f70b32 0x11c42f3847b071a) (w 0x4a63d287a70ba6 0x23c20c1c5b512d5 0x1c641bf875306f2 0x126c3ce84250306))) (q (q (w 0x6bc1788513045e 0x235405880af02aa 0x16d413b812905a2 0x64c1668783048e) (w 0x2be3d287a70ba6 0xf2427f836b09d9 0x8bc2c684a3099e 0xf7c2f982eb0fd2)) (q (w 0x2bc54185a70b3a 0x11c41c683850ba6 0x20cc3d3847b0f4a 0xdc2057c12904ee) (w 0x184279831d092a 0x20dc3ca83e90892 0x2d415286c708da 0x10941e686890b96)))) (q (q (q (w 0x2c623484030506 0x1d9a094c15109d9 0x8bc0b641518296 0x226c363836482ab) (w 0x1cca0ccc74b0a2e 0xa4a0ccc199061a 0x257c3c28a2908e2 0x1d3c0cc85e312aa)) (q (w 0x6be03f817a8333 0x1b14348817b0109 0x23aa0bdc6c7106e 0x66439c41d58532) (w 0x1c4c151817a8333 0x10940c183650e7e 0x1d1c3bb82470e5a 0xb44172851f0e66))) (q (q (w 0x1d2c18680470e6a 0x1e142a4869f0c46 0x171423887290902 0x17ac2ab81990ba6) (w 0x1fa20bdc5d310d2 0x14744a986b90152 0x264a0efc2ad0bc6 0xa5428e82dd0272)) (q (w 0x1cdc0bd875083df 0x97a0bdc9550e72 0x5ec162873905b6 0x1d3c3a881990a66) (w 0x29e04080a682f7 0x7fc1fe83d90fd1 0x34c457804c8333 0x2272026c335088e))))))) (q (q (q (q (q (q (w 0x10dc07b41f184aa 0x1d44254867481ef 0x5ee3a7873902f6 0xa8c22483e70231) (w 0x6cc05a816502fa 0x9f210cc2770d12 0x10cc42281650682 0x6c40da89e30c8a)) (q (w 0x1f5c10c88090a82 0x1e9c3ae87ff0e5a 0x5ec15a878f048e 0x155c2f58469070e) (w 0x16d411c819b0a46 0x205c0018769130a 0x11342f185e90f0a 0x70210cc5e30bd6))) (q (q (w 0x85c4a7819504c2 0x1b1c327889b036a 0x6d62b0819b0da2 0x1c820bbc17702f5) (w 0x70640e86a5022a 0xc40e82cb03dd 0x7061f181c10f4e 0x28a423882190ad5)) (q (w 0x45416585eb0bd2 0x1e9c0e08781103a 0x7be16584aa8383 0x20740e087ff0f4e) (w 0x85e44d808e8383 0x1ffc40e807b0f4d 0xfa42c4872c8433 0x155c26e86a90d1a)))) (q (q (q (w 0x149c2f585e908d2 0x10bc18f87a70596 0x86408a81c10fae 0x1da440b819b103a) (w 0x20743d386cb0006 0x46402d80f08007 0x5ea078c16d023e 0x21d42a3411588b2)) (q (w 0x73415685010c86 0x18aa0e0c6e90a0a 0xcd406880c707b2 0x16c1998a1881a3) (w 0x86e1d981188433 0x69a0b8c17102f5 0x28ac13842298666 0x826104801c8467))) (q (q (w 0x8d63a982cb0ecd 0xdbc1bb804913d1 0x8de09882ce8093 0x1fba125c1971081) (w 0x35c0bd424f868e 0x97e098847281af 0x986238845b0d65 0x1bac20881370f41)) (q (w 0x216209bc2b90f22 0x275a13dc47108b6 0x2132149c50d0b62 0x48215ac607085e) (w 0x486154883d03f2 0x114a154c43b0ca5 0x66c48242cd817e 0x5b421f87de859f))))) (q (q (q (q (w 0xb660cf838085af 0x10bc41b889b0411 0x4443a680fe8413 0x71c0c74111829a) (w 0x7ec0fe8640829b 0x2ec099821103fb 0x223453d83e90186 0x1aac354863f0d1a)) (q (w 0xf3418f842f09ba 0x734280886a8187 0x841e9824a8267 0x1c22010c85309b2) (w 0xafc18142118866 0x19d4403424b8546 0x10ec40342eb885a 0x846216821105d6))) (q (q (w 0x12841e189b30c0d 0xc5c23a82c085d7 0x168c2ed841505d6 0x10cc210877908c2) (w 0xc3610884790b7e 0xc3e2ed8535008d 0x1df439485370b31 0x213218dc0990946)) (q (w 0xc3c18d846f08ea 0xc343e5860d007e 0x10d4210821108f2 0x2641e484a08423) (w 0xc3e23a88e6861b 0xa06ac29b01a9 0x5ea108c7950422 0x175c35c425f84be)))) (q (q (q (w 0x11dc0bd431b87ae 0x110c15180ea8657 0x62c2aa40eb81a6 0xd0e15f85e08683) (w 0x402071c2a301c5 0xddc08e8333069a 0x17603f83c700ba 0xf5c221846f07f5)) (q (w 0xc2408082c6823b 0xa8c442817d0efa 0x1a2439580b5079e 0x11c1d788030366) (w 0x11a42b585490006 0x9dc2f585e91452 0x178c25a87f90a5a 0xb1e51287a0808f))) (q (q (w 0xb1c226804702f5 0x9d2023c7a10596 0x169431a42c78596 0xd2623c80028667) (w 0x237a1b1c3a10ad9 0x17e414743658bae 0xda614a82510292 0xd3a1b5c47b0005)) (q (w 0xdb601686e90806 0x26ea068c21501a1 0x21ec13842158b3a 0x110c43e436f8b3e) (w 0xde62b38a5886ef 0xe06156812f0921 0xcc21c2c3830ddd 0x10d410843318a72)))))) (q (q (q (q (q (w 0xe2e2e389248423 0x288212dc5a304b5 0xafc12443a581b2 0xd9623883648493) (w 0x1ec21bcc5d506f1 0xa6c1d543af8c02 0xece22485808757 0xce21e8c1a90cfd)) (q (w 0xa540444339855a 0xf4e1ec89908113 0x9e21efc4230ff5 0xf6400742798b16) (w 0xdf627f837c801f 0xb721f3c5ab0e19 0xb2c0ef42dd853a 0x3c614f80f083bf))) (q (q (w 0xa21fcc73d11f1 0x25c0d340298c8e 0x69e2da872c812f 0x6f2202c2a70971) (w 0x16dc3f741bd8b6e 0x1661b680588817 0x93a050c0e10141 0x178c0c940e18b6e)) (q (w 0x60e21681828327 0x1eaa127c42f1059 0x16ec1a54413885e 0x49630b81248697) (w 0x19da20ec5910c5d 0xbd41424037806e 0x48615d8120850b 0xa15dc43910bd)))) (q (q (q (w 0x170400144398bbe 0x11862df800288b3 0xa233c5db0005 0x14cc001446d8bba) (w 0xb9e173800288e7 0xa23bc5ef0005 0xb8400144798be2 0xb6e16d800285c3)) (q (w 0xa23dc5370005 0xbb400142ef85de 0xb8e171800285db 0xa172c2e50005) (w 0x15e400142e985d2 0x124629a80028903 0xa23ec47d0005 0x17d400144958b32))) (q (q (w 0x12a62fb80028937 0x5ea001c5f30005 0x3340bd4487890e 0x326064817a819b) (w 0x5ea164c2c902f5 0x4f40bd444d889a 0x4b6098812c827b 0x1ca095c1310255)) (q (w 0x4c406d40738262 0x4c6098818081b7 0xd720bdc56107bd 0xd1c213817b020a) (w 0x18a418f85150862 0x4162b0850f0d52 0x12a20bdc32b10b1 0xa0c0c00303ba))))) (q (q (q (q (w 0xd241a741dd8902 0xbcc24880030992 0x16b452582b08657 0x5ee243817a86bb) (w 0x51e1ea814706b5 0x6021adc2e70935 0xaec37943df86d6 0xf5421b84610692)) (q (w 0x109e03b86c68577 0x10c622c82e10951 0x402243c2ad0d71 0x12ae08f8117087e) (w 0xf601e848b0199 0x12b617282e30109 0x12de0bb82c90611 0x12e63b380010efd))) (q (q (w 0x4c00883190069 0x11bc22180d30012 0x20540d387d4806b 0x11cc24d41a78ece) (w 0x1f2c217871e898b 0x1b1c41b824e898f 0x20543ea85cb017e 0x94442e44cd8e5e)) (q (w 0x1366123818289a3 0xd0a26fc1b3100d 0xd6a1a1c25305b6 0x1184131435b88b2) (w 0x118400142638692 0x209c2e544f78692 0x269a27cc5b3079a 0x1b1c2e585870b12)))) (q (q (q (w 0x1494217831f0e06 0x14363ea88150ffa 0x56442c82e101f5 0x105420f843f092a) (w 0x4418b834908c2 0x1164176849a81f7 0x10bc1048882882b 0xfdc2b8450f8a4a)) (q (w 0x1842ba817487ef 0x145e20382a501a6 0x15b228ec437028d 0xa840f98367071e) (w 0xcc427684410f4a 0x14b43b382ad0352 0x2054285852b0faa 0x16b20f9c5130a3e))) (q (q (w 0x15b4017854d08e6 0x1b0c150825704e2 0xcc419c84410f4a 0x2054156850b0352) (w 0x71c29587d50a3e 0x144c296876703e6 0x11240ad8682805f 0x15b4164838d0916)) (q (w 0x76419884eb1126 0x87c3e9816b138e 0x14e41e881a910f2 0x34632382a701a2) (w 0x1c4e1860500ad 0xb84391880680af 0x73c361416b8b66 0x6c406e80ed01c2)))))))) (q (q (q (q (q (q (q (w 0x1c8c0a4876d100e 0x76622c825105c2 0x7620f9c02f0b95 0x23c40a802f0836) (w 0x7cc36286c71136 0x23e323876702d6 0x90a0b5c2e1060d 0x76624d830708f6)) (q (w 0x20542bf86cd122d 0xcc60c881ad0a5e 0x14448b85970a51 0x39405e878c86cf) (w 0xd8440382bf077e 0xe1419683d507ce 0xab438784ef0722 0x2dc2fe81b90cda))) (q (q (w 0x1944314896703c2 0x1c2c36886cf0c9e 0x14401783e30f82 0x1c0028367102a) (w 0x16d419880d9002e 0x16d421089230472 0x9cc27286d8800f 0x95c0528473055a)) (q (w 0x1d34361834f02a2 0x45406b82c3027a 0x1932052c2c902ee 0x139429786d90416) (w 0x14421a81db0322 0x2de156831d0a62 0x119c1a884f7069d 0x11cc220856d0922)))) (q (q (q (w 0xd0426440bd855a 0x4f6239849108ce 0x126a0a8c5490ad5 0x167c1008847044e) (w 0x78612a82530b4a 0x1f0a100c3490951 0xb43bf420b84ae 0x93a113c5b30b6a)) (q (w 0xe6c01e424f8ac2 0xfc251801508ae 0x1ea428284610692 0x20dc1278815036e) (w 0x2d401785cb0d8e 0x3140d080cf0416 0x10fc11387a502fa 0x34c3fe87d5085e))) (q (q (w 0xe9c20784a6807b 0xf1c12080730056 0x1f4c01d81c3010a 0x1a0c1d880f301a2) (w 0x10fc0be82a500c2 0x33c36180cd007a 0x1e9406281a101a6 0x1a0c0ad81008057)) (q (w 0xf60be86470892 0x139c1a388d70c81 0x6dc3c687a90a0a 0x243419088150492) (w 0x1a4441b803d0faa 0x11ac36286c70d92 0x172c1ee84690726 0x201c21283cd0d12))))) (q (q (q (q (w 0x1f04385802f0056 0x34c3fe80cd016a 0xa9406786c3030a 0x191c3bf80c50342) (w 0x82a015c2270f4a 0x126a01ec5a9125e 0x12a2068c2e108b2 0x74409d40f388ce)) (q (w 0x4ee14c820703aa 0xa320adc6330519 0xb9c147418585da 0x5fc4d541a188b2) (w 0xb8422c83688387 0x119c11684ce83ab 0x21241404207892a 0x16d421680e50b96))) (q (q (w 0x29e22380a6844f 0x5f4224821b0ee9 0x93e0498a488437 0x20543d082cb03a9) (w 0xcb622688de8587 0xb0c3bd80471029 0x1d840e184ac808f 0xa84198c2cb0587)) (q (w 0x1d8c3d088150683 0xdac2184047808e 0xda625684a886c3 0xe3e2a585490b85) (w 0xe4e2b780010921 0x169423384f1024d 0x3d607a82ba824f 0x921cdc47b02d9)))) (q (q (q (w 0xd2407e402585ce 0xa34199825d0862 0x5bc39481c9103e 0xb8414d864708b2) (w 0xd6e21c835a84bb 0xcae23984670655 0x11341d8c9550bd5 0x1e94207c5e307cf)) (q (w 0xa4c0ca8036886b 0x1052220c5b30a4e 0x55425444158902 0x178c1a484f70946) (w 0x119c1c984f682ab 0x98c3b58475062e 0x34c08e80f5055e 0xfac06e88d281eb))) (q (q (w 0x1b1c30a88370212 0x26409842af8da2 0x22c11e40998946 0x186435a805300ea) (w 0x11ac05d848880eb 0x6c03a855f0bfe 0x78c4a784dd032a 0x193c41b889b0c4e)) (q (w 0x144436886c70d9a 0x16cc21285cb0ab6 0x6e2b0819b0a4e 0x1dac14c82ef02ad) (w 0x5b416786a70f2a 0x12a413d822f0922 0xd2421f84f702aa 0x40c00d879d08c2)))))) (q (q (q (q (q (w 0x66c2f187910dd6 0x161203ac5610472 0x6d44ae855f0782 0xd2c30a889b0c4e) (w 0x11ac36886c70d9a 0x1c42d986890cf6 0xc942b089dd0a22 0x66c29380bf07ca)) (q (w 0x56404c408b8866 0x12a4248841704f6 0xd2427b834d087a 0x1e54239808b0f3a) (w 0x59421980710a22 0x178c3c886eb00ea 0x1d62b082390336 0x182c2ff85d109b5))) (q (q (w 0x14c3b8861902ba 0x1b403781fb0852 0x8340f185cb05a2 0x1b1c24d88cb0426) (w 0x1524330863f0c9e 0x1a84355889b0a86 0x16cc1e584dd07f2 0x8541fd831d1172)) (q (w 0x34c1bb879d1336 0x1bac08180f50886 0x8e40cd85270f22 0xae421d83990ac2) (w 0x1d43cd84b50822 0x19bc24740538bc6 0x7e42c88329006e 0x253c26e8395032a)))) (q (q (q (w 0x232c106813f127a 0x1a4431f864f1136 0x172c36286d10d8e 0x1c1c2d9842d06ce) (w 0x149c3c886eb0f3a 0xde02385610336 0x10dc36f84e1028d 0x59401b834904c6)) (q (w 0x12d415c841100a6 0x1d43cd83990876 0x10d43d285e30472 0x56c15b4037808e) (w 0x116421c835b05ce 0x11ec177808480a7 0x116400184a90766 0x1be1e1856a80db))) (q (q (w 0x3f201ac4750069 0xdc3a9407593fa 0x33443d84f2806f 0x9d2045c1db02e2) (w 0x6204cc0cd10f6 0x61200cc5b30b6a 0x77416b40bb8392 0x16940ba80350692)) (q (w 0x1f8c138839f07f6 0x34c5388a3d06de 0x7207ac1db0886 0x176436388371136) (w 0xbc40ac8682803b 0x13dc254822f029e 0x241a07ec4610692 0x374341811b0926))))) (q (q (q (q (w 0x12344dc8409068a 0x46e1e680610892 0x11cc098c4910005 0x76c00c827b0162) (w 0xea058c51f0bc6 0x88411582930322 0x1524001849508e6 0x12840b6839d0ad6)) (q (w 0x46c05884a30bce 0x10942e586c50d22 0x29b416280fd0f3a 0x743ca8449054a) (w 0x178c2b0851f081e 0x11c3c886eb0f4a 0x1e6c01b81db0032 0xc4cf81808077))) (q (q (w 0x1a4408d806d0162 0x742e587950d8a 0x178c20785610a3e 0xa7c01684250f4a) (w 0x1e44375803b08b2 0xdc0ed8019008e 0xd1c2c140198f36 0xa9401b403b885e)) (q (w 0xdc52780f480db 0x3bc03680b18032 0x110c3ce84610692 0xf4c05840f58032) (w 0x642218037054a 0xba424084948163 0x8dc0b68035090a 0x145c1dc8a6d0282)))) (q (q (q (w 0x22c030844301a6 0x2c407a840300da 0x12a2036c019006e 0xe7c4cd811f090a) (w 0xbb41998773050e 0x34c07880810392 0x110c0368459053e 0xf9a00cc0370032)) (q (w 0x1e942f18413017e 0x58c2b9861280db 0xabc2a184910626 0x11a413d88970912) (w 0x20dc36286ad0dd6 0x1b4430a81eb0d8e 0x10cc2da851f0cf6 0x22e1a48461017e))) (q (q (w 0x22c307814f0945 0x10f427b84a9045e 0x178c3b584610692 0x179c03784a48117) (w 0x494234815f0a86 0x1b5c3448109091a 0x22c3ce80e5079a 0x1a442f1806d0f2a)) (q (w 0x1b4430a81eb0d8a 0x226c1f68327064a 0x1b1c41b85610866 0x147c3b585b50cf6) (w 0x11c00c8719017e 0x1b63cd87a5086a 0x4543d285e30761 0x58c046406f80da))))))) (q (q (q (q (q (q (w 0xd641ab806b0476 0x164401084d705aa 0x394204840d0b1e 0x11ca010c2470d22) (w 0x1254254856f0b9e 0x60c1688021091a 0x1044072889b048e 0x1e7436286c70d92)) (q (w 0x1e54108851d122e 0x6438c87910dd6 0x10ec037876b0b6a 0x1b41cc8557096a) (w 0x11c3d2851f0bc6 0x152c12a818e8043 0xcbc3f38a4f0a9e 0x3fc09683cb0166))) (q (q (w 0x16d4246847d0812 0x39421684070876 0x22e38c876b0f3a 0x1254046c54905d5) (w 0xb440d886910116 0x172c0c182270d8a 0x183c208842d048e 0x1dac2da87190f3a)) (q (w 0xe6425a843b07c6 0x22e203851f0bc6 0xd2413184e10dbd 0x2a4c01084070116) (w 0x1e942f1843b0732 0x1b400c8037008e 0x116405d402180de 0x1be17780f880db)))) (q (q (q (w 0x14e02980ab0341 0x1e5418e805f08bd 0x54c25f8105134e 0x26e404280dd068a) (w 0x123423e844512b6 0x16cc28f85610866 0xa5c128806d079a 0x2b4435408b88d2)) (q (w 0x154427a85ad0522 0x1ab404580030ade 0x9ec53c86870d22 0x9442f1845908d2) (w 0x16cc38c851f052e 0x7344ff408b8f3a 0xa5c12881050dc2 0x256c31e87448157))) (q (q (w 0x172406e80ad0322 0xa5c12881530266 0x2b44fa83728163 0x16b41f080050152) (w 0xf1c058828309a6 0x123423e808500be 0x1b422c8741008e 0x1292002c29704a2)) (q (w 0x140c0e683c703ea 0xc17786ff010a 0x2ac3ca80050952 0x1b404585e71526) (w 0x11643ce8251052e 0x15842f18719017e 0x10d43cd87a50a3e 0x11c01b80190042))))) (q (q (q (q (w 0x1e1c35685b8800b 0xf1c1f580150d0e 0xf2c527843d00be 0x4dc26883ad0f2a) (w 0x12442a8894d0b62 0x11a413d84710a86 0x2142b780bf0866 0x94427b822f05de)) (q (w 0x141a484a9052e 0x147c38c84590bc6 0x6421a879b0f4a 0x17e0108037008e) (w 0x293c048878703d9 0x7341ce8603094a 0x179c2a486ff0ad6 0xbbc042829700be))) (q (q (w 0xd2427b84a9045e 0xdc3d285e3000a 0x8da002c02108b2 0x94414b82b300a6) (w 0x10d40108019006e 0xb9c4814053800a 0xa5c15986b7046e 0xd2407b83a504a2)) (q (w 0x8422c803700a6 0x1ada029c005086a 0x96c3a08385001e 0x51a007c43b074a) (w 0xd2421b84f7011a 0x10ec1cc8a93001e 0x141f180530bc6 0x8422c8019006e)))) (q (q (q (w 0x11244de8682800b 0x29ec380400f80c2 0x20dc44d890d031a 0x66211831f079a) (w 0x12aa010c0930451 0xc0c09c8a15049e 0xa8c13a84b70436 0xde1648177019a)) (q (w 0x92a029c1250dad 0x444251405f85b6 0x1cf2045c3490576 0x34c2218467006a) (w 0x11cc25681d8806b 0x29c0138100811b 0x5f422186ed00fe 0xdac1ec812a804f))) (q (q (w 0x12a42d682b108fa 0x24615f843904a6 0x12ca053c43702d1 0x124424d40ab878e) (w 0xda056c47308ce 0x9a01bc00504ee 0xdac4b040b181c6 0x112425984a30786)) (q (w 0xd2440340b382fa 0x1c2c0d3801b0766 0x8e425880370f82 0x2ee02385610ece) (w 0x9dc05d80b10ff9 0x2c600284ad0962 0x1cec24583490645 0x6c22480b3100e)))))) (q (q (q (q (q (w 0x1f0438587fd034e 0x8e4258803702fa 0x11c4c280ad0ac2 0x6e00280b10ece) (w 0xd407180270119 0x9dc4c2801b0546 0x140be80470ece 0xb24181401b8962)) (q (w 0x256c03b8692806f 0x2d406987fd084a 0x149c24e811f08d2 0x1ff404787d48163) (w 0x2ee21084430892 0x2ec00a848d0161 0x374042809b0126 0x1c8c3b6821f100e))) (q (q (w 0x158423282510292 0x5f418384590ece 0x12c43bf82e1053a 0x6e00280470036) (w 0x26e21083f50421 0x1ff2058c43d07e9 0x67406080dd0576 0x20dc44d861f04fe)) (q (w 0x1b143638807108a 0x26c12385cb0306 0xb6c256878d010e 0x16d429387c105a2) (w 0x10dc234850c8177 0xeec00a84a5087a 0xbac10840c18b0a 0x164422040e38842)))) (q (q (q (w 0x158409f8367076e 0x1b14348819b0472 0x1b1c44d86d10c9e 0x16cc293842d0b96) (w 0x1f042468349100e 0x3c600d8767008e 0x11a412f84df0ff9 0x19242528407087a)) (q (w 0x11b43ea89610786 0x8e4254872906ce 0x12e423980ad08f6 0x16d405d84950ade) (w 0x2ee3b385270efe 0x10cc07184750ff9 0x85c3fe40e392c2 0x10f421b86bb0faa))) (q (q (w 0x158411c85270182 0x14ec4f140c1808e 0x192406088070b66 0x1584149847b0e52) (w 0x1d9c0cd85270472 0xb8424a856f08b2 0x11b423380e312c2 0x3c402380bb0862)) (q (w 0x86200dc0050036 0x101402040bb854e 0x5f4476843f08fe 0xc040b787648083) (w 0x11d404540c18606 0x173c056408b886e 0x14150801a81e3 0xb943e984b681eb))))) (q (q (q (q (w 0x5fc22180ba81ef 0x3f6230820081f3 0x3141f081230b59 0x1a4c20480dd132e) (w 0x82c2b080190076 0x11dc24b82410052 0x1c2c246836b08f2 0x1084172851f095a)) (q (w 0x3fe40387fd079a 0x71c0f38a710d85 0x16943088351141a 0x41623980030b42) (w 0x129401483a700e5 0x7da014c17f0482 0x30c0c881ed09f6 0x4142488961089e))) (q (q (w 0x1f0438585610076 0x3fc01483c5100e 0x3e43ea834f0ffa 0x12c402d800f0176) (w 0xb442da88070306 0xb6c3c6824702fe 0xb943e9851f0efe 0x12b40e180f70572)) (q (w 0x11a410487fc8053 0x128c01387d50cb2 0x10fc07783b3050a 0x1f04385804700b6) (w 0x9e0bf877f0b6a 0x1f5426682d913bd 0x2fc3e0870b008e 0xb34058872f0ffa)))) (q (q (q (w 0x37406f82bb0ffa 0x1b1c422883704fe 0x1cbc04d85cb0d8a 0xa42308349004e) (w 0x70c123851f01ee 0xb4416d84ad0f1a 0x1400d877f0b6a 0xda013c0f5008e)) (q (w 0x59c25d402982ee 0x48429082d30322 0x130c3308637107e 0x1a1c347868b0982) (w 0x129423483e9134e 0xefc1de85a50b9a 0x11cc2c284a90776 0x6418f803b0d76))) (q (q (w 0x10a422187fd079a 0x1f0438587d5020e 0x158428f81030b6a 0x6612384950ade) (w 0xeec53c889f0b09 0x128c00a80b508d2 0xee422484f30ffa 0x15bc02f878d0032)) (q (w 0x147c2b08495100e 0x1f4c0a1847d0082 0x5f447683070462 0x270200cc0290efe) (w 0x102408487fd0796 0x1b44348861502e6 0x121424c85cb0d8a 0x1f4c183851f02be))))))))) (q (q (q (q (q (q (q (q (w 0xde216848d08fa 0x11bc3ea80f112c1 0x6cc3fe840708ea 0xeec00a84a508d2) (w 0x1b1436686270b0a 0x8c428f85610b96 0x12542b7842d060e 0xee2da80e5006e)) (q (w 0x18540c883a90219 0x172c2b086d10526 0xbfc23d822d0a3e 0x125401d815f0e52) (w 0x16d421680e5006e 0x158426640378ec2 0x11c324843d139e 0x67c20e403b8ffa))) (q (q (w 0xa4c3568853032e 0x172c2b0801d0d8a 0x1ca423d851f097e 0xe4404587fd0076) (w 0x11b4233896101c6 0xd2425484950b9a 0x91c01b880708c2 0x1cbc3b082bf0f1a)) (q (w 0x3d401380290032 0x1f04385877f0b6a 0x6602380050036 0x11f424a81270861) (w 0xa6c12e816b0fa6 0x1400d801905c2 0x6e28f80468033 0x19ea00ec2a30009)))) (q (q (q (w 0x13dc3bb875f084e 0x2fc344856b0a92 0x1584234844d0866 0x20bc46f82c11452) (w 0x12d400d801d02ca 0x178c002804705ea 0x6cc13040278032 0x116c0a8882e8053)) (q (w 0x9c24d803791be 0xee00c80050bc6 0x1d54371850f0eb1 0x2614038876e8083) (w 0xc1411880410336 0x111424182c10092 0x155c234844d090a 0xb2c41788df096a))) (q (q (w 0x16bc23980430506 0x740b280470076 0x142f1802701fa 0x28a40a8401d8032) (w 0x7401b84948077 0x642f18005004e 0x9e01d85e8803b 0xa8400282950039)) (q (w 0x12142f5401d800a 0x178c18180c1092a 0x10405a8426806f 0x108422481170b96) (w 0x24c44380210202 0x1dc3af40218eee 0x2fc33d86890d8e 0x1ddc01081651242))))) (q (q (q (q (w 0x113401384f70036 0xb04184855708d2 0x12b40bf882f11be 0x12d401b82e105ca) (w 0x642f18005008e 0x11ec262401b803a 0x14165801a8043 0x6400e83310032)) (q (w 0x7842aa4005800a 0xb2404c40198b52 0x7608081168037 0x9e16881bb0959) (w 0xe2201bc4550301 0xee23982f30922 0x1e32020c2e11205 0x73c5264043857e))) (q (q (w 0xa64128845111ee 0x1264f780d4808f 0x16e06380ed06f5 0xcda038c0e701d1) (w 0x1292039c3af01b2 0x135400240778792 0x35c16489988127 0xb6c0484099800a)) (q (w 0x11140988a668123 0x2c623a83fe8137 0xe040c7847b0409 0x144ec820a8177) (w 0x3044d680a48183 0x35c04c8115025e 0x26600281030592 0x71c1f983f70fcd)))) (q (q (q (w 0x19419d82710252 0xa84276820b0a7e 0xab428288750352 0xf5c2314065800a) (w 0x296236836b08de 0x1a4010847d0139 0xe7400385a3094a 0x11d4277840107fe)) (q (w 0x2b44b088c110e6 0x9c417d82f505fa 0x40c032876704e6 0x11cc052812f0faa) (w 0x201a003c005055a 0x1fac0d882d11302 0xab4233832b015a 0x6c405d4021800a))) (q (q (w 0x22c40380e50c5a 0x32c361802112c2 0x29400380b501b2 0x144108852d0b6a) (w 0x1943b3812f0faa 0x2443c682470206 0x143bf82ad08e6 0x141c04d83fc800f)) (q (w 0x82c19e80d909de 0xab400385a50b56 0x2582003c00508e6 0x29401080cb0162) (w 0x2dc10586c30c02 0x1f5400381ad034a 0x11cc2968239025e 0xab404c80650ece)))))) (q (q (q (q (q (w 0x1e94002877f0206 0x8613285ac800f 0x6b40d2800b0c02 0x11cc01a844301d6) (w 0x1e9400282ad07c6 0xd82003c0070e5e 0x14e4002406588da 0x22e19a800480d3)) (q (w 0x12048c1a90009 0x13bc00240998996 0x27627580048137 0x12052c4e90009) (w 0x69400240b18ad2 0x2ee0d68004816f 0x12060c4e30009 0x159c00240c389da))) (q (q (w 0x35647d8004818f 0x1f206fc92d0009 0x24c00f407d8126 0x24e4d18004803f) (w 0x12071c9990009 0x224c00240e9940e 0x3c6439800481df 0x1207ac8c10009)) (q (w 0x1ea400240f793e2 0x3fe32b800481f3 0x12082ca2b0009 0x1bc40024109872e) (w 0x4464678004821b 0x1208dc7e90009 0x249c00241218dca 0x49e29e80048247)))) (q (q (q (w 0x12094c3b50009 0x13fc002412b849a 0x4be2be8004825b 0x12098c2ad0009) (w 0x1abc00241338746 0x4e62828004826f 0x120a0c3ab0009 0x204c00241478836)) (q (w 0x54e0d5800482a3 0x120aac28b0009 0x8c002415986fe 0x56e1be80048047) (w 0x120aec6e70009 0x43c002400d801a 0x57e3c28004821f 0x120b1c2df0009))) (q (q (w 0x68c002416787a2 0x5be387800482d3 0x120b8c61b0009 0x16400241738672) (w 0x5d650e800480b3 0x120bfc55d0009 0x7c4002400b8016 0x13602680048307)) (q (w 0x120c2c1990009 0x77c002418d8326 0x6560e080048327 0x120cbc2330009) (w 0x2bc00241998492 0x66e1b68004815f 0x120cec3790009 0x3ac002419f861e))))) (q (q (q (q (w 0x2f605e800481d7 0x120d1c6dd0009 0xf400241a5890e 0x69e0db8004807b) (w 0x1d2002c0570009 0x11d423281ff014e 0x258407a816b0706 0xa3c05680650e52)) (q (w 0x5240e781d10282 0x94414a850105c2 0x51c07686c280af 0x52414781cf00ae) (w 0x944280829505c2 0xa5c02c4007800e 0x1c3d240578a02 0x1662968558800f))) (q (q (w 0x1ec006c00d0ed5 0x19600385e3096a 0x178c0ca810f0349 0xc6c2a2407580ca) (w 0x1d405880c704a2 0x1c28085e30262 0x31c2a2400780ca 0x25f41a840658162)) (q (w 0xea03ac13106a6 0x4da03dc32b025a 0x31c09e40a78396 0x178c03240f58262) (w 0xd3436c812e80cb 0x43e2848131025a 0x74a097c0910265 0x3bc4428697020a)))) (q (q (q (w 0xc540904133846a 0x38c048825701d2 0x4e41508093044a 0x33c16340938596) (w 0x5ea09bc2a30176 0x11ec053413d82be 0x3a418a40a788e6 0x35407180ef04ae)) (q (w 0xe3c40341418542 0xe8405a856d111a 0x2740618273063a 0x5ee096803d0262) (w 0x65613a80bb0d85 0x33644280cd01de 0x30a0d4c31d0135 0x43c05b849106c6))) (q (q (w 0x4b4098812b0b86 0x14241ed8162821f 0x58e25680ac8257 0x502055c0b30156) (w 0xb2406640b38592 0x58c2b640cd8546 0xe8415080bd13de 0x4e409880910186)) (q (w 0x28ba05ec7a5025e 0x43c36c8807068a 0x11cc098812d02f6 0x20dc36286910866) (w 0x16d4017867b0d8e 0x4e600387fd0efe 0x94c16d80fd06b9 0x11cc00381310872))))))) (q (q (q (q (q (q (w 0x90c23d84c88283 0x12b41af8305068a 0x25243108087077e 0x2a040d881410f1a) (w 0x4e43ea80510172 0x11cc09881770592 0x211421982390f82 0x193c09f86150d8a)) (q (w 0x1ff42da867b0da2 0xbc05e87670efe 0x10c09c40b9800e 0x7ac03e87d511fa) (w 0x2e405f895d0ca2 0x193c41b8967027e 0x1b4436388450c2a 0x1c2c219867b0d8a))) (q (q (w 0x16d43fe802f0f82 0x2f43b380070472 0x29fc0ca40438efe 0x1f6151888501de) (w 0x2b418e8a670149 0x11a4256842509f2 0x43c055805d100e 0xbc098812d0892)) (q (w 0xa8c05e80070ffa 0x176021872f02fa 0x47c1c683f702dd 0x5425180950916) (w 0xd2421f81070c92 0x15400e40ab800e 0x1694105808d00fe 0x761518a7104e2)))) (q (q (q (w 0x1ec0c781e5060d 0xa0413f81b105a2 0x7f410740558262 0x15403880e700d6) (w 0x18e418e809b0aae 0x29fc1338453111a 0x201c1e6801d016a 0x1f0438581310156)) (q (w 0x1f412388950546 0x12c41b863f085e 0x211447e80cd0d8e 0x5f402f878d0d8a) (w 0x193c4b380430e5e 0x1743ea85d90da2 0x8e43bf87fd0b6a 0x1c01780bd0ece))) (q (q (w 0x37416a827e803b 0x13c04f81171082 0x9ac0f186c3008a 0x740c880b70176) (w 0x2114327804b12ce 0x176436286d10d8e 0x91c03e805d0faa 0x5f4066805f0f1a)) (q (w 0x1c2c021872f0546 0x16d43fe802f0f82 0x2f43b380070472 0xcb200ec7a50efe) (w 0x2c417c40438bc6 0x2fc328404f8bc6 0x18840a2813480ab 0x9fc13e8087016a))))) (q (q (q (q (w 0xa8c16884ad04ea 0x58402a84b1079e 0x20dc02588fd12ce 0x1b1c42286370c9e) (w 0xad42ec86c50da2 0x91409680c1109a 0x50403280750f72 0x14b411c85b508e6)) (q (w 0x251c49a86690616 0x24008801308d2 0x237c027815f062e 0x10c1b282c1105e) (w 0x1c2f182cb0126 0x183c23880648023 0x9540a6404b84a6 0x5c202ac0910262))) (q (q (w 0x1da02ec5e312f6 0xdac2548833029e 0xc540b9800908e2 0x12c102805500ba) (w 0x2c40638473014e 0x4c4048812f0242 0x15600e80110bc6 0x12e057804b0cb5)) (q (w 0x124401d818b0339 0x1dac02588588077 0xe6c001404b809e 0x178c238836b0946) (w 0x13f401d405f88e6 0x11cc02580f500f6 0x74008879b00aa 0xecc1b44011800e)))) (q (q (q (w 0x23a00ec46d06d6 0x1840aa403b885e 0x49c49c404b8336 0x73402b8111052e) (w 0x75202ac2510a02 0x443d280578592 0x7fc2d98a3680d7 0x28c0178239100e)) (q (w 0xa3c0b986c30716 0xa5414681cf0362 0xbe128850105c2 0x42c318857f1295) (w 0xbc3ea853100a2 0xa3414781b101ba 0xa541708433017e 0x1ff43d2872f0ece))) (q (q (w 0x944280800700aa 0xb02017c06b0022 0x154c1024051800e 0x2dc0e7857b031e) (w 0x4c4096813b0d86 0x1fc04081470a02 0xafc12885bd02f2 0xec3ea407180fa)) (q (w 0x8da028c05100e2 0x94407688870342 0x9411b40718532 0x1c436181cf01de) (w 0xbc02881470532 0x152012c01100d6 0x4f41d8402f8096 0x92025c9550bc6)))))) (q (q (q (q (q (w 0x17408d4051881e 0x105a02ac0a50186 0x3f41a4843d0512 0x16cc3ce8127069a) (w 0x10cc05f852d07ba 0x1e6c2f181650ea6 0x3b408d405d800e 0xf82035ca3b0556)) (q (w 0x56c03580c500be 0x15418e805d0892 0x1c098812d00a2 0x6941e581930a02) (w 0x4401780250bc6 0x12e0c9804a80a3 0x17613688870235 0x4ac22e844b0619))) (q (q (w 0x13c12885e700ca 0x442f180510a02 0x1c60128131000e 0x1a2424884f70f39) (w 0x2fc038846904f6 0x178c0c9879b02ca 0x9402c80070096 0xbe008802f00a2)) (q (w 0xf84369811300bd 0x1c51d8a71149a 0x11c14c85e3034a 0x111400140478326) (w 0x80c03585e709f6 0x140408d826b0182 0x178c0d2829900ba 0xcfc02a804704a2)))) (q (q (q (w 0x1440178147009e 0x4c401285e3034a 0xe0088501000e 0x1e12b80c904dd) (w 0x16842d480990a89 0x3542d480c28023 0x9603480910166 0xa544a980ef0d81)) (q (w 0x45406b8128805f 0xb240124047880e 0x25640038104804b 0x1d9a003c2c9052a) (w 0x1dfa003c007004a 0xc3e0870b0072 0x1cbc3fe802f004b 0x33402382c9000e))) (q (q (w 0x8e0488022800f 0xa5403480910091 0x1f6c138402f84a2 0x8c2cd85a10b52) (w 0x3ca011c09102d2 0x11841fa8317095a 0x67c0ae82630692 0x8a023c40707aa)) (q (w 0xb8c0eb40238542 0x15240c780d10936 0x1272024c0030a9e 0x4a025c37100c6) (w 0x424024804b0786 0x168c1ec811b01b2 0x4a403985a70b56 0x574045817f0d46))))) (q (q (q (q (w 0x126a024c023080e 0x26c138854905ea 0x27142d583d90236 0x264045817501fe) (w 0x125424183708097 0x192400e848a80a3 0x1c1a484610946 0x14200ec17d0892)) (q (w 0x75c31682e3008a 0x3943c68123048e 0xd0c2a785490372 0x2dc22c809b0efe) (w 0xfc410586c30b5a 0x12c05a80d90196 0x11d44b0809908ce 0x201c3b38049085a))) (q (q (w 0x101c02380230506 0x1cbc2d8808b02ba 0x118420c40238006 0x14a022c43d0692) (w 0x1144038047879a 0x252406d80a90146 0x1ff405f877f01d2 0x256a022c0690e5e)) (q (w 0x3741e68143024a 0x1b41478807010a 0x139c0228459005e 0x1b244228691106e) (w 0x16c42e586c50d8e 0x1ff42198007017e 0x9c4289872f0046 0x12b40cc878d007a)))) (q (q (q (w 0x1a4150809113de 0x9a400f402f8006 0x139c18883dd0c72 0x6c409f8453030e) (w 0x1ab432788370f1a 0x1b2404481490472 0x116436286d10d8e 0x1d9c01281f305c2)) (q (w 0x2fc2198513005e 0xd5439780230ffa 0x16c43e0870b000e 0x282424a40078006) (w 0xdd417b847d013a 0x13cc002800f034e 0x2440ac806102ce 0x5f4224864700d2))) (q (q (w 0x74141807d0546 0x160018007009a 0x29fc13582670245 0x12344ad80dd0232) (w 0x88c10f821d092a 0x6bc25683070486 0x1b143638691106e 0x201c212800503e6)) (q (w 0xa8c03e87fd003a 0x1c224817d009a 0x7bc002c0030b62 0x24d401c8946800f) (w 0x19a406d849f01c6 0x5c400980090616 0xb2c1b2882f02be 0x10c02780070582)))))))) (q (q (q (q (q (w 0xc00285e302ca 0xc1c68036800f 0x3ec04b84ac801f 0xc24077831909e2) (w 0xf3c44282dd02be 0xb2c1b282a3026e 0x1c224817d009e 0x1c92002c003000a)) (q (w 0x1be41318211098e 0x1252003c003007e 0x29f41688591057a 0x2114356827904fa) (w 0xd1c21486c50816 0xc28c85b1095e 0x1f542e788068027 0x6e4009401d8006))) (q (q (w 0x12e43b388070ade 0x122a00fc0030faa 0x10fc251864908ae 0x1af2011c34908c2) (w 0xb2c09b888501de 0x1f541a08758804b 0xa84161402f800a 0xc1c30a8850806f)) (q (w 0x10343e9869903da 0x24424a848d08fa 0x7403c403d8542 0x1364168803d0ade) (w 0xd1c07285950362 0x144c2d88005100e 0x7600181990f1a 0xb9413889bf083d)))) (q (q (q (w 0x13dc24a85a50b46 0x11841a48005007e 0x20c4df403d8006 0x119c138841f099e) (w 0x1401f85a50b46 0x26a022c00308c2 0xe1c2a48017067e 0x3f40c080270132)) (q (w 0x1b14422803d008a 0x98c1a484610b96 0xa843c68247003a 0x1f043b380910332) (w 0x1400385b1007e 0xc01785130962 0xd9401b8946800f 0x178c165815f1452))) (q (q (w 0xe41604007800e 0x1c2c3e0814b04c6 0x1400384b1007e 0xa415440178006) (w 0x57c02184f708d2 0x5c2f182cb11be 0x1c000851b0ade 0x24d2003c0030962)) (q (w 0xb2c0af8a2906ca 0x1e003877f0bc6 0xdbc06f83870ae1 0x125425486ff099e) (w 0xc1c3e9823f08fa 0x2440d1817d000a 0x5e00182a30266 0x12b4080802b132d))))) (q (q (q (q (w 0x8c0ac801705ca 0xdc165817d0346 0xa8c09980910036 0xc002803f000e) (w 0x7940f4818e802f 0x12b41e282408037 0x3e4078801b060e 0x11b450689610d86)) (q (w 0x5c2d085a508ce 0x5f401b81a30596 0x5640cc8091000a 0x5e00382a30266) (w 0x43200dc0250efd 0xc1c00a83fd08f2 0x19c04a860104ca 0x2dc05d800b049e))) (q (q (w 0x3ac221869b023a 0x141f1803501a6 0x6a2005c17d0546 0x10bc0de84f9097a) (w 0x8c00f40158006 0x5f4002803f019a 0x5c00381db0016 0x4c359400b8006)) (q (w 0x13dc44280ef0cfa 0x4dc0af8a2906ca 0x15bc00585e30596 0xa8c00280010372) (w 0x6c0018007002e 0x2132003c0070546 0x237c0af8a29001e 0x143ea85e30596)))) (q (q (q (w 0xc1c683de8017 0x2214077867c801f 0xa5400287d50596 0x1a009c007028e) (w 0x3640ff401780ae 0x12641fd401b8176 0x8b40b58495090a 0x2ec0c48601043e)) (q (w 0xb8414681ff016e 0x1c14a825108b2 0x11940b5401d8006 0x740658937150a) (w 0x94414a82e1051e 0xfc131800708b2 0x3f2002c003000a 0x760018349040e))) (q (w 0x16c0c280b70061 0xa5406980eb0886 0x6c003401f800e 0x20bc1b280648037) (w 0x8e00382510bc6 0x44402080cb0d85 0x8c14a80050036 0x2c00708b2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60480052191273),(1,102),(2,14295769240),(3,1581238),(4,128657491853445),(5,16510361672),(6,1139527816599543990),(7,16779231451),(8,135255165714636),(9,12953264200),(10,584357268560055810709271519305),(11,1581084),(12,1126030764565946547),(14,14429962407),(15,14295769241),(16,9224480046622017298597),(17,16980558017),(22,100616656592982),(25,128106527785063),(29,9298028308493278814281),(35,56831393101540283041230339045251555348),(39,2072781),(50,1139545961561538738),(52,15638012073),(54,828762948696924329),(55,968375087236792479),(68,135252883759287),(72,1384613),(76,1925347),(78,129757943185572),(80,292180448849430019954954149907),(87,986393883993350199),(91,1351843),(99,16980484331),(112,1022569908321459731210250272790),(123,139103993102500),(136,12282306708),(145,801734203301724323),(163,12282175621),(168,1139539911495721123),(169,124258304204933),(171,532374972204375226847826526361),(172,11342651539),(182,11678261401),(193,137455463973027),(198,16980115644),(203,828760197904351272),(211,15234908292),(223,12415467544),(245,84628054247696038992486420),(300,9076622335366153789543),(352,1736788),(363,7932928709695397634196),(368,12953575607),(415,954875284611965060),(439,1112479278182858792),(487,139101174481049),(494,35667148997762394196836372),(496,981902380739747986),(520,16980090938),(522,137454725554351),(538,1572892),(556,2023607),(560,2023639),(576,16040943791),(600,1245208),(627,230904623325243),(635,16779165911),(636,3837337146881655611460),(753,2072827),(758,31133492715769044853112836),(778,3547417),(786,3481959),(796,12544182333624451440660),(829,1693418338057363481),(840,3383639),(859,105563989098628),(868,3449209),(964,16980476117),(972,9224480020230516654212),(1017,138552827371623),(1051,3416405),(1068,128657491853504),(1074,103367511405016791560798230),(1094,1531271707766587412),(1265,35667148997742050480013348),(1318,105563989155989),(1334,105565734117529),(1340,1531274456680013844),(1342,13208332681419566948390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482337 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x11ac2f6862514f9 0x29e431c86950642 0x2fc1e68865111a 0x28434380050582) (w 0x14541a3842b01c2 0x1c2c3f988070f1a 0x2c06e81b1003a 0xa3c14680230112)) (q (w 0x12c41708459002e 0xc0038251052a 0xf3c01d82c0800b 0x1400f801305c2) (w 0x1e21a8005800e 0x31c22c800f10b1 0x178c0c68789001a 0x143d28005009e))) (q (q (w 0x1e740f580468017 0x1a4422c84610ed6 0x20dc36886150d8a 0x1e940c6841109ce) (w 0x1c21980bf0d8e 0x2c3cd867b0d92 0x142d885130e32 0x8407b400d8006)) (q (w 0xfbc1f5831d0796 0x4406385e708d2 0x13c006800f10b2 0x20dc3d285e3031a) (w 0x10cc33d80bf0d8e 0x1c64003800b0f36 0xc00285130b62 0x1e92006c103000f)))) (q (q (q (w 0x2c1604011800a 0x5e00287948027 0x1daa00dc299000d 0x143a9401d800a) (w 0x860198002803f 0xa011c5130005 0x143ce40258372 0xa600583e0804f)) (q (w 0x1a005c00b067d 0x16c4001402b819e 0xc62128012805f 0x1ada019c3cd0025) (w 0x1442c4035800a 0x145368006806f 0x1c12c80028073 0xf60a380068077))) (q (q (w 0x1a01fc3dd0025 0x340df404182b2 0x1c0028a4c801b 0x1160ab80068087) (w 0x1a023c16d000d 0x4001402d805a 0xe002818c8003 0x1600280af0025)) (q (w 0x1a024c2d7000d 0x13e4009400786de 0x4e00a80128097 0x7a00ac4690095) (w 0x12401340398072 0x15bc24084690026 0x31c00c80170bce 0x3c01a800902a6))))) (q (q (q (w 0x65c00385a904aa 0x10400685e30046 0x44027801f0122 0x274034800a800f) (w 0x10c04c80c702a2 0x13c00380370056 0xe4162801d000a 0x1e00f80910022)) (q (w 0xc740a8806d0409 0xc40e2803f0246 0xb405a80430066 0x24400382510222) (w 0xe400f800d058a 0x1e0088023005e 0x3dc2f3831d0029 0x278c01b8191018e))) (q (q (w 0xb140138031000a 0x15bc027800309ee 0x8c0178001004a 0x1c11c80110bc6) (w 0x8402380448003 0xa404e841500de 0x69c05b803700ca 0x1e640c1804f001e)) (q (w 0x442f184590076 0x94400d800703b6 0x801d007a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h56 h58 h60 h64 h90 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2482337 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4140 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1070 u69 69) u86 86),(R Z2169 u122 122),Z3320⟩,⟨(R u71 Z321 71),(R Z1365 u28 28),Z2370,Z3665⟩,⟨Z545,(R Z1654 u128 128),Z2642,(R Z3925 u48 48)⟩,⟨Z805,(R u37 (R Z1888 u5 5) 37),(R u56 Z2862 56),(R Z4049 u63 63)⟩⟩,⟨⟨Z61,(R u71 Z1163 71),Z2223,Z3385⟩,⟨Z410,(R u90 Z1431 90),Z2462,Z3775⟩,⟨Z602,Z1727,(R u56 Z2659 56),Z3949⟩,⟨(R u90 Z892 90),(R u101 Z1937 101),(R u121 Z2939 121),(R Z4073 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1225,Z2258,Z3500⟩,⟨Z455,Z1530,(R u57 Z2493 57),Z3833⟩,⟨Z704,Z1761,(R (R Z2699 u120 120) u124 124),Z3969⟩,⟨Z943,(R Z2033 u48 48),(R u121 Z3038 121),(R Z4099 u62 62)⟩⟩,⟨⟨Z187,(R u121 Z1280 121),(R u101 Z2317 101),Z3589⟩,⟨Z497,Z1586,Z2579,Z3898⟩,⟨Z759,Z1844,(R u56 (R u22 Z2766 22) 56),(R Z3992 u48 48)⟩,⟨(R Z995 u28 28),Z2112,(R u121 Z3149 121),(R Z4118 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4146 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u22 Z1095 22),Z2193,Z3327⟩,⟨(R u7 Z340 7),Z1384,Z2377,Z3708⟩,⟨(R Z569 u28 28),(R Z1658 u128 128),Z2646,Z3930⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),(R u57 Z2921 57),Z4056⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1171 71),(R u60 Z2231 60),Z3410⟩,⟨(R u65 Z422 65),Z1469,Z2468,Z3782⟩,⟨(R Z646 u69 69),Z1734,Z2663,(R Z3953 u48 48)⟩,⟨(R u90 Z905 90),(R u101 Z1941 101),(R u121 Z2943 121),Z4080⟩⟩,⟨⟨Z156,(R u57 Z1250 57),Z2267,Z3510⟩,⟨(R u90 Z472 90),(R u90 Z1538 90),(R u121 Z2516 121),Z3860⟩,⟨(R u7 Z722 7),Z1787,(R u101 Z2729 101),(R Z3973 u48 48)⟩,⟨Z948,(R Z2060 u120 120),(R Z3050 u124 124),Z4103⟩⟩,⟨⟨Z191,(R u90 Z1328 90),Z2329,Z3613⟩,⟨Z512,Z1594,(R Z2588 u122 122),Z3908⟩,⟨Z787,Z1850,Z2796,(R Z3998 u63 63)⟩,⟨Z1003,(R Z2138 u58 58),(R (R Z3206 u122 122) u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4152 u48 48) u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1101 22),Z2205,Z3337⟩,⟨(R u71 Z365 71),Z1391,(R (R Z2406 u48 48) u63 63),Z3716⟩,⟨Z573,(R u37 (R u1 Z1677 1) 37),Z2651,(R Z3938 u63 63)⟩,⟨Z864,Z1905,(R u57 Z2926 57),(R Z4065 u32 32)⟩⟩,⟨⟨(R u65 Z71 65),Z1182,Z2238,Z3436⟩,⟨(R u65 Z431 65),Z1496,(R Z2482 u128 128),Z3792⟩,⟨Z652,Z1750,(R u60 Z2667 60),(R Z3959 u63 63)⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3001 57) 60),Z4086⟩⟩,⟨⟨Z161,(R u121 (R u90 Z1265 90) 121),(R u37 Z2278 37),Z3521⟩,⟨Z481,Z1553,(R u121 Z2529 121),Z3864⟩,⟨(R u71 Z740 71),Z1814,(R u101 Z2738 101),(R Z3979 u63 63)⟩,⟨Z961,(R u57 Z2074 57),(R u57 Z3124 57),Z4108⟩⟩,⟨⟨(R Z269 u5 5),(R (R u90 Z1338 90) u122 122),Z2358,Z3641⟩,⟨Z525,Z1600,Z2594,Z3913⟩,⟨Z796,Z1866,(R u56 Z2807 56),Z4039⟩,⟨Z1019,Z2150,Z3256,(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4160 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),Z2219,Z3352⟩,⟨(R u71 Z369 71),(R u90 Z1423 90),Z2418,Z3724⟩,⟨Z595,(R u101 (R u65 Z1703 65) 101),(R u60 Z2655 60),(R Z3945 u32 32)⟩,⟨(R u22 Z876 22),(R u101 Z1932 101),(R u121 Z2935 121),(R Z4069 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 (R u22 Z1195 22) 56),Z2251,Z3469⟩,⟨Z444,Z1500,(R Z2486 u128 128),Z3825⟩,⟨Z678,Z1754,Z2689,(R Z3965 u32 32)⟩,⟨Z926,(R u101 (R u71 Z2000 71) 101),(R u57 Z3014 57),(R Z4090 u48 48)⟩⟩,⟨⟨Z183,(R u121 Z1274 121),(R u101 Z2310 101),Z3574⟩,⟨(R u90 Z486 90),Z1580,(R Z2563 u58 58),Z3881⟩,⟨(R u71 Z748 71),Z1822,(R u56 Z2754 56),Z3987⟩,⟨Z969,(R u121 Z2100 121),(R u121 Z3138 121),Z4114⟩⟩,⟨⟨(R u7 Z315 7),Z1355,Z2366,Z3653⟩,⟨Z538,Z1635,Z2619,Z3920⟩,⟨Z801,Z1870,Z2847,(R Z4043 u48 48)⟩,⟨(R u22 Z1025 22),(R Z2164 u122 122),(R Z3261 u128 128),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1072 u69 69) u86 86),Z2170,Z3321⟩,⟨(R u71 Z330 71),(R Z1366 u28 28),Z2371,Z3670⟩,⟨Z546,(R Z1655 u128 128),Z2643,(R Z3926 u48 48)⟩,⟨Z806,(R u101 Z1890 101),(R u64 (R u56 Z2867 56) 64),(R Z4050 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1165 71),Z2225,Z3386⟩,⟨(R u65 Z415 65),(R u90 Z1432 90),Z2463,Z3776⟩,⟨Z605,Z1728,(R u56 Z2660 56),Z3950⟩,⟨Z894,(R u101 Z1938 101),(R u121 Z2940 121),(R Z4074 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1231 u86 86) u120 120),Z2260,Z3506⟩,⟨Z458,(R u90 Z1532 90),(R u57 Z2497 57),Z3854⟩,⟨Z705,Z1763,Z2700,Z3970⟩,⟨Z944,Z2048,(R u121 Z3039 121),(R Z4100 u62 62)⟩⟩,⟨⟨Z188,(R u90 Z1315 90),(R u101 Z2320 101),Z3593⟩,⟨Z499,Z1588,Z2580,Z3899⟩,⟨Z769,Z1845,(R u56 (R u22 Z2769 22) 56),Z3993⟩,⟨(R Z996 u28 28),Z2117,Z3193,(R Z4119 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4147 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1097 22),Z2194,Z3330⟩,⟨(R u7 Z341 7),Z1388,Z2380,Z3712⟩,⟨(R Z570 u28 28),Z1659,Z2647,(R Z3935 u62 62)⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u57 Z2922 57),(R Z4058 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1172 71),Z2232,Z3427⟩,⟨(R u65 Z424 65),Z1470,Z2470,Z3783⟩,⟨(R Z647 u69 69),Z1735,(R u60 (R u56 Z2664 56) 60),Z3954⟩,⟨Z906,(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121),Z4083⟩⟩,⟨⟨Z157,(R u57 Z1251 57),(R Z2273 u124 124),Z3512⟩,⟨(R u90 Z476 90),(R u90 Z1539 90),(R u121 Z2519 121),Z3861⟩,⟨(R u7 Z725 7),Z1788,(R u101 Z2732 101),Z3974⟩,⟨Z950,Z2064,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4105⟩⟩,⟨⟨(R u22 Z261 22),(R u90 Z1331 90),Z2336,Z3620⟩,⟨Z515,Z1595,(R Z2589 u122 122),(R Z3909 u32 32)⟩,⟨Z790,Z1855,(R (R Z2802 u86 86) u120 120),(R Z4035 u32 32)⟩,⟨Z1011,(R Z2140 u58 58),(R (R Z3207 u122 122) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4153,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1102 22),Z2214,Z3338⟩,⟨(R u71 Z366 71),Z1392,Z2411,Z3718⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),(R u60 (R u56 Z2652 56) 60),Z3939⟩,⟨(R u22 Z865 22),(R u37 Z1910 37),(R u57 Z2927 57),(R Z4066 u32 32)⟩⟩,⟨⟨Z88,(R u22 Z1183 22),(R u60 Z2239 60),Z3437⟩,⟨Z436,Z1497,Z2483,Z3805⟩,⟨Z670,Z1751,Z2676,Z3960⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3002 57) 60),Z4087⟩⟩,⟨⟨Z163,(R u121 (R u90 Z1268 90) 121),Z2299,Z3530⟩,⟨(R u90 Z482 90),Z1564,Z2537,Z3866⟩,⟨(R u71 Z742 71),Z1817,(R u101 Z2742 101),(R Z3984 u32 32)⟩,⟨Z964,(R u57 Z2080 57),(R u121 Z3132 121),Z4109⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R u90 Z1339 90) u122 122),Z2359,Z3644⟩,⟨Z526,Z1605,Z2615,Z3914⟩,⟨Z797,Z1867,(R u56 Z2813 56),Z4040⟩,⟨Z1020,Z2152,(R Z3258 u128 128),(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4161 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1149 7),Z2220,Z3375⟩,⟨(R u71 Z370 71),Z1425,Z2420,Z3733⟩,⟨Z596,(R u101 (R u65 Z1704 65) 101),(R u60 Z2656 60),Z3946⟩,⟨(R u22 Z877 22),(R u101 Z1933 101),(R u121 Z2936 121),(R Z4070 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 (R u22 Z1198 22) 56),Z2253,Z3472⟩,⟨Z447,(R u22 Z1508 22),(R Z2487 u128 128),Z3827⟩,⟨Z699,Z1755,(R (R Z2694 u120 120) u124 124),Z3966⟩,⟨Z932,Z2011,(R u57 Z3015 57),Z4091⟩⟩,⟨⟨Z184,(R u121 Z1276 121),(R u101 Z2311 101),Z3575⟩,⟨Z488,Z1583,(R Z2565 u58 58),Z3895⟩,⟨(R u71 Z749 71),Z1839,(R u56 (R u22 Z2757 22) 56),Z3989⟩,⟨Z970,(R u121 Z2102 121),(R u121 Z3142 121),Z4115⟩⟩,⟨⟨(R u7 Z316 7),(R Z1362 u28 28),Z2367,Z3656⟩,⟨Z540,Z1643,Z2627,Z3921⟩,⟨Z802,(R u37 Z1873 37),Z2850,Z4044⟩,⟨(R u22 Z1028 22),(R Z2166 u122 122),(R Z3262 u128 128),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1073 u69 69) u86 86),Z2179,Z3322⟩,⟨(R u71 (R Z333 u69 69) 71),Z1367,Z2372,Z3690⟩,⟨Z548,(R Z1656 u128 128),Z2644,Z3927⟩,⟨Z811,(R u101 Z1891 101),(R u56 Z2882 56),Z4052⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1167 71),(R u60 Z2226 60),Z3394⟩,⟨(R u65 Z418 65),(R u90 Z1434 90),Z2465,Z3778⟩,⟨Z609,Z1729,(R u60 Z2661 60),Z3951⟩,⟨(R u90 Z899 90),(R u101 Z1939 101),(R u121 Z2941 121),(R (R Z4077 u32 32) u62 62)⟩⟩,⟨⟨Z141,Z1235,Z2262,Z3508⟩,⟨(R u90 Z469 90),(R u90 Z1533 90),(R u57 Z2499 57),Z3858⟩,⟨(R u7 Z710 7),Z1765,(R u37 Z2710 37),Z3971⟩,⟨Z945,Z2052,(R u121 Z3040 121),(R Z4101 u63 63)⟩⟩,⟨⟨Z189,(R u90 Z1319 90),(R u101 Z2322 101),Z3601⟩,⟨Z503,Z1589,Z2583,Z3900⟩,⟨(R (R Z782 u32 32) u48 48),Z1846,(R u22 Z2772 22),Z3994⟩,⟨Z997,Z2122,Z3204,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1098 22),Z2195,Z3331⟩,⟨Z360,Z1389,Z2382,Z3713⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1666 1) 37),(R u60 Z2649 60),(R Z3936 u62 62)⟩,⟨(R u65 Z851 65),(R u101 Z1901 101),(R u57 Z2923 57),(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1174 71),(R u60 Z2233 60),Z3432⟩,⟨(R u65 Z428 65),Z1494,Z2474,Z3784⟩,⟨(R Z649 u69 69),Z1737,(R u60 (R u56 Z2665 56) 60),Z3955⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1971 7) 37),(R (R u121 Z2945 121) u122 122),Z4084⟩⟩,⟨⟨Z158,(R u57 Z1253 57),(R Z2275 u124 124),Z3514⟩,⟨(R u90 Z478 90),(R u90 Z1545 90),(R u121 Z2523 121),Z3862⟩,⟨(R u71 Z736 71),Z1799,(R u101 Z2734 101),Z3975⟩,⟨Z952,(R u57 Z2067 57),Z3105,Z4106⟩⟩,⟨⟨(R u22 Z264 22),(R (R u90 Z1336 90) u122 122),Z2347,Z3632⟩,⟨Z522,Z1597,(R Z2591 u122 122),(R Z3910 u32 32)⟩,⟨Z791,Z1862,(R (R Z2803 u86 86) u120 120),Z4037⟩,⟨Z1017,(R Z2141 u58 58),(R (R Z3210 u122 122) u128 128),(R Z4128 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4156 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,Z2217,Z3339⟩,⟨(R u71 Z367 71),(R u90 Z1421 90),Z2414,Z3721⟩,⟨Z585,(R u101 (R u65 Z1692 65) 101),(R u56 Z2653 56),Z3940⟩,⟨Z868,(R u37 Z1912 37),(R u57 Z2928 57),(R Z4067 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z1189 56),(R u60 Z2243 60),Z3439⟩,⟨Z440,Z1498,(R Z2484 u128 128),Z3820⟩,⟨Z675,Z1752,Z2677,Z3963⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3003 57) 60),Z4088⟩⟩,⟨⟨Z178,(R u121 (R u90 Z1270 90) 121),(R u101 Z2304 101),Z3534⟩,⟨(R u90 Z483 90),Z1565,Z2541,Z3868⟩,⟨(R u71 Z745 71),Z1818,Z2748,Z3985⟩,⟨Z966,(R u121 Z2093 121),(R u121 Z3136 121),(R Z4112 u62 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R u90 Z1340 90) u122 122),Z2361,Z3645⟩,⟨Z529,Z1633,Z2616,Z3916⟩,⟨Z798,Z1868,(R Z2832 u63 63),Z4041⟩,⟨Z1021,Z2158,(R Z3259 u128 128),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4167 u62 62) u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1158 71),Z2221,Z3382⟩,⟨Z386,Z1426,Z2430,Z3752⟩,⟨Z597,Z1712,Z2657,Z3947⟩,⟨Z880,(R u101 Z1934 101),(R u121 Z2937 121),(R Z4071 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1201 56),Z2254,Z3477⟩,⟨Z451,(R (R (R Z1523 u26 26) u32 32) u62 62),Z2488,Z3829⟩,⟨Z701,Z1758,(R (R Z2695 u120 120) u124 124),Z3967⟩,⟨Z935,(R u56 Z2023 56),(R u121 Z3036 121),Z4093⟩⟩,⟨⟨Z185,(R u121 Z1277 121),(R u101 Z2313 101),Z3577⟩,⟨Z493,Z1584,(R Z2567 u58 58),Z3896⟩,⟨(R u71 Z751 71),Z1842,(R u22 Z2760 22),Z3990⟩,⟨(R Z992 u28 28),(R u121 Z2106 121),(R u121 Z3143 121),Z4116⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1363 u28 28),Z2368,Z3658⟩,⟨Z541,Z1644,Z2630,Z3922⟩,⟨Z803,(R u37 Z1879 37),(R Z2855 u120 120),Z4045⟩,⟨(R u22 Z1032 22),(R Z2167 u122 122),Z3317,(R Z4138 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4145 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z1080 22),Z2191,Z3323⟩,⟨Z334,Z1378,Z2375,Z3707⟩,⟨Z555,(R Z1657 u128 128),Z2645,Z3928⟩,⟨Z833,(R u101 Z1892 101),(R u57 Z2920 57),Z4055⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1169 71),Z2227,Z3401⟩,⟨(R u65 Z421 65),Z1437,Z2466,Z3780⟩,⟨Z618,Z1732,(R u60 Z2662 60),Z3952⟩,⟨(R u90 Z904 90),(R u101 Z1940 101),(R u121 Z2942 121),(R (R Z4078 u32 32) u63 63)⟩⟩,⟨⟨Z155,(R u57 Z1248 57),Z2264,Z3509⟩,⟨Z470,Z1536,(R u57 Z2503 57),Z3859⟩,⟨(R u7 Z713 7),Z1773,Z2722,Z3972⟩,⟨Z947,Z2055,(R u121 Z3041 121),(R Z4102 u63 63)⟩⟩,⟨⟨Z190,(R u90 Z1320 90),Z2325,Z3608⟩,⟨Z509,Z1592,Z2586,Z3906⟩,⟨(R (R Z783 u32 32) u48 48),Z1848,Z2784,(R Z3997 u62 62)⟩,⟨Z1000,Z2126,(R (R Z3205 u122 122) u128 128),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4151 u48 48) u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1100 22),Z2203,Z3335⟩,⟨(R u71 Z363 71),Z1390,Z2395,Z3715⟩,⟨(R Z572 u28 28),(R u37 (R u1 Z1672 1) 37),Z2650,(R Z3937 u63 63)⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),(R Z4064 u63 63)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1175 71),(R u60 Z2237 60),Z3433⟩,⟨(R u65 Z430 65),Z1495,Z2476,Z3789⟩,⟨(R Z651 u69 69),Z1749,(R u56 Z2666 56),(R Z3958 u62 62)⟩,⟨(R Z913 u86 86),(R u37 (R u7 Z1973 7) 37),Z2999,Z4085⟩⟩,⟨⟨Z160,(R u57 Z1254 57),Z2276,Z3515⟩,⟨(R u90 Z480 90),(R Z1550 u86 86),(R u121 Z2525 121),Z3863⟩,⟨(R u71 Z739 71),Z1813,(R u101 Z2736 101),(R Z3978 u62 62)⟩,⟨Z958,(R u57 Z2070 57),(R u57 Z3123 57),(R Z4107 u48 48)⟩⟩,⟨⟨(R u22 Z267 22),(R (R u90 Z1337 90) u122 122),Z2356,Z3635⟩,⟨Z523,Z1598,(R Z2592 u122 122),Z3912⟩,⟨Z794,Z1865,Z2806,Z4038⟩,⟨Z1018,(R Z2143 u58 58),Z3253,(R Z4129 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4157 u63 63),Z35,Z35⟩,(R u7 Z1139 7),Z2218,Z3341⟩,⟨(R u71 Z368 71),(R u90 Z1422 90),Z2415,Z3722⟩,⟨Z593,(R u101 (R u65 Z1698 65) 101),(R u56 Z2654 56),Z3943⟩,⟨(R u22 Z871 22),(R u37 Z1915 37),(R (R u57 Z2929 57) u58 58),(R Z4068 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u22 Z1194 22),Z2250,Z3458⟩,⟨Z441,Z1499,(R Z2485 u128 128),Z3823⟩,⟨Z677,Z1753,Z2683,Z3964⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),(R u57 Z3013 57),(R Z4089 u48 48)⟩⟩,⟨⟨Z181,(R u121 (R u90 Z1271 90) 121),(R u101 Z2307 101),Z3572⟩,⟨(R u90 Z485 90),(R (R Z1577 u32 32) u63 63),(R Z2562 u58 58),Z3875⟩,⟨(R u71 Z746 71),Z1819,Z2753,Z3986⟩,⟨Z968,(R u121 Z2096 121),(R u121 Z3137 121),(R Z4113 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z1341,Z2365,Z3651⟩,⟨Z535,Z1634,Z2618,Z3919⟩,⟨Z800,Z1869,Z2843,Z4042⟩,⟨Z1022,Z2161,(R Z3260 u128 128),(R Z4133 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1161 71),Z2222,Z3384⟩,⟨Z387,Z1428,Z2434,Z3763⟩,⟨Z598,Z1726,(R u60 (R u56 Z2658 56) 60),Z3948⟩,⟨(R u22 Z883 22),(R u101 Z1936 101),(R u121 Z2938 121),(R (R Z4072 u32 32) u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1213,Z2256,Z3479⟩,⟨Z453,(R u90 Z1527 90),(R u57 Z2490 57),Z3830⟩,⟨Z702,Z1760,(R (R Z2698 u120 120) u124 124),Z3968⟩,⟨Z940,(R u56 Z2030 56),(R u121 Z3037 121),Z4094⟩⟩,⟨⟨Z186,(R u121 Z1279 121),(R u101 Z2316 101),Z3579⟩,⟨Z496,Z1585,Z2573,Z3897⟩,⟨Z758,Z1843,(R u56 Z2765 56),Z3991⟩,⟨(R Z994 u28 28),(R u121 Z2109 121),(R u121 Z3144 121),Z4117⟩⟩,⟨⟨(R u71 Z320 71),(R Z1364 u28 28),Z2369,Z3663⟩,⟨Z544,Z1646,Z2641,Z3924⟩,⟨Z804,(R u37 Z1880 37),(R Z2856 u120 120),(R Z4048 u62 62)⟩,⟨(R Z1049 u5 5),(R Z2168 u122 122),Z3319,(R Z4139 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
