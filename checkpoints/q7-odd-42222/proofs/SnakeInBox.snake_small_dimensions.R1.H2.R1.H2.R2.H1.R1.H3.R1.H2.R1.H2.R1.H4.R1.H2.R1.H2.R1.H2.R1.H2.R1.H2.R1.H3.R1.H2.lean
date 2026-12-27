import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115557171377) (lf 3195139) (lf 9518817198302440767492)) (node (lf 117110136316053) (lf 14027432081) (lf 3473791) (lf 117110136316053)) (node (lf 125905692598437) (lf 12987084339227268874272) (lf 15436513382) (lf 125905692598437)) (node (lf 12550824099) (lf 16040911023) (lf 12550824099) (lf 12550824099))) (node (node (lf 188423) (lf 117111478853765) (lf 3359031) (lf 188423)) (node (lf 118209782145171) (lf 990909030104334484) (lf 1736839) (lf 118209782145171)) (node (lf 6715398561535624495238) (lf 61029942616103) (lf 1736896) (lf 6715398561535624495238)) (node (lf 170428463505430) (lf 2056403) (lf 170428463505430) (lf 170428463505430))) (node (node (lf 1140957189) (lf 99135754527527676485861384) (lf 3195211) (lf 1140957189)) (node (lf 119859250970779) (lf 5973401673) (lf 12080971816) (lf 119859250970779)) (node (lf 10994520702001000833058) (lf 1621353597059530792) (lf 14228717640) (lf 10994520702001000833058)) (node (lf 864792845495894168) (lf 2056411) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 10805715081) (lf 15906513101) (lf 3457387) (lf 10805715081)) (node (lf 105563922088080) (lf 1810525) (lf 13892943916) (lf 105563922088080)) (node (lf 12819226795) (lf 15906726117) (lf 12819226795) (lf 12819226795)) (node (lf 34638576148527) (lf 2089087) (lf 34638576148527) (lf 34638576148527)))) (node (node (node (lf 1597573) (lf 9445602264933327044768) (lf 3211535) (lf 1597573)) (node (lf 1237015) (lf 14698586323) (lf 11275395112) (lf 1237015)) (node (lf 125906229502117) (lf 15772475619) (lf 13893025846) (lf 125906229502117)) (node (lf 103915996995749) (lf 15906709713) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 1237127) (lf 8412634141899923931268) (lf 3522871) (lf 1237127)) (node (lf 10330573015638421454868) (lf 1540279456911376406) (lf 15436144742) (lf 10330573015638421454868)) (node (lf 57727112241189) (lf 1612345848116068390) (lf 17047224446) (lf 57727112241189)) (node (lf 9076653869361651925142) (lf 1728691) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 647199) (lf 876621) (lf 3490135) (lf 647199)) (node (lf 1302559) (lf 729113) (lf 11274936360) (lf 1302559)) (node (lf 1417261) (lf 15638257865) (lf 1736911) (lf 1417261)) (node (lf 105016045559979) (lf 17114816699) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 7674638256168252833928) (lf 663631) (lf 3252619) (lf 7674638256168252833928)) (node (lf 12013838499) (lf 14832804045) (lf 139649520484396) (lf 12013838499)) (node (lf 1369121227842879504) (lf 1941733) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 106115691405471) (lf 1720444884026638398) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 1597587) (lf 1614019) (lf 3490073) (lf 1597587)) (node (lf 47832446984211) (lf 121510330785989) (lf 12214255623) (lf 47832446984211)) (node (lf 8412490009117514285188) (lf 130307766132901) (lf 13087752250) (lf 8412490009117514285188)) (node (lf 103915996881045) (lf 1153052362329948336) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 40133852209157) (lf 127008023060679) (lf 3547567) (lf 40133852209157)) (node (lf 119309428007061) (lf 9076798002144061571222) (lf 12080840728) (lf 119309428007061)) (node (lf 10920940892388331929608) (lf 9076843046387410583718) (lf 1736899) (lf 10920940892388331929608)) (node (lf 101717107974313) (lf 17114783927) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1433745) (lf 1794253) (lf 3440993) (lf 1433745)) (node (lf 14966579355) (lf 119311307448473) (lf 126455112319016) (lf 14966579355)) (node (lf 7449485359) (lf 128108474212521) (lf 17046683727) (lf 7449485359)) (node (lf 12953559227) (lf 17248919741) (lf 12953559227) (lf 12953559227))) (node (node (lf 12013756563) (lf 1712335) (lf 3506553) (lf 12013756563)) (node (lf 8338730055520019054755) (lf 8523604055) (lf 1474627) (lf 8338730055520019054755)) (node (lf 12953460881) (lf 15906676941) (lf 12953460881) (lf 12953460881)) (node (lf 140200686117047) (lf 9445881521099197104318) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 13221568645) (lf 1613893) (lf 3195179) (lf 13221568645)) (node (lf 118207768879251) (lf 121510330671253) (lf 1597575) (lf 118207768879251)) (node (lf 30239724216359) (lf 1044961022799544484) (lf 1597632) (lf 30239724216359)) (node (lf 846776247694688404) (lf 2023651) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 92919001325701) (lf 57729796874311) (lf 3227975) (lf 92919001325701)) (node (lf 7969822186296669536392) (lf 1777753) (lf 14228324376) (lf 7969822186296669536392)) (node (lf 8560118009301034107016) (lf 7047274569) (lf 1867971) (lf 8560118009301034107016)) (node (lf 106115288703129) (lf 1144050110474928310) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 927837191354318982) (lf 1925339) (lf 3457383) (lf 927837191354318982)) (node (lf 270353) (lf 14832853147) (lf 12886310956) (lf 270353)) (node (lf 11879702695) (lf 1630363545496281130) (lf 17047388286) (lf 11879702695)) (node (lf 12953559221) (lf 140754267504828) (lf 12953559221) (lf 12953559221))) (node (node (lf 117108257235091) (lf 1712209) (lf 3416479) (lf 117108257235091)) (node (lf 99517145063587) (lf 1144036915530023070) (lf 1695924) (lf 99517145063587)) (node (lf 12148170915) (lf 13503584176538449985582) (lf 12148170915) (lf 12148170915)) (node (lf 140200551833775) (lf 2105599) (lf 140200551833775) (lf 140200551833775))))) (node (node (node (node (lf 1106053) (lf 7121298999747529801888) (lf 3375365) (lf 1106053)) (node (lf 117110136283269) (lf 14027399313) (lf 3506559) (lf 117110136283269)) (node (lf 99517145063557) (lf 15504023779) (lf 17047126142) (lf 99517145063557)) (node (lf 12550824083) (lf 140203773485287) (lf 12550824083) (lf 12550824083))) (node (node (lf 319495) (lf 125908377247941) (lf 3408183) (lf 319495)) (node (lf 6715326495144419672198) (lf 1761367) (lf 14362402902) (lf 6715326495144419672198)) (node (lf 8486285992611741450374) (lf 57731273252903) (lf 14362869846) (lf 8486285992611741450374)) (node (lf 170427993604118) (lf 2056371) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 3020038157) (lf 8560262138234951729288) (lf 3244369) (lf 3020038157)) (node (lf 6241345557) (lf 48934106505241) (lf 12886278184) (lf 6241345557)) (node (lf 10994736881380318601250) (lf 15638257893) (lf 15302459464) (lf 10994736881380318601250)) (node (lf 1414164371881812010) (lf 2056379) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 14026940553) (lf 14832738501) (lf 3195245) (lf 14026940553)) (node (lf 2886000675) (lf 761947) (lf 14228488236) (lf 2886000675)) (node (lf 12819226791) (lf 1941739) (lf 12819226791) (lf 12819226791)) (node (lf 69823216705591) (lf 1720445434923434078) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1204359) (lf 9445602263833815416992) (lf 3244303) (lf 1204359)) (node (lf 30238247673875) (lf 14295916691) (lf 11543830572) (lf 30238247673875)) (node (lf 125905692565637) (lf 15504007331) (lf 14228570166) (lf 125905692565637)) (node (lf 103915996995733) (lf 1153052362330144976) (lf 103915996995733) (lf 103915996995733))) (node (node (lf 1368199) (lf 1630279) (lf 3359035) (lf 1368199)) (node (lf 10330573015638421438472) (lf 135804653084887) (lf 17046757502) (lf 10330573015638421438472)) (node (lf 57727649128487) (lf 9076870068535266394310) (lf 13423370312) (lf 57727649128487)) (node (lf 9076626847213796245654) (lf 1126035161941164210) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 647215) (lf 745551) (lf 3539287) (lf 647215)) (node (lf 14966595743) (lf 5973286937) (lf 13892911144) (lf 14966595743)) (node (lf 90671650296583557193433100) (lf 15638257833) (lf 1867855) (lf 90671650296583557193433100)) (node (lf 9224227824150620029098) (lf 16846250171) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 10134659219) (lf 647239) (lf 3375481) (lf 10134659219)) (node (lf 11476983971) (lf 121510666338508) (lf 12215287862) (lf 11476983971)) (node (lf 11879702697) (lf 15906676909) (lf 11879702697) (lf 11879702697)) (node (lf 140200686117051) (lf 9445881521099734106334) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 1597603) (lf 1630403) (lf 3522841) (lf 1597603)) (node (lf 47832447049751) (lf 117112149942421) (lf 12214919222) (lf 47832447049751)) (node (lf 8412526040113556504708) (lf 128108474179749) (lf 13893058618) (lf 8412526040113556504708)) (node (lf 846777897163571364) (lf 1153052362061512880) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 22541666230281) (lf 7896134315035445444742) (lf 3195205) (lf 22541666230281)) (node (lf 6789122479188201341064) (lf 9076770979996205891734) (lf 12886147096) (lf 6789122479188201341064)) (node (lf 8560118009301034123428) (lf 9076870068535266164902) (lf 14362001475) (lf 8560118009301034123428)) (node (lf 101717107974297) (lf 16577781975) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1302663) (lf 1925325) (lf 3490145) (lf 1302663)) (node (lf 14966579351) (lf 119311374549144) (lf 12081004588) (lf 14966579351)) (node (lf 7449468967) (lf 1049465172316979368) (lf 17047347326) (lf 7449468967)) (node (lf 12685107381) (lf 17248788669) (lf 12685107381) (lf 12685107381))) (node (node (lf 7748434236364146507923) (lf 1695943) (lf 3539321) (lf 7748434236364146507923)) (node (lf 1351717) (lf 8523603999) (lf 1597620) (lf 1351717)) (node (lf 7084346957107568115856) (lf 15906676909) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 140200686117039) (lf 9445881518900173848766) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 11074183301) (lf 1459208065542299714) (lf 3522861) (lf 11074183301)) (node (lf 100615985504407) (lf 990910679573217476) (lf 13422878792) (lf 100615985504407)) (node (lf 56628003282983) (lf 1062975421309026468) (lf 13423345736) (lf 56628003282983)) (node (lf 846777897163456660) (lf 2023635) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 110512261243017) (lf 99135754527527676485877828) (lf 3375433) (lf 110512261243017)) (node (lf 1269787) (lf 5973401673) (lf 117657945423896) (lf 1269787)) (node (lf 1400875) (lf 7047274537) (lf 15436636262) (lf 1400875)) (node (lf 101716973658265) (lf 206716776808536) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 5435957257) (lf 1053962173398220994) (lf 3506535) (lf 5435957257)) (node (lf 2214797329) (lf 14967070931) (lf 11543273516) (lf 2214797329)) (node (lf 12819243183) (lf 9224444023324234498218) (lf 15302574166) (lf 12819243183)) (node (lf 12953559213) (lf 140754267373756) (lf 12953559213) (lf 12953559213))) (node (node (lf 117110136283283) (lf 5436448841) (lf 3359103) (lf 117110136283283)) (node (lf 125905424130211) (lf 12987084340327049003088) (lf 1736884) (lf 125905424130211)) (node (lf 12148170899) (lf 16040943847) (lf 12148170899) (lf 12148170899)) (node (lf 106115691421881) (lf 17249067201) (lf 106115691421881) (lf 106115691421881))))) (node (node (node (node (lf 1204357) (lf 9445602264933595545776) (lf 3449251) (lf 1204357)) (node (lf 810731505810817156) (lf 941365585509941392) (lf 3539327) (lf 810731505810817156)) (node (lf 125906229469349) (lf 15772459235) (lf 12886392886) (lf 125906229469349)) (node (lf 6863008549520194945170) (lf 140203773485231) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 581639) (lf 125908377182341) (lf 3473719) (lf 581639)) (node (lf 7896026205551422750854) (lf 1540282755513507910) (lf 1867783) (lf 7896026205551422750854)) (node (lf 8486322024707295297670) (lf 1612349146718330950) (lf 1867968) (lf 8486322024707295297670)) (node (lf 1396149973036613654) (lf 1859795) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 112161729912964) (lf 647245) (lf 3359063) (lf 112161729912964)) (node (lf 4093911061) (lf 729161) (lf 13087604776) (lf 4093911061)) (node (lf 837765199746654370) (lf 128108608659657) (lf 126457259802696) (lf 837765199746654370)) (node (lf 1414164371881811994) (lf 17114816747) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 11879587985) (lf 15906480325) (lf 3309935) (lf 11879587985)) (node (lf 11208532131) (lf 761933) (lf 117659287601196) (lf 11208532131)) (node (lf 26941189365801) (lf 15906726117) (lf 26941189365801) (lf 26941189365801)) (node (lf 69823216705583) (lf 1720445434923434046) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 1335431) (lf 565315) (lf 3293455) (lf 1335431)) (node (lf 30238650343447) (lf 14698602707) (lf 1474567) (lf 30238650343447)) (node (lf 125906229436549) (lf 128108474425541) (lf 15302311990) (lf 125906229436549)) (node (lf 103916265447589) (lf 1153052362330144944) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 1630343) (lf 56630687899719) (lf 3391803) (lf 1630343)) (node (lf 119307280507029) (lf 9076798002144061571270) (lf 92369177608216) (lf 119307280507029)) (node (lf 57727112241161) (lf 9076870068535266394278) (lf 1597519) (lf 57727112241161)) (node (lf 9076653869361651826838) (lf 17114783975) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 9961593105864873607174) (lf 876623) (lf 3318163) (lf 9961593105864873607174)) (node (lf 10671579287) (lf 119311441764553) (lf 14228455464) (lf 10671579287)) (node (lf 90673421238059478307602444) (lf 15638241481) (lf 1867983) (lf 90673421238059478307602444)) (node (lf 9224227824150620029082) (lf 17249034477) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 12013707411) (lf 778319) (lf 3424633) (lf 12013707411)) (node (lf 12013854883) (lf 1826911) (lf 12483723322) (lf 12013854883)) (node (lf 12953460911) (lf 1941709) (lf 12953460911) (lf 12953460911)) (node (lf 106115691372719) (lf 9445881521099734106302) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 873787397950718084) (lf 1728707) (lf 3375401) (lf 873787397950718084)) (node (lf 87421443301523) (lf 121510599237829) (lf 12483354682) (lf 87421443301523)) (node (lf 1368103) (lf 1062977070778040516) (lf 14228602938) (lf 1368103)) (node (lf 846777897163571348) (lf 1153051262549885104) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 40134926016521) (lf 8486430125394151096454) (lf 3162439) (lf 40134926016521)) (node (lf 7969714099905612644488) (lf 9076798002144061472918) (lf 13087473688) (lf 7969714099905612644488)) (node (lf 8560118005452542083208) (lf 9076870067985174806694) (lf 14362894422) (lf 8560118005452542083208)) (node (lf 106115288719513) (lf 16577781943) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1433735) (lf 1794243) (lf 3514795) (lf 1433735)) (node (lf 1318945) (lf 14967087323) (lf 100067101294636) (lf 1318945)) (node (lf 91277957943850287122169894) (lf 1925227) (lf 1867988) (lf 91277957943850287122169894)) (node (lf 12685107373) (lf 15906611389) (lf 12685107373) (lf 12685107373))) (node (node (lf 1220629) (lf 1827023) (lf 3187075) (lf 1220629)) (node (lf 24741763391523) (lf 140202699612375) (lf 13423247432) (lf 24741763391523)) (node (lf 12282405043) (lf 1957999) (lf 12282405043) (lf 12282405043)) (node (lf 140200686117023) (lf 2105473) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 13221666949) (lf 125907840344261) (lf 3440943) (lf 13221666949)) (node (lf 118209782161559) (lf 990910679573217428) (lf 1105999) (lf 118209782161559)) (node (lf 56628540153895) (lf 1062977070777794724) (lf 1572943) (lf 56628540153895)) (node (lf 1499191) (lf 2023603) (lf 1499191) (lf 1499191))) (node (node (lf 7379454313395251101828) (lf 99135754527523827993837576) (lf 3424585) (lf 7379454313395251101828)) (node (lf 102815008776339) (lf 729175) (lf 15302066200) (lf 102815008776339)) (node (lf 32438747504683) (lf 57731273269289) (lf 17047249022) (lf 32438747504683)) (node (lf 106115288604825) (lf 2089211) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 5436088337) (lf 6241787981) (lf 3539303) (lf 5436088337)) (node (lf 106113677910169) (lf 14967070875) (lf 13087637548) (lf 106113677910169)) (node (lf 16040468655) (lf 200118431989804) (lf 15436906598) (lf 16040468655)) (node (lf 12685058221) (lf 137454792966332) (lf 12685058221) (lf 12685058221))) (node (node (lf 99516071190661) (lf 5436416017) (lf 3383707) (lf 99516071190661)) (node (lf 99517413499043) (lf 12987084340327049003040) (lf 14362771542) (lf 99517413499043)) (node (lf 12282388643) (lf 17114718443) (lf 12282388643) (lf 12282388643)) (node (lf 106115691421873) (lf 17249067201) (lf 106115691421873) (lf 106115691421873))))) (node (node (node (node (lf 1335429) (lf 9445602264933595545760) (lf 3547567) (lf 1335429)) (node (lf 954846693886673028) (lf 14430150867) (lf 10201653272) (lf 954846693886673028)) (node (lf 125905424130181) (lf 15369789603) (lf 13087719478) (lf 125905424130181)) (node (lf 103916265447603) (lf 16040927409) (lf 103916265447603) (lf 103916265447603))) (node (node (lf 1122439) (lf 7822338331541218279556) (lf 3506487) (lf 1122439)) (node (lf 1253401) (lf 1540282755513507862) (lf 1867911) (lf 1253401)) (node (lf 1384489) (lf 1612349146718330918) (lf 15436611686) (lf 1384489)) (node (lf 7010591510958326464662) (lf 1859763) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 647185) (lf 745549) (lf 3424599) (lf 647185)) (node (lf 6241624085) (lf 5973286937) (lf 109962437656616) (lf 6241624085)) (node (lf 1053937981860438178) (lf 128108608659625) (lf 1736783) (lf 1053937981860438178)) (node (lf 1414164371814563866) (lf 17114816731) (lf 1414164371814563866) (lf 1414164371814563866))) (node (node (lf 14027202705) (lf 15906611405) (lf 3482023) (lf 14027202705)) (node (lf 11476967587) (lf 14832853205) (lf 15302230060) (lf 11476967587)) (node (lf 26941055115281) (lf 15906726061) (lf 26941055115281) (lf 26941055115281)) (node (lf 106115691405487) (lf 1720445434923302974) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 1335443) (lf 581699) (lf 3440913) (lf 1335443)) (node (lf 47832447000599) (lf 14430134419) (lf 1474695) (lf 47832447000599)) (node (lf 6641602578041397330052) (lf 130307497681093) (lf 12886425658) (lf 6641602578041397330052)) (node (lf 101716973625493) (lf 1071986469257216176) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 1122313) (lf 98531217785703672605851654) (lf 3522875) (lf 1122313)) (node (lf 119307280490633) (lf 8191327264458147414166) (lf 94568200896536) (lf 119307280490633)) (node (lf 10920940888539839889416) (lf 8781695141208057757862) (lf 1695939) (lf 10920940888539839889416)) (node (lf 106115288719541) (lf 17114783959) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1187975) (lf 12175328519692063703106) (lf 3375457) (lf 1187975)) (node (lf 12819095707) (lf 119311441764505) (lf 15302197288) (lf 12819095707)) (node (lf 4228259887) (lf 15638241449) (lf 15436734566) (lf 4228259887)) (node (lf 1548349) (lf 17249034429) (lf 1548349) (lf 1548349))) (node (node (lf 10403111059) (lf 909391) (lf 3449251) (lf 10403111059)) (node (lf 12013887651) (lf 8523604059) (lf 1573044) (lf 12013887651)) (node (lf 12953460905) (lf 1941677) (lf 12953460905) (lf 12953460905)) (node (lf 106115691372703) (lf 9445881521099733975230) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 78582687194285503361908741) (lf 1859779) (lf 3522857) (lf 78582687194285503361908741)) (node (lf 100615582834835) (lf 119311307415701) (lf 1572999) (lf 100615582834835)) (node (lf 30239321546787) (lf 1062977070778040484) (lf 15302344762) (lf 30239321546787)) (node (lf 828761849185206420) (lf 2056439) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 40134926082057) (lf 1646665) (lf 3211591) (lf 40134926082057)) (node (lf 7969822190145161576596) (lf 9076798001593970114710) (lf 13892780056) (lf 7969822190145161576596)) (node (lf 8560118009301034123400) (lf 1908841) (lf 1867843) (lf 8560118009301034123400)) (node (lf 106115288703145) (lf 16577650871) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1433759) (lf 1925315) (lf 3359079) (lf 1433759)) (node (lf 270361) (lf 16846135515) (lf 102266124582956) (lf 270361)) (node (lf 11879702699) (lf 7315742763) (lf 15436775526) (lf 11879702699)) (node (lf 106115557138605) (lf 140754267504860) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 99516071190675) (lf 1958095) (lf 3219847) (lf 99516071190675)) (node (lf 24741763391493) (lf 1004422578034032798) (lf 1474639) (lf 24741763391493)) (node (lf 12550840499) (lf 69826438291503) (lf 12550840499) (lf 12550840499)) (node (lf 140200551866551) (lf 1056895) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 13221798021) (lf 125908377215173) (lf 3309873) (lf 13221798021)) (node (lf 100615985488019) (lf 972894631594852500) (lf 1695879) (lf 100615985488019)) (node (lf 127005875298467) (lf 1892455) (lf 1695936) (lf 127005875298467)) (node (lf 170428463505446) (lf 2056419) (lf 170428463505446) (lf 170428463505446))) (node (node (lf 7379454317793297612932) (lf 99135754527527676485877768) (lf 3490121) (lf 7379454317793297612932)) (node (lf 119857371898002) (lf 5973401625) (lf 94569274638376) (lf 119857371898002)) (node (lf 58827831877675) (lf 7047028777) (lf 13893173320) (lf 58827831877675)) (node (lf 833265998702641304) (lf 2056427) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 82209907429036952849055752) (lf 14832771277) (lf 3178857) (lf 82209907429036952849055752)) (node (lf 106113677861009) (lf 9224371956933029675162) (lf 109962706092076) (lf 106113677861009)) (node (lf 11745452199) (lf 200118431744044) (lf 17047519358) (lf 11745452199)) (node (lf 1564735) (lf 140753327849660) (lf 1564735) (lf 1564735))) (node (node (lf 117108257235077) (lf 12396576851988690042896) (lf 3441023) (lf 117108257235077)) (node (lf 125906229436579) (lf 12987084340326780502048) (lf 1867956) (lf 125906229436579)) (node (lf 12282388627) (lf 17114718439) (lf 12282388627) (lf 12282388627)) (node (lf 106115691421857) (lf 2105537) (lf 106115691421857) (lf 106115691421857))))))
set_option maxRecDepth 65536 in
private def p2472822 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea2b0c21f0535 0x5225dc2bd0592 0x7641ec425784ae 0x96a2b2c3690ac7) (w 0x10222b3c2e705d2 0x4026840108ee 0x1400781108ad3 0x48c03581aa8ad7)) (q (w 0x11f4210456d802a 0x115e23e84568843 0xc5a2b7c42108d5 0xc9a2b8c36b0212) (w 0x11bc2234573823a 0x3fc08680148aeb 0x15e617882fc8aef 0x1be066806f0145))) (q (q (w 0x11ea051c46f08d9 0x101c21440cd88fa 0x5ec03d81948853 0x11ee14382b288db) (w 0xf62229c45508a5 0x11dc220457b877a 0x1026026824f0812 0x10522bec1e307cd)) (q (w 0x334227457f8842 0x130a2c1c3e30b03 0x522c2c1b90376 0x1ca288c511092a) (w 0x1e400a45878516 0x12842a480588b13 0x14c629880148b17 0x65220cc4770831)))) (q (q (q (w 0x163e0bd858d80ee 0xa7a2c8c1d90329 0x16261d283070b12 0xa72202c40508a1) (w 0xdbc1ec44518512 0x16560bc81928b27 0x44a2cbc0f90325 0x44e09c813701ca)) (q (w 0x1620d6c39d0359 0x87c18c41e983d2 0x8c41d982b2873b 0x16661de83d68567) (w 0x996132826307ad 0xc5a2cdc369062d 0x3f40cc459d86e6 0xc0c18a40fd83ba))) (q (q (w 0x4dc07281388b3f 0x168e1e0825a8b43 0xd5c0a145a5877e 0xf9a0a1c14b029a) (w 0x79c0f4414b85e2 0x79e0f18528829b 0x65a0f4c3690a49 0x11041274357820a)) (q (w 0x11061838316849f 0xc522bdc3fb0af5 0x78c0d045a7843e 0x8f402d823a8b53) (w 0x34416e82f880b7 0xd8c1b685a281a3 0x16216ec3df07b6 0x1620aec06502ba))))) (q (q (q (q (w 0xa7a2d1c17102da 0xc1418a45ab80fe 0xa2414d45ad86c2 0x16c61b1838a8b5f) (w 0x16ce08382250631 0xc0c10f83450631 0x16de0ec83da8b6b 0xa822dcc1d90af5)) (q (w 0xb6405f45bb8512 0x111623e84448b7b 0x16922ddc2e70b75 0x16fe16e83d904c6) (w 0x170601080230345 0xeea2e1c11d033d 0x115420845c58596 0x10461dd80a908e2))) (q (q (w 0x78608c81e1033d 0x2aa2e3c347062d 0x14a22e4c0d7006e 0xd0c18b45cb83b2) (w 0x173e08481988b9b 0x174608281b70325 0x15b40d581630351 0xe8c1cb800f00d6)) (q (w 0xa6c05882a080d7 0xdb418a40b18742 0x172e2e585028adb 0x7642e9c0810329) (w 0xb741de85ca8bab 0xefc29e85590ace 0x104a16ec3bd0aa6 0x1ec2bb4407880e)))) (q (q (q (w 0x88c18d82a10a06 0x169425583a1073e 0xefc29e85590ace 0xb741e683bd0aa6) (w 0x104e1de855f079b 0x682163c2c70b91 0x22c2b44559811e 0xea414f408b811a)) (q (w 0xea40cc4567832e 0x9f411f4569853e 0x15de17382de847f 0x169614382cd0539) (w 0xf5a2e4c1b70335 0x101422345cb86da 0x111421d440585fa 0xeaa223c23b054a))) (q (q (w 0x125402c45d7876e 0x9dc1388392892b 0xfcc1cb83f08bb3 0xfce222846a87e3) (w 0x176e244833f0935 0x131e263833b0a89 0x131c19f833909a1 0x7bc0f68058898f)) (q (w 0xb5c16c81cc89a3 0xabc1cd82b485af 0xad61c183ec855f 0xeaa05fc0bf0399) (w 0x144c24a42d981da 0x1516066846a892b 0x10ba215c47d0855 0x474097442f8862)))))) (q (q (q (q (q (w 0x6200800088fb 0x342037c02900dd 0x9c01f40d184ea 0x8d61098234807f) (w 0xbda119c2130465 0x84411442f784ea 0xbe613a82f88453 0x482092c02b0249)) (q (w 0xac09141218056 0x29601480a48247 0xf2142c2710509 0x844113403d804e) (w 0x57613b815c844f 0x86a117c025045d 0x9a413f421b841a 0x9fe137837884d3))) (q (q (w 0x15da07ec17901f9 0x85c2c443798512 0x15de10885be8803 0x1aa045c0210115) (w 0x100c00b406b8022 0x100e205804c802f 0x17a026c40d0099 0x10740aa405f881e)) (q (w 0xd66230835882ab 0xd62205c46708b1 0x115421f435988ce 0x103e22a8448881b) (w 0x10f220ec4790859 0x10c420d442d88de 0x105e21884168837 0x10ca218c4750869)))) (q (q (q (w 0x11dc231443388ee 0x623b8000886b 0x10e2127c477049d 0x1134026443988d2) (w 0x85e10b8014809b 0x52108c2110029 0x84c00a4215842a 0x95612a80148427)) (q (w 0x5221ec52d0029 0x14ac00a443f8a5e 0x113626e80148893 0x5222ac4c50029) (w 0x14e400a44598a7a 0x118e29d801488c3 0x52233c5350029 0x146400a446989e6))) (q (q (w 0x11d6283801488df 0x96a00ac4b50029 0x2412d40118022 0x4e009825a8013) (w 0x8ba12dc49904b5 0x10fa117c26b041e 0x9cc11a443f893e 0x8ce1398232846b)) (q (w 0x10f2109c02d0425 0x127c12d443d893a 0xde61e0837884b7 0x1132224c49b0891) (w 0x122422a444d8916 0x1166255845888ab 0x118a230c4a708c1 0x128c23344638952))))) (q (q (q (q (w 0x11de250853088cf 0x11ba234c48f08d1 0x124c23a446f892e 0x56243801488eb) (w 0xa82035c00b00d5 0x4423b44798422 0xcbc1cc8332890f 0x25405e8072865f)) (q (w 0x95204ac1830516 0xeaa05ec1830302 0xecc11a4181860a 0x520c1c2af0562) (w 0xb1429f42558592 0xe0c184835a855f 0x45c07a812e8563 0xcce009848681eb))) (q (q (w 0xe0e00980110a21 0x121e00980110029 0x122e00880130899 0x4c008800908dd) (w 0x4400484688933 0xdb41e084698026 0x13e41ef83db06c6 0x127e0088460893b)) (q (w 0xdb4245c0090915 0x36c05544a189c2 0xbcc20440338066 0xdbc1ef40ab85de) (w 0xbbe004838281b7 0xbce2018439045d 0x2ae13e827b0155 0x11d20b1c1630245)))) (q (q (q (w 0x142400980090022 0xe0e27c846884f7 0x1262201c3350a9d 0x2419944698a3e) (w 0x2ec17682de8667 0x8741a283148933 0xd160f785a2843b 0x24009801108a9)) (q (w 0xdcc1ee44a38996 0xffc1fc852886e7 0x85410b83aa896b 0x5d40d78194898b) (w 0x4be01b812e89bb 0x12dc1df83c1090d 0x5d40d78192890f 0xefc1e0838289e7))) (q (q (w 0x14661b484e68a0f 0x127a295c36909fd 0x15341b680130012 0x14b61b68468893f) (w 0x11a224fc369093d 0x143a297c3bf0782 0xda41eb453183b2 0x12dc00484868a6b)) (q (w 0xdb4243c3c1077e 0xcce2a48332896f 0x155229cc3ff0a41 0xeea29dc3df06d2) (w 0x764290453d8592 0x14e629c853b09f6 0xc6a29dc34d044d 0xd14103453f860e))))))) (q (q (q (q (q (q (w 0xeaa1a2c1af0416 0x1294204454f851a 0x1242252c54b0a6e 0x5ec23a44918b82) (w 0x5a620f81688a6f 0xcb20e3c1e3038d 0xd241da830b023e 0x15c61818570883f)) (q (w 0x11322c4c07509b9 0x160c17d45bf821a 0x170617883e28b07 0xa7a2eec38507d9) (w 0x87c18c85df874a 0x5f40bf82108bc3 0x5d40d981aa82fb 0x178e00e822882ff))) (q (q (w 0x67a043c01b010d 0x89410845e58842 0x17a6168829e8bcf 0xbba2f5c34f0b35) (w 0xf7c1df83c105d2 0x7641ff836907b2 0x143c27685170a26 0x22417681828bdb)) (q (w 0x5ec0bc85e68bdf 0xc522f3c1970ace 0xda41ec8577073e 0x17b62f685148aef) (w 0x1742054c0d70151 0x103c15245d183b2 0x17ce192845b0be3 0x17d61e082e707b5)))) (q (q (q (w 0xeaa2fbc2210b55 0x103c15345f98612 0x160417e45fb884e 0x5ec288458187ce) (w 0x10a40d1451182f2 0x17f611682a90896 0xcb2161c08f0586 0x4ca2ffc37b0612)) (q (w 0x15c2099c16f036e 0xd0c2cf45718686 0xedc167847a8c03 0x75c0e0409d813a) (w 0x131223dc199032e 0x44004825b030a 0x6e42c641858026 0x3fc2ca458d82f6))) (q (q (w 0xf1c1d7854e8b2b 0x4841da81228a9f 0xaec17885f28c07 0x6b40d345f3845a) (w 0xa6c03d8210834f 0x4142cd41ad853a 0x5dc0e981cc8b37 0x5e42cb46058786)) (q (w 0x41e08381388b2f 0x181e014802b0355 0xbfa120c27d0481 0x28415b460984fa) (w 0xb4119460b851e 0x18361b283d88467 0xf0c0e685bd07b9 0x4422c41cd83a2))))) (q (q (q (q (w 0xb0a307c5530026 0xafc05442c3823a 0xd9c1ec40a9811e 0x184610f829e86cf) (w 0x15da01ec0610079 0x3ac091406183b2 0x154c004860e8c27 0x8d601682348c1f)) (q (w 0x252288c1770a21 0x144c177409580f2 0x122e270848a85df 0x1462158c3c50561) (w 0xda430044e186de 0x18061db860a8a33 0x8721b7c36f0941 0xc0c2e6421d8606))) (q (q (w 0x1ae002806a8943 0xcba055c26d0155 0xf5a016c02b005a 0x182e16e85cd85ce) (w 0x169c10f82d10bbd 0x18561b083168bbf 0xc6c18b82630a75 0x119602684648a77)) (q (w 0xfc229bc1790a6d 0xe4230bc3fd06fa 0xe321b0c36106fa 0x9ea130c39304c2) (w 0x67a13dc2e705d2 0xd411f461983c6 0xf6413383da847f 0x186e0db859684cf)))) (q (q (q (w 0x17661a7816f0bb1 0x4ce1a781050265 0x137230ec3690a99 0x187e0ec84f3010e) (w 0x9d41f881fd0af5 0x187413b83ff0722 0x474201427584e2 0xe7c1398277022a)) (q (w 0x74c0ca4273872e 0x5d40d981968807 0x64c086843e8c43 0x179221fc46d0b2a) (w 0x142423581e304e6 0xfdc21f81af0776 0xf0c26582af0a26 0x154c19b834d0746))) (q (q (w 0x9d41c583d90bb2 0x9c413b83ff03b2 0x13e42a685490c3a 0x9ce08285ea84e3) (w 0x482138c2710a3d 0xa2c10a427581d6 0xbf213bc0ff021a 0x174a062c0c7018a)) (q (w 0x8b415240c78372 0x10fe17885fa855f 0xd7a265c1750ba1 0xbfa124c35d0492) (w 0x158212ec2fd04ba 0x19c09b42ff859a 0x9942f1413780c6 0xa721aec29b053a)))))) (q (q (q (q (q (w 0x8a200ec29b003a 0xdac2d340198032 0x9c402c435f8606 0x536138814c80b3) (w 0x13421b5c2710b45 0x9c400944d184e2 0x4613880108027 0xd12004c2710011)) (q (w 0x9c42bb434584e2 0x616138818489f3 0xbfa030c27100c1 0xba42344271850e) (w 0x14261bf832c85ff 0x14b2289c3f90a69 0x1940b9451f86c6 0x5ce10f851880cb))) (q (q (w 0x14b617483710b31 0x44009800908c5 0x44009821088c7 0x88e112822304b6) (w 0x119a2a4c009021d 0x153600480110026 0xf6a147c28f0755 0xd9418d455387f2)) (q (w 0x6060c082228ac3 0xe3208fc11f0661 0x4c230406780ce 0x522bbc0090022) (w 0x4042ce40158022 0x37c06e80588b33 0x894085831a8b3b 0xad61e282b48217)))) (q (q (q (w 0x522d1c2250b55 0x5617480090026 0x16ae03d80830989 0x17e208fc30b023d) (w 0xf0c1ec45d3877e 0x89c00f84a08bb3 0x1464131851906d2 0xbce13582f2844f)) (q (w 0x11ba2f1c0d90c11 0xe0a2f2c0ff021a 0xda41ee45eb86da 0x14cc17882a48bf7) (w 0x57c3094533841e 0x17c62f884828c13 0x11e20b1c16302fd 0x8b42f8417f842a))) (q (q (w 0x17c6229847088f3 0x177a2a2c5450775 0x74c0c94613869a 0x3c609d80f08c3b) (w 0x134a17fc2e705fd 0xc141ad41d583aa 0x189601380b88c47 0xec10f83510485)) (q (w 0x90e2f281988077 0x11522f2c10d08e9 0x100a22ac10d01fe 0x3fc2f2440382ee) (w 0x8401181a48bcb 0x69608e86188043 0xf9a313c2e70445 0xaec15745ef8bde))))) (q (q (q (q (w 0x166e181859a8577 0x166a314c3070739 0xc142b0459b8696 0x5ec03b81968ac3) (w 0x18ae1d3819680ef 0xa7a316c07f0801 0x87c2b4827784ee 0x87c13b85b48ad3)) (q (w 0x1f4086819a84ef 0x89e11385348c5f 0x1872318c17b0899 0x3fc220461d82ee) (w 0x115608284548883 0x2fe12c83cb017d 0xd6a02fc42d00bd 0x163c22a43cb8732))) (q (q (w 0x4c2216c1d30c3a 0x74c0ea4131806e 0x1666181859883ab 0x9d229bc1750a6d) (w 0x76430d415f82be 0x47e1da811e84eb 0xd7a15ac3ad0569 0xef42a9435f8686)) (q (w 0x17de16885f68aa7 0x182012c02505e5 0xb0423c406187fe 0xbce1a385988583) (w 0x11e600480130989 0x1f603e810d032d 0xeaa262c2230535 0x84214dc29b061a)))) (q (q (q (w 0xc5408f830d803e 0x47e18183430942 0x16661ce862d0bc1 0x18522f0c21f06a2) (w 0x740d64615860a 0x10842f785a8803b 0x1bc16f41ad819a 0x77406d406f856e)) (q (w 0xefc1e084c481b7 0x10fc2ac44c58742 0xf7221fc08f057e 0x15e22f7c3c303a6) (w 0x12dc1ef42bf857e 0x140411884fc896f 0x186e1b483d88af3 0x11e612d801108f1))) (q (q (w 0x99613283710b3d 0x1ba316c363093d 0xdba037c28d05ea 0xef4289428d86c6) (w 0x144e111856c86df 0x9fe137846504fd 0xca611683390651 0x84a232c3c50bf1)) (q (w 0x15b62da80ff021a 0x8522fcc33b08a9 0x1892319c10d01fe 0x24c01246258052) (w 0xf6a012c2a7054a 0x3fc29246358786 0x18de00d807b08de 0x13ba054c0a90a45)))))))) (q (q (q (q (q (q (q (w 0xeb428446398c6e 0x18ee00780848a13 0x39c0e481610289 0xc6a0b0c2b1056a) (w 0xbfc1b882a10c72 0xe7c1d083bf0a5e 0x5d40d883568393 0x5617380148363)) (q (w 0x12c2158c1d10bb1 0x45407842b583b2 0x10bc214819f0386 0xd5e141839281e3) (w 0xe3a297c17908dd 0xcf4098415982b2 0xe3e1a684f88263 0x6b22ecc34d0c51))) (q (q (w 0x3ec10941ad83c6 0x17841a8803b0b66 0x3ee1e285dc8077 0xd46213840f0575) (w 0x82c10280df0299 0x434315831a829b 0xff430d4427844a 0x171e18185c687fb)) (q (w 0xca2232c3ad08c9 0xffc1ec45dd823a 0x18a6003863a8bc3 0x3c04b81630351) (w 0x131a0b1c1b302ea 0x13ca1cec337073a 0x76426e44c783b2 0x18ae1d783ec89e7)))) (q (q (q (w 0x118e1e083bf08c5 0xdb41ef82e90aad 0x1572231c1d908c6 0x76423183d906d2) (w 0x2042ef446387fe 0x15761a685a68aaf 0x149a2abc34d0aad 0xb442cc446388c6)) (q (w 0xb3c14e4527843e 0xe40834599850e 0x177e173828c820f 0x14020a6c1bd0299) (w 0x76c1b3446388c6 0x14dc0d7860686cf 0x125c24784930006 0x14de174825a8a03))) (q (q (w 0x164a303c4c70925 0x4440eb839707fe 0x3424785010c0e 0x15920ebc1270006) (w 0x14041cb81d707fe 0x132c25341d7891e 0x123c0eb84890926 0x34001800b08de)) (q (w 0xb61a1802c83af 0x732015c02b0265 0x78c24a851106d2 0xac24485c303be) (w 0x123c0eb80030016 0x13c02a8053094e 0xdcc0a3402b8842 0x181405f81cb0b7a))))) (q (q (q (q (w 0x78c24a85110786 0x34001800b03be 0x75c02a8053009e 0xf941ba802c817f) (w 0x76401584a9017e 0x334253848f092e 0xb9c12d402b88d6 0x15ec1ed826706ca)) (q (w 0x2c22c81d907f6 0x11bc1e6800d0006 0x34001800b0056 0x14c2c584a7091e) (w 0x952015c04f00aa 0xb600680030016 0x176c19c859b0951 0x2fe253848f0936))) (q (q (w 0x146418e85f908c5 0x2fc10f833706d2 0x162c253848f0016 0x2fe027805500a6) (w 0x189405a81b901c1 0xeec15c802d0102 0x123c2c5802b017e 0x14c02780270052)) (q (w 0xfec2db402780aa 0xae01b847c8053 0xb60b7834f0729 0x12aa027c36f094d) (w 0x13e013804f07ee 0x13c23b82e70a6d 0x13e006800b0006 0x11641b185b9091d)))) (q (q (q (w 0xc00583f7092e 0xe0278027001a 0x118a005c31f0771 0xc7c11a400d8686) (w 0x13e1818462804f 0x118a029c30908c5 0xcac231405586fe 0x3861988462817f)) (q (w 0x118a099c32d08c5 0xcd42314147865e 0x49618f8124839b 0x118a091c31f0245) (w 0xed423141d78692 0x95618f8352846b 0x118a12dc34708c5 0xecc23143038696))) (q (q (w 0xcae1d684628613 0x118a185c30b08c5 0xe04231432d86f6 0x8c61188462865f) (w 0x118a159c2b308c5 0xc7c03543318b6a 0xcd620f846280d7 0x118a10ec21d08c5)) (q (w 0x128423143438a32 0xd262ff8462868f 0x118a1a5c57108c5 0xc7c304435386be) (w 0xdce2cf846286bf 0x118a0b9c17308c5 0x166c231437b8ba6 0x89e113846286ff)))))) (q (q (q (q (q (w 0x118a13bc27708c5 0x47c23142f385e6 0x9961328462823f 0x118a1c0c50908c5) (w 0x15b4231416182c2 0xeb62328462872b 0x58a1d9c5c708c5 0xc7c1ce4163863e)) (q (w 0xdd417683e8863f 0x2240e68467056e 0x16a42e18559022a 0x84c21080cd0c32) (w 0xc0f18215042e 0xed60e98634873b 0x162156c2cd0559 0xc20040598006))) (q (q (w 0xdae001836a8773 0x13420aec00302b9 0xc0c143e98006 0x85600182148307) (w 0x85a12bc00304ad 0xc10842178006 0x2f600180bc8423 0x179a1a2c0030689)) (q (w 0xc0be44018006 0x107e00185aa82fb 0x5fa22cc0030b39 0xc2b4417f8006) (w 0x9de001827688c7 0x47a00ec0030039 0xc01d411f8006 0xc36001830c8077)))) (q (q (q (w 0x18ca0d6c0030359 0xc29344658006 0xe001814c88cf 0x53614383090755) (w 0xaa223ec1b90ba9 0x26c0d342a9888a 0x82c0b883e88137 0x1162105c1b5040e)) (q (w 0x7b6105820503da 0xea1f4c3ff0b95 0xf4c104403b85a2 0xcb41ad42038406) (w 0x9ca029c3bf00a6 0xb341594209860e 0x6cc0ba807c8567 0x12261b4834680fb))) (q (q (w 0x182247c33f0b89 0x3741b54493801a 0x13c1c041ed83da 0xc1c10b4381801a) (w 0x125e2a78222892b 0x157213bc2d104ed 0x8ac070449b809e 0x87c16883b881c3)) (q (w 0x3c60f180f08773 0xf041df82230391 0x9ac13783248393 0xd341dc85a684d7) (w 0x40608083b2864b 0x7441ff816f0005 0x8761b8821c8007 0x9bc1de83e30aa1))))) (q (q (q (q (w 0xd942d343b384da 0x129e19685b08943 0x144a0f6c1b503d9 0xcf401544a984a2) (w 0x13dc249851c8057 0x9141258049094a 0x11e12680470096 0x102c13540498676)) (q (w 0x152a023c0470902 0xecc2a8804b87fa 0x9b4137804707c6 0x13dc0ec84c90092) (w 0xb7402540478a3a 0xffc02383f70aa2 0x11e27b851d03b2 0x40c2e480830a8d))) (q (q (w 0x13dc28e81d9008e 0x10f423685468093 0x6dc13a81d90092 0x11e27b80470a3a) (w 0x125a024c2310559 0x12e14383ad009e 0x82a03bc10500ed 0x1ac30f41ed83da)) (q (w 0x1522035c4dd031e 0xda418a420b8026 0x88c1cf834f0463 0x8c2122c3bf0782) (w 0xefc1e08223073e 0xf041df849e8497 0x2417482a0849b 0xf041df83a10036)))) (q (q (q (w 0xc6c07f84f484d7 0xe7c1df83c10446 0x13d2136c24d069a 0x4417482a100f6) (w 0x9ac1a6826d0892 0xe841cf824d0636 0x8c41df83c10446 0xefc1e08223073e)) (q (w 0x17942c482c68463 0x11ac239839d080e 0x11f424383f7091e 0x128c237838303b2) (w 0xe8c008801305de 0x9141e683c3072e 0xf04111826b0462 0x15142be4231877e))) (q (q (w 0x13f40d582f109d6 0x18a405882cf015a 0x13b408783f701ca 0xf0c1cb83a303b6) (w 0x92c19b8245079a 0x64426282b904d6 0xe8411882e90542 0x7241df83c10446)) (q (w 0x2c631c82a0815b 0xefc1e082230742 0xf7c1ff823105d2 0xc4411882e9015a) (w 0x127c18d40ad8496 0xefc1cf8223015a 0xefc19940ad8782 0x14e20c8c0ad0782))))))) (q (q (q (q (q (q (w 0xdc418d8263015a 0x5520c8c191073e 0x59408d81e506ee 0x15fc015411b827a) (w 0x34035850b034a 0xf0c28a80f3079a 0x3fc23b858d0972 0x2b426681d9021a)) (q (w 0x1502035c191020a 0x184056806b069a 0x14007810e80c3 0x2b403084fa80d7) (w 0x43e072812280c3 0x132045c0470115 0x11c127404d808e 0x11e023840882ab))) (q (q (w 0x18603080ad0a41 0x122014c3bd0051 0xeaa024c309050e 0x140a056c175046a) (w 0x1841b483d903b2 0x67a0c8c529096a 0x72608e802b0afe 0x3dc0b281670115)) (q (w 0xdc015813101ea 0x18430d40f5823a 0x18429a40f783b2 0x55c1e580fa82cb) (w 0x3dc2aa40fb82b6 0x18bc23b41578a42 0x6e40adc5950b1e 0x1de0dd807683cb)))) (q (q (q (w 0x1f409a816b0249 0x6ec0038039020e 0x41430a4039820a 0x4ce0278132820f) (w 0xa3a09ac2cf0b45 0x36412e416b82f6 0x50412483588463 0x31406181c50286)) (q (w 0xbea00bc041002e 0x552020c58100ba 0xb8c20c8435002e 0x4118821b0082) (w 0x51c21b83750866 0x94152822b045e 0x114c29982a70122 0x334217841b081e))) (q (q (w 0x52c24284830902 0xcfc0958129025a 0xbc415e82a3066e 0x47408a802307ee) (w 0x52a000c1170232 0xd0200bc3f7019a 0x4f4023402388be 0x17b40e184d9027e)) (q (w 0x10bc0ee81d903a6 0xffc0b24025839e 0x9427f84ef0083 0x17ea010c4290042) (w 0x11e27f802580c2 0x66c2cb810302fd 0x15540dd808108da 0x11c01284cf097a))))) (q (q (q (q (w 0x14cc17082e50042 0x103c0d080930546 0x67c1dd80010906 0xaf40a584850852) (w 0xfdc21f801708d6 0x8bc21880228043 0x8417d82390047 0xa941918001089e)) (q (w 0xeec1788483081e 0x52c2428429033e 0xfdc15e801708d6 0x10e422182688043) (w 0x113c17d8239045e 0x120c20782a50646 0x10a40cf83bb05e2 0x11ac15e814b090a))) (q (q (w 0x8412383f7002e 0x8a010c02105c6 0x419180210bc6 0x10a4207819f054a) (w 0xeec0a584850906 0xfdc00b844f08d6 0x14c2000c2f1057a 0xffc07b401783a6)) (q (w 0x41420f85548043 0xf0c30e84030b2e 0x1614259402382ee 0x8e00b8023036e) (w 0x8c258800309dd 0x133c0dc842c8007 0xc26084ad0986 0xd8c00a40038bda)))) (q (q (q (w 0x12e41ff82b10c6a 0x78c001402383a2 0x674151800b0002 0x11f40f2400387c2) (w 0x13e2012c1d102ee 0x11f2023c1d107fe 0x17627f855502ee 0x94023834d09e9)) (q (w 0x155a011c02300ba 0x148428d852503d2 0x17b401184ef0966 0xeec23584450576) (w 0xaf41fb80030676 0xe00081e305e2 0x68c1dd83210b81 0x15d4214846b08fe))) (q (q (w 0xfdc153844b088a 0xc04782f1057a 0x12cc0db84ac8007 0x7a41a340258b0a) (w 0x14ac2f040478a4a 0xac416b862c80bb 0x5dc1ff81d10c6a 0x2461e181d100ba)) (q (w 0xcb40a3837f02bd 0x5dc11982ff0396 0x342ae85ef002e 0x7a429084ef009e) (w 0xa8c0ce80910a4a 0xfcc1dd40918786 0xc04885ec8127 0x600081e303be)))))) (q (q (q (q (q (w 0xdd419083090265 0x852001c115066e 0xb5417b40918516 0x26e0f7809a8187) (w 0x69a062c0790b0d 0xe6c3018073019e 0x8d2007c00f00ae 0x1ce0d381a9021e)) (q (w 0x16fa067c2e70b5d 0x177c1ec411781fe 0x4661de83f90aa6 0x139a094c2e90915) (w 0x131c2368117822e 0x136427181af03b2 0xcfc097412b89a6 0x138403083d8825b))) (q (q (w 0x4ce03083da825f 0x37e06f817100d1 0x4f62cc808109a5 0x136209fc00109d1) (w 0x135400084e90052 0x134c09e84e50256 0x13541b7813e827b 0x11940cc413f8256)) (q (w 0x113407683808283 0x1bc013804b00e2 0xb4c17a83af05be 0x894095813d046e) (w 0x592025c3c70512 0xce42e2806f87ea 0x12e025845080e3 0x8b403882a908d5)))) (q (q (q (w 0xcac1d784e5011e 0x134a076c12b09aa 0x761448307003a 0x1b422681790109) (w 0xa5c076801d0756 0x12bc16283c70096 0x761448225027a 0xce425f837f09a5)) (q (w 0x22a025c5c5091e 0x16c11e80e30062 0xadc05d822b038e 0xc0a982ed05be) (w 0x18641f283e70112 0x10ac066840d0342 0x12c23584710842 0x78c09f84e509b6))) (q (q (w 0xe037812b09aa 0x135a018c1790c61 0xe8c05e80038006 0xf740ea800280b7) (w 0x16c03083ab061e 0x86409e84af058a 0x742748289044a 0xaac1fb81ac8007)) (q (w 0x2ec038837908d6 0xa2411b842f038a 0x78c09f84e50612 0x4f4257812b09aa) (w 0x16c0e785fa80b7 0x1bc0258473072e 0x17ea02dc13d095e 0x13a402d84d703aa))))) (q (q (q (q (w 0x88c0018397003a 0x13642e884be8007 0x1ec22682c702f2 0x11cc20380750106) (w 0xa8426983f70096 0x13a409f84e5050e 0x4f4257800306de 0x30c1f8400389ce)) (q (w 0x7602b81f30c56 0x12e1108083053d 0x462018c3a90062 0x4274805b83b2) (w 0x4ac26a82cd09ca 0x1362036c4d309b2 0x135400084e900b6 0x136202dc4d30256))) (q (q (w 0x64a037c4d303b2 0xc6018846d022e 0x1ec0c785d90899 0x1bc01884e708c6) (w 0x16c27282870096 0x4a2018c4d300da 0xa341ec83df077e 0xa02dc4d907fe)) (q (w 0x76402d825905ce 0x134c01884df09b2 0x71424c857c8007 0xc271403183c6) (w 0x13ac00084fc8007 0x1b61df860c80b7 0x161a037c1df0405 0xb4c050860101a2)))) (q (q (q (w 0x13c10b802702c6 0x1c60ba8399060e 0x9e40d3815900e5 0x3fc0bf8447012e) (w 0xdd40cb81df0626 0x17cc0d982c107ce 0x148c169822d05e2 0x1c405683ab076e)) (q (w 0x87c112851b067e 0xa7415082b90432 0x1c60d884c302ea 0xaf418f8093055d) (w 0x8cc08f851b05e2 0xa2c232855d0a46 0x6c403883a5050e 0x6942b7848e80e3))) (q (q (w 0x1ce139814d0986 0x11ac21580cd0061 0x13c0c083390b8a 0xc614380730732) (w 0xc40bc817b02fd 0x146c15084b3044a 0x148c2d282870b32 0xfe403885050002)) (q (w 0x2a2018c3f5096a 0x101c0788529075e 0x1c61fa85c508e6 0x130c15283f3091d) (w 0xb2c1fa82f10412 0xedc291822d0a52 0x1c428280ad0762 0x87c149851b0536))))))))) (q (q (q (q (q (q (q (q (w 0xc1c29f8337052e 0x62c259846f0882 0x20403d80830c6e 0x73c00b803100ea) (w 0x13bc1e883cf07a6 0xebc29140318a4a 0x130c0d285dd0a52 0x108422b8047069e)) (q (w 0x146c16283bb08d6 0x3ec0324071866e 0xbc13c80b506c2 0xbe1be823d0476) (w 0xbc21d84570651 0x47411685fd0112 0xebc26181c10a46 0xfdc0238529069e))) (q (q (w 0x10040c3818100e2 0xc5c19b84ef002e 0xb9c28d82c5033a 0xa5410c82ff060a) (w 0x1841eb82990522 0x2dc01e80b8805f 0x2642fe8522807b 0x47428d803d0112)) (q (w 0xebc294403d8986 0xb0c0e4852303c6 0x130c28d803d0966 0x11e0338284807b) (w 0x602032c4a7065a 0x6340c48257007a 0x13bc00b810501fe 0x194079822500c2)))) (q (q (q (w 0xa4414c802f0626 0xb9c28d82c5052a 0x1841eb82ff05d2 0x14a40008522805f) (w 0x51201ec161029a 0x161c1ad80c100ae 0x17f4005808906fa 0x1ca005c19d0546)) (q (w 0xb3c29484b307ee 0x4740058523075e 0xa2c14f83ab007a 0x62408684c304ae) (w 0x5c0e9810501fe 0xbc18d863909de 0xb1417382ff060a 0x2e28d806107ae))) (q (q (w 0x16b418e82ff0161 0x5e10f81e9069a 0xa2c18d846509dd 0x7a410f8017074a) (w 0xbe0ee84ee802f 0x7a4030803107ad 0xf4c017800a807b 0x2e0f48017007a)) (q (w 0xfa200bc1db0005 0xd8c2f5402f85d2 0x15e0308226807b 0x14403185a10249) (w 0x85a028c285026e 0x4410940678616 0x51a038c0130012 0xd2419683090466))))) (q (q (q (q (w 0x594313805680e7 0x182c1c140858686 0x13ec295808b8a5a 0x22a049c3e109fe) (w 0x18e40ca408b87c2 0x1b400a40a18326 0x36c001406d8266 0x2c608480028153)) (q (w 0x2d62db81d9096d 0x1b205bc3050ab9 0x12f425983ff056a 0x774001406d8972) (w 0x5405a84b08173 0x15941df83ff0972 0xc9a00ac3ff097a 0x47419d846b08ae))) (q (q (w 0x16e4173862c816b 0x2ee292855f0052 0xeec27f855507ee 0x1b419d82c9016a) (w 0x105422b8572817b 0xfd40ab40cd8676 0x5a2068c3bb09f6 0x22c281404d809a)) (q (w 0xc6c1d3830508f6 0xcc12080750432 0x49c00184e1009a 0x83411e4033806e) (w 0x3cc01980f5041e 0xdc098802b029e 0xae046811d033a 0xda407b800b07b1)))) (q (q (q (w 0x14ac05b403380c2 0x64401984f50126 0x12442e181a30056 0x116c2038429081a) (w 0x15cc1fa83f708ba 0x33405a80d10776 0x67403680bd0592 0x55a015c11d0676)) (q (w 0xaec27e40338066 0x157431582ed09ea 0x13bc182837d0c2e 0x13ec28180930a56) (w 0x1552019c0610066 0x77c01984ff0176 0x116c214840f0b86 0x15cc1fa83f708ba))) (q (q (w 0x72026c33b0776 0x81422c80dd02ba 0x76401481b9040e 0x7629283bd07f6) (w 0x15ca026c0b50099 0x1b619d84250816 0x168c192408b8b86 0x146c29181e9050e)) (q (w 0x29c01185250a42 0x13fc00e855e8047 0x69400ec4b50066 0x116c20780230bda) (w 0xae4015833b0ae6 0x1b402682bd058a 0xa7a011c08b03be 0x6e4040856708ca)))))) (q (q (q (q (q (w 0xe942fb83b88057 0x1360b3827e8067 0x99c1ec83630c1d 0x55a036c1d905ba) (w 0xb741ed806d05ce 0x186428184b503b2 0x1b62358421023a 0x6fc06180cb040d)) (q (w 0x67415a801507b6 0xb84014408b824e 0x23c06b84fd05fa 0xfc425d82ed0116) (w 0xdd41de83fb0c56 0x68c23884530046 0x10842e181df023a 0x18aa014c06d08d6))) (q (q (w 0x23c1de8523096a 0xdd401484b303ce 0x4740d186190046 0x11ac21085c303be) (w 0x1864222801c8053 0x47421085c303be 0x84200ec46b0052 0x16342ca802b044a)) (q (w 0x18402e81b902b6 0x5e402584608053 0x150c2c680c7050e 0xa427f85550ab6) (w 0xd6c07382568053 0x168c1c1831b00f2 0xba417383d50c22 0x9c410f8033050e)))) (q (q (q (w 0x13fc27a84fd00c2 0xaf401481d909f6 0x8c15c8375058a 0xae16484b08053) (w 0xac00a833b0a79 0xeec014833b0776 0x14f200ac33b003a 0x54259833b003a)) (q (w 0x146c00584628053 0x5415c80810a4a 0x741dd82c50052 0x148400a84ef0676) (w 0x84414f4015802a 0xa60a48144803b 0x112025c1490221 0x52408940458292))) (q (q (w 0x22e07e800280db 0xa046c5cf0005 0x5242b5408f85e6 0x2d61a980028127) (w 0xa05bc34b0005 0x40400140bb86ce 0x1ae0a4806a817b 0xa063c1490415)) (q (w 0xefc05d40038216 0x2c4270831a8177 0x3360c8855e8197 0x3460bd807b0119) (w 0x20c00183a70119 0x36e1748576811b 0xefc1e0812f0152 0x155427080b907b2))))) (q (q (q (q (w 0xaca054c0b9025e 0x13841a340dd850e 0x3b6145846481c7 0xec03c828b0bd1) (w 0x11540cb403b843e 0x3d620282a481e3 0x20430880ed08cd 0xdd411a80be81db)) (q (w 0x3ee19d84ce81ef 0x15e207ec32f0719 0xe2a080c4eb0002 0x94c2544047808e) (w 0xce019803a8213 0x14a01dc3650c45 0x6d404d405386c6 0xee1df803a8137))) (q (q (w 0x1282041c083084d 0xd3c083410b860a 0x3b616880ec820f 0x50201cc34f0071) (w 0x27c007410d8752 0x1360a8804c801f 0x33204fc3c90199 0xebc06641118762)) (q (w 0x45e1e280cc8227 0x33208cc3c70199 0xfec066411f8656 0x4a60fb80cc824b) (w 0x33202ac0550199 0x7c4066412b86fa 0x4c60f580cc825f 0x332099c2f50199)))) (q (q (q (w 0x7cc066413783f2 0x4fe0fa80cc827b 0x3320a0c3850199 0xfb4066414387e2) (w 0x5261f780cc828b 0xbe2066c3eb0199 0x53e069814b87c2 0x13fa094c1290289)) (q (w 0x75c1ab41518082 0x3be077802882a7 0x15e1ff80570aa9 0xda4006826500c9) (w 0x13fa032c061010a 0x2161ff806503b2 0xb9c283803d07b1 0x36a01ec49d05d2))) (q (q (w 0x1942b183df077e 0xffc02b8085007a 0x15c04285f50c5a 0x18b41ef405787fe) (w 0xefc2bb40858bea 0x21417485f5071e 0x12206dc3ff00ae 0xf2024c0dd029e)) (q (w 0x1534000827b015a 0x4c04880670092 0xf641b180110012 0x17d404282e901b6) (w 0xb6201ec05707fe 0x24c04340858616 0x1552043c1930b22 0x15c1ff838f007a))))))) (q (q (q (q (q (q (w 0x2462f882be807b 0x24e01e81d909f5 0x15c01e81d90201 0x14c19a80eb028e) (w 0xba40eb8013065a 0x36e02b809305ce 0x11d403380f70b05 0xfdc1788001057a)) (q (w 0x153400480710022 0x74406d802900a6 0x75c01e82e1002e 0x24c173804905d2) (w 0x3f2024c27900ae 0x129c2bb40db82da 0xba417380db0092 0xffc1ea809302e6))) (q (q (w 0x54401e805703ae 0x13ea01ec03d03b2 0x4e400f801b0b76 0x51c042812100da) (w 0x61416d81330466 0x9841c9836300c6 0x4bc09880cd071a 0x4f402c815300ca)) (q (w 0x76400b813f06d6 0x104c02a814503f6 0x7e01e811f07fe 0x1fc057804501bd) (w 0x16ec00c80b28093 0x182c16983890092 0xffc05284fb06ba 0x16ea00cc2510826)))) (q (q (q (w 0x1a401f84fb00f2 0x11411483d70712 0xb6c0998019000a 0x334097825105aa) (w 0x4f402c815300ca 0x76400b813f06d6 0x1540a281ff03f6 0xf408f83ff0826)) (q (w 0xe42002c01f0606 0xdea00cc36d0502 0xa1c0c2805301de 0x76400282f709f6) (w 0x4bc09880cd002e 0xdac09e80590032 0x47c2098145027e 0x161ff803d00aa))) (q (q (w 0x17d41ec83630309 0x7341818120802f 0x440098067017e 0x13ea004c00900e2) (w 0x640978131002e 0x4fc1b5813d00b2 0x15408f8413028a 0x1600283ff007a)) (q (w 0x158c16a83630011 0x16400c80050b6e 0x4fc09e812f06d6 0x104c02a8145019a) (w 0x161ff803d023e 0x46408b8071017d 0x522004c11f073e 0x2b2008c111025e))))) (q (q (q (q (w 0x4f402c4013809e 0x5d42eb4017827e 0x7e08881288033 0xf608881370289) (w 0xaf406b80910775 0x44258803f87ee 0x4604d81a701a6 0xe1c173803b0445)) (q (w 0xc1c29f83170a76 0xd7c0878123000e 0x5b410081fd0022 0x8419d812706d6) (w 0x1e1b483d902ca 0xa44112817d0301 0x1161ff80ba8023 0xc0417e811b0155))) (q (q (w 0x12623880a308a6 0x13f411682f101e9 0x12424784b1013a 0xb14013848d09e2) (w 0x12600a84eb09ea 0x1c160806f07cd 0x6d404e84fd05e2 0x12406a80d70962)) (q (w 0x9c27a83ff05c2 0x1e002801509d6 0x4ac013c1110289 0x542758007025e) (w 0x1402283bf06aa 0x13bc1ff82b109da 0xbac1b183050aba 0x9a003c25904a6)))) (q (q (q (w 0x10c02f4027825e 0xd413e823f01b2 0x8b40f0804d04fe 0x30c27e83510192) (w 0x5140a1811305da 0x10740e14035891a 0xd40ef819f0846 0xb1412a803b0276)) (q (w 0x1141aa84f5008e 0x49c1ec81cf0676 0x8c1b182b109da 0x4ac01384eb023a) (w 0x13bc00283bf07fe 0xa0c1c8402384a6 0x13fa00bc01703fa 0x5c0a283990aba))) (q (q (w 0xffc1ec812b0046 0x13bc1b183bf05d6 0x13fa00bc25904a6 0x1e00b83f7000e) (w 0x2a200bc5f309f9 0x3e42304023896a 0xb9c2aa40278206 0xf642db80358c5a)) (q (w 0xffc0ec83a30087 0x1ec2aa40458a4a 0x6dc2c88193004e 0x9e022852503b2) (w 0x2242b183970355 0x12c208862d01ca 0x6c06a82c90bea 0xd1425e8075010e)))))) (q (q (q (q (q (w 0x7b427981af098e 0x3ec02283ff03b2 0xac200dc525000a 0x5428b83b5006a) (w 0x9c267801b0a1a 0x6e29283ff000a 0x6c1fb84130085 0x6e29281d907fe)) (q (w 0x149400d83ff0151 0x9e1e085cc8037 0x7a00dc01b09fd 0x50401e401f813e) (w 0x1e0038382806b 0xf61ec85f50a3d 0xe0a021c1790421 0x1161c680270256))) (q (q (w 0x138405e80b70981 0xa2c1ca40478036 0x2fc0a683ab0466 0x3402a81090012) (w 0x2600d811f009e 0x1dc18c8043032d 0x96c2d981bb020a 0x10e00d8081009e)) (q (w 0x5e411981350425 0x3b405f83a902f6 0x13c00680550012 0x9da004c01b023e) (w 0x382024c01b0102 0x864096823d022a 0xdcc0798037067e 0x2d427080e309ea)))) (q (q (q (w 0x3401584b1009e 0x11c42068473082e 0x6a01bc0470036 0x41400d4047843e) (w 0x1361b4801a8097 0x6a02ac34f0035 0xd3400d4057860a 0x17e07f801a80b3)) (q (w 0x6a031c1650035 0x168c00d40678686 0x1b60b9801a80d3 0x6a037c5610035) (w 0x90c00d40718c26 0x1e6232801a80eb 0x6a03dc0830035 0x3400d407f862a))) (q (q (w 0x20e198801a801b 0x6a027c04f0035 0x122400d40858926 0x22610e801a810f) (w 0x6a03ec07d0035 0x1dc00d40918216 0x24e083801a80ef 0x6a04dc5fb0035)) (q (w 0x8400d40398072 0x186030801a8043 0x6a005c00b0035 0x43400d409d8936) (w 0xe001801a813f 0x6a047c08f0035 0x32c00d40a38162 0xce019801a814b))))) (q (q (q (q (w 0x6a054c0f10035 0x23400d40ab81a2 0xb6016801a811b 0x6a01dc03b0035) (w 0x10400d40ad8212 0x4e009801a8083 0x6a057c4950035 0x4400d406580ca)) (q (w 0x84414c808a8023 0x18405c80ab07ba 0xc2401b401b89c2 0x13d4000848f09fa) (w 0x23c1fb84eb0982 0x12ca01bc4e1013a 0x21c0518037000a 0x22e0058504806f))) (q (q (w 0x12c047c00509dd 0xc34033404b810e 0x1ae03580e900cf 0x13c035814d09f9) (w 0xdc275800100c2 0x19a01bc04b010e 0x184027830902d6 0x214291404b80be)) (q (w 0x1412025c0010096 0x21c01b804b010a 0xc00d80a4806f 0x12d4032400389c2) (w 0xde01b806d0037 0x4c1458079010d 0x4e00284ef00c2 0xc2774037806e)))) (q (q (q (w 0x31a025c005009e 0x20c0448091019e 0xdc02382d103ae 0x5e400e404b8096) (w 0x1a4047808102d6 0xb3c1848287029a 0x16c0308037009e 0x14c0af8072803b)) (q (w 0x19e01883dc80a7 0x14c234406980c2 0x194056806905ce 0x124027804d001a) (w 0x1400e80370086 0xdc019804a801b 0xdc004800d0036 0x13b2004c013001a))) (q (q (w 0x1482006c4eb035a 0x11e2002c009000a 0x261cf83a700ae 0x13ac260801509d9) (w 0xe640044013800a 0x6e145809e8013 0xbc03f80270011 0x2603083ff009a)) (q (w 0x7627d804700b2 0xc055808d015d 0x8400e400389c2 0x2414a800c803b) (w 0x17402a81d10082 0x11ac1438061003a 0x16c1fb83390776 0x7427d84f50056)))))))) (q (q (q (q (w 0x74402e400d800a 0x4e03083f70026 0x144016400d801a 0x1541ff816f005e) (w 0x14030801d0a56 0x3427d8013037a 0xdd41db8016801b 0x241c680270022)) (q (w 0x14ac1ff804102de 0x7427a806100aa 0x7427a8339000a 0x9c0034009800a) (w 0x14ac1ff8041005e 0x24260800780c2 0x13ea004c4fb001a 0x5bc016825f008a))) (q (q (w 0x24092804d00aa 0x1c27d40098082 0x1e01080090982 0xc4031400989de) (w 0x24c17f800d8136 0xa009c00700c2 0x144405040038172 0x70404581a500f6)) (q (w 0x1400384c30a0a 0x148c1438018802f 0xb8417f803f00ae 0x14003833b00c2) (w 0x11ac2108017001a 0x4c261833b0776 0xfdc0048061009a 0x1400384b30592)))) (q (q (q (w 0x13ba006c0070a42 0x5e003800d0046 0x7c01d80e70051 0x44095803500de) (w 0x9c04582ff0222 0x12d4026803d00c6 0x34008c00700c2 0x360038521002e)) (q (w 0x14bc0544017814e 0x9426180770072 0x5c002800d000e 0x1840338062802f) (w 0x52c0c14019800e 0xb3c03a8099012a 0x6c287852302ee 0x20400580150002))) (q (q (w 0x1c00683f70012 0x3c0604001800a 0x11bc0b18097018a 0x1f4310840300be) (w 0x428281b302ea 0x5c038801905ce 0x20400881e90026 0x1400680090006)) (w 0x1c2904001800e 0x2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2472822 : (runProg 5 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h14 h28 h32 h48 h56 h58 h60 h120 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1643,Z3319,(R (R u1 Z18 1) u5 5)⟩,⟨Z482,(R u120 Z2053 120),Z3884,Z482⟩,⟨Z903,(R u48 Z2461 48),(R Z4029 u26 26),Z903⟩,⟨(R u121 Z1279 121),(R u120 Z2839 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1753,Z3572,(R u7 (R u1 Z99 1) 7)⟩,⟨Z535,(R Z2168 u122 122),(R Z3922 u42 42),Z535⟩,⟨Z964,Z2601,(R (R Z4070 u32 32) u42 42),Z964⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2940 121),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u14 Z258 14),Z1844,Z3663,(R u14 Z258 14)⟩,⟨(R (R Z649 u69 69) u78 78),(R u60 Z2231 60),(R Z3981 u26 26),(R (R Z649 u69 69) u78 78)⟩,⟨(R Z1044 u5 5),(R (R Z2670 u50 50) u56 56),(R Z4105 u42 42),(R Z1044 u5 5)⟩,⟨(R Z1445 u124 124),(R u126 (R u121 Z3137 121) 126),(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1934 101),Z3806,(R u71 Z365 71)⟩,⟨(R (R Z808 u78 78) u112 112),Z2329,Z4007,(R (R Z808 u78 78) u112 112)⟩,⟨(R u71 Z1169 71),(R u120 Z2780 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1564,Z3211,Z1564,Z1564⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1657,Z3384,(R u65 Z23 65)⟩,⟨Z493,(R u121 Z2096 121),Z3900,Z493⟩,⟨Z908,(R u121 Z2525 121),Z4040,Z908⟩,⟨Z1319,(R u120 Z2897 120),Z1319,Z1319⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1761,Z3579,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z569 u28 28),(R (R Z2194 u41 41) u59 59),Z3930,(R Z569 u28 28)⟩,⟨Z974,(R (R Z2618 u49 49) u59 59),(R Z4078 u32 32),Z974⟩,⟨Z1390,(R u121 Z2944 121),Z1390,Z1390⟩⟩,⟨⟨(R u7 Z315 7),(R u37 Z1876 37),Z3722,(R u7 Z315 7)⟩,⟨Z705,(R u60 (R u48 Z2242 48) 60),Z3988,Z705⟩,⟨Z1076,(R u120 Z2679 120),(R Z4115 u42 42),Z1076⟩,⟨Z1475,(R u121 Z3144 121),Z1475,Z1475⟩⟩,⟨⟨Z386,(R u37 (R u7 Z1962 7) 37),Z3854,Z386⟩,⟨(R u65 Z845 65),(R u126 Z2372 126),Z4016,(R u65 Z845 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R u126 (R u120 Z2790 120) 126),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z1582,(R (R Z3237 u59 59) u61 61),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u65 Z1692 65) 101),Z3437,(R u65 Z32 65)⟩,⟨Z509,Z2148,Z3905,Z509⟩,⟨Z913,Z2580,Z4052,Z913⟩,⟨Z1331,(R u120 Z2909 120),Z1331,Z1331⟩⟩,⟨⟨Z156,Z1799,Z3620,Z156⟩,⟨Z588,Z2219,(R Z3942 u26 26),Z588⟩,⟨(R Z995 u28 28),Z2644,(R Z4086 u42 42),(R Z995 u28 28)⟩,⟨Z1422,(R u121 Z3038 121),Z1422,Z1422⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1891 101),Z3760,(R u71 Z321 71)⟩,⟨(R u71 Z746 71),Z2264,Z3994,(R u71 Z746 71)⟩,⟨(R u7 Z1139 7),Z2689,Z4130,(R u7 Z1139 7)⟩,⟨(R u126 Z1530 126),(R u126 Z3199 126),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R u65 Z430 65),(R u101 (R u71 Z1988 71) 101),Z3863,(R u65 Z430 65)⟩,⟨Z859,(R u48 Z2388 48),(R Z4020 u26 26),Z859⟩,⟨(R u120 Z1228 120),(R u126 Z2796 126),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1586,Z3261,Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1712,Z3519,(R u65 Z65 65)⟩,⟨Z523,Z2161,Z3914,Z523⟩,⟨Z922,(R Z2591 u122 122),(R Z4066 u32 32),Z922⟩,⟨(R Z1339 u122 122),(R u121 Z2936 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z181,Z1824,Z3645,Z181⟩,⟨Z596,Z2223,(R Z3951 u42 42),Z596⟩,⟨Z1022,(R u60 Z2655 60),(R Z4092 u50 50),Z1022⟩,⟨Z1432,(R Z3050 u124 124),Z1432,Z1432⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1901 101),Z3789,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u48 (R u14 Z773 14) 48),(R u101 Z2311 101),(R Z4002 u32 32),(R u48 (R u14 Z773 14) 48)⟩,⟨(R u71 Z1161 71),(R (R Z2722 u49 49) u61 61),(R Z4139 u42 42),(R u71 Z1161 71)⟩,⟨(R u126 Z1539 126),(R u126 (R Z3206 u122 122) 126),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨Z470,Z2011,Z3875,Z470⟩,⟨Z892,(R Z2432 u112 112),(R Z4024 u26 26),Z892⟩,⟨(R u121 Z1270 121),(R Z2830 u56 56),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1597,(R u126 (R u120 Z3292 120) 126),Z1597,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1653,Z3329,(R u65 Z19 65)⟩,⟨Z486,(R u120 Z2056 120),Z3885,Z486⟩,⟨Z904,(R u121 Z2516 121),(R Z4033 u26 26),Z904⟩,⟨(R u121 Z1280 121),Z2843,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1755,Z3574,(R u7 (R u1 Z100 1) 7)⟩,⟨Z540,Z2170,Z3924,Z540⟩,⟨Z966,Z2604,(R Z4071 u32 32),Z966⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z2941 121),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u14 Z261 14),Z1868,Z3691,(R u14 Z261 14)⟩,⟨(R u14 Z659 14),Z2232,(R Z3984 u32 32),(R u14 Z659 14)⟩,⟨(R Z1049 u5 5),(R u120 Z2674 120),(R Z4108 u50 50),(R Z1049 u5 5)⟩,⟨(R (R Z1469 u25 25) u61 61),(R u126 (R u121 Z3138 121) 126),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1936 101),Z3811,(R u71 Z367 71)⟩,⟨(R u1 Z823 1),(R u48 (R u14 Z2333 14) 48),(R Z4008 u42 42),(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),(R u126 (R u120 Z2781 120) 126),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1566,(R (R Z3232 u59 59) u61 61),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1658,Z3385,(R u65 Z25 65)⟩,⟨Z496,(R u121 Z2100 121),Z3902,Z496⟩,⟨Z909,(R u121 Z2529 121),(R Z4041 u42 42),Z909⟩,⟨Z1320,(R u120 Z2906 120),Z1320,Z1320⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1765,Z3589,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z572 u28 28),Z2202,Z3938,(R Z572 u28 28)⟩,⟨Z977,Z2641,Z4080,Z977⟩,⟨Z1391,(R (R u121 Z2945 121) u122 122),Z1391,Z1391⟩⟩,⟨⟨(R u7 Z316 7),(R u37 Z1879 37),Z3724,(R u7 Z316 7)⟩,⟨(R u71 Z740 71),(R u60 Z2243 60),Z3989,(R u71 Z740 71)⟩,⟨Z1097,(R u120 Z2680 120),(R Z4120 u50 50),Z1097⟩,⟨Z1495,(R u121 Z3149 121),Z1495,Z1495⟩⟩,⟨⟨(R u65 Z415 65),(R u37 (R u7 Z1971 7) 37),Z3858,(R u65 Z415 65)⟩,⟨(R u65 Z849 65),(R (R Z2377 u78 78) u112 112),(R Z4017 u26 26),(R u65 Z849 65)⟩,⟨(R u120 Z1215 120),(R u120 Z2792 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1583,Z3258,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 (R u65 Z1698 65) 101),Z3439,(R u65 Z33 65)⟩,⟨Z512,Z2152,Z3906,Z512⟩,⟨Z915,Z2583,Z4055,Z915⟩,⟨(R Z1336 u122 122),(R u120 Z2910 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z158,Z1813,Z3633,Z158⟩,⟨Z593,Z2220,(R Z3945 u32 32),Z593⟩,⟨Z1018,Z2645,Z4087,Z1018⟩,⟨Z1423,(R u121 Z3039 121),Z1423,Z1423⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1892 101),Z3762,(R u71 Z327 71)⟩,⟨(R u71 Z749 71),(R (R Z2274 u112 112) u124 124),(R Z3999 u26 26),(R u71 Z749 71)⟩,⟨(R u7 Z1148 7),(R Z2697 u124 124),Z4131,(R u7 Z1148 7)⟩,⟨(R u126 Z1533 126),(R u126 Z3200 126),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z436,(R u101 (R u71 Z1997 71) 101),Z3864,Z436⟩,⟨Z864,(R u48 Z2392 48),(R Z4021 u26 26),Z864⟩,⟨Z1229,(R u126 Z2797 126),Z1229,Z1229⟩,⟨Z1588,Z3262,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1733 u42 42) u50 50),Z3534,(R u65 Z69 65)⟩,⟨Z525,(R Z2164 u122 122),Z3916,Z525⟩,⟨Z924,(R Z2592 u122 122),(R Z4067 u32 32),Z924⟩,⟨(R Z1340 u122 122),(R u121 Z2937 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z187,Z1839,Z3652,Z187⟩,⟨Z599,(R u48 Z2228 48),Z3952,Z599⟩,⟨Z1023,(R u60 Z2656 60),Z4094,Z1023⟩,⟨Z1434,(R u60 (R (R Z3077 u28 28) u59 59) 60),Z1434,Z1434⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R Z1904 u69 69) 101),Z3791,(R u7 Z341 7)⟩,⟨(R u48 Z776 48),(R u101 Z2313 101),Z4003,(R u48 Z776 48)⟩,⟨(R u71 Z1163 71),Z2748,(R Z4141 u50 50),(R u71 Z1163 71)⟩,⟨(R u126 Z1541 126),(R u126 (R Z3207 u122 122) 126),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨Z476,(R u48 Z2022 48),Z3880,Z476⟩,⟨Z894,(R u48 Z2456 48),(R (R Z4025 u26 26) u42 42),Z894⟩,⟨(R u121 Z1271 121),(R u120 Z2833 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1633,(R u126 Z3294 126),Z1633,Z1633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1654,Z3333,(R u65 Z21 65)⟩,⟨(R Z487 u78 78),(R Z2059 u112 112),Z3886,(R Z487 u78 78)⟩,⟨Z905,(R u121 Z2519 121),(R Z4035 u32 32),Z905⟩,⟨Z1282,Z2847,Z1282,Z1282⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1758,Z3577,(R u7 (R u1 Z101 1) 7)⟩,⟨Z545,(R (R Z2191 u41 41) u59 59),(R Z3927 u50 50),Z545⟩,⟨Z969,(R (R Z2615 u49 49) u59 59),(R (R Z4073 u32 32) u50 50),Z969⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z2942 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 Z1873 37),Z3716,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z664 14),(R u60 (R u48 Z2240 48) 60),Z3986,(R u14 Z664 14)⟩,⟨(R Z1070 u69 69),Z2676,Z4109,(R Z1070 u69 69)⟩,⟨(R (R Z1470 u25 25) u61 61),(R u121 Z3142 121),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1937 101),Z3824,(R u71 Z368 71)⟩,⟨(R u65 Z840 65),(R u48 (R u14 Z2344 14) 48),Z4009,(R u65 Z840 65)⟩,⟨Z1183,(R u126 Z2784 126),Z1183,Z1183⟩,⟨Z1568,(R (R Z3233 u59 59) u61 61),Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R u1 Z1666 1) 37),Z3388,(R u65 Z26 65)⟩,⟨Z499,(R u121 Z2102 121),(R Z3903 u26 26),Z499⟩,⟨Z910,Z2570,(R Z4044 u50 50),Z910⟩,⟨Z1325,(R u120 Z2907 120),Z1325,Z1325⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1773,Z3591,(R u71 (R u65 Z127 65) 71)⟩,⟨Z576,Z2217,Z3940,Z576⟩,⟨Z980,Z2642,Z4083,Z980⟩,⟨Z1392,(R u121 Z3036 121),Z1392,Z1392⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z1880 37),Z3756,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z742 71),Z2251,(R Z3990 u42 42),(R u71 Z742 71)⟩,⟨Z1102,(R u120 Z2685 120),(R Z4121 u50 50),Z1102⟩,⟨Z1496,(R u126 Z3186 126),Z1496,Z1496⟩⟩,⟨⟨(R u65 Z421 65),(R u37 (R u7 Z1973 7) 37),Z3860,(R u65 Z421 65)⟩,⟨(R u65 Z851 65),Z2382,(R Z4018 u26 26),(R u65 Z851 65)⟩,⟨(R u120 Z1217 120),(R u126 (R u120 Z2793 120) 126),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1584,Z3259,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1703 65) 101),Z3508,(R (R u65 Z34 65) u69 69)⟩,⟨Z520,Z2154,Z3908,Z520⟩,⟨Z917,(R Z2588 u122 122),(R Z4056 u42 42),Z917⟩,⟨(R Z1337 u122 122),(R u120 Z2911 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z160,Z1814,Z3642,Z160⟩,⟨Z594,Z2221,Z3947,Z594⟩,⟨Z1020,Z2646,Z4088,Z1020⟩,⟨Z1426,(R u121 Z3040 121),Z1426,Z1426⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1898 101),Z3763,(R u71 Z328 71)⟩,⟨Z758,(R u101 Z2304 101),Z4000,Z758⟩,⟨Z1151,Z2700,(R (R Z4134 u42 42) u50 50),Z1151⟩,⟨(R u126 Z1535 126),(R u126 Z3204 126),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z440,(R u101 (R u71 Z1999 71) 101),Z3866,Z440⟩,⟨Z865,Z2420,(R Z4022 u26 26),Z865⟩,⟨(R u121 Z1265 121),Z2806,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1589,Z3264,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1750,Z3539,(R u65 Z70 65)⟩,⟨Z529,(R Z2166 u122 122),Z3919,Z529⟩,⟨Z926,(R Z2593 u122 122),(R Z4068 u32 32),Z926⟩,⟨Z1341,(R u121 Z2938 121),Z1341,Z1341⟩⟩,⟨⟨Z190,Z1842,Z3654,Z190⟩,⟨Z637,(R u60 (R u48 Z2229 48) 60),(R Z3954 u50 50),Z637⟩,⟨Z1025,Z2657,Z4102,Z1025⟩,⟨Z1437,(R u126 (R u121 Z3132 121) 126),Z1437,Z1437⟩⟩,⟨⟨(R u7 Z343 7),(R u37 Z1907 37),Z3792,(R u7 Z343 7)⟩,⟨Z790,(R u101 Z2317 101),Z4004,Z790⟩,⟨(R u71 Z1165 71),(R (R (R Z2775 u50 50) u56 56) u62 62),(R Z4153 u50 50),(R u71 Z1165 71)⟩,⟨(R u126 Z1544 126),(R u126 (R Z3209 u122 122) 126),(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩,⟨⟨Z480,(R u48 Z2029 48),Z3881,Z480⟩,⟨Z895,(R u48 Z2458 48),(R Z4026 u26 26),Z895⟩,⟨(R u121 Z1276 121),(R u120 Z2834 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1634,(R u120 Z3299 120),Z1634,Z1634⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1655,Z3339,(R u65 Z22 65)⟩,⟨(R Z488 u78 78),(R u121 Z2093 121),Z3896,(R Z488 u78 78)⟩,⟨Z906,(R u121 Z2523 121),Z4037,Z906⟩,⟨Z1315,(R u120 Z2892 120),Z1315,Z1315⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1760,Z3578,(R u71 (R u65 Z115 65) 71)⟩,⟨Z546,(R (R Z2193 u41 41) u59 59),(R Z3928 u50 50),Z546⟩,⟨Z970,(R (R Z2616 u49 49) u59 59),(R Z4074 u32 32),Z970⟩,⟨Z1388,(R u121 Z2943 121),Z1388,Z1388⟩⟩,⟨⟨(R u7 Z306 7),(R u37 Z1875 37),Z3719,(R u7 Z306 7)⟩,⟨(R u14 Z671 14),(R u48 Z2241 48),Z3987,(R u14 Z671 14)⟩,⟨(R Z1072 u69 69),Z2677,(R Z4114 u42 42),(R Z1072 u69 69)⟩,⟨(R (R Z1473 u25 25) u61 61),(R u121 Z3143 121),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1939 101),Z3830,(R u71 Z370 71)⟩,⟨(R u65 Z843 65),(R u126 Z2361 126),(R Z4011 u50 50),(R u65 Z843 65)⟩,⟨Z1194,(R u126 Z2788 126),Z1194,Z1194⟩,⟨Z1581,(R (R Z3234 u59 59) u61 61),Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1672 1) 37),Z3394,(R u65 Z31 65)⟩,⟨Z503,(R u121 Z2106 121),(R Z3904 u26 26),Z503⟩,⟨Z911,Z2573,(R Z4050 u32 32),Z911⟩,⟨Z1328,(R u120 Z2908 120),Z1328,Z1328⟩⟩,⟨⟨Z141,Z1788,Z3596,Z141⟩,⟨Z587,Z2218,Z3941,Z587⟩,⟨(R Z994 u28 28),Z2643,Z4084,(R Z994 u28 28)⟩,⟨Z1421,(R u121 Z3037 121),Z1421,Z1421⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R Z1888 u5 5) 37),Z3758,(R u71 Z319 71)⟩,⟨(R u71 Z745 71),Z2253,(R Z3993 u50 50),(R u71 Z745 71)⟩,⟨(R u7 Z1137 7),(R u120 Z2686 120),Z4123,(R u7 Z1137 7)⟩,⟨Z1500,(R u126 Z3188 126),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z424 65),(R u37 (R u7 Z1974 7) 37),Z3861,(R u65 Z424 65)⟩,⟨(R u65 Z854 65),(R u48 Z2385 48),(R (R Z4019 u26 26) u32 32),(R u65 Z854 65)⟩,⟨(R u120 Z1226 120),(R u126 (R u120 Z2794 120) 126),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1585,Z3260,Z1585,Z1585⟩⟩⟩,⟨⟨⟨Z61,(R u101 (R u65 Z1704 65) 101),Z3515,Z61⟩,⟨Z522,Z2158,(R Z3910 u32 32),Z522⟩,⟨Z919,(R Z2589 u122 122),(R Z4059 u50 50),Z919⟩,⟨(R Z1338 u122 122),(R u121 Z2935 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z161,Z1818,Z3644,Z161⟩,⟨Z595,Z2222,Z3950,Z595⟩,⟨Z1021,Z2647,(R Z4091 u50 50),Z1021⟩,⟨Z1431,(R u121 Z3041 121),Z1431,Z1431⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1899 101),Z3784,(R u71 Z330 71)⟩,⟨(R u48 (R u14 Z771 14) 48),(R u101 Z2310 101),Z4001,(R u48 (R u14 Z771 14) 48)⟩,⟨(R u71 Z1158 71),(R u37 Z2710 37),(R Z4135 u42 42),(R u71 Z1158 71)⟩,⟨Z1537,(R u126 (R Z3205 u122 122) 126),Z1537,Z1537⟩⟩,⟨⟨Z469,(R u101 (R u71 Z2000 71) 101),Z3868,Z469⟩,⟨Z876,(R Z2430 u112 112),(R Z4023 u26 26),Z876⟩,⟨(R u121 Z1268 121),Z2824,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1592,(R u60 (R u48 Z3270 48) 60),Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1752,Z3550,(R u65 Z71 65)⟩,⟨Z531,(R Z2167 u122 122),Z3920,Z531⟩,⟨Z958,Z2594,(R Z4069 u32 32),Z958⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2939 121),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z191,Z1843,Z3658,Z191⟩,⟨(R (R Z647 u69 69) u78 78),(R u48 Z2230 48),Z3980,(R (R Z647 u69 69) u78 78)⟩,⟨Z1032,(R u60 Z2667 60),Z4104,Z1032⟩,⟨(R Z1444 u124 124),(R u126 (R u121 Z3136 121) 126),(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨Z360,(R u101 Z1933 101),Z3793,Z360⟩,⟨Z801,Z2325,Z4005,Z801⟩,⟨(R u71 Z1167 71),(R (R (R Z2779 u50 50) u56 56) u62 62),(R Z4157 u50 50),(R u71 Z1167 71)⟩,⟨Z1553,(R u126 (R Z3210 u122 122) 126),Z1553,Z1553⟩⟩,⟨⟨Z481,(R Z2034 u56 56),Z3883,Z481⟩,⟨Z899,(R u48 Z2460 48),(R (R Z4028 u26 26) u50 50),Z899⟩,⟨(R u121 Z1277 121),(R u120 Z2837 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1635,(R u126 (R u120 Z3305 120) 126),Z1635,Z1635⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2472822 ok2472822)
