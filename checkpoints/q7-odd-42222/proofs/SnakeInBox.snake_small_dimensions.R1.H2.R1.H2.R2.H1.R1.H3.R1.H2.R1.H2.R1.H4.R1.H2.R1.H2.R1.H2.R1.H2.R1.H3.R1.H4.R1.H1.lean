import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2132567 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12685090981) (lf 1876069) (lf 15436144742)) (node (lf 10403111059) (lf 1548445) (lf 132507057873069) (lf 16644407340)) (node (lf 12819095703) (lf 119311039013001) (lf 16577781975) (lf 15435874383)) (node (lf 8560118009301034123428) (lf 103367511405016791359471638) (lf 3375401) (lf 8560118009301034123428))) (node (node (lf 13221601413) (lf 105015777091751) (lf 1892455) (lf 125354526933016)) (node (lf 14295408773) (lf 105015911309471) (lf 140203907735727) (lf 13087752250)) (node (lf 864779649745617040) (lf 1053962173398220994) (lf 2056411) (lf 16644751446)) (node (lf 8707709974640019669132) (lf 5973401673) (lf 3408201) (lf 8707709974640019669132))) (node (node (lf 40134926082057) (lf 16711622839) (lf 57731273498697) (lf 14362574934)) (node (lf 84628054252200188107210760) (lf 581699) (lf 9445818463007429755056) (lf 117660629778496)) (node (lf 55528088969221) (lf 132505178579145) (lf 9445881521099734106334) (lf 55528088969221)) (node (lf 35737416622121) (lf 14832853203) (lf 3375461) (lf 35737416622121))) (node (node (lf 1433745) (lf 9224218816401005428890) (lf 132506789159081) (lf 125355600674856)) (node (lf 121506572230805) (lf 125908377182341) (lf 1859795) (lf 2080835)) (node (lf 100617059377319) (lf 102762974726248130400632852) (lf 3195139) (lf 100617059377319)) (node (lf 7084346957107568115856) (lf 6376054815) (lf 1278087) (lf 7084346957107568115856)))) (node (node (node (lf 1597573) (lf 101167016476820) (lf 107598678058756990325784612) (lf 2080903)) (node (lf 46730922074131) (lf 35738356211759) (lf 132507057823917) (lf 13087719478)) (node (lf 2214846489) (lf 8560262138234951729288) (lf 141303956299961) (lf 2031823)) (node (lf 102816082665643) (lf 122610110881991) (lf 3506473) (lf 102816082665643))) (node (node (lf 1105927) (lf 9076653869361651925142) (lf 108203214782563847118569510) (lf 17046896664)) (node (lf 30238650343447) (lf 140200551833775) (lf 9372022478413690945710) (lf 117660227125306)) (node (lf 11476967587) (lf 15906480325) (lf 17114816699) (lf 17047519332)) (node (lf 7449600047) (lf 5973385241) (lf 3244363) (lf 7449600047))) (node (node (lf 6198790635083801870468) (lf 136901614297241) (lf 132506789404901) (lf 2031772)) (node (lf 88520954912905) (lf 1728707) (lf 958515) (lf 16644571200)) (node (lf 11611218085) (lf 1728595) (lf 9445881518900173848766) (lf 11611218085)) (node (lf 106114751783085) (lf 9224371956933029675162) (lf 3359079) (lf 106114751783085))) (node (node (lf 927837191354318982) (lf 12685107373) (lf 7449976939) (lf 17047027752)) (node (lf 121506572181645) (lf 1630279) (lf 7852564565) (lf 116561655005256)) (node (lf 8486285992611741450374) (lf 119311307530389) (lf 3482023) (lf 8486285992611741450374)) (node (lf 3691405347) (lf 1144036915530023070) (lf 12483354682) (lf 3691405347)))) (node (node (node (lf 1597587) (lf 31339772698647) (lf 130307497681093) (lf 100065759117336)) (node (lf 117108525670547) (lf 106115691405471) (lf 15906676941) (lf 116560447045686)) (node (lf 106113677910173) (lf 876623) (lf 136904835801273) (lf 125358553464916)) (node (lf 1053937981860438178) (lf 8191327264458147414166) (lf 3473719) (lf 1053937981860438178))) (node (node (lf 581639) (lf 1515577) (lf 131407143297191) (lf 12483526714)) (node (lf 118209782210711) (lf 9371806279240076607646) (lf 141303419363561) (lf 16644522042)) (node (lf 12013854883) (lf 663631) (lf 17248919741) (lf 2031856)) (node (lf 11745452199) (lf 136903762043081) (lf 3490133) (lf 11745452199))) (node (node (lf 112711552966797) (lf 16711622825) (lf 132506789404873) (lf 102265856147496)) (node (lf 102815008792731) (lf 55531042086981) (lf 679987) (lf 14227767363)) (node (lf 15369347237) (lf 14295916691) (lf 17249067201) (lf 15369347237)) (node (lf 106114751766697) (lf 14832853205) (lf 3539303) (lf 106114751766697))) (node (node (lf 11879456905) (lf 12685107357) (lf 15906726059) (lf 13087637548)) (node (lf 8117414157133615890572) (lf 7896134315035445444742) (lf 7986667575) (lf 16107765832)) (node (lf 89462576903014139050622984) (lf 990910679573217476) (lf 3244303) (lf 89462576903014139050622984)) (node (lf 1466531) (lf 6778806307) (lf 13422878792) (lf 1466531)))) (node (node (node (lf 10000343173) (lf 93696104703966975552176150) (lf 1062977070778040484) (lf 109961363914776)) (node (lf 10268876933) (lf 140200686117047) (lf 1957999) (lf 16107618358)) (node (lf 106113677893777) (lf 1925325) (lf 1121531562716496056) (lf 17047388244)) (node (lf 130304007577765) (lf 1777753) (lf 3440961) (lf 130304007577765))) (node (node (lf 1630343) (lf 35737953443865) (lf 9076843046387410583718) (lf 13423050824)) (node (lf 1253401) (lf 9445602264933595545776) (lf 9445818464107210014928) (lf 109964048269376)) (node (lf 1351717) (lf 1712335) (lf 140754267373756) (lf 1351717)) (node (lf 16040452263) (lf 136903761928345) (lf 3473751) (lf 16040452263))) (node (node (lf 647215) (lf 136901614182553) (lf 136904835899593) (lf 11274936360)) (node (lf 120409073885339) (lf 125908377215173) (lf 2023603) (lf 15302418532)) (node (lf 30239321546787) (lf 46734814781461) (lf 17249018097) (lf 30239321546787)) (node (lf 106114751733905) (lf 14832738461) (lf 3416479) (lf 106114751733905))) (node (node (lf 14027202705) (lf 12953559213) (lf 9224444023324234498218) (lf 117659287601196)) (node (lf 14966595743) (lf 99135754527527676485877828) (lf 16712130743) (lf 14228774996)) (node (lf 89464347826477860678565896) (lf 990910679573102740) (lf 3424537) (lf 89464347826477860678565896)) (node (lf 12282388627) (lf 15772475619) (lf 14362402902) (lf 12282388627))))) (node (node (node (node (lf 1106053) (lf 12685090965) (lf 107598678076773038304280644) (lf 1966215)) (node (lf 14161207443) (lf 12684992669) (lf 15906726117) (lf 17047060524)) (node (lf 14966579351) (lf 8560262142083443769540) (lf 16577781943) (lf 1966159)) (node (lf 8560118005452542083208) (lf 103367511432038939215052822) (lf 3408169) (lf 8560118005452542083208))) (node (node (lf 11074183301) (lf 105015777091735) (lf 108203214782563847118798918) (lf 126454038577176)) (node (lf 7822122132367603810436) (lf 140200551866551) (lf 140203773485287) (lf 109963645616186)) (node (lf 864779649611399312) (lf 14027432133) (lf 2056379) (lf 17047404630)) (node (lf 8707709976289488437388) (lf 5973401625) (lf 3457353) (lf 8707709976289488437388))) (node (node (lf 110512261111941) (lf 106115288719529) (lf 57731273498665) (lf 15302099044)) (node (lf 84628054252200188107194376) (lf 811075) (lf 974965) (lf 125357211287616)) (node (lf 11342749859) (lf 132505178546321) (lf 9445881521099734106302) (lf 11342749859)) (node (lf 35737416605737) (lf 16846135515) (lf 3391845) (lf 35737416605737))) (node (node (lf 1302663) (lf 1548349) (lf 136904835670185) (lf 126455112319016)) (node (lf 121508719730843) (lf 7822338331541218279556) (lf 1859763) (lf 2080963)) (node (lf 127005875314855) (lf 102762974708232082422267924) (lf 3227907) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 140202699612375) (lf 11275395112) (lf 8855234388183685070992)))) (node (node (node (lf 1204359) (lf 103366039732372) (lf 107598678076773038304034852) (lf 10470227992)) (node (lf 46730922074117) (lf 35738356211743) (lf 16175177933) (lf 109963377180726)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 136905775456473) (lf 2080847)) (node (lf 102815948431523) (lf 122610110881943) (lf 3522857) (lf 102815948431523))) (node (node (lf 73735) (lf 9076626847213796245654) (lf 128108608643239) (lf 11275567144)) (node (lf 47832447000599) (lf 140200551833759) (lf 132507192107241) (lf 125356808634426)) (node (lf 12013838499) (lf 13758931085) (lf 16846250171) (lf 16108011622)) (node (lf 11879702695) (lf 48933972287513) (lf 3375445) (lf 11879702695))) (node (node (lf 7379382255801213173892) (lf 12953526441) (lf 136904835916005) (lf 2080924)) (node (lf 119309428072601) (lf 1859779) (lf 974899) (lf 17047224384)) (node (lf 11342749829) (lf 5839167571) (lf 9408965512754617893054) (lf 11342749829)) (node (lf 132503030849709) (lf 1810525) (lf 3408231) (lf 132503030849709))) (node (node (lf 1187857) (lf 12685107357) (lf 16040960235) (lf 100067101294636)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 2023543) (lf 117661166649416)) (node (lf 8486322024707295297670) (lf 121510599237829) (lf 3514795) (lf 8486322024707295297670)) (node (lf 3691405331) (lf 6376104017) (lf 12885426183) (lf 3691405331)))) (node (node (node (lf 1597603) (lf 93694038668630720082395158) (lf 130307766132901) (lf 102264782405656)) (node (lf 14295408787) (lf 140200686117051) (lf 15906676909) (lf 117659958689846)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 1153058410315186392) (lf 126458065109076)) (node (lf 1053944579064422562) (lf 9076798002144061571222) (lf 3506487) (lf 1053944579064422562))) (node (node (lf 1122439) (lf 35737953558569) (lf 9076870068535266394310) (lf 12886179904)) (node (lf 6715326495144419672198) (lf 1581121) (lf 132507192074417) (lf 17047175226)) (node (lf 15235080355) (lf 647239) (lf 15906611389) (lf 2081008)) (node (lf 12819226795) (lf 136903762043033) (lf 3539285) (lf 12819226795))) (node (node (lf 918828891648401540) (lf 16711622809) (lf 136904835915977) (lf 105564391079976)) (node (lf 120407194837147) (lf 55531042021381) (lf 2056439) (lf 14228676692)) (node (lf 15369281669) (lf 14698602707) (lf 141304358969585) (lf 15369281669)) (node (lf 106114751766673) (lf 14832853149) (lf 3482023) (lf 106114751766673))) (node (node (lf 14026940553) (lf 12953559213) (lf 16040943843) (lf 109962706092076)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 17114800375) (lf 16644636744)) (node (lf 89464347826477860678582308) (lf 990910679573217428) (lf 3326223) (lf 89464347826477860678582308)) (node (lf 1466515) (lf 15504023779) (lf 1105999) (lf 1466515)))) (node (node (node (lf 11074084997) (lf 93696104730989123407757334) (lf 1044961022799544484) (lf 10201194520)) (node (lf 14295441557) (lf 140200686117039) (lf 132507192090855) (lf 16644489270)) (node (lf 106113677861009) (lf 1794243) (lf 1153058409375531192) (lf 125358687682646)) (node (lf 130303739076749) (lf 5973401685) (lf 3547567) (lf 130303739076749))) (node (node (lf 1122313) (lf 12953526455) (lf 9076870068535266164902) (lf 1278031)) (node (lf 18143619751945) (lf 9445602264933595545760) (lf 9445818464107210014896) (lf 12885549120)) (node (lf 24741763391523) (lf 1695943) (lf 137454792966332) (lf 24741763391523)) (node (lf 16040583343) (lf 977398781112287384) (lf 3490135) (lf 16040583343))) (node (node (lf 9961593105864873607174) (lf 1531963) (lf 136904835899561) (lf 13892911144)) (node (lf 981871590655615122) (lf 117111478853765) (lf 2056419) (lf 15436636262)) (node (lf 30239724216359) (lf 51132995510293) (lf 17249018049) (lf 30239724216359)) (node (lf 132504104607913) (lf 995415378645057692) (lf 3383707) (lf 132504104607913))) (node (node (lf 7674638256168252833928) (lf 12953559197) (lf 1941613) (lf 125355869110316)) (node (lf 10671579287) (lf 99135754527523827993837576) (lf 17114783975) (lf 14362001487)) (node (lf 128104447402149) (lf 1761367) (lf 3473689) (lf 128104447402149)) (node (lf 12550824099) (lf 15504007331) (lf 15301640199) (lf 12550824099))))) (node (node (node (node (lf 1204357) (lf 103366442500260) (lf 107598678076773038304280612) (lf 2031751)) (node (lf 7748434236364146507923) (lf 1564735) (lf 15906726061) (lf 102266795671606)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 16577650871) (lf 1966287)) (node (lf 8560118009301034123400) (lf 122610110882003) (lf 3424553) (lf 8560118009301034123400))) (node (node (lf 13221666949) (lf 7010591510958326464662) (lf 108203214782563847118798886) (lf 16107372568)) (node (lf 1237015) (lf 140200551866543) (lf 140203773452463) (lf 13893058618)) (node (lf 1335331) (lf 15906513101) (lf 17114816747) (lf 126459138850916)) (node (lf 3288719399) (lf 48934106505241) (lf 3490121) (lf 3288719399))) (node (node (lf 110511187435657) (lf 136902151184567) (lf 57731273269289) (lf 15436316774)) (node (lf 119307280507029) (lf 1614019) (lf 958563) (lf 126456722931776)) (node (lf 11611185315) (lf 941365585509941392) (lf 9445881521099733975230) (lf 11611185315)) (node (lf 26941055115281) (lf 14832853147) (lf 3457381) (lf 26941055115281))) (node (node (lf 1433735) (lf 35738222026797) (lf 9150666052579048063144) (lf 16107503656)) (node (lf 88521223348365) (lf 8412634141899923931268) (lf 1728691) (lf 13422420040)) (node (lf 127005875298467) (lf 102762974726248130400518164) (lf 3252619) (lf 127005875298467)) (node (lf 1466419) (lf 140202699612319) (lf 11543830572) (lf 1466419)))) (node (node (node (lf 1335431) (lf 103366442385556) (lf 130307766132963) (lf 92369177608216)) (node (lf 10268876947) (lf 34638576148511) (lf 16175177901) (lf 12214460470)) (node (lf 2214797329) (lf 647245) (lf 136905775325369) (lf 2080975)) (node (lf 129204227498147) (lf 122609976631495) (lf 3359031) (lf 129204227498147))) (node (node (lf 188423) (lf 9076653869361651826838) (lf 131407277777063) (lf 11544002604)) (node (lf 47832447049751) (lf 7084410014100092207262) (lf 132507192107217) (lf 126456320278586)) (node (lf 15235063971) (lf 15906611405) (lf 16846119099) (lf 16644882534)) (node (lf 12819243183) (lf 5973286937) (lf 3391829) (lf 12819243183))) (node (node (lf 95118293082253) (lf 12953526425) (lf 128108608659657) (lf 94569274638376)) (node (lf 7969822186296669536392) (lf 1613893) (lf 811091) (lf 13422362691)) (node (lf 15369314469) (lf 14430150867) (lf 17249067257) (lf 15369314469)) (node (lf 106114751783081) (lf 6241869909) (lf 3457383) (lf 106114751783081))) (node (node (lf 10805715085) (lf 1548475) (lf 15906726115) (lf 102266124582956)) (node (lf 8117414157133615939732) (lf 98531217821735768159698950) (lf 7986798679) (lf 125357748158536)) (node (lf 1384489) (lf 121510599237781) (lf 3547567) (lf 1384489)) (node (lf 1499315) (lf 6913040483) (lf 12886007872) (lf 1499315)))) (node (node (node (lf 873787397950718084) (lf 93696104730989123407855654) (lf 130307497435301) (lf 105563317338136)) (node (lf 10537345173) (lf 106115691372719) (lf 15906480301) (lf 125356540198966)) (node (lf 88521223381137) (lf 1679555) (lf 1153058410315186360) (lf 16107864148)) (node (lf 1417261) (lf 9076770979996205891734) (lf 3522871) (lf 1417261))) (node (node (lf 1237127) (lf 35737953558553) (lf 9076870068535266394278) (lf 1278019)) (node (lf 7895918115861830975622) (lf 96716463925156082222497824) (lf 132507057856689) (lf 12885450816)) (node (lf 15235113123) (lf 778319) (lf 140754267504860) (lf 2081016)) (node (lf 16040452267) (lf 136903762026697) (lf 3359063) (lf 16040452267))) (node (node (lf 647185) (lf 136902151184553) (lf 136904835915945) (lf 13087604776)) (node (lf 102814874558611) (lf 117111747322053) (lf 2023651) (lf 14362894422)) (node (lf 8412490009117514285188) (lf 8043744303020015894674) (lf 141304358969537) (lf 8412490009117514285188)) (node (lf 132504104607917) (lf 14832804045) (lf 3449251) (lf 132504104607917))) (node (node (lf 11879587985) (lf 12953559197) (lf 16846282987) (lf 13892943916)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 16712130791) (lf 17047289928)) (node (lf 89464347826474012186542088) (lf 972894631594852500) (lf 3375385) (lf 89464347826474012186542088)) (node (lf 12550856883) (lf 15772459235) (lf 1695879) (lf 12550856883)))) (node (node (node (lf 13221568645) (lf 105015777091763) (lf 1062975421309026468) (lf 13892780056)) (node (lf 10537312389) (lf 140200686117023) (lf 140203907735787) (lf 17047142454)) (node (lf 725166411895472272) (lf 1925315) (lf 2089211) (lf 126458199326806)) (node (lf 6936768500368374268044) (lf 48934106603593) (lf 3342663) (lf 6936768500368374268044))) (node (node (lf 22541666164741) (lf 12416639145) (lf 9076870067985174806694) (lf 1695900)) (node (lf 84628054252200188107210772) (lf 9445602264933327044768) (lf 9445818464107209818288) (lf 13893107776)) (node (lf 24741763391493) (lf 1827023) (lf 140753327849660) (lf 24741763391493)) (node (lf 1450033) (lf 1117012018962432152) (lf 3539287) (lf 1450033))) (node (node (lf 1187975) (lf 9224227824150620029098) (lf 136905372803273) (lf 116559507521576)) (node (lf 981886983952629915) (lf 125907571875973) (lf 2056403) (lf 1966275)) (node (lf 56628540153895) (lf 102762974726248130400632900) (lf 17248952513) (lf 56628540153895)) (node (lf 132503030800529) (lf 1826911) (lf 10201653272) (lf 132503030800529))) (node (node (lf 10134659219) (lf 12684992669) (lf 132507057873125) (lf 126455380754476)) (node (lf 12819095707) (lf 99135754527527676485877768) (lf 17114783959) (lf 15301640271)) (node (lf 101716705222823) (lf 103367511432038939215151174) (lf 3490073) (lf 101716705222823)) (node (lf 12550824083) (lf 15772442787) (lf 15301927012) (lf 12550824083))))) (node (node (node (node (lf 1335429) (lf 103366442500244) (lf 107598382910851810972958756) (lf 2080775)) (node (lf 1220629) (lf 35738356244535) (lf 16175177957) (lf 105565330604086)) (node (lf 1318945) (lf 8560226109437932765320) (lf 141303956299993) (lf 2031695)) (node (lf 8560118009301034107016) (lf 119311441748119) (lf 3457321) (lf 8560118009301034107016))) (node (node (lf 13221798021) (lf 9076653869361651925158) (lf 108203214755541699262988326) (lf 16644243480)) (node (lf 30238247673875) (lf 140200551866527) (lf 8855513644349823500462) (lf 116560715481146)) (node (lf 11208532131) (lf 14832738501) (lf 17114816731) (lf 16107995236)) (node (lf 7449485359) (lf 5973385289) (lf 3195211) (lf 7449485359))) (node (node (lf 110512261177481) (lf 136901614297257) (lf 57731139051561) (lf 1966236)) (node (lf 119307817394327) (lf 1630403) (lf 958547) (lf 16107700288)) (node (lf 15369281699) (lf 1080978823360118928) (lf 9445881521099197104318) (lf 15369281699)) (node (lf 35737416572945) (lf 14967070931) (lf 3506533) (lf 35737416572945))) (node (node (lf 1433759) (lf 12953559227) (lf 8855486620552901755048) (lf 16644374568)) (node (lf 121508719763613) (lf 8412670172895966150788) (lf 1126035161941164210) (lf 13893173320)) (node (lf 6715398561535624495238) (lf 121510599237843) (lf 3350935) (lf 6715398561535624495238)) (node (lf 3959873587) (lf 1004422578034032798) (lf 12214919222) (lf 3959873587)))) (node (node (node (lf 1335443) (lf 1499191) (lf 128108474425509) (lf 94568200896536)) (node (lf 10537312403) (lf 106115691405487) (lf 132507057627309) (lf 13893025846)) (node (lf 4362346521) (lf 745551) (lf 141303956054201) (lf 117661971955796)) (node (lf 129205167038635) (lf 9076798002144061571270) (lf 3408183) (lf 129205167038635))) (node (node (lf 319495) (lf 9076653868811560468630) (lf 127008828350631) (lf 12215091254)) (node (lf 118209782145171) (lf 9371810785588483047582) (lf 132507192107185) (lf 16107651130)) (node (lf 11476983971) (lf 15906480269) (lf 16846135485) (lf 17047535718)) (node (lf 16040468655) (lf 136903762043093) (lf 3473749) (lf 16040468655))) (node (node (lf 95118293049477) (lf 16711688377) (lf 136905372803303) (lf 100066832859176)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 811059) (lf 13423370312)) (node (lf 11611185285) (lf 14698586323) (lf 17249067249) (lf 11611185285)) (node (lf 132504104607919) (lf 6241820749) (lf 3506535) (lf 132504104607919))) (node (node (lf 10805715081) (lf 103916399599773) (lf 16846266603) (lf 105564659515436)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 7986798647) (lf 126457259802696)) (node (lf 22542605918217) (lf 119311307415701) (lf 3211535) (lf 22542605918217)) (node (lf 1532083) (lf 7181475939) (lf 1597575) (lf 1532083)))) (node (node (node (lf 2483200005) (lf 93696104730989123407855638) (lf 1062977070778040516) (lf 13087473688)) (node (lf 117108525703317) (lf 106115691372703) (lf 8855504637150434525356) (lf 126456051843126)) (node (lf 106113677893785) (lf 1794253) (lf 1153058410315055288) (lf 16644735060)) (node (lf 97318390292645) (lf 9076798002144061472918) (lf 3375425) (lf 97318390292645))) (node (node (lf 1368199) (lf 31339772715033) (lf 8781695141208057757862) (lf 1597596)) (node (lf 7896026205551422750854) (lf 106115691389105) (lf 141303419314353) (lf 13087801408)) (node (lf 8338730055520019054755) (lf 909391) (lf 140754267504828) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 136903762026649) (lf 3408215) (lf 12819226791))) (node (node (lf 647199) (lf 136902151184537) (lf 136905372803301) (lf 109962437656616)) (node (lf 120407060603027) (lf 125907840344261) (lf 2023635) (lf 15301640259)) (node (lf 1368103) (lf 1744981) (lf 141304358904001) (lf 1368103)) (node (lf 132503030833297) (lf 14832803997) (lf 3219847) (lf 132503030833297))) (node (node (lf 14027071633) (lf 1581245) (lf 16040943787) (lf 116559775957036)) (node (lf 12819112095) (lf 1646665) (lf 16712130775) (lf 14227767375)) (node (lf 89464347826477860678582280) (lf 990909030104334484) (lf 3408153) (lf 89464347826477860678582280)) (node (lf 12282388643) (lf 15369789603) (lf 14228185172) (lf 12282388643)))) (node (node (node (lf 11074117765) (lf 101717107957911) (lf 1062977070777794724) (lf 116558433779736)) (node (lf 14295474325) (lf 105015911309487) (lf 140203907735783) (lf 105565599039546)) (node (lf 864779649745649816) (lf 1925339) (lf 2056427) (lf 16107880534)) (node (lf 8707709976289488486540) (lf 48934106603545) (lf 3375433) (lf 8707709976289488486540))) (node (node (lf 22541666230281) (lf 12416639129) (lf 1908841) (lf 14228357204)) (node (lf 84628054252196339615170568) (lf 9445602263833815416992) (lf 9445818464106941382832) (lf 116561118134336)) (node (lf 55528357437477) (lf 1958095) (lf 140203773386943) (lf 55528357437477)) (node (lf 26941189365801) (lf 14967087323) (lf 3514795) (lf 26941189365801))) (node (node (lf 1302673) (lf 9224227824150620029082) (lf 136905372803241) (lf 117659019165736)) (node (lf 981886983952621714) (lf 125908377247941) (lf 2056371) (lf 2031811)) (node (lf 100616656707747) (lf 102762089264516544363790356) (lf 141303956250817) (lf 100616656707747)) (node (lf 132504104607889) (lf 6376087639) (lf 1277959) (lf 132504104607889))) (node (node (lf 10403094675) (lf 1548461) (lf 16175177963) (lf 16107536428)) (node (lf 14966579355) (lf 119311039013063) (lf 17114783927) (lf 15302516836)) (node (lf 6789194545579406164104) (lf 103367511432038939215151126) (lf 3522841) (lf 6789194545579406164104)) (node (lf 12685090995) (lf 8634112179769926238370) (lf 15435874311) (lf 12685090995))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c1bf84d1042d 0xc82056c0ad07c2 0xd9239bc3d307b2 0xe021afc35f098e) (w 0xd9627880ab0746 0xd7218ec31d0029 0x1a8c35586a7059e 0x149429383208e73)) (q (w 0x17c03082ac8e77 0x150427986f28e7b 0x1cfe2ec85ac8de7 0x17123a0c7370c71) (w 0x15942b147438ba6 0x175c2b745638002 0x1596000805b0ac2 0x5523a2c45f0a29))) (q (q (w 0x8aa3a3c005001e 0x1d2600a816900fa 0x165c3a5c5db0b19 0x57415a82150e9b) (w 0x1d3e27782330386 0x17042e4c5db0b91 0x57420284250ea3 0x1d4e27783ed027e)) (q (w 0x1d023aac2510a29 0x1b9e24e86e70d9e 0x18e23a0c2410a29 0x1bcc37385390502) (w 0x1bce1db85168dcf 0x4a40c947578492 0x1d520cfc1a3033e 0x15ac2d8475988be)))) (q (q (q (w 0x12240a884188ad7 0x16c2b3857282a3 0x27c10544898b3a 0x15ce2ec85768acf) (w 0x2ca2cec34d071d 0x139a2d8c0fb0102 0x7b4114475b8a46 0x16562b685948ebb)) (q (w 0x1d7e0f98093040d 0x1d8627a844b0a29 0x14da3b1c4f30a29 0xf5c29c47658a3a) (w 0x1da622b85128ecf 0x89c11581010169 0x15bc2eb85a68ed7 0x15d22d3c05b0626))) (q (q (w 0x145a2c6c58d0bb6 0x16023b6c4f7075e 0xa1c3a7476f8e96 0x94422d851a8ee3) (w 0x13d422585128ee7 0x90427c85168eeb 0x1a842f480148eef 0x2161a880848ef3)) (q (w 0x1dee2fb86f900d1 0x146a369c6d30029 0xed4231877d8ab2 0x138c20c477f84a2) (w 0x124e24985368f03 0x1e0e0f9808d040d 0xb9a3c2c34b06c5 0xc2e18583090646))))) (q (q (q (q (w 0x812191c48d0a6d 0x50c102478783e2 0x1e2e2ec85c28f13 0x8b23c6c0f700d1) (w 0x174c2d7422d89b2 0xa4403445c58b8a 0xb1416383088f1f 0xa6427f85428613)) (q (w 0x13d427b82f48f23 0x10c6218854a8f27 0x150a3a8c7510811 0x147429a4795893e) (w 0x1e6613f82048f2f 0x1e6e19483270a69 0x1e7627f82ab0451 0x82a3cfc1450f31))) (q (q (w 0xfcc20b47a1828a 0x1e961dc851a8f47 0x1e9e279854d0a25 0x1ea60c28127030d) (w 0x1eae14d829d00d1 0x147c3d6c5210641 0x1ec622e85128f5f 0x1ece12c84630f49)) (q (w 0x9823c7c28f0f1d 0xa9c03447b58316 0x13fc11447b7854a 0x1eee2a685388f73) (w 0x1d9214fc29f04b9 0x62414f47bd8aa2 0x344150825e8313 0x612068c18900d2)))) (q (q (q (w 0xdfa0c4c1b9035e 0x17c091429f8696 0x122c3d6411f823e 0x48e29e853908fe) (w 0x6be03a81af00d1 0xa860ef81cf00d1 0x150a3cac51d0f29 0x136c2a147ad8532)) (q (w 0x11f41fa84168f7f 0x126c1fc843288fb 0x1f0e23f84b88f83 0x113420d47c5893a) (w 0x14e2226c3f305b2 0x9dc3de47c784ee 0x1f2e1a783768f93 0x1f3607c807500d1))) (q (q (w 0x1f3e13381ef0409 0x36e03f83c501b5 0x1f2a2dac5db0b69 0x157c28a45db87a2) (w 0xc9c3d747cb88ae 0x5d2091c1230a6e 0x5ca3e8c15d088a 0x8523e9c44302ba)) (q (w 0x15f23eac4ef02ba 0x57c113457d8b7e 0xeac02080c28faf 0x1f6e22c85128fb3) (w 0x95c3eec3b30a2d 0xd7e167835e8fbf 0xd7a3c2c2cf0f09 0x13341b1435f874e)))))) (q (q (q (q (q (w 0x43c05e47e18812 0xee428c47e38752 0xd741f5837c8a33 0x122c39947e585f2) (w 0x1fa61f684028fcf 0x160a3f5c2810c95 0x15cc2d647ed8f16 0x1cdc140853c8ae7)) (q (w 0x1ebc28f87e70c96 0x16b628e86e30e1a 0x1cde2c385d30af5 0x16b43d7c5590e65) (w 0x16a418945ad8a3a 0x14742d687348627 0x16b6057822a8b53 0x19a43f3c5590eb1))) (q (q (w 0x1dbc0bb47ef8e66 0x1fce22b87328fe3 0xa1c0ae87f10fa9 0x112420c47f183ce) (w 0x16162ea85848feb 0x14543fbc45d0e65 0x14523fcc55b049e 0x1ff62ad87fb849e)) (q (w 0x1d2411581b70451 0x137c269800f00fa 0x1ffe2ad85148e93 0x79c3b8480189a6) (w 0x15a42c348038e5e 0x161e2ac87348ad3 0x144a401c8030d39 0x15bc02d480588a6)))) (q (q (q (w 0x201e22f87328adf 0x15e22b6c56d0afd 0x72403445798baa 0xbac21341c983a6) (w 0x2ac27882168aff 0x20262af87448bab 0x15923f4c2cf0fd1 0x1752405c0a9014e)) (q (w 0xa1c0f382b50e9a 0x9d4106474d846a 0x8242728374901b 0x8a40db878c901f) (w 0xf5c1b9478d8456 0x13d427c88029023 0x1f4c3f684049007 0x1d72409c3ed0886))) (q (q (w 0x9a4105475d8482 0x92c106481583de 0xde41a683bc902f 0x117c3be43bd86ee) (w 0x20662e485808efb 0x1634060481b884e 0x324025458d8baa 0x832064c06f0032)) (q (w 0xfec273481d84a2 0x127c219481f89f6 0x11c0c2482189f6 0x11dc0c8482383ba) (w 0x14a4350873a904b 0x1cee1f988208d43 0x151a413c34b0701 0x1a22a3c54909a6))))) (q (q (q (q (w 0x129a2a4c2a90556 0x137c23a822702c6 0x13fc2a38545067e 0xc0e166830282c7) (w 0x11d614b829500d1 0x10221b0c34b06c1 0x12f21acc4cd06b2 0x12fa25ec49d0902)) (q (w 0xb9a414c451093e 0xf1412f42e7858a 0x1efc410482b8786 0x135c1cb47bf893e) (w 0x128c2a143918722 0x18402f82b0872f 0x155c24f84ba905b 0xd661ac835c905f))) (q (q (w 0x170e2ec85c30815 0x8ba2ecc49d0a85 0xd401b860909fe 0xf0c1df85449063) (w 0x20ce26f85448787 0x2c628280b10451 0x1a241ac52b04b9 0x8ba0e5c1d70396)) (q (w 0x5740ba41d78862 0x20de16782fa8863 0xdfa000c5610001 0x10ca2b0c34b0156) (w 0x1092177c50105de 0x155c15e483987da 0xd42d8483b8532 0x36e07080da8b63)))) (q (q (q (w 0x2092064c0330191 0xb1c17941b5836a 0x12a619f84a885e7 0xbd2178c2c705e1) (w 0xcf41f342f5858e 0xffe16583fe87cf 0xd52172c2c505c9 0xcf41f443558592)) (q (w 0x5ae01b816a87d3 0x129a0b3c03702cd 0xdc0b444a7867e 0x2ce01a80b282d3) (w 0x2d205bc035016d 0xce41a340b5806a 0xce619c8344868f 0x122025c0330095))) (q (q (w 0xb1417140498066 0xd16163879285c7 0x1f323c9c1f10f3d 0xcfc0d7479f867a) (w 0x1d7627c875c835f 0x1f12176c03105d9 0x118441147c58a9e 0x15861cf85608f9b)) (q (w 0xc2a3a9c4430ea5 0x9943b843098612 0x48e16281228617 0x2b23b8c2330fe1) (w 0x7d406840ad89e2 0x1f8627487e081a3 0x200a016c02d1015 0x443a447f189e6))))))) (q (q (q (q (q (q (w 0x16e2b8805a8e93 0x17322b8c5d30b45 0x16fc2d245a38ba6 0x16ee2df85ba8b4b) (w 0x22c5c59b0b15 0xb2c00a40018bae 0xb1616280148597 0x5218ac3150029)) (q (w 0xb1c00a42c98592 0xc6e18d8014858f 0x522cdc6cf0029 0x195400a45bf8ce2) (w 0x174e37180148b9b 0x522ebc6d90029 0x1b6c00a46378c6e 0x19c636a80148cab))) (q (q (w 0x5235bc6b70029 0x1b7c00a46898d12 0x185e30b80148d9f 0xc8200ac6dd0029) (w 0x2419040118022 0x4e00983208013 0xbb2190c5ef0641 0xbca160c3330582)) (q (w 0xcec17842ed8676 0xbce19d82f485e3 0xb1a17ac33b0689 0x17d419042c78072) (w 0xcee2f8859a8643 0x17321a2c5e50b7d 0x18242e9459b8bc6 0x17362fe85d68b7f)))) (q (q (q (w 0x19522e9c5e10c6d 0x17e433845d78c02 0x178e2fb86d28bc3 0x1a222f2c5ed0d6d) (w 0x181436745ef8bce 0x17762ee86168be3 0x158200ac6030029 0x79c185456189e2)) (q (w 0x34613780d08617 0x1d222fac2650fe1 0xb141bb45f78016 0x18de00885e28c2f) (w 0x10de21b84d50875 0x98232ac4e506ed 0x14a412e467183f6 0x1ade0fa82a30d13))) (q (q (w 0x1b3e196832906ed 0x1b4e0fe81fb0635 0xbb236ac3f509cd 0xe461c883930a02) (w 0xe4e0c588350025 0x1b6613b824f040d 0x78a36dc13f02f1 0x12d40d682b100be)) (q (w 0x200415d82bf0a3a 0x93c2ad853d0a72 0x113c28941e384ee 0x1b7627a85590563) (w 0x106436fc32905c5 0x1b8e22583f30836 0x1d2627a84f70e39 0x1fc631682650c61))))) (q (q (q (q (w 0xb0619984890581 0x4ee0ac813b02e9 0xe02244c24f0d8d 0x17c2400c5930b76) (w 0x18da401c0130022 0x442e946378026 0x443bc480b8026 0x148424a88238026)) (q (w 0x209629c853d0a3e 0x20f600980110bb9 0x20fe14085a90a71 0x5e2420c74b0fa9) (w 0x15343d748438fda 0x211e2a68628908b 0x212600880130689 0x1564425c44f0a29))) (q (q (w 0x213e2a686b2909b 0x19fa3ddc5a90f75 0x125400448518ab2 0x14e429e851f0a42) (w 0x20de223883690a7 0x81a42ac54d0e65 0x5442bc1f3011e 0x2096429882490b3)) (q (w 0x214e0f881450409 0x144a42dc4db0a81 0x1a94412485d8762 0x27404785f0904b) (w 0x156c2a686ca90bf 0x4400485e490c3 0x442e648638026 0x2126004884890cb)))) (q (q (q (w 0x219e33a867f0916 0x30a434c03d02e9 0x200a435c03f021a 0x123429e48038012) (w 0x14e2437c27910db 0x122c40188718a42 0x21ce384853d08fe 0x16a443ac5510f8d)) (q (w 0x209613c882490ef 0x208a43cc4530869 0x4b427348238012 0x111c16787e090f7) (w 0x1f6e1d887da90fb 0x109a0d3c1a70059 0x7b4102487f87da 0x1c05148818482))) (q (q (w 0x112c20c4883801e 0x6dc0b4488587e6 0x222604785e4910f 0x8ac0db812702d1) (w 0x2400885ee9117 0x2d2347c68f0026 0x8ac080888d80fa 0x11ac253488f844e)) (q (w 0x224e09f84049123 0x18ba441c8830411 0x1e2c2d048958502 0x22661408632912f) (w 0x13e434e489b84ee 0x24405489d89e6 0x1af635e88629017 0x14e2431c54d0e31)))))) (q (q (q (q (q (w 0x2431b489f8502 0x147c241853a8c6f 0x228e00f81549143 0x2296398854f0e69) (w 0xa82453c2810c91 0x442cd4297852e 0x552454c0090026 0x122c29080230026)) (q (w 0x14e4103848d08fe 0x115c0f6853d1102 0x90427c85590a2a 0x22b60a7820c9157) (w 0x139a32dc65b1151 0x18b2165c2c90596 0x22be13f88a98502 0x22c60f6823b040d))) (q (q (w 0x187428f85211079 0xfc08580c2907b 0x22d604e87789167 0x8ec10248b7811e) (w 0xa142a148b983da 0x191c24386429177 0x4c0048864917b 0x1bfe39386ff0916)) (q (w 0x4c00480110029 0x121c24888658e0a 0x123424a8864917f 0x1af424586c69183) (w 0x1bfe45f86fe9187 0x20f2462c4870a69 0x148428f861d0012 0x18de37c86368c3b)))) (q (q (q (w 0x7b411d8299044d 0xa3410b46f989fe 0xa3613a82ba842f 0x8ec15f82970575) (w 0xa5e1a984e68477 0x20f613a82730c59 0x152a3dcc2990f71 0x2a406048c788ee)) (q (w 0x9f432548c98212 0x181c37085a69197 0x233e0f387d4919b 0x1cfc16981410fc1) (w 0x7c445a47e18f16 0x22d6102820d03e6 0x169e2ef86350b4d 0xc4e18983f10ac5))) (q (q (w 0xfc624e85250a81 0x85a2efc4cd084d 0x178a054c1e70152 0x1eaa10bc09d011e) (w 0x74e15d82bf03a6 0x175a468c3f302a1 0xaea469c645011e 0x235612282990aaa)) (q (w 0x81c01181451111 0x222612081ed1102 0xd8246bc5550ec5 0x8e43434361873e) (w 0x9f444448d9846e 0x9040f682089113 0x9f4047820a91b7 0x18bc04e85ee91bb))))) (q (q (q (q (w 0x191404e88d291bf 0x18b442b834491a7 0x28c2fb84e691c3 0x22044588153081e) (w 0x7b427c844b049e 0x20064008218881f 0x151a0e9c27303a5 0x15cc05f48e38712)) (q (w 0x13e43a0457386c6 0x10cc0dc81668e83 0xafa472c4f50872 0xeea473c1d504e6) (w 0x127c47148e989ee 0x93c473473b8e76 0x126421148e38abe 0x74e12781d291cf))) (q (q (w 0x109424c88bb0429 0x22ee11b84ef02ba 0x204c2c084c91081 0x2475c13f0fa6) (w 0x8aa000c1e903d6 0x59a0f4c1ed047e 0x9417241318262 0x23be2d1859091db)) (q (w 0x812445c88b0eb9 0x23c60a481ef04d2 0x23ce27c82450a2d 0x97a47ac12f0321) (w 0x23d206ac1fd01aa 0x171420541b18362 0x13a4167844706be 0x6dc0dc854283fb)))) (q (q (q (w 0x23c612888f091eb 0x14ea47bc2e10589 0x1de220ac377082a 0x1d7c09588f982a6) (w 0x208a47dc207041a 0xb7c41148fd87aa 0x228420a83770a42 0x24062d488c491ff)) (q (w 0x138c32a85330839 0x10741fa88228cab 0x1076352853307aa 0x1b52299c6a511fd) (w 0x147c24185370a12 0x14cc1e883d51046 0xd440f986a511f6 0x14ce0a981470ef2))) (q (q (w 0x14cc36ac2810c61 0xfcc21c45338d62 0x55c0ae86ad11f7 0x3042ba874b0432) (w 0x143428886510082 0xe6426484c304a2 0x1de4170865491ff 0x83410481f303e2)) (q (w 0x1a8c11a810f11fe 0x2ac1da85e905e2 0xedc30983af0d52 0x1ac429988db0d0a) (w 0x93c40686308cab 0x14cc35886550d3e 0x7cc0f888f68cab 0x1de2407c209101e)))))))) (q (q (q (q (q (q (q (w 0x7cc0f8837505c2 0xf0420e48f789ca 0x23dc105837906ea 0x4da20ec5330caa) (w 0xa140ab83dd118e 0x175410c86b306fe 0x3042ba874b0b6a 0xd3c35480130156)) (q (w 0x1a9426b84dd069a 0xdfe26484c70986 0x1acc35686a1103d 0x15d43a5821902ba) (w 0x132426186a50182 0x13dc29784e6903f 0xdcc40f80ab0d52 0x236c34283f706fe))) (q (q (w 0x93c34f810f0462 0xeb416f88f70416 0x107416c86a30082 0x94c30982510ca2) (w 0x17a42998655101e 0x3fc06e437f8d62 0x1aa407183c50722 0x17a405280ab010a)) (q (w 0xfcc273408586a2 0x1acc35684f30d42 0x15d43a5821902ba 0xd441b980850182) (w 0xeb4020837f0ef2 0xb6417082df0d46 0x43c47b820b083a 0x94c34f86510c26)))) (q (q (q (w 0x203c118824f04a2 0x130c35285e90caa 0x14cc46d86850992 0xbac40040858d62) (w 0x132426384c302ba 0x120c248882281bb 0x239c2a040e38d4a 0x156436a853881ff)) (q (w 0x1ac41e885210d5e 0xdfe128877c85b3 0x5740e1881b0fa5 0xdfc3288233027e) (w 0x9dc13f869f0cda 0x14d429b868506d6 0x208c013847f11b6 0x1abc2ac879b05ca))) (q (q (w 0x131426186a505d6 0x21435584410d62 0x94c05943918d46 0x14013876d11b6) (w 0xc9c1f482e50a9a 0xe3c1ca83730206 0x1aca1f4c4f7075e 0xfa435483910a3a)) (q (w 0x17a435682ed05b2 0x1e6a16cc6b1010a 0x11fc35743918b52 0x208c28f853507d3) (w 0x10761b586a50722 0x101a261c84f0d61 0x111c0e180411086 0x8d43ac8651027e))))) (q (q (q (q (w 0x1a7c342866d092e 0x1f1c46d827f08f6 0x148401385390a6a 0xe4420e82e5063e) (w 0xedc1b586130986 0xb3404286ab098a 0x1ac416c84f50d46 0x21436e86ae810b)) (q (w 0x145a042c6b105b2 0x1d3c33642cd8a9a 0x1ab429b826304fe 0x13242ac86dd08fe) (w 0x18c216cc6af0a3e 0xed41b9839187ae 0xdda042c6b1010a 0x1aca042c0850722))) (q (q (w 0x1b54103439189e6 0x30220ec08509ca 0x1040bcc1790e6e 0x11ac29b44c3888e) (w 0xa14359854d0a86 0xde216cc10f05b2 0xb6441183d505aa 0x137426b86a5076a)) (q (w 0x139436c869f069e 0x19441208685010a 0x1074129861304a2 0x1aca16ac6d50d62) (w 0x1ab4357844f1042 0xb5435182f101ba 0x8c427085e90746 0x1a1405582510ca2)))) (q (q (q (w 0x184c1a686a90482 0x214358841d04a6 0x3762cc82b4810b 0x116c10484d90a29) (w 0x1d7216ac251029a 0x23e410642d9910e 0x1b6413b81f303e2 0x15342a1441d849e)) (q (w 0x1aac22b86ae898f 0x1a9c35884e909c3 0x16ec2e7452f810a 0xf6c193841e8a67) (w 0x14541e182810402 0x16a427988c50a6e 0x156424382850d66 0x19563a786ac8bd3))) (q (q (w 0x9fc100866d110a 0x184c08784c904c6 0x15643a08685090e 0x1a7c29786af0bd2) (w 0x1ac427486ab083a 0x105a100c0850d4e 0x121c29b812309b6 0x19b43b086548247)) (q (w 0x48c131827f0402 0x15643a086850bd2 0x1a94309810f0d5e 0x1aac20e869f0992) (w 0x21435386b109d2 0xe4428a42018a5e 0x213c32ac2530bd3 0x806358852f0402)))))) (q (q (q (q (q (w 0x207410485310f01 0x9440a6845b05aa 0x1ac435582010ca2 0x21604286a709d2) (w 0x139a100c84f0bd1 0x23f2297c4f30a3a 0x802298c6a507a2 0x117c357420184a2)) (q (w 0x80635882010d43 0x1ac43a7c5590a25 0x13dc1d186a88efb 0xe6435886af0efa) (w 0x1d3e1c8874e8efb 0x43c055848b103d 0x80c342869f0a7a 0x2140f88241049e))) (q (q (w 0x8c42ac82010ca2 0xed435486a30082 0x2141d7836906da 0x1d3c3be82010ca2) (w 0x80c09186aa8403 0x1a9410086a709d2 0x15642f48559010a 0xb8a100c6b10d5e)) (q (w 0x1064194884f0f4a 0x94c1fb81470836 0x1c35384e90d56 0x26c10086130d62) (w 0x80604282010c26 0x14dc29e851f0a61 0x1a9c04f863087ef 0x21422b86ab09d2)))) (q (q (q (w 0x80635886af0402 0x80404288b70c61 0x80628f8822810b 0x214351839d0e71) (w 0xd722f4c34b06ae 0x70c47545c58b8a 0x93c46b86b28e9f 0x1e0627b885c8efb)) (q (w 0xf4c1ec83e90011 0x7c43e385370ef2 0x81c31884df03e6 0x9dc2ad86a5010e) (w 0x7f435543e9849e 0x147c29b847b0826 0xf2c1e983d91046 0x4e43be855b0d4a))) (q (q (w 0x15dc16785c28ef3 0x11ec20987d90d56 0x20940f1853d020e 0x21445a81390ef2) (w 0x5b43be843f0ab6 0x18c41f4824f04ee 0x1db41d886a70d46 0x156c107824f0a2e)) (q (w 0x51c45b41e389ee 0x104e13d88b9083a 0x22e43bc85a90f8d 0xfa42ad863104f6) (w 0xec41d786a30d4e 0x156c0f1868511e6 0x21c13b88b083c7 0x4640ec82be87d3))))) (q (q (q (q (w 0xf4c1ec8200883b 0x806352853d0a6e 0x1df40f186a10ca1 0x139c0f6868483c7) (w 0x19442908353046e 0x13dc22d80e3081a 0xf2c45586ae81c7 0x9dc45c813903fa)) (q (w 0x194411b868507d2 0x1aac0fec6a10d4a 0x1db4353877d01c6 0x8c428b83b10d46) (w 0x38e2ad84f703c6 0x14da0fec1fd0ef9 0x9dc209840f09ba 0x116c32882370d0a))) (q (q (w 0x1df407181fd0d56 0x1a8c3b686a70172 0x78c11885170762 0x1aba071c55b09ee) (w 0x28c2fb81fd889e 0x22c429b82010046 0x8dc34282771172 0x2e43be855b0ca2)) (q (w 0x38c23d86a10462 0x156c0f182310eda 0x1f7c30940e38efa 0x38e2ad84f701c6) (w 0x95c2ad83910a2d 0xd4e350877c83c7 0x172c1e5873f0e71 0x126425584230a6a)))) (q (q (q (w 0xf74359851d0a82 0xe6421f855b010a 0xedc353834b0a16 0x1aa435182eb09da) (w 0x1df4210846701c6 0xfa61a981e30772 0x102417d816f084d 0x16e43c585710b46)) (q (w 0xfa41be816f8b6e 0x21427682eb07da 0xd2c1cc877d087e 0xd4c32880e30d52) (w 0xee435182cf0802 0x78e0f183b70d4e 0x1df40f181fd0d59 0x7f614d84a683c7))) (q (q (w 0x78e3be81e309c1 0x122c29888711045 0xd4e35283f708fe 0x1a142cf85b506c9) (w 0xd2c16788f305f6 0xbac1a986a70776 0x1aac35186ad0082 0x115c22e844f0ca2)) (q (w 0x1df421f855b08be 0x1aa40f186130746 0x38e357827701c6 0x78e27a83b51009) (w 0x15021a9c0f907cd 0x115428a43e987ba 0xfb40b743f789ea 0x16ac2f4416f8882))))))) (q (q (q (q (q (q (w 0x108c29a85c90796 0x14742a084990956 0x5bc1be83dd0d66 0x1aa427682eb0696) (w 0x145c3a283b30ca2 0xbdc35780850a2a 0x11041f68401074e 0x103e1298391059e)) (q (w 0x10643cd802705c5 0x104e26a84d3082e 0x103c35584570ca9 0xe44379440f8d5e) (w 0x103e20786a704a6 0x13d422782530a29 0x103e357840f0d5a 0x1a8c22e82530f49))) (q (q (w 0x48a207c6af081e 0x1abc35284570daa 0x16a436a853688ab 0x10dc174838289c3) (w 0x23d427880ab0b6a 0xad415686a90b2e 0xa1408283dd07c6 0x1acc24f85430a82)) (q (w 0x70c09f88130d5a 0x1234411866d0a42 0x138423d847f0916 0x43c35780850d4a) (w 0x38c34f840f0c26 0x115435586850462 0x1fc2298c5130732 0x122c246882307a6)))) (q (q (q (w 0x1a9429b853908fe 0x98c35780e30d3e 0x18c2298c5310b52 0xa143a745c38402) (w 0x12ac24685430cda 0x1acc2d484e108f6 0x1abc298844f0d5a 0x1a1411880e30d3e)) (q (w 0x19441c884550d56 0x138622e878088ab 0x1156128824108a9 0x194434284f90e89) (w 0x170a298c239046a 0x170e357848d04fe 0x4e40e188430809 0x80445a866d08f6))) (q (q (w 0xfb402082810b86 0x18c435586a30d5a 0x115c22e844f0ca2 0x21428a8745087e) (w 0x1a7c35784550a62 0xe44207861301c6 0x38e1fc84e6810b 0xbe421185c90b3d)) (q (w 0xe461a5837c8403 0xbb2207c281040d 0x1e6222ac2f30762 0x1f405945318292) (w 0xe3e1ca838f0206 0xe0a042c84f0109 0x59411745338a66 0x8a20b2c1f70a06))))) (q (q (q (q (w 0x94c28c45039066 0x6401181828a33 0x170e22b85148307 0x91c2f4c45b0a29) (w 0x3e428145f789f2 0x149c1f3450381ea 0x1e7232ac5470c27 0x1eb42a384df0206)) (q (w 0x19b614c82a10966 0x1d12342c3b50f61 0x1d5a350c4f9048e 0xf7407f46a389f2) (w 0x13cc2aa851681ff 0x13cc2aa86f28d4b 0xac627a82b08d57 0x1b562e5873f06b9))) (q (q (w 0x1ce627985530eb1 0x100e201889705f1 0x1d5e27985530a29 0x13bc05582eb104d) (w 0x1df626883808ef3 0xfec3cec1b702cd 0x127c3df88210876 0x1eb6000856e8877)) (q (w 0x10ea3d8c34b06c9 0x109a3efc4f3089e 0x16542d18219099e 0x133e27785bd0b72) (w 0x133410c88ef084d 0xbac267838109a2 0xe9627780ab074a 0x1592213c24f0d49)))) (q (q (q (w 0x1d5a0acc15b02b2 0x6c025415b88be 0x14941fb84a68037 0xaec3cf85450a8e) (w 0x95427985550f56 0x12e0ec81cd03b6 0x32414d816b02fd 0x81440e82b903e2)) (q (w 0x7440e9814904e6 0x235c231855507ee 0x34e06983c88193 0x150a0bfc5df06f9) (w 0x127c27d8541020a 0xf0c0fe854083a3 0x140c0d741d9877e 0xa6427f82bb0572))) (q (q (w 0x7f60888068835f 0xf260ed824b0301 0x64a0fec11903f9 0x64e0d1819d0902) (w 0x6761ec848b0a75 0x1e8a0d1c44911a1 0x13ec3ca44cf8892 0x3d406644d18a9e)) (q (w 0xa6c2a140cf819e 0xc4a252c4fb094a 0xa6415c431387de 0x51c3c343ef8aae) (w 0x149c27e82968acb 0x6cc0db8136852f 0x1041d680c2826f 0x122c23f88028367)))))) (q (q (q (q (q (w 0x8b411245b98e12 0x8b631e880a844b 0x2d22d6c1f90b59 0x11c0c340fb81f6) (w 0x9b410245df88c6 0x6dc08e82bc8c7b 0x28c007816b00ce 0x1a96102820904ea)) (q (w 0x12fc0dc846b0951 0x3e42a247878982 0x3e603487ab057a 0xcf619f833d0a81) (w 0xcfe0c287a902d5 0x1e5614d84a10a85 0x1e7e279854d0a29 0x1b2c3d1c2350d39))) (q (q (w 0x17942af80149003 0x202e13a88b0900b 0x1a92407c32905cd 0xf242ef81870086) (w 0x146c1da83f70e82 0x76c231875509b2 0xae413a811c8087 0x19c0db83c9857a)) (q (w 0x177e3c3816b0686 0x12a403381bb0791 0xc0425f84c108d6 0x50c2ef81850f9a) (w 0x1b2c39981db0086 0x13cc28d83f70e82 0x8c4021c4630eaa 0x1e8c31443c9908a)))) (q (q (q (w 0x1d541e484f30e82 0x20721e4c463108a 0x9b412f45df8296 0x190a352c52303de) (w 0x81a3d1c5cd011e 0x226c29c47cd84d6 0xc7c1ed481b8796 0x177e04e85de903f)) (q (w 0x3ea3c4c1f10f11 0x7dc3eb40818102 0x584154822681f7 0xd401b822a82c3) (w 0xdcc19382e4806b 0x4141f342e586ea 0x15043b683e68faf 0x13cc18f846b07b6))) (q (q (w 0x32424b4821865a 0x1eac14c841d1042 0xafc15c832d01ee 0x17a402587bd0a72) (w 0x12e28e84f30e8a 0x18923f4c4e90fd1 0x8c4279854d0e8a 0x208e1c485409043)) (q (w 0x22321f4c49907d1 0x5843ae81630206 0xeea0b0c4f303da 0x2841dd41638126) (w 0xdc0af81630596 0x584155888d0456 0x13cc0f6851d0a2e 0x11cc1f3854082c3))))) (q (q (q (q (w 0x20c27383ff063e 0x89c11582ab016a 0x584104817b0286 0xfdc28a85e903da) (w 0x207a041c4f30a3a 0xf6c29a41618632 0x220418c846d0502 0x139c0af817b07fe)) (q (w 0xe2c1f183850456 0x14741fb85150bd2 0x13cc28b83af03da 0x14dc14083da82bf) (w 0xc6418f846b0a6a 0x15142a081bb094e 0xebc0af81638a3a 0xa6c0fe40838106))) (q (q (w 0x1e8a0afc2bf0572 0x1a620bdc643013a 0xf2436382350106 0xfdc27985171042) (w 0x12a041c2310a9a 0x180c382808304ee 0x8c40ad854d0462 0x62400d81808097)) (q (w 0x12a43c380610037 0xcfa041c46b095a 0xc6419c815b80e6 0x6e400d41818952) (w 0x20c260818100c2 0xce4030815a8037 0x6c25d84bf064a 0x76c1fb86a10037)))) (q (q (q (w 0x12c1e482310abe 0x2004314408388be 0x20e04186a10096 0x56e16784e90811) (w 0x60622083ed0afd 0x20a0c4c44110fd 0xfcc0b540838ab2 0x940c3841b0356)) (q (w 0x6600380190306 0x106c20c836f0dbd 0x53416a84d50032 0x6622d87730bd2) (w 0x7f2012c04b1001 0x60e15c82bb039a 0x61e13d83d90a79 0x2c623a80b100d1))) (q (q (w 0x1daa0e6c03905e1 0xf2c1af42d5806a 0xcfe241853685e3 0x60e0c1841d08e9) (w 0x642040c5050101 0xa3e14782610252 0x215c3c485df0b7d 0x442df436f84a2)) (q (w 0xe921e4c70d0026 0x16fa20ec15d088a 0x1074314445b828a 0x11ce1da83b70dea) (w 0x1d340de801b0e65 0x141c1da83b70c52 0x227427a84f90a16 0x17d433484f70e46))))))))) (q (q (q (q (q (q (q (q (w 0x121429b401b89e6 0x12b6279864a8953 0x15fe25684d71021 0x143428383b50031) (w 0x12b404f84f90afe 0x136412882088dbf 0x1bd41da857e8ed7 0x15fe256809f09e6)) (q (w 0x135c1db809705c9 0x1b2c087801a812f 0x52413182750d06 0x244172850d06de) (w 0x18a426b81430b7e 0x1b7c2bf82f7012e 0x1daa00dc4f3095a 0x12b4359801b013e))) (q (q (w 0x218429c401b89e6 0x6c135836e8123 0x204200dc4ad09e6 0x227426b823708e6) (w 0x13dc39184f50e5e 0x27c279801b0cd2 0x94c207401b895a 0x27c00d8629012f)) (q (w 0x6e27984ad09b2 0x11ca256c41d0de9 0x18a40a58669046e 0x9c0118375076e) (w 0x13d4397889d09ae 0x6c27984f70e46 0x18a416d84ac88e7 0x1434129866906ea)))) (q (q (q (w 0x284104876b0462 0x1cbc44e84d709b2 0x13cc27b872309ea 0x2da00dc4730036) (w 0x25432540b7819e 0x104c2438732819f 0x6c38c84e90e52 0x13cc3f542db89e6)) (q (w 0x54c2df808d040e 0x13cc12984d9028e 0xb3c3a881888827 0x1114209872907da) (w 0x1c6444e84eb02ba 0xee437a82eb0036 0x13d439784f70e46 0xd720c4c13909e6))) (q (q (w 0x1f92209c2f907d6 0x171c2da85a50ad6 0x110416784090b82 0x19a40a6872907da) (w 0x13ac09c82db0312 0xe6400d87190696 0x1bd417585070a16 0x13dc39186290772)) (q (w 0x53627984f50e5e 0x534067c0cf0411 0x13cc314825309b2 0xec04380cc829b) (w 0xe0417d8363014a 0x171c2da85a50ad6 0x110416784090b82 0xbac1a584e907da))))) (q (q (q (q (w 0x9b40424189873a 0x5343d7851a85b7 0xd8e279862904a6 0x18a412984d9019d) (w 0x1fcc39440cf89e6 0x13dc39184eb0312 0x18a4129801b0e32 0x33c09c8363029a)) (q (w 0x33e27984f50e5e 0x33c0a6c7f70de9 0xc8a067c36309e6 0xf2c1ae41898ab2) (w 0x8dc1d2814c86c7 0x10fc403866902ba 0x33c27a872f113a 0x53627984f70e46))) (q (q (w 0x1242b980730605 0x100405c83090076 0x9f4105403b89d2 0xec32584d9013a) (w 0x2ac1a5860905ea 0x5b40a68139073e 0x33c11b841d0dea 0x1c6444e84f70e46)) (q (w 0x1a0c27a872f0036 0x1e6201dc4f3027e 0x4e426c803b0a1a 0xee279813f0d06) (w 0xec04388cb0415 0x4e426c813f0d06 0xf4c1e4403b89e6 0x8142848483113e)))) (q (q (q (w 0x106426984d90502 0x53420d82dd05ae 0xec39484d50272 0x33c11b841d0dea) (w 0x13d439784f70e46 0x13cc32584f3113a 0x9443f582048077 0xec334813909b2)) (q (w 0xa041b7403b89e6 0x19a427980498c96 0x15f43f1407389e6 0x6c38c80ab0b26) (w 0x13dc39180cf046a 0x1eb20a6c4f3113a 0x2fc45982dd807a 0xfc16e42f5846a))) (q (q (w 0x1ca40a8868285bb 0x10fc22181c30e66 0x15a416e817502e2 0xa2414582f50af6) (w 0x13540a682190436 0xe7c38586070dc2 0x13d4397807302ba 0x1c8c055803b046a)) (q (w 0x6c38c80cf09ee 0x53627984eb113a 0x42c060873702e1 0xa2c2b782dd038e) (w 0x86410d80010512 0x43c0604001846a 0x48a085c5930afa 0x21413582070a12)))))) (q (q (q (q (q (w 0x13540a886830bea 0x192c043870d09b2 0x22c000810b0176 0x13ac37086070e16) (w 0x1c641cf803b02ba 0x1c8c11a80ab0036 0x227427a872f09ee 0x2ee2798073019e)) (q (w 0x70416884691199 0x1f4c2048405084a 0x2ec39483ed0886 0x163c3c583e107be) (w 0x15842c885a30ad2 0x42c01f85930b76 0x1c2c0a6808b0002 0x57427586e10c0e))) (q (q (w 0x1c641cf803b046a 0x13dc39180ab0036 0x13cc27a872f113a 0x1ccc22e8073019e) (w 0x8d4039841d0dea 0x1cbc27b8723019e 0x6279889d09ea 0x15f439980bb0fc5)) (q (w 0x864394859308b2 0x1bd400084c909d2 0x8d4039815d083a 0x1c6427a872f09d6) (w 0x1c8c06780ab0036 0x644e84f309ee 0x13a439482770245 0x41c146403b8e1a)))) (q (q (q (w 0x86c05e82850c96 0x16ac2d9874b0ada 0x206c1b040738156 0x93c1cf84d300e6) (w 0x107437a845d0076 0x1cbc0ae873310c2 0x13dc391823709ea 0x1b2c275889d019e)) (q (w 0x13cc00d87190002 0x81c13a864a8037 0x1b2c12784d9010e 0x6e00d84f30002) (w 0x19a4325827506dd 0x13cc00086cb0036 0x6e04187328003 0xee38680090791))) (q (q (w 0xbb2039c0850d61 0xe417940838072 0x2f601c84548177 0x2122067c7091005) (w 0x1574437410b8cea 0x54627b87da829b 0x23020b8c483117d 0x27c10b41c1890a)) (q (w 0x85e12b86aa838f 0x16b2146c487099d 0x70443342d18a0a 0xc601882c085db) (w 0x1fd2160c1f311b9 0x2e401242f387e6 0xbd62ab8794804b 0x1072181c4410fd1))))) (q (q (q (q (w 0x154c3ef4309846e 0xe0627d87be86df 0x1de21d2c2ab0a05 0x17dc00c43c9873a) (w 0xf7e01a878c8033 0x169a1c9c1fb0725 0x15540e944058c76 0x1066224873a83a7)) (q (w 0x60a20dc4fb0875 0xbc0ac41838486 0x32612580c8805f 0x10a0acc31f03b1) (w 0xac16e40438f66 0x76625b866c8057 0xe9207cc33d01f1 0x94400c424389fe))) (q (q (w 0x56629381588033 0x762021c8610085 0xf4429a41d989fe 0x428942dd8b52) (w 0x120424d8478874b 0x14059418f831e 0x16741c7810305ca 0x111c36d438f869a)) (q (w 0x15142948072883b 0x37221dc285050e 0x1e7421a40dd8b0a 0x1b8c20c83f3000e) (w 0x59a20cc4f3093e 0x136c1fd8791094a 0xfee27d84370866 0x1a3a224c47f0a6d)))) (q (q (q (w 0x14dc0ce83d308fe 0x11a62ae87c708ab 0x20d2239c68f0a3e 0x36412f44a588e2) (w 0x14ac33844ad8a5a 0xf4c1ec8472896f 0x133e29285d888e7 0xafc15d81df0f55)) (q (w 0x43401f80c08577 0x43623f853c807f 0x122c347852108d1 0x11cc2ae853d021a) (w 0x12fc19284ba821b 0x8140f888de864b 0xa4c3444469841a 0x436086869888e7))) (q (q (w 0x1ed226ac08b0fc1 0x9bc06c852d0da6 0xf441ea868e89af 0x140e0f7820689d7) (w 0x141e29b832d0a71 0xfda284c54d0a3a 0xee40e6450d84a2 0x1214009456f8766)) (q (w 0x66c23c4495892a 0x34415781370376 0xff425b852b01fa 0x134009878f0f6e) (w 0x135c13781fb00a2 0xe4c0c5800d000e 0x1c26b826f00a2 0x5140d0404d801a))))))) (q (q (q (q (q (q (w 0x135c0c5804d0382 0x136137800d000e 0x84a028c4f510f1 0x1f4a068c21b0996) (w 0x9443c440fd8ede 0x62e22982ee826f 0x4a0fdc24b0f11 0x862109c3d907a6)) (q (w 0x812053c1eb014e 0x13dc3ee421b849e 0x812157c25704df 0x153c19e42ef847a) (w 0xa642a3433d8a3a 0x1c34279833c8727 0x202a19ec7090e0a 0x155c1c943fd813e))) (q (q (w 0x11e60ae80d08727 0x81a25bc26d040d 0x132e04a81ed047e 0x20611380810449) (w 0x862147c28f04bd 0xbac1be44d7805e 0x15fe14084ca8af7 0xf5c1e883d50459)) (q (w 0x1c5c1eb86488b1f 0x169e3f684088b3b 0x63a2d6c45d0a35 0x23b20c7c3f90a56) (w 0xdc61b883730f36 0x4400483210595 0x1b022ecc33d1056 0x1a22fac68709e2)))) (q (q (q (w 0xcf41504069867a 0xf7e19e83de8543 0x1eaa0e5c33d0395 0xcf43db45f7867a) (w 0x152619e85488c0f 0x4a23ac33d08e9 0xcf40e44013867a 0x4619e80108393)) (q (w 0x8ea004c33d0011 0xcf4091423b867a 0x74e19e81d28247 0x7620fec33d03f9) (w 0xcf406441d9867a 0x60e19e81828193 0xaea058c33d0161 0xcf40af42bb867a))) (q (q (w 0x125619e849482bf 0x84a026c33d0099 0xe3c1ca4213867a 0x13b4349433d869a) (w 0x19e4276867c871f 0x127c11084368cdb 0x13c438f43818702 0x13c438e46718d32)) (q (w 0x13bc1c746758d2e 0x1c6c2768724871f 0xc8400482ca8d13 0x4b427183f50022) (w 0x4b61b5841f082e 0xfd622384430ddd 0xfd432b84410cc5 0x105e27686ea87eb))))) (q (q (q (q (w 0x107e36084ed0d89 0x1a521c7c38f0ce9 0x13bc389467589de 0x127c21a46ab8d22) (w 0x59e09381668d63 0x11fc17683bf0a81 0x1b4e29b85390956 0x89236dc5a90ecd)) (q (w 0x15140d7838b006e 0x2c236fc2990f22 0x137c01a82270356 0x235415c80750dbe) (w 0x23d40b440758532 0xe2c114822503ee 0x1e42058c2990a8a 0x153c46241af835e))) (q (q (w 0x1b1c23f88c28453 0x1c16009833a8dbf 0x1c2624f84510971 0x1c361ea84910f2d) (w 0x4400980090bad 0x4400982c48e6f 0xb7e17082df0642 0x2400880130bc1)) (q (w 0x1cee1e8803a85c3 0xf4c29c475187aa 0x1dae2a785388ecf 0x33e1e983d9019d) (w 0x6be2a8851d035d 0x128e25183f90879 0x1a23b9c3d30075 0x1e425d4045808a)))) (q (q (q (w 0x147426347798972 0x1e1e22b83a4898f 0xce23c6c0110bb9 0xf8c2a0407980f2) (w 0xe2421943398a4e 0x44c03444338a82 0x14a406a478f8236 0x1e6601185f08f2b)) (q (w 0x20a21cbc525072d 0x149c00943438686 0x4c3c647a38a4a 0x9e4249478d8012) (w 0x113c2ac87408f57 0x81c3cc82048f5b 0x52c2f847998f12 0x4541ef47b58286))) (q (q (w 0x156428a40cb8196 0xf7e2bf864a822b 0x121c171802705e5 0xd641af42e3851a) (w 0xbce167878b0e7e 0x32a171c32705c5 0x9c1bb40c7818e 0x11601980448197)) (q (w 0x1dca1acc3d90075 0xb3c0b7477388fe 0xb3c2e2840882df 0x13a40b745c587da) (w 0xb26164861682df 0x14ca08ac45f0229 0x55c0c083a105d6 0x13e43ae8227014a)))))) (q (q (q (q (q (w 0x1294067453383da 0x33e13885390a6e 0x19ca30bc4e90f09 0x10223c2c67b059e) (w 0x49c37142d385a6 0xfcc4728439000e 0x44004833a87e7 0x7bc3ad4439890a)) (q (w 0x12de0f784b68dc7 0xfce27a844b07e5 0x12da3adc4f51099 0x115c09147b784a6) (w 0x1f6e0ae81808f7f 0x1f860a381530bad 0xb4a3f1c14f0415 0x17c02942d38282))) (q (q (w 0x1f960ae883880a7 0x1f323dfc5590f7d 0x115429c47cd83de 0x94c3e644558ab2) (w 0x94c10347cd812a 0x25404b47e9812a 0x1fb623f8636812f 0x16b23f9c2530a2d)) (q (w 0x15643b445ad8ab2 0x1fd604c88ac8ed3 0xd723fbc28310d9 0x7ac01748018b56) (w 0x12e403c84ba805f 0x7ae04d87b680f3 0x101e20384c50815 0xe8422282eb02fd)))) (q (q (q (w 0xa0442b846882ff 0x52c2f7440b8c5e 0x102c14088570286 0x3f43ea440b8c5e) (w 0x1cbc3ad873281fb 0x1a0c39481c301fa 0xa1c2df814f02a6 0x1acc0f281f10272)) (q (w 0x2543e687e9041a 0x192c12987830466 0x1cd400087ef0fd6 0xf7e1ef869d0d96) (w 0x14dc1e9847f0f19 0x11a62ac819d0a72 0x12e61ec83d30f19 0x1316283882b07b5))) (q (q (w 0xb8c14645ef8a72 0xf406142e3918a 0xf641e986bc807b 0x1fa6248853a8f6f) (w 0x1fbe0f68241040d 0x200e0a1814b0bb9 0x18741ec848b0a79 0x11a6140855908d2)) (q (w 0xb4230ec2d10145 0x107203ec07d05b2 0x111c17942d18386 0x7b411e853085b3) (w 0x7b411e820685e7 0x5240f983448a63 0x94440e82070296 0x23c3234807826e))))) (q (q (q (q (w 0xbcc01188e09017 0x201c12881371102 0x204604e859a85e7 0x1934026881b811e) (w 0x27400a481d8c56 0x202c00a481f811e 0x102a405c1370fce 0x206c3f742f385e6)) (q (w 0x1934327862b0f26 0x9432742f385e6 0x193e1ec87e88817 0xf2026c04d10bd) (w 0x13a416c403d8116 0x1a04026864885b3 0x1fa642f8648809b 0x68231ec1ef0c79))) (q (q (w 0xf4c1098495031a 0x5142cd40e981d2 0xd120c6c64d029e 0x6340a481430296) (w 0xfb422188928287 0x1944135862a8297 0x6863da8666831b 0x194603481bb097d)) (q (w 0x15ee1a5839d0af5 0x1ed60a381530029 0xb9a40dc63d0109 0x7c4408479b8f36) (w 0x215c0a18205041a 0x5da408c64d04fa 0x207440a48218082 0x92428b481d8c9a)))) (q (q (q (w 0x4fc2d387d2904b 0x14da419c3ed0386 0x3f423d81e705b6 0x3f60e1813f11d6) (w 0xb6e33984950871 0x10e600880090e09 0x185a085c4910215 0x11b41ff4495873a)) (q (w 0x7ee13b81fa8c2f 0xe5a251c4fb0945 0x13cc166439789f6 0x131e27984c6859b) (w 0x43219cc4fd0671 0x14743b5410d84ea 0x60627681808e0b 0x102a2bdc4ed0af5))) (q (q (w 0x944021440b91b2 0xaee2ab82ba8087 0x1f923b5c4f10fb5 0x13a416947db8886) (w 0x3a614180e885a7 0xbca141c2c30625 0x13fc03a42c3915e 0xbce2a786d280eb)) (q (w 0x75a189c5010865 0x148c06741d789fe 0x10ce27485c4819f 0x2c20bfc4ed02fd) (w 0x54420c40b189fe 0x140627787da8833 0xbca03ac24500e9 0x110421942f38a3a)))))))) (q (q (q (q (q (q (q (w 0x106620c87748867 0x171600480130595 0x1b4e14088570f31 0x215c42f81a10419) (w 0x20520d0c6670f12 0x1dd6340804d0292 0x24e05080930bb9 0xb12050c27f0311)) (q (w 0x7c40e34789804e 0xcf23ccc20d040a 0x175219ec3af09ee 0x8d4205477d8efa) (w 0x16d43be440b8566 0x10723bec0ab0e96 0x191206ec1c301ba 0x1f6e320862f0612))) (q (q (w 0x139429c850f06e5 0xd5c3cc820b09be 0xdce04f828107ae 0xdac16f85211189) (w 0x13d436e828d0f82 0x207a146c55908ae 0x11c413042df8aca 0x215c09b85e28a1f)) (q (w 0x1b7612882810bbe 0x9a613582690c59 0x19c0db888d0eb9 0x90427c81ed111e) (w 0x904007807c8f33 0x1f962ac84e080fb 0x205600580030bb9 0x1022287c52b0a1d)))) (q (q (q (w 0x50c40e42838506 0x9a431586690f2a 0x9a440387748287 0x23842ef862c8eeb) (w 0x1344788251026e 0x1360a182690eea 0x1a74325826b0a61 0x197a0a1c5290cd2)) (q (w 0xc52134c7210e72 0xec04780fb013a 0x19a4304869d0c96 0x14a4295852d0286) (w 0x102c34d40fb89a6 0x12c3244143846a 0x96c135818d0c96 0xc740118880831b))) (q (q (w 0x1fc09781b10fd2 0x97c12e85030102 0x20c411880fb031a 0x4d4273407f83de) (w 0x150c12e8355036a 0x20629484ad01aa 0x1dda06ac09d0fc5 0x3ee3ae85450716)) (q (w 0xf9c22e831f094d 0x23d4081842d0776 0x15142a187410eee 0x7b412082270eba) (w 0x153c1368506825f 0x6c610983da831b 0x1c141f1849d0bb2 0x153c13685450a86))))) (q (q (q (q (w 0x13f40c6c357031a 0x1474039828503de 0x20ac23f82e08427 0x7bc38285070a6e) (w 0x1474354854f04da 0x84e142821304b7 0x6c212fc0130bb1 0x14e423b85d907c6)) (q (w 0x215426385090876 0x7bc27e825d0e62 0x1a6438f86af04da 0xa1428e83570426) (w 0x1474142818c8363 0x96c03981f509fe 0x11dc12f418d850a 0x150c283853907c6))) (q (q (w 0x1cc2109c25d0a8a 0x7bc109825b8a9a 0x63438f86af04da 0xa1428e81b109fe) (w 0x1a3c44a8508831b 0x131c2a2849d07c6 0x13f434c869b0aa6 0x153407d41b18b52)) (q (w 0x229c29b40fb89fa 0x153c2a283e30b72 0x13f40d880fb0e62 0x442e241b18b52) (w 0x150c1e1849d0427 0x9762a7819d0e0a 0x63414282870361 0x13fc2a7812e8363)))) (q (q (q (w 0x976140825c84bf 0xd5c05c825f0e41 0x1534097426b8b52 0x9ac38f412f89fe) (w 0xa1c14281b10d26 0xa0422a418d831a 0x2ac34d86990c5e 0x134433841b18b52)) (q (w 0x1d4c2cd426b871e 0x4c39c84e90bae 0xbb4004868f0022 0x127423d85b90dfe) (w 0x150c29b83d30932 0x153c268819d0e0a 0x7bc04042e18502 0x14dc03983d30382))) (q (q (w 0x1cc442a8287113e 0xd5c14082e10d32 0x862040c5a9050a 0x1ce4315815d0056) (w 0x191406082890516 0x18bc324863b0c6a 0xa7c2de856d0b2a 0x153c268854507ba)) (q (w 0x191c2d4839f050a 0xdec1358081021e 0x13143824081850a 0x153c039826d019e) (w 0x13cc34d8731050e 0xd5c0d8808109b2 0x1922040c5a9050a 0xd5c05c825f04ba)))))) (q (q (q (q (q (w 0x20c427f85a906f6 0x4bc39840cf83da 0xd5c05c8081019e 0x2062d4837b050a) (w 0x84a067c27f0925 0x9b42f741b18642 0x97623581b08427 0x227c283853707a6)) (q (w 0x14da12fc2810a86 0xf0c12ec50704ba 0xeea135c5430a72 0x1e5a144c2cd08c6) (w 0x632145c48b07b2 0x153c39840818102 0x9aa14fc54d031b 0xc8600082e18a9a))) (q (q (w 0x21cc29b83d30b71 0xe7e398838f8a9e 0x68614083210341 0x68432480fb025d) (w 0x8c4142835703da 0x20411c85a90286 0x118c3c040818172 0x4be2a787f681f7)) (q (w 0x141c29b84a50075 0x1a94136821301b2 0xa141ab80d983de 0x1a7414386b30b52) (w 0x1fac29b41a18102 0x185a109c0810b52 0x10ac0998213081a 0x1d741c3822709ce)))) (q (q (q (w 0x1cd43bb87410482 0x6840f687230a0a 0x68604085a9050a 0x8e4334801b0e69) (w 0x84e04087348037 0x14da0d0c1a1108a 0x21142d483218502 0x215c1aa43878426)) (q (w 0x1a740f6824109ce 0x1acc01d828708da 0x227c28380d907a6 0xd5c00082850502) (w 0x84c0d0837b0b52 0x2114040864b070e 0x52417740818426 0x65402640d983da))) (q (q (w 0x127c411841a809b 0x5262a982b1089e 0xba0d0c79902d1 0x175405680d1007e) (w 0x11743ab402f8156 0x10d41c4885a8427 0xac4227849f086e 0xe043ab42ef8aa6)) (q (w 0xb1c3ef4355889e 0x4c17680fd0bae 0x196c00486ff0022 0x14dc39c83d308fe) (w 0xe3c22a828b0e0a 0x1cc41c3c2810a9e 0x14da1c7c5a90102 0x227c1e9828102e2))))) (q (q (q (q (w 0x1036393840b8b52 0x10ae09b85df10b1 0x19fa21ac28104a2 0x704087804101ba) (w 0x1f5a21bc0810cca 0x1cac26385410316 0x125c07e846b08da 0x19940e086f10cfe)) (q (w 0x10dc0c5c4010d32 0xe3c000840d086a 0x227c29b850707a6 0x2042d483870502) (w 0x1036278877c871f 0x2041c3825b071d 0x1ddc398425b8b52 0x150427383e7070a))) (q (q (w 0x6c412e847f08da 0x141c13583d30556 0xa042d4889f0a6e 0x96c14f81ed09fe) (w 0x1bfc23f872684b7 0x127c322429f82e2 0x18b41df80fd0a82 0x141c0c488bd07b6)) (q (w 0x1ce431585370a72 0x52432040fd8c8e 0x70c185874d0c8a 0x3f413688af0c62) (w 0xd5c00087390c56 0x191c08785a90102 0xbca07ec6490c5e 0x18e402080dd115e)))) (q (q (q (w 0x18ac2e182130c86 0x13fc39c82410e82 0x43c32480fd0c8e 0x96c324854d0102) (w 0x150c110805081fb 0x7d4135425b89fe 0x7d627f82710546 0x199c32481ed0da5)) (q (w 0x139c1c283e684e3 0x6c412e846d0a82 0xf641e982ab0a6e 0x7b444f825f0502) (w 0x9c402582cd0c56 0x8e411880b90b52 0x12e07e814309fe 0x50c11c823104e1))) (q (q (w 0x12e025854d01fa 0x104440780070c2d 0x97e30b84e681fb 0x152c0eb842d060d) (w 0x236a185c4ff045e 0x3c00381270146 0x1d7411582a902d2 0x236a115c24103da)) (q (w 0xfe40d8438f8e8e 0xce4189832509c6 0x127c3ad814902fa 0x153422782b105de) (w 0xe2411085468293 0xac4177849f0eae 0x5f62a9844f06aa 0x1074325840b0e51))))))) (q (q (q (q (q (q (w 0x1c8c27086f50082 0x15e42c2803d005e 0x165c2cc874b0b6a 0x19a434181c3056a) (w 0x16a42ac87e70142 0x1c2c040810f0752 0x12c34e80010dc2 0x41238114805f)) (q (w 0xf60258735005e 0x220406a885708b5 0x374325868304fa 0x170c37a87290082) (w 0x43c000808109c2 0xbc12081ed0096 0x1cd401e86690ab2 0x11741dd403d8096))) (q (q (w 0x156406ac7410eee 0xf401783570172 0x12c399804b0e6a 0x6e05c804b0036) (w 0xc8a017c4570e81 0x98c1cf403d8a9e 0x12e32485a90036 0x3762a681ef04d5)) (q (w 0x177c0f7880b040d 0x994039422184a2 0x177c09b822111c2 0x98c025800104a2) (w 0xf4c29b81c10036 0x6c131854d0a72 0xf6a110c04b0b52 0x640f78617052e)))) (q (q (q (w 0xd5c07d81370a1a 0x98c29b85390a12 0x662a685a90036 0x143411683e302c5) (w 0x643f88189090a 0x14dc284800106ae 0x16a400d82630a9a 0x3ee1dd82cc8033)) (q (w 0x6412882890ea9 0x41ab80b90442 0xa7a00cc04b0a9a 0x119c17b854d0316) (w 0x82c3d38167087a 0x1b8c070838d070a 0x1504236850f0906 0x7bc1c3825d0362))) (q (q (w 0x142400080190102 0x98c29c83d30a6e 0x15342d481f50036 0x406e82a50096) (w 0x6c13185a90096 0x15040f7825c8033 0x374153801907ce 0x153429c83d30002)) (q (w 0x12c2d4801b04c6 0xbb423f867e8033 0x1cc13280818382 0x14e41e985370032) (w 0x16a400d82630a9a 0x62432380198096 0x1b8c13081350322 0xf6c18f83c1078a))))) (q (q (q (q (w 0xd5c0f782e1054a 0x153429c85090002 0x16a400d82630096 0x62432340dd8032) (w 0x6c131804b0fe2 0x6606e80190b52 0x12e077806d01d9 0xa0a06ec1b702d5)) (q (w 0x3861e783cd06b6 0x1fa069c3e501a5 0x9c2026c2a3009a 0x13403982650586) (w 0x8d411c81430462 0x13600d80b90032 0x67444f87730a6d 0x1cd42d487330ab2))) (q (q (w 0x6e026801b04c6 0x1fe04e808f0b7d 0x6e026801b0c95 0x227a026c07f0c95) (w 0x6c2ce851d031a 0x4d628e822880ff 0x227c1eb86dd0cb9 0x6c28e807f0a9a)) (q (w 0x191a0a1c64900ff 0xb74096416b8e72 0x1c3428e8487026a 0x50c03f816a825b) (w 0xac4041833c826b 0x434283af0f0e 0xf9c12e85408287 0x14e417083d1054e)))) (q (q (q (w 0x1474000826d03de 0x4d4315416b8a9a 0xda4297407f80fe 0xb54093813311b6) (w 0x7b412084ff001e 0x2cc07a80ea8267 0xd3c0d840b38b62 0x4d62a9878681d7)) (q (w 0xf0a0c5c5530285 0xf4432d418d8e7a 0x142429b8539090a 0x89a0c8c54d0a3a) (w 0x37a095c1270256 0x14c20cec351069e 0x5520e0c09f0502 0x82413e80e70196))) (q (q (w 0x38a065c09f040e 0x35c16240e38a4a 0x34c090805d0096 0x1b3c01380d38362) (w 0x14741eb853b06ee 0x27c1fe84ff01c6 0x32c11f82810ace 0x14ea065c1ed0382)) (q (w 0xa0428e83d704be 0x32e06581ed09fe 0xb1a06bc0f50169 0x51e226814702a6) (w 0xa042ed80df01dd 0xa8c2a4806d07ae 0x37e01c809f01ee 0x13741a7835303ad)))))) (q (q (q (q (w 0x51c06f81650196 0x7b406380d70176 0x137406540bb89fe 0x1bc0f681650616) (w 0x12c42a240df80ee 0x39c1bb84dd0a96 0x5a423281270416 0x8bc0e0809f01be)) (q (w 0x37e03081ed09fe 0xf9c1a783bf06ed 0x1bc03b830701be 0xed404f83fd0242) (w 0x13fc0f680c701ae 0x49c2b340bb8176 0x7b41bb80cb01ce 0x66c45140df813e))) (q (q (w 0x159c29d80ef024e 0x37c26e83d70502 0x7b407a80f3045e 0x37e0e0809f09fe) (w 0x2ec077c3d706f1 0x3ba05dc09f01be 0x21ec06540df813e 0x7b407383670ace)) (q (w 0xa0402540cb89fe 0x4840658377033a 0xff40f680df018e 0x27c15582a309fe) (w 0x32e3d1887a818f 0x17c416582410069 0x3ac20a403583da 0x159c04f864f1142)))) (q (q (q (w 0x34c07840df8502 0x125c06580270336 0x27c18b834f0bb6 0x14ec2b3870507fa) (w 0xf5c28e80df0502 0x2ea065c1ed09fe 0xef407880bb818e 0xca4197834d06a2)) (q (w 0x8fc120809f0d9e 0x147406f82810a76 0x31e0f684ff07ae 0x13fc0f680cb0361) (w 0x7c02940cb8a3a 0x7e07680f1033a 0x37c12080bb0779 0x1adc00f8351069a))) (q (q (w 0x13fc23684e708e2 0x14ec11f80cb090a 0x7b42b380c70a3a 0x14e04f83d70502) (w 0xaac2a4819d0095 0x5540068127045e 0x7c06b8053004e 0x139c35b834d06a2)) (q (w 0x32c242846d08e2 0x159c29d80df018e 0x7b404f851d0502 0x8fc11e83d709fe) (w 0x7e04f81ed081e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040055),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(12,1148464638586191897),(13,5704785945),(15,140202028228765),(18,9187343339902711832601),(21,1582191373794627758048966672064521),(22,1582191373794443236556237485244420),(23,1153058409979617463),(24,3763523139640452431888),(26,9224480022979295723652),(29,139653681987788),(30,1148555360107724973),(31,84628054252205135909535761),(33,136902687924288),(34,905319193217540233),(36,17047691433),(38,17046978709),(40,9187550532427432140966),(45,14610172612439680614406),(52,95668115996806),(57,1523770),(58,633902378322571081395188760759),(60,77380144857966264442257608),(62,75264118741659108993310867),(63,140192094945305),(64,15906586668),(65,15436677319),(66,16711630906),(72,1126036810805772352),(73,959355791273533464),(75,136901144322201),(80,137455665553581),(83,93696104703966974746763283),(84,93696104717478324525588505),(86,846844681869239047670389465119),(88,42540468498605779993053219130208346280),(89,465520466689057718300740567180),(90,963857191877664914),(91,4381530368342877960579801465110664),(94,136904634474695),(100,77078208348276112496074886),(103,140754267447469),(104,11437260579666835849238),(106,77380440019370146706940056),(107,963858841145106578),(108,103366375350441),(109,121506639339669),(110,1035932929870848162),(112,3969690553638714933496819883413325777094098948),(113,9408947492308324597938),(116,8154240093486050418837),(124,42540468498610614810748341173879963782),(125,77078208442868199157334168),(126,1067479570759450821),(127,487326889899282490291595814244302061297734),(133,8744810659159844683820),(134,106115087179830),(138,1121531563320213673),(143,105563922071704),(145,1153054011329126588),(149,9076653869361651818659),(150,633902378211998712692253335765),(151,1148550410895990941),(152,819753550150434983),(153,631424683674665766285152116888),(154,1148554810352247000),(155,136901815509155),(157,732891937394538162075562434568),(161,77380440019370696529854616),(164,631424987086856421244317393078),(165,107598678076772488548032553),(166,132505916678317),(168,1153058409174196425),(172,633902378211994207992577482945),(173,107598235323386772274618404),(175,633902376256405123706953900166),(176,129207449059484),(177,77380661402831324217852116),(179,819750800968704165),(180,1035923583082487970),(181,1148554808540176571),(183,6957158679035360798901875314835497),(184,15906676954),(188,17281748935912820717339926705188552712),(189,125355198423140),(190,77078208586999332232421559),(191,886468435086361993005005873190),(192,13208332683068834390054),(193,77378373745326065670398086),(195,1153051260737822877),(196,1126036812215058605),(197,77078208564467039236178072),(198,5192928282311955526044852742963345),(199,1085496718316232877),(200,77078208438351403578359848),(201,4888526236156368524870305942093964),(207,584378427639960483573290868876),(208,5050889508411620824899515202076821),(209,132506655170733),(211,18444620632889502290457343641132335108),(215,9408708775686396371078),(216,9224480051020600803506),(217,84627500849882925092773908),(218,131403183644834),(227,89070979162196),(228,869292046472691846),(229,1085464828586475654),(230,14362935495),(232,9445881521099398504607),(233,9408960980013569802374),(236,631422266413227755850415087750),(241,1153058409308397769),(244,1107986124788408470),(245,136903493378201),(253,12953395363),(254,869290396399935622),(256,19608344260406572436250161416688418884),(265,1148554810352017592),(267,1148554808472903833),(269,1121502422705258660),(274,855785096552431766),(277,42374193294771523100023087694026571926),(285,77380144655277889642823814),(289,9445881484811621900447),(301,42540468498611523165531715451710021815),(308,1148550410492624936),(311,1153058408234418329),(325,1153061708514304157),(326,9187564043226515677382),(327,5071181815188910778404036479852698),(335,15906586724),(336,1085473624947933318),(343,1153058408234492057),(344,1153058409979633880),(349,77077913200374232416256134),(352,95118762942611),(356,66498779121444518171295876),(358,140204444418232),(360,732891031327407791653662302216),(361,107598235323386772274356229),(362,609131183648982553635815882898),(364,1032472521535549691716440498212),(365,8744738587820702629932),(367,8855468583061694947477),(369,77380476912867641115967688),(370,68916741670855888258367620),(371,1026937276964839556),(376,12544781321171186032660),(377,9408947495606993518636),(378,9408965512754818982063),(385,13134568225872584286281),(388,3800421132487614603289),(394,923326993851793540),(397,986377388634980484),(398,1058434982672908420),(400,140754267504797),(401,1153058959735095469),(402,9445818464106941358256),(412,1153061708313092311),(413,900808995714924616),(414,616563056268896739142911049880),(415,1153058959332778172),(417,77380661380308376332140689),(418,774708206148550700),(419,131955422757008),(428,1144042963045400733),(431,12544240884268099248148),(432,102762974726247580644352020),(433,102766848650590000463364164),(434,12617964804669589348377),(439,77078208564475834322567336),(440,633900866390546823362899493064),(441,136903493189789),(447,136905372663977),(448,633902378027490739006675034295),(455,75264044810561578765287571),(456,103367511432038939215175750),(457,9408924975958851068087),(459,1153061708111863998),(466,140754200363224),(481,9445881518899032973502),(484,103366957998189880329822233),(495,17047224473),(499,122610177982622),(500,9445881521099733065823),(503,77077913200374232416444592),(504,9445881518900375281886),(505,616563963479765780579032154280),(506,1035937876733141093),(507,1153058409308160169),(509,633902377916810274564417790120),(511,1053968771944571042),(513,19275996696640531701773554442528407620),(514,47152018080079915230937104),(515,13134568226422339960868),(518,1022565072027804383796517068825),(521,462838519713320526127978876127205411831876),(523,963880279406862408),(524,2854842514803289123343293321778105342466785444),(525,633902378027490739006675009704),(526,732891031327367254858969456648),(527,1035945574925262912),(531,140204444418241),(533,9187559515984368050333),(536,732891939128536614101445804040),(537,255046176864330879080394727460),(540,1053962173263970376),(548,1153058959735480508),(564,1121528808903737368),(569,9408708775686597656746),(570,869299743725060230),(572,93695551328666912121233430),(574,1085496718383685828),(580,136905305301056),(586,12544240881519320178708),(593,1148547113099509926),(596,1153058959332442285),(603,12550865044),(604,1053963819376902168),(606,77380661380310575825158317),(609,16783288479585856710620094892066676758),(611,140204444598462),(613,103366375219353),(615,9445881518900375281854),(618,1032473428561955796012945842181),(619,28317910073432023093210896719680852574400040534020),(624,1153058409979502793),(629,1053963823135244342),(640,13208364209366676987945),(643,140754267250876),(644,140204444328124),(646,140754200354985),(647,8744815140217403359386),(652,1121531562716373145),(663,1148554809345458354),(665,41376075482247447528674382865310081097),(675,1153061708313116862),(676,1148522920622030982),(688,12617996332616766644249),(689,14647012050793696116740),(690,125906699354275),(692,3481897),(693,3514709),(694,3547417),(695,136903761911961),(696,3481929),(697,19275591001400993670928665712114434056),(701,12618036868861838139465),(702,3514649),(703,12282208409),(707,17249059057),(709,3547433),(710,14623272676791084159497565653166112776),(711,15705284821),(714,3547447),(717,756693807639068712),(721,3481959),(722,3514697),(723,89767022219441209998868516),(724,251),(726,1121528812863561912),(730,3383639),(732,136355617022170),(733,3514711),(735,139648849559684),(737,9445854497302611009720),(738,619044377214654560520776073350),(740,3383655),(742,1026909785281298532),(745,89070912028804),(747,1035916984536039526),(750,729666712316706840),(752,963859390498111574),(753,954852191243370580),(754,864780198695960640),(756,9445854497301805334697),(762,963875885588340800),(763,1148524020670529670),(771,1148522920890466438),(777,1148555908655792286),(782,4361243006979106100672446239776900),(795,1053962173800874068),(798,12550865060),(808,5192893615759135425290449468915846),(810,77380661425348221769072798),(822,1035945573583085612),(826,1026920778585399396),(834,9445854497302610878665),(836,1035953272983052388),(848,1153058409979240617),(849,1153058408100192409),(853,1035944474742546516),(856,77078097884011944036024486),(862,1053962173263904832),(874,108505372369417618980487236),(876,136902151127188),(877,140751784083613),(879,130306759196736),(883,77380661420846271946096712),(889,9445854497300731592857),(892,140200686051494),(898,140203907580092),(900,77380661380311127124738249),(923,1053968771273293926),(924,140204444623017),(925,1144042963045359820),(927,3416405),(928,140754200363191),(929,3481957),(930,9445854497302610641065),(931,1026915284316102803),(932,136905774383190),(933,3383607),(934,215421214094099937019488895001),(935,2190755283370248495375868175425577),(936,139653682012373),(937,287235338559208272290812108841),(939,1148554810352271544),(940,1153058410315260073),(941,136905372786872),(942,136901949841558),(943,117110606332051),(944,1153058409308528824),(945,1153061709051396280),(946,140754603049148),(947,1153058958258700445),(948,1121531563320582360),(949,108202661339699891323461673),(950,1153058408234655928),(951,2548009),(952,257522660409556646080314417160),(955,140754200232119),(956,9445818464107210014865),(957,954858789118541908),(959,1121528812662235305),(961,103366442295443),(962,8412616112100734443564),(964,887299847174111366),(965,3416421),(966,1053962173263577112),(967,869290396399902854),(968,9445881521099196866743),(969,12349448355),(971,140754603049180),(973,9445858991004687310980),(974,860287595661549730),(975,140204444549304),(976,846774598091694228),(978,9445854489603344892057),(979,140204444549336),(980,8560118009301034098824),(981,1153058958929830061),(982,136905372786871),(983,17249059065),(984,12617964806318856790041),(985,1153058407294771353),(986,131956764614802),(987,1053963821725753408),(988,9408708773487305965718),(989,140204444451004),(990,140203571814588),(991,136905372770492),(992,9076883580983483097286),(993,9445818464107142906064),(994,1148550411903107280),(995,140754267373761),(996,17114693825),(997,9187586566722210504888),(998,136901748301977),(999,106115422945444),(1000,732891635790277066021579030536),(1001,732891636823294734149783724068),(1002,93695551328666912121307177),(1003,122610177982655),(1004,693272114366956623696335413268),(1005,69521130654045624221376537),(1006,9445854497300865810585),(1008,1035953819450753126),(1010,136905372655817),(1014,8892398116500686864468),(1015,136901815623828),(1017,1153058410315055257),(1018,846777896626495621),(1020,1144051211060191425),(1021,1153058410315186369),(1022,136905708339393),(1023,1121531562716307640),(1024,124523639479311455545344068),(1025,761199056936648728),(1026,9482747939264165609536),(1027,1121499672650874924),(1028,9187586566719794512041),(1030,869295894159401108),(1032,828754700949356584),(1033,2353026940205645760928668862193700),(1034,89070643503128),(1035,869298093518258324),(1036,2941225),(1037,136901547032634),(1040,732891938021731965830582026265),(1042,9445854497300932911257),(1043,103367511405016791560798230),(1044,77380661380308376802107568),(1046,1144019321196298385),(1047,77077913394053208803385520),(1049,19275915564526235909612857694374699049),(1051,812119194395164532798566768648),(1053,77077913200372033326022816),(1054,12953559084),(1055,17181671581),(1056,124825391183743613369991209),(1058,2105593),(1059,141303955521560),(1061,9445854497302611026104),(1064,141303955685420),(1065,103366442459299),(1066,17249018096),(1067,103366442328211),(1072,17249017920),(1073,141303956013140),(1074,131957100593356),(1076,732891937394475107832152924165),(1077,84628054252205135909519377),(1082,140204511559873),(1083,17114562753),(1086,7221379648655332684584615657373716),(1088,136901815623844),(1089,64079857643125375939870872),(1092,9187343340452736901184),(1093,5050929127328618196575018219249814),(1095,609131183648982553635815882901),(1096,1080995318115123374),(1100,12886450240),(1101,1548352),(1103,140754267373725),(1106,2105592),(1108,12684984364),(1110,846777896626454661),(1111,1548332),(1117,32704556099276242982012515796421293645621310595097),(1124,84628054252212832893607944),(1127,93695551328668561455898665),(1129,126454710050918),(1131,1148554809747972280),(1132,864791187838803993),(1133,136901479923860),(1137,1121528811319828640),(1140,9187591057126557548696),(1149,9076843046387611910310),(1152,140753663467740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2132567,get4 s2132567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2132567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a013c287119d 0x12e361866f027e 0x1b7a029c0b70199 0x2de29e85390a42) (w 0x125a05dc5230a71 0x18ca063c317063e 0xebc0e640cb813e 0x2462d48090819b)) (q (w 0xb32069c4fb0d61 0xc2436040df876e 0xedc1d7861501cf 0x1c6400d862881d7) (w 0x4543ea865281db 0xf742a28163050a 0x147435f86c50af6 0x16d43a584f30a9a))) (q (q (w 0x3c63ad86c681df 0x3ce36388610b85 0x7b427c81a1111d 0x25431940f58482) (w 0x51e2bf86328243 0x84441341538bea 0x1b1407782eb0302 0x17242da83a706ae)) (q (w 0xf2c44f863281df 0x3c407785aa82ab 0x1a1c0f3815506ba 0x1b041a58153028e) (w 0x14742a682cd0766 0x13a412984b70d3e 0xf7c35c83a7059e 0x1b1a077c6c30242)))) (q (q (q (w 0x3bc1dc82530b5a 0x3bc12980f281df 0xf7a077c3df09e6 0x3bc35f825301be) (w 0x7600e805281df 0x14e251879d072d 0x9601288d90ca5 0x1f72078c1f10f41)) (q (w 0x18ca079c4f90492 0x14343624121813a 0x1042da86530792 0x2ac24a85730b56) (w 0xeac16784e90696 0x3bc30a80250d0e 0x5dc16981a6828f 0x1d0c280886b017e))) (q (q (w 0x16bc2e4856d0b16 0x5741f685ab0b66 0x5561e5870482a7 0xbec22782e90835) (w 0x16bc0a985710d8a 0x1794092815506be 0x1afc1678633011e 0x21c35d86b50316)) (q (w 0x111c1d686870242 0x13dc3ac86530082 0x3bc30a88610d8e 0xac404141258d96) (w 0x4920a9c33d075e 0x32c35f41259132 0x218409286c1028e 0xbc405b4125810e))))) (q (q (q (q (w 0x10242e3889b0ad6 0x51e05188890096 0x113c362807d07da 0x3cc3a08759087e) (w 0x48404388610d8e 0x13a409284f90802 0x55606586bf059e 0x218436380ef01a9)) (q (w 0x35609280cb02aa 0x1efa092c8610e81 0x1b0c22b87570406 0x35636586c701aa) (w 0x115c2e188e90a35 0x4b6096813482ab 0x13e407780250c29 0x3541188517026b))) (q (q (w 0x1f40a3416390c2 0x3bc30a83bb004a 0x10fc22786c507da 0x13a416785150e8a) (w 0x1b0c0b180cb0d7e 0x35411881350b86 0x21c43086c705ee 0x226c05b407d8242)) (q (w 0xaa065c3610796 0x11e428082190352 0xdbc362402b82ba 0x194c01582e901ab) (w 0x2fc1f086cb0086 0x17242b6856106ca 0x16ac2d9874b0b6a 0x1aec35a84e90196)))) (q (q (q (w 0x1afc1a58399010e 0x2ac2fa8025076a 0x117443087410d0e 0x1b041dc86150d8e) (w 0x10e03e86b90762 0x10c361889b0245 0x1ae4363845d10c2 0x1ae422e83a500fa)) (q (w 0x10e43086c700fa 0x58203ec8610749 0x3ac0b04121876a 0x14d414081210d72) (w 0x1f4363847f0a6e 0x3ae43087410d0e 0x3aa090c4451041 0x1edc05b40eb8a3e))) (q (q (w 0x3ac05bc6331136 0x106c36540eb90c2 0x1a1c055882705d2 0x1b0c22381768247) (w 0x6f40d581670832 0x34c35e8157064a 0x218426d85250a4e 0x1b14363849f02da)) (q (w 0x1f41d886b901d6 0xe2435c80410a82 0xba43d886c10762 0x2184363849f06de) (w 0xd5c27a816d00fa 0x16dc09286870b06 0x4d636580eb0d8a 0xc6424d846f00f1)))))) (q (q (q (q (q (w 0x21f404480e080f3 0x218417140e185b2 0x51e363835705ee 0x1b1c0a38079016d) (w 0xbdc43080eb0d8a 0x1e2c39f80e080f3 0x38622384d509d2 0x9f410584df0141)) (q (w 0x18cc07081390096 0x17ac35d80790d86 0x1f41cc80430d8e 0x1d04012813502da) (w 0x96077861510c2 0x1e60f380a909ad 0x1e434f818f016d 0x16540458089007e))) (q (q (w 0x48c2de80cb0ada 0x1ad434385f50156 0x5b41d488610d76 0x1b0427480eb0d8a) (w 0x4d439f807d0762 0xfe36386b908ba 0x49401f81a30d85 0x1ae422e80eb0d8a)) (q (w 0x113c362403f8d8e 0x1b041dd830900fa 0x22e17b80b90d8e 0x139402780b30729) (w 0x3c4160820b0bca 0x3842c1404f84fa 0x2a602083a90fa2 0x4e41068511009d)))) (q (q (q (w 0x20c319827d0152 0x115c22786c30d8a 0x10c36385eb0d76 0x22c27b82f70172) (w 0x941ab803f0d0e 0x2224319403f807e 0xbfc3e1403f807e 0x1b1c05b87c10936)) (q (w 0x1f407586c509ea 0x13e363886108ba 0x22e27984570259 0x1b040e6830901a9) (w 0x2ce35c86870ca6 0x1b1c05bc4f51095 0x1b1c22e80ea8197 0x35606586c50ca6))) (q (q (w 0x32c36280eb0ca5 0x4960f6888a8247 0x40405a827f0e8d 0x1b2a05ac0ef08ae) (w 0x5a41ee81b90a8e 0x2d40958533044e 0x107c36384570d86 0x236c09287ef03da)) (q (w 0x1b0418486870086 0x194c36280ef0c2a 0x32c35c81230a16 0x10c44d87ee816b) (w 0x2a401f804a8087 0x1afc021868711b2 0x3bc30a80b50eda 0x1aec09184570d86))))) (q (q (q (q (w 0x1b1432986c70bd6 0x39a021c6b90196 0x145c30a868709ee 0x1ae402180ef0eee) (w 0x35406586c50ca6 0x10c00087588087 0x2d612880438d8e 0x32e1d781cd0519)) (q (w 0x1b1406580250d7d 0x1b1c22b807d01d6 0x2d4329804f0d72 0x111c2d387d080fb) (w 0x1b141f682cf09d2 0xfc012804b089e 0x10434382310d8e 0x10c120804f0d72))) (q (q (w 0x3bc30a80b50ca6 0x1b2a012c07d0d86 0x9435f81530166 0x90430a804f00fa) (w 0x10c05a865301de 0x1a12012c8610d8e 0x16ec0bf403f89e6 0x10e2c885930b46)) (q (w 0x12e38a82170e65 0xb941ba80050039 0x95c00086f2800b 0x127c1fd401d8abe) (w 0x1952027c55f089e 0xafa03ec2f50942 0x1f2059c55f04ee 0x44c08d877b0536)))) (q (q (q (w 0x1dec14e84c680fb 0x2cc0ef81cf0966 0x109c3ab83b300fa 0x1c6412b855f09e6) (w 0xb9a00ec04b003a 0x188a010c0210656 0x4396404b80fe 0x234c45685d680fb)) (q (w 0x188a059c85710a6 0x94c39787130032 0x66118872d06e6 0x83410281f111a5) (w 0x1b141408019016b 0x1c4c00d86228033 0x492065c09f012a 0x8c06285d7026e))) (q (q (w 0x7b410282070f06 0x1912062c24109f2 0x6c31181ed012e 0x7c39740d58d8a) (w 0x9dc06a401f8c8a 0x119a00fc01f0e26 0xb5408c83b10476 0x4ac2b2812708ea)) (q (w 0x1914469818310ae 0x7b410382050c02 0x13e428b80c50a2a 0x1cba062c01f0482) (w 0x1912062c0c50aaa 0x81c06286c50196 0x1cb40f68241003e 0x3162ad872c803f))))))) (q (q (q (q (q (q (w 0x191405a88570fc1 0x13f42a140b58e4a 0x35608b86448197 0x1cba059c0b30c89) (w 0x188c06a86010576 0x14541dc846681ab 0x35439540e78fe6 0x36c287828e81ab)) (q (w 0x7bc25b863d0522 0x3ae242873681b7 0x40627b83b10a2d 0x1ef41e8847f0e6d) (w 0xeec39787bb0a12 0x69401841178172 0x10740ba8837038a 0x15dc2c185a11192))) (q (q (w 0xdec3b6871301c2 0x8dc09f8041022e 0x11741cc86630dde 0x145428b8809087e) (w 0x7c34b87010bfe 0x2cc33e872d01aa 0x1912018c72b018a 0x141c23f873707a6)) (q (w 0xc426987c70a6e 0xc605a80c50e56 0x2ce38e87490fb9 0xc205ac3b5084d) (w 0x7bc239403184ee 0xc4127872c818b 0x3562a787968063 0x147429b82810c89)))) (q (q (q (w 0x11ec396872f0a9a 0xf2c44f864481c3 0x4e400c8644822f 0xd742d78743080e) (w 0x1e7c21f84e9059e 0x1bbc059834b0732 0x45c12982cd0772 0x6c311854d0a3a)) (q (w 0x1cb401886c50e5e 0x1c9422b872a8033 0x94c070879f0032 0x1cb4389801b0c46) (w 0x6601886c50e5e 0x14dc28483d101d5 0x153400c827f0a72 0x2ce397851d0e5a))) (q (q (w 0x1caa070c2530de5 0x1d3438e80eb8316 0x99400f8697021e 0x12c0e186230d5a) (w 0x1f400c854d01c2 0xc4362872f0e5a 0x3aa00cc0b30cfa 0x64397801f03d6)) (q (w 0x7e397801902d6 0x6c31187cd0c89 0xc4362801f0e26 0x194200cc72d0032) (w 0x7e07b806f0602 0x7c3d480dd0309 0x11840ed82b9057e 0xc612c85e8803f))))) (q (q (q (q (w 0xd2025c2790951 0x179c001800b0b52 0x15741914035801a 0x13e4302406f89a6) (w 0x10c201ac5e7006a 0x954404407d8082 0x37639c86048167 0x205419e83090bf1)) (q (w 0xd41078039001a 0x174a075c2f70c0a 0x34001800b0516 0x45e30486050aa6) (w 0x18042fe84f511f5 0xe401b8445088e 0x182201bc43f0c0a 0x14a406540dd81ba))) (q (q (w 0x45c30140cb8526 0x37606e8602822f 0x5b418483f30c01 0x181401a820f0072) (w 0x1174301411985ee 0x17b412786048247 0x2c00185e30036 0x1d8400c4125801a)) (q (w 0x4b622780188257 0xffa041c4210105 0x10bc00c41358842 0x51e24f8018826f) (w 0x5a20a9c43d0031 0x114400c41618842 0x596229801882c7 0x620b4c4f50031)))) (q (q (q (w 0x112c00c416b89f6 0x5de210846682eb 0x620bfc8290031 0xdbc00c4183905e) (w 0x63e0e88018830b 0x620cdc3f70031 0x106c00c419d83c6 0x2f621080bc8343)) (q (w 0x620acc42102b1 0x14400c41a38a1a 0x6961c0801880a3 0x620d3c7ad0031) (w 0x108405841a98e12 0x6e61a180188163 0x1aaa0e0c4210cd9 0x10841fa41cf8842))) (q (q (w 0x75e210868883a3 0x1f6a0edc2b10031 0x52400c41df8842 0x5f60be80188293) (w 0x3f20f1c25b0031 0x108411540fd8842 0x7d6210889083d7 0x62069c0d30031)) (q (w 0x13c00c40e381c6 0x3d621080f4809f 0x62029c0530031 0x10840734019816e) (w 0x7e210801e816f 0x146c28b817702d1 0xeec28d812d049e 0xbdc09281190612)))))) (q (q (q (q (q (w 0x2e42cd8605006a 0x18c3bd801b0bca 0x2c001805d00ca 0xd1a073c37b001a) (w 0xcc28d830508ba 0x181408b805d0072 0x46609186048067 0x181408c80010a29)) (q (w 0xc00580e70676 0x1794302824f001a 0x194031877b0036 0x34005800300ba) (w 0x18141d8803281cf 0x75407281928233 0x1f3c106834511c6 0x640548139027e))) (q (q (w 0xcec2e98275002a 0xa42e682e70232 0x8dc30281170be6 0x1dec00d85e5006a) (w 0xc02e806500c6 0x52014c00d0016 0x494014815102aa 0x181405c80e70bc2)) (q (w 0xc006800b0b36 0xcc22c82e68053 0x45c00183b90f4a 0x61400a40338c0a) (w 0xd410786050072 0x34001800b0b7e 0x1cfc2d284128153 0x5bc2e585cf0af6)))) (q (q (q (w 0x173427482cf0ed6 0x2a417580150b86 0xdc01a84f10696 0xc00083a70b36) (w 0xde302800d0016 0xcec01b826f0bc1 0x18c3bd86050066 0xa42ee805d00ca)) (q (w 0x94c006800b0006 0x3401485dd0c0a 0x16fa014c00b0006 0x181401480338a9a) (w 0xa6001800d0016 0x34001800b0065 0x38407540338c0a 0x16fc000808b030a))) (q (q (w 0x181401c8033002a 0xa42cd8035041e 0xd6006800b0006 0x16fc019803f0029) (w 0xd419d80290c0a 0x374005800d0006 0x128414d85468007 0xb240e385d28017)) (q (w 0x21d42f2801b0bc6 0x2ea006c0030a3a 0x163c006402984da 0x16fc00d85e3063a) (w 0xf4c432400d8006 0xc0344033865a 0xde00182a0806b 0x17da01cc0030395))))) (q (q (q (q (w 0xc303405d8006 0x196001854880c7 0xc72034c0030629 0xc18d40a98006) (w 0x37600181c88177 0x74a072c0030475 0xc0fe40e78006 0x45e00181d881d7)) (q (w 0x3e2064c0030191 0xc15d40f98006 0x48e001815e8233 0x6ba092c0030f1d) (w 0xc2e241518006 0x57e001878882ab 0x86a001c003003d 0x218428b401f83de))) (q (q (w 0x1fc39941938566 0x95412c86c70c4a 0x19415641af82da 0x1de40828063035a) (w 0x18e2a185410976 0x1b6a032c16d00fd 0x65c0da41058502 0x14a415c85430252)) (q (w 0x93c00f8293018a 0x7c40af8374803f 0xedc103820d09ca 0x31612987830136) (w 0x4a60b581470a85 0x1720afc1ab02cd 0x46e08c82b90236 0x46a0cbc161044d)))) (q (q (q (w 0xd040d4411b8aae 0x6960d281a08357 0x141c29c84850e75 0xdac23e803a836b) (w 0x240422b83d507a2 0x144a01dc0010ed2 0x108a066c19d019a 0xfa0cec333066e)) (q (w 0x6c37b403f8aa6 0xdf4266819c838f 0xbf42cf85b50b92 0xccc1988041088a) (w 0x154c00c41c9866a 0x2e2ab800a8397 0x22a0e9c54f0515 0x155403a408b8ab2))) (q (q (w 0x7e2aa801e80eb 0x1d3a01dc08b0075 0x111403e408b8466 0x766119883280fb) (w 0x4ca0a4c17d0291 0x94c05b4133876e 0x1e611b8078816f 0x1ff2015c4ef0055)) (q (w 0x5f6383816902ca 0x1e9c30d83b5038d 0x5a40b2870b0a32 0x5a60be86bb0e0e) (w 0x4b40d381cd0341 0x68c0b5851d0292 0x1c0c38381498a9a 0xea0b4c1690e16)))))))) (q (q (q (q (q (q (q (w 0x19620bec7070ab2 0x110422186e50efe 0x1c1c0b4817d0dfa 0xa04202417d8e06) (w 0x16402b80550f7e 0x156188830f061a 0xa02bc7030e0e 0xdfc07686bb1136)) (q (w 0x19643d982510e72 0x1bf422084430dca 0x1c0c2ac874100ae 0x1c1c0b4843f02fa) (w 0xccc1cd83908007 0x16b40024057866a 0x186c12983b70136 0xdf41c183490156))) (q (q (w 0x1bdc38383350666 0x6742e785bb00ae 0x13b400186fd07da 0x1634686fb02d2) (w 0xe8c28d82530c35 0x1bec3a080050732 0x186a02cc7070ab2 0xe840e480050d46)) (q (w 0x117422f86e50cb2 0x16ec02b86f700b2 0x1bf41f6819d0b9e 0xc0b486fb09da) (w 0x1c1c02a87070ab2 0x1f9438140038e06 0x5a422287070dca 0x16a429b40058006)))) (q (q (q (w 0x100c35d847b04ee 0xfb416784e90036 0x1bf430d83990dee 0x170c13785170eda) (w 0x1b9427b83330662 0x5a4001855909c2 0x6c0a186f680ab 0x94c12086bb0c36)) (q (w 0xc2ac8055049e 0x196400287030e0e 0x194137861a800b 0x1c1c128870b0a9a) (w 0x1c0a02ac0050006 0xc38384f70166 0xe00280550d76 0x19ba002c4ab0671))) (q (q (w 0x189202ac60f0036 0x18a40a280e9025e 0x23c04e801b0bba 0x1b2202bc09500aa) (w 0x58202bc057004a 0xc0164059824e 0x16e001805a805b 0xaa03cc00300f1)) (q (w 0x12c27540038006 0xae28e85510a72 0x215a04ac277102d 0x120431b409b84ea) (w 0x12f40cf8005091e 0xc2403b806d0e1e 0x1a44149805d0536 0xafc1f782b90c3e))))) (q (q (q (q (w 0x157c13981d50236 0x1ba422f865d025a 0x2c4213406d88ba 0x157c096845f0a3a) (w 0x79c06586a680ef 0x172421288bb0932 0x8dc3e885810e96 0x1dc34881cf02ba)) (q (w 0x4fc1f6843f0abe 0x1b433b851d0082 0x117437484570e22 0x13cc096845f0cba) (w 0x7422e861f01f6 0x157c27987fb049e 0x1f43b78214803b 0x1b60ae81e7046e))) (q (q (w 0x8c02c861d0775 0x22043f7877701d6 0x1c62011c24f052a 0x7dc0b0401d803a) (w 0x7140164077844a 0x48409d813d037e 0xb60ae804100fa 0x11ec246814b0ced)) (q (w 0x2c600e871680fb 0x33a059c48b0fd9 0x123438a40cb8b52 0x3a613f8764819f) (w 0x32613980d90191 0xa6412180dd0571 0x1c6406780e881b3 0x149c2928636819f)))) (q (q (q (w 0x51c0b181ab00c6 0x3ae13a812280c7 0x3ee38a81490e31 0x2cc38283d30c7d) (w 0x10342cb82b504c6 0x2ce08782390386 0xa1c09485290d4d 0x18c38780b3050a)) (q (w 0x1a4417480fb09c2 0x76c12081a50732 0x33c33b8019025a 0x1c6439c865d0002) (w 0x18e38a801d0d7e 0x16d42e480ad0005 0x43c2c081790e96 0x1a441cc87d30156))) (q (q (w 0x117438787410a26 0x4fc00086d109c2 0x8e406786770386 0x1c4430f80630886) (w 0x1afc38c87390cba 0x14da001c715003a 0x1a9c264826d00fa 0x70c00087711176)) (q (w 0x17243a5844307da 0x160c3c585a90b02 0xc374804105a2 0x187c03187110472) (w 0x19dc38c87390cba 0x1c5400e86bf019e 0x7ac14087ee80fb 0x6cc2618087014a)))))) (q (q (q (q (q (w 0x1c6411c8001021e 0x1dda056c65d0c3e 0x1f434880ad0732 0x10416885890afa) (w 0x8e403180030dd2 0x70c388813f0c3e 0x1afc38c87390cba 0x33c33b8715003a)) (q (w 0x5cc40c81808007 0xc2bf863e80c7 0x8cc0ae806280fb 0x10fc374807d0d22) (w 0x1d5c00c82130e1e 0x70c001825304de 0x1c6439c865d027e 0x33c33b801d0d7e))) (q (q (w 0xe38b87150e22 0x121c2d4826d0a6d 0x115c1298756803b 0x14dc140863e80c7) (w 0xe00184870b52 0x1c5203ec3d3113d 0x12439a40ad8006 0x2ce416811c8093)) (q (w 0x33e41f83d306b1 0xc8207dc45d0749 0x161c2d480cf08fe 0x1fd442985be819f) (w 0x504434410f8f06 0x12c3a88538823b 0x12e36588610b52 0x49e2d481b50a6d)))) (q (q (q (w 0x62094c0010ff1 0x434317412f8abe 0x4f60dd81f4821b 0x56a0a0c3bf07cd) (w 0x1b9a0a2c3ed0882 0x19543c8414b8a7e 0x1e7c341415b8532 0x19fa0b1c68104b2)) (q (w 0x58e340816308be 0xdc20b4c8510d01 0x5e61e88521069e 0xedc34184f30fe5) (w 0x5f630781690d02 0x19ec3c286d50ed5 0x1b520c0c34b0ce6 0x1264100842307d6))) (q (q (w 0x5bc2bd83dd0a82 0x19ec3c284e907da 0x1a0c2d4867f0b86 0x10fc1cc81c105d6) (w 0x20941dc86730a2a 0x9bc33c834b09f2 0x22a429c416f8492 0x19fa0cec5a90796)) (q (w 0x92428a816f025a 0x183c0b1864d09f2 0x5be340817d0cee 0x19ec0ce84e90301) (w 0x58c32680190b86 0x5bc335817d0cee 0xb341dc83990002 0x1a0413786790d06))))) (q (q (q (q (w 0x1a04129867f0c1e 0x42a0b1c1690c1e 0x14dc29c83d30906 0x5a431685a904f6) (w 0x1ffc22e867e8217 0x1a040008681049e 0x14dc03e808082df 0x93c0b4820709be)) (q (w 0x2020bec68104ee 0xf2c29c853d0a42 0x5142e3856b06be 0x81409c867f025e) (w 0x27433b834503e2 0x19cc0be8087013e 0x19ec0b4809b02de 0x9dc340824f0216))) (q (q (w 0x414316409f8c5a 0x5a405c80550cee 0x69202ac163013e 0x6600c812d019a) (w 0xf9a04fc7d70a85 0x3362a08543053a 0x1452085c51f067d 0xfc20b1c665035e)) (q (w 0x150a04fc49d013e 0x5a625084bf035a 0x15207dc55301f5 0x184c2a1416f83aa) (w 0x1dc3dc417d8a8e 0x172407f857a80ef 0x3fe27682eb0b6a 0x1832077c0ef0c29)))) (q (q (q (w 0x4bc38f407f80fe 0x6c3104181849e 0x6b401482ac833b 0x63c0a084bf056e) (w 0x136c2a1854105fe 0x51c10984e101f6 0x5ac06981850aa6 0x34e3c980548053)) (q (w 0x1c142a784490971 0x35425c860a82d7 0x3fc2e04185893a 0x5aa0cfc3ed0606) (w 0x18920b5c51d0502 0x4563138247022a 0xbe312802f0c4d 0xe2c08181410a69))) (q (q (w 0x131c2a2875d0956 0xb520d0c7770e82 0x4cc0b080f5071e 0x3d612081ed0776) (w 0xe2c2a084ab0309 0xaa407a876d03d6 0x5ac050845d0342 0xbc3a082410eee)) (q (w 0x45431386290b52 0x69c312402f8c4a 0xbe3138847005e 0x25208ac51d0c51) (w 0x7ec3af80931006 0xf6a049c2770496 0x2ca04ac7c70a0e 0xeec07b80db0672))))))) (q (q (q (q (q (q (w 0x12ac04a82b9057e 0x62423484b508ba 0x45413b85370f8e 0x64c28a8625049e) (w 0x18a2059c02f049e 0x6dc15c40db8aa2 0x7340a9816702be 0xdb43b68177041a)) (q (w 0x2cc28a83b50126 0x11b4313824f0326 0x14dc3c6847f08d6 0x9dc08a80db0a0e) (w 0x21dc3144093805e 0x2cc1e9860a8167 0x1e3406d810a81ef 0x3dc059809304ee))) (q (q (w 0x12443e4862881b7 0x3dc059809301b6 0x2ce09282bc8127 0x44c00581410e09) (w 0x93413b8119024a 0x147c29088648017 0x36e13d81870a6e 0x10aa07bc5a90f55)) (q (w 0x42e32381af04ea 0xd8a089c5210ecd 0x11ec07f87970b56 0x67c27482cf07da) (w 0x1bc438f87270696 0xc421f83990e2a 0x37c0cd87b304de 0x21540b182cd0a3a)))) (q (q (q (w 0x189427981af02da 0x42c363873300ca 0x44c04080da8063 0x56404a406584f6) (w 0x2062a887c704ee 0x2032018c0310e61 0x9d416f809b0f6a 0x36e13e80548137)) (q (w 0x15206fc14f00a9 0x6540f0410b891a 0x4662428054822b 0x152092c19900a9) (w 0x53402a40398072 0x37606e80548267 0x152073c0e700a9 0x64402a414d8312))) (q (q (w 0x2860508054829f 0x15201ec03d00a9 0x1bc02a40f181e2 0x54e429805480df) (w 0x1520acc7f500a9 0x43c02a4127824e 0x32e0658054821f 0x152064c0c900a9)) (q (w 0xac02a40e981d2 0x12e02580548057 0x31a06cc0d900a9 0x65407a40c7832a) (w 0x15607b805481eb 0xf0c095813d0a81 0x14dc1ed80c7077e 0x14a063c7bb0a12))))) (q (q (q (q (w 0x7c44328171016e 0x132c04b85090a6e 0x15bc01882810226 0x16a439986470fe6) (w 0x25e398800110aa 0x6c36380650c8d 0x14c0f880e280cb 0x15044098389070a)) (q (w 0x11ac274813f019a 0x44c0198727037a 0x194063809b0246 0x21dc23d8699046e) (w 0x9dc3de842702a2 0x189400d86c70912 0x16a442a8001012e 0x1cc401886650e66))) (q (q (w 0x674361403186ae 0xb3c07f88008067 0x1772029c34b07da 0x77c305400d801a) (w 0x4640d840658c72 0x3a43dd850907a2 0x25e457851d0a9a 0x4600880090019)) (q (w 0x31204bc001012d 0x464004409b915e 0x3a43dd850907a2 0x26c00688af0a9a) (w 0x2604b81f103e6 0x22bc00487af024d 0x137c1b682068013 0x1bc0a681330326)))) (q (q (q (w 0x12a037c24f115e 0x1eec025c009115e 0x26e2138024812f 0x163205bc0090049) (w 0xae40558041050a 0x79411b818105b6 0x14240a783d1024a 0x1db40bb8399020e)) (q (w 0x24c36c802b041a 0x2d402a87bd00de 0x235c213855501ce 0x201c3f780b7049e) (w 0x25c062804b09e6 0xac1b6809a8057 0x22bc0258009012e 0x94c457810e8013))) (q (q (w 0x52015c00901da 0x56410384df007a 0x5607882530f06 0x542d4803d0c49) (w 0x94457802b0036 0xf643180ac802b 0x1c4200ac009002a 0x28443240338066)) (q (w 0x1a405480bb09be 0x7cc10680df01e2 0x54127883d040e 0x54c0068804802b) (w 0x5400480a301b6 0x6c430400d8172 0x24047863f0097 0x27431f4055802a)))))) (q (q (q (q (q (w 0x2400a8055001a 0x1534015400d8096 0x36006855b01de 0x1a1c348801b0c21) (w 0x93c07686ca8057 0x1534004800d04a6 0x1eec05d83da801b 0x2445780d30a12)) (q (w 0x54046809904a6 0x12e12988af021e 0x189445785a90299 0x5402b801b0096) (w 0x94004800d015a 0x41c073804c8097 0x2b400a80870fb2 0x20f40a98009001a))) (q (q (w 0xae202ac04b049e 0x394097816f0046 0x3400487330d3a 0x8e025883d049e) (w 0x8dc01180750219 0x145c05c883d00aa 0x12c12781010002 0x2b41af85b30ada)) (q (w 0x540438009001a 0x8c408862a8047 0xbca011c04b049e 0x12c1278515107a) (w 0x8c37a86f1001a 0x93c00681010002 0x32402440238096 0x16a404040498096)))) (q (q (q (w 0x4a428a816508ba 0x93c00085170776 0x44406e40558172 0x4a407380550246) (w 0x2e441e80090776 0x12c12780010a2e 0xf2c0484055801a 0x16a4050803080af)) (q (w 0x1a60068009015a 0x20f402b80490045 0x8e02a804b0566 0x210202ac45902f5) (w 0x30c15c8575050a 0x10411b81e702de 0x1bb4330869502ee 0x41c1d480870196))) (q (q (w 0x36402a801f00e6 0x1454024802301ce 0x54056883d02a6 0x34025824f0002) (w 0x5d439340098012 0x428a8009025e 0x8c006804b049e 0x20f40a98015009a)) (q (w 0x42000c04b049e 0x40c3dc40098026 0x56c3c8854709be 0x149404f400d8532) (w 0x4e12282128023 0x3e00781f9032d 0x1d8a00ac29900ed 0x5406b883b022e))))) (q (q (q (q (w 0x3402784a1001e 0x4c14c8245039a 0xe4c1c58516801b 0xc7c008400f848a) (w 0x13c0dc81cc8023 0x5612b80b28027 0x19c25082af02f9 0x562798553002a)) (q (w 0x7e12b82770235 0x2242b1810900b5 0x5c0df818b0162 0x1c6c05f813b0182) (w 0x1040368121005a 0xe64376843f0612 0x421382130eae 0x17403585fb0dae))) (q (q (w 0x16442b4815d0cea 0x8dc3ea85930afa 0x1cc0f382850c42 0x93c14c86950526) (w 0x60c19c829e8003 0x40a3812d0026 0x17400f855302da 0x4e12a87448003)) (q (w 0x13cc2a980010cc2 0x58402c88828003 0x154c3b6800f0942 0x7b4127812f09e6) (w 0x13cc3ae800d0df2 0x154c12782b904ea 0xae413a8642801f 0x62a98001049e)))) (q (q (q (w 0x14743e480050129 0x154c3ab80eb04ee 0xabc127820f0316 0xfac21940058aa6) (w 0xe741a5857b05f2 0x17042da82cf05d6 0x5e0a285c70b4a 0x12ac3c880050219)) (q (w 0x93c3ab87c9096a 0x1f2425580cd0aa6 0x154c279824f0eae 0xf4443b401f8a3a) (w 0x7c21382f70776 0x1d5c25587c88047 0x2c011402d849e 0x154c00f802d0672))) (q (q (w 0x140a087c68017 0x2c12782130d16 0xa7401b85410f22 0x7e27985530a86) (w 0x1a2c14c80f3001d 0x160058553000a 0x154c14c80150019 0x52c00a400d89e6)) (q (w 0x3e00f800b0aa6 0x1e415c82670109 0x344053811d050a 0x162c30c82370156) (w 0x14042e8800f0b2a 0x105c006868b02ba 0x1ac0e880050dd6 0x93c3e580f90002))))))))) (q (q (q (q (q (w 0xbd400585530d9a 0x7c0a3849909e6 0x93c109400182da 0x195a000c001000b) (w 0x154c00080050026 0x235a000c4f30016 0x93c00f80010966 0x11c03f40018a3a)) (q (w 0x1602f8061008a 0x1a400184e90ea5 0x90400085530056 0x940198213000a) (w 0x12641dc803f0002 0x12fc260847b090e 0x154c22e807102fe 0x740c6400581f6))) (q (q (w 0xb5c004874101aa 0x121c0d480bd060e 0xee422e8001004a 0x13cc07d83b10022) (w 0x1302005c0050aa6 0x139a006c0390216 0x1c1e0813503fe 0xc1c193879b0012)) (q (w 0x6a429b80d5017a 0xee401f8001004a 0x13cc07d83b10022 0x1e7c28e800b000a) (w 0x14ba003c55308ba 0xc1c01580fd043a 0x1e7c1dc80bd0116 0x4c2007c28508f6)))) (q (q (q (w 0x1474297805103c6 0x4dc12080288027 0xf1c00781a50026 0x12bc03f817d0a82) (w 0xcc002806103ba 0x1e7c28e803f0016 0x2422e805f001a 0x441dc80070916)) (q (w 0x154c27980fb0762 0x47a006c001004a 0xc1c010807b00fa 0x24006817f017a) (w 0x2c28e80070916 0xee41d88011000a 0x94279855301f6 0x1622e803f0002))) (q (q (w 0xac045825100fd 0xf942a282850556 0x121c24580330012 0x401284f308f6) (w 0x1e2a9851d031e 0x1c26082510229 0x1e7c00087c5007e 0x5a401a87a70772)) (q (w 0x154c279845d0a3a 0x1462002c069000a 0x182a003c45d09e6 0x24001807d0036) (w 0xd0428e87e50022 0x142a984f3004a 0x1601f80070002 0xc00d84690c15))))) (q (q (q (q (w 0xe00080250aa6 0x524082806500fd 0x1400080250e72 0xe2a980030286) (w 0x2bc1ea84cf02a9 0x5e41b8821f0446 0x1db41a683af072a 0x64041803b0a3a)) (q (w 0x142a986a109e6 0x68415480f4800f 0x6400380690eee 0x147400284f30076) (w 0x2b42a980030d42 0x154c001802f0036 0xe000802509e6 0x10a2003c5530159))) (q (q (w 0x168c175804307d2 0x38400340098b22 0x1e00184f30aa6 0x67c1e5847b01a9) (w 0x195c28e84e900a6 0x1ce4003800504d2 0x13cc3f983b30732 0x94c3ab843f0396)) (q (w 0x1902005c5530006 0x5c0ec86930afe 0x1a409f84e9059e 0x74c03e8438801b) (w 0x34008851d0c72 0x1400080250016 0x1fcc1d981cb000e 0x94c3ab843f09e6)))) (q (q (q (w 0x1a52005c5530006 0x10a40ab815d03d2 0xf7405285410932 0x16d42e4837d104e) (w 0x4e440d400d8696 0x8cc0048173004e 0x1a40e184f302ba 0x15fc32140098a3a)) (q (w 0x342c080090d2a 0x198438d82eb0a3a 0x10fc00581d70dda 0xe641d981cb0eae) (w 0x1ce43f9825300c6 0x940028003000e 0x62a984f30002 0x600080cf0c95))) (q (q (w 0xf4c001c6490c8e 0x1e01e8716800b 0xa000c0010b71 0xf5c00140098502) (w 0x2e00485388007 0x1a006c8451149 0x1400180010062 0x16a4006800b0a6e)) (w 0x12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h48 h56 h60 h63 h90 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u90 Z2979 90) 121) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2132567 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u90 Z1325 90),Z2541,Z3930⟩,⟨(R u65 Z424 65),(R u126 (R u90 Z1545 90) 126),Z2783,(R Z4014 u60 60)⟩,⟨(R u71 Z748 71),Z1862,(R u121 Z3039 121),Z4122⟩,⟨Z1018,Z2194,Z3508,Z1018⟩⟩,⟨⟨(R u65 Z68 65),Z1372,Z2594,Z3954⟩,⟨(R u90 Z486 90),Z1591,Z2841,Z4052⟩,⟨(R Z809 u112 112),(R u101 (R Z1904 u69 69) 101),(R u126 (R u121 Z3137 121) 126),(R Z4144 u60 60)⟩,⟨Z1127,(R u48 Z2228 48),Z3653,Z1127⟩⟩,⟨⟨Z161,(R u90 Z1424 90),Z2650,(R Z3972 u14 14)⟩,⟨Z571,(R u37 (R u1 Z1672 1) 37),Z2911,Z4071⟩,⟨Z880,Z2049,Z3258,Z880⟩,⟨Z1187,(R u101 Z2307 101),Z3775,Z1187⟩⟩,⟨⟨(R u71 Z321 71),Z1498,Z2692,Z3993⟩,⟨Z685,Z1758,(R u121 Z2942 121),(R Z4101 u63 63)⟩,⟨Z948,Z2140,Z3319,Z948⟩,⟨Z1229,(R u48 Z2389 48),(R Z3898 u14 14),Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u90 Z1338 90) u122 122),Z2565,(R Z3938 u63 63)⟩,⟨Z444,Z1558,Z2792,Z4037⟩,⟨(R u48 Z765 48),Z1868,Z3085,(R Z4127 u60 60)⟩,⟨Z1051,Z2201,Z3514,Z1051⟩⟩,⟨⟨Z88,Z1390,Z2619,(R Z3959 u63 63)⟩,⟨Z499,Z1597,Z2858,Z4057⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),(R u121 Z3144 121),(R Z4157 u63 63)⟩,⟨(R u7 Z1149 7),(R u48 Z2236 48),Z3665,(R u7 Z1149 7)⟩⟩,⟨⟨Z188,Z1430,Z2674,(R (R Z3977 u14 14) u60 60)⟩,⟨Z583,(R u101 (R u65 Z1703 65) 101),(R u57 Z2918 57),(R Z4076 u60 60)⟩,⟨(R u90 Z901 90),Z2064,Z3262,(R u90 Z901 90)⟩,⟨Z1210,Z2325,Z3784,Z1210⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u90 Z1531 90),(R u37 Z2703 37),(R Z3998 u63 63)⟩,⟨Z696,Z1765,(R u57 Z2954 57),Z4105⟩,⟨Z966,Z2147,Z3335,Z966⟩,⟨(R u57 Z1250 57),(R Z2432 u112 112),Z3908,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1349,Z2573,Z3943⟩,⟨Z473,Z1582,(R u126 Z2796 126),Z4041⟩,⟨Z787,(R u37 Z1880 37),Z3098,Z4134⟩,⟨(R Z1072 u69 69),Z2218,Z3577,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1394,Z2639,(R Z3964 u14 14)⟩,⟨Z538,Z1605,Z2890,(R Z4062 u60 60)⟩,⟨(R u65 Z851 65),(R u37 (R u7 Z1962 7) 37),(R u126 Z3199 126),(R (R Z4162 u56 56) u60 60)⟩,⟨(R u71 Z1167 71),Z2257,Z3713,(R u71 Z1167 71)⟩⟩,⟨⟨Z293,(R u90 Z1435 90),Z2679,Z3983⟩,⟨Z628,Z1729,(R u57 Z2928 57),Z4085⟩,⟨(R u90 Z908 90),(R u121 Z2100 121),(R u126 Z3294 126),(R u90 Z908 90)⟩,⟨Z1219,(R u126 Z2361 126),Z3792,Z1219⟩⟩,⟨⟨(R u71 Z366 71),(R u126 Z1536 126),(R u101 Z2736 101),Z4004⟩,⟨Z704,Z1813,(R u57 Z3015 57),(R Z4110 u56 56)⟩,⟨Z991,(R Z2164 u122 122),Z3385,Z991⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u57 Z2497 57),Z3916,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1365,(R Z2589 u122 122),Z3948⟩,⟨(R u90 Z480 90),Z1586,Z2806,(R Z4046 u56 56)⟩,⟨Z798,(R u101 Z1892 101),(R Z3102 u122 122),(R Z4139 u63 63)⟩,⟨Z1115,Z2223,Z3616,Z1115⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1411,Z2644,(R Z3968 u14 14)⟩,⟨Z546,Z1654,Z2906,Z4067⟩,⟨Z864,(R u101 (R u71 Z1988 71) 101),(R u126 (R Z3207 u122 122) 126),Z864⟩,⟨(R u71 Z1174 71),Z2269,Z3721,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z316 7),Z1440,Z2687,Z3988⟩,⟨Z635,Z1752,(R u121 Z2938 121),Z4092⟩,⟨Z919,Z2126,(R u126 Z3301 126),Z919⟩,⟨Z1225,(R u126 Z2375 126),Z3875,Z1225⟩⟩,⟨⟨(R u71 Z370 71),(R u126 Z1541 126),Z2748,Z4009⟩,⟨(R u71 Z740 71),Z1839,(R u121 Z3029 121),Z4115⟩,⟨Z996,(R Z2169 u122 122),Z3434,Z996⟩,⟨(R u121 Z1277 121),(R u121 Z2525 121),Z3924,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u90 Z1326 90),Z2562,(R Z3932 u56 56)⟩,⟨(R u65 Z428 65),(R u126 Z1546 126),(R u126 Z2784 126),(R Z4016 u63 63)⟩,⟨(R u71 Z749 71),Z1865,(R u121 Z3040 121),(R Z4124 u56 56)⟩,⟨Z1020,Z2195,Z3509,Z1020⟩⟩,⟨⟨(R u65 Z69 65),Z1373,Z2615,Z3955⟩,⟨Z488,Z1592,Z2843,Z4053⟩,⟨(R Z810 u112 112),(R u101 Z1932 101),(R u126 (R u121 Z3138 121) 126),(R Z4146 u63 63)⟩,⟨Z1128,(R u48 Z2230 48),Z3656,Z1128⟩⟩,⟨⟨Z183,Z1425,Z2651,(R Z3974 u14 14)⟩,⟨Z572,(R u37 (R u1 Z1678 1) 37),(R u57 Z2914 57),Z4073⟩,⟨(R u90 Z892 90),Z2056,Z3259,(R u90 Z892 90)⟩,⟨Z1193,(R u101 Z2310 101),Z3776,Z1193⟩⟩,⟨⟨(R u71 Z327 71),Z1500,Z2693,Z3994⟩,⟨Z688,Z1760,(R u121 Z2943 121),(R Z4102 u63 63)⟩,⟨Z952,Z2141,Z3321,Z952⟩,⟨Z1231,Z2420,Z3900,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u90 Z1339 90) u122 122),Z2567,(R Z3939 u14 14)⟩,⟨Z455,Z1559,(R u126 Z2793 126),Z4038⟩,⟨Z775,Z1869,Z3086,(R Z4130 u63 63)⟩,⟨Z1054,Z2203,Z3515,Z1054⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1391,Z2624,(R Z3960 u14 14)⟩,⟨Z503,Z1598,Z2886,Z4059⟩,⟨(R u65 Z845 65),(R u101 Z1938 101),(R u121 Z3149 121),(R Z4158 u56 56)⟩,⟨(R u71 Z1161 71),Z2238,Z3707,(R u71 Z1161 71)⟩⟩,⟨⟨Z189,(R u90 Z1431 90),Z2675,(R (R Z3979 u14 14) u63 63)⟩,⟨Z591,(R u101 (R u65 Z1704 65) 101),(R u57 Z2922 57),(R Z4078 u63 63)⟩,⟨(R u90 Z904 90),(R u57 Z2067 57),Z3263,(R u90 Z904 90)⟩,⟨Z1212,Z2329,Z3786,Z1212⟩⟩,⟨⟨Z334,(R u90 Z1532 90),(R u101 Z2729 101),Z4000⟩,⟨Z699,Z1773,Z2999,Z4106⟩,⟨Z969,Z2154,Z3337,Z969⟩,⟨(R u57 Z1251 57),(R u48 Z2437 48),Z3909,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1362,Z2580,Z3944⟩,⟨(R u90 Z476 90),Z1583,(R u126 Z2797 126),Z4042⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R Z3099 u122 122),Z4135⟩,⟨(R Z1075 u69 69),Z2219,Z3578,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1399,Z2641,(R Z3965 u14 14)⟩,⟨Z540,Z1606,Z2892,(R Z4064 u63 63)⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1971 7) 37),(R u126 Z3204 126),(R (R Z4164 u56 56) u63 63)⟩,⟨(R u71 Z1169 71),Z2259,Z3715,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z296 u69 69),(R u90 Z1436 90),Z2681,Z3984⟩,⟨Z629,Z1732,(R u121 Z2935 121),Z4086⟩,⟨(R u90 Z910 90),(R u121 Z2102 121),Z3295,(R u90 Z910 90)⟩,⟨Z1222,(R u126 Z2365 126),Z3830,Z1222⟩⟩,⟨⟨(R u71 Z367 71),(R u90 Z1537 90),(R u101 Z2738 101),Z4005⟩,⟨(R u71 Z733 71),Z1814,(R u121 Z3026 121),(R Z4111 u60 60)⟩,⟨Z992,(R Z2166 u122 122),Z3390,Z992⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z2516 121),Z3919,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1366,(R Z2591 u122 122),Z3949⟩,⟨(R u90 Z482 90),Z1588,Z2833,(R Z4047 u60 60)⟩,⟨Z801,(R u101 Z1898 101),(R Z3104 u122 122),Z4141⟩,⟨Z1121,(R u48 Z2224 48),Z3620,Z1121⟩⟩,⟨⟨Z141,(R u90 Z1421 90),Z2645,(R Z3969 u14 14)⟩,⟨Z557,Z1655,Z2907,Z4068⟩,⟨Z865,(R u101 (R u71 Z1997 71) 101),(R u126 (R Z3209 u122 122) 126),Z865⟩,⟨(R u71 Z1175 71),(R Z2271 u112 112),Z3722,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1447,Z2688,Z3989⟩,⟨(R Z647 u69 69),Z1753,(R u121 Z2939 121),Z4094⟩,⟨Z922,Z2135,(R u126 Z3303 126),Z922⟩,⟨Z1226,(R Z2377 u112 112),Z3881,Z1226⟩⟩,⟨⟨Z386,(R u126 Z1542 126),Z2753,Z4011⟩,⟨(R u71 Z742 71),Z1842,(R u121 Z3036 121),Z4116⟩,⟨Z1000,Z2170,Z3436,Z1000⟩,⟨(R u121 Z1279 121),(R u121 Z2529 121),Z3927,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u90 Z1336 90) u122 122),Z2563,(R Z3934 u60 60)⟩,⟨Z436,Z1553,(R u126 Z2788 126),Z4034⟩,⟨(R u71 Z751 71),Z1866,(R u121 Z3041 121),(R Z4125 u56 56)⟩,⟨Z1021,Z2197,Z3510,Z1021⟩⟩,⟨⟨(R u65 Z70 65),Z1388,Z2616,(R Z3956 u56 56)⟩,⟨Z493,Z1594,Z2850,Z4055⟩,⟨Z811,(R u101 Z1934 101),(R u121 Z3142 121),Z4153⟩,⟨(R u7 Z1135 7),Z2232,Z3658,(R u7 Z1135 7)⟩⟩,⟨⟨Z185,Z1427,Z2657,(R Z3975 u14 14)⟩,⟨Z576,(R u101 (R u65 Z1692 65) 101),(R u57 Z2916 57),Z4074⟩,⟨(R u90 Z895 90),(R Z2059 u112 112),Z3260,(R u90 Z895 90)⟩,⟨Z1194,(R u101 Z2311 101),Z3780,Z1194⟩⟩,⟨⟨(R u71 Z328 71),Z1502,Z2695,(R Z3995 u56 56)⟩,⟨Z689,Z1761,(R u121 Z2944 121),Z4103⟩,⟨Z958,Z2143,Z3322,Z958⟩,⟨Z1235,Z2424,Z3902,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u90 Z1340 90) u122 122),Z2568,Z3940⟩,⟨(R u90 Z469 90),Z1565,(R u126 Z2794 126),Z4039⟩,⟨(R u48 Z776 48),(R u37 Z1873 37),Z3088,(R Z4131 u63 63)⟩,⟨Z1056,Z2207,Z3572,Z1056⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1392,Z2627,(R Z3961 u14 14)⟩,⟨Z512,Z1600,Z2888,Z4060⟩,⟨(R u65 Z847 65),(R u101 Z1939 101),(R u121 Z3150 121),(R Z4159 u60 60)⟩,⟨(R u71 Z1163 71),(R u48 Z2241 48),Z3708,(R u71 Z1163 71)⟩⟩,⟨⟨Z287,(R u90 Z1432 90),Z2676,Z3980⟩,⟨Z596,Z1712,(R u57 Z2926 57),Z4079⟩,⟨(R u90 Z905 90),(R u121 Z2093 121),(R u126 Z3291 126),(R u90 Z905 90)⟩,⟨Z1213,(R u48 Z2330 48),Z3789,Z1213⟩⟩,⟨⟨(R u71 Z362 71),(R u126 (R u90 Z1533 90) 126),(R u101 Z2732 101),Z4001⟩,⟨Z701,Z1791,(R u57 Z3013 57),Z4108⟩,⟨Z970,Z2156,Z3339,Z970⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u57 Z2490 57),Z3910,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1363,Z2586,Z3945⟩,⟨(R u90 Z478 90),Z1584,(R u126 Z2799 126),Z4044⟩,⟨Z795,(R u101 Z1890 101),(R Z3100 u122 122),(R Z4136 u56 56)⟩,⟨Z1076,Z2220,Z3579,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1400,Z2642,(R Z3966 u14 14)⟩,⟨Z541,Z1627,Z2898,Z4065⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1973 7) 37),(R u126 (R Z3205 u122 122) 126),(R (R Z4166 u60 60) u63 63)⟩,⟨(R u71 Z1171 71),Z2263,Z3716,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1438,Z2682,Z3986⟩,⟨Z631,Z1749,(R u121 Z2936 121),Z4088⟩,⟨Z913,Z2112,Z3297,Z913⟩,⟨Z1223,(R u126 Z2372 126),Z3861,Z1223⟩⟩,⟨⟨(R u71 Z368 71),(R u90 Z1538 90),(R u101 Z2740 101),Z4007⟩,⟨(R u71 Z736 71),Z1817,(R u121 Z3027 121),(R Z4113 u63 63)⟩,⟨Z994,(R Z2167 u122 122),Z3432,Z994⟩,⟨(R u121 Z1274 121),(R u121 Z2519 121),Z3920,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1368,(R Z2592 u122 122),Z3950⟩,⟨(R u90 Z483 90),Z1589,Z2834,(R Z4049 u63 63)⟩,⟨(R Z806 u112 112),(R u101 Z1899 101),(R u126 (R u121 Z3132 121) 126),Z4142⟩,⟨Z1123,Z2225,Z3651,Z1123⟩⟩,⟨⟨Z155,(R u90 Z1422 90),Z2646,(R Z3970 u14 14)⟩,⟨Z569,Z1657,Z2909,Z4069⟩,⟨Z876,(R u101 (R u71 Z1999 71) 101),(R u126 (R Z3210 u122 122) 126),Z876⟩,⟨Z1182,(R Z2274 u112 112),Z3724,Z1182⟩⟩,⟨⟨(R u71 Z319 71),Z1495,Z2690,Z3990⟩,⟨(R Z649 u69 69),Z1754,(R u121 Z2940 121),(R Z4096 u56 56)⟩,⟨Z926,Z2138,(R u126 Z3305 126),Z926⟩,⟨Z1227,Z2382,Z3896,Z1227⟩⟩,⟨⟨(R u65 Z415 65),(R u90 Z1543 90),Z2780,Z4012⟩,⟨(R u71 Z745 71),Z1843,(R u121 Z3037 121),Z4120⟩,⟨Z1001,Z2191,Z3437,Z1001⟩,⟨(R u121 Z1280 121),(R u121 Z2532 121),Z3928,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u90 Z1337 90) u122 122),Z2564,(R Z3937 u63 63)⟩,⟨Z440,Z1554,(R u126 Z2790 126),Z4035⟩,⟨Z758,Z1867,Z3084,(R Z4126 u60 60)⟩,⟨Z1022,Z2200,Z3512,Z1022⟩⟩,⟨⟨(R u65 Z71 65),Z1389,Z2618,(R Z3957 u60 60)⟩,⟨Z496,Z1595,Z2855,Z4056⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),(R u121 Z3143 121),(R Z4154 u56 56)⟩,⟨(R u7 Z1139 7),(R u48 Z2234 48),Z3663,(R u7 Z1139 7)⟩⟩,⟨⟨Z186,Z1429,Z2663,(R (R Z3976 u14 14) u56 56)⟩,⟨Z579,(R u101 (R u65 Z1698 65) 101),(R u57 Z2917 57),(R Z4075 u56 56)⟩,⟨(R u90 Z899 90),(R Z2061 u112 112),Z3261,(R u90 Z899 90)⟩,⟨Z1199,(R u101 Z2313 101),Z3782,Z1199⟩⟩,⟨⟨(R u71 Z330 71),(R u90 Z1527 90),Z2696,(R Z3996 u60 60)⟩,⟨Z694,Z1763,(R (R u121 Z2945 121) u122 122),Z4104⟩,⟨Z964,Z2144,Z3328,Z964⟩,⟨(R u57 Z1248 57),(R Z2430 u112 112),Z3906,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2571,Z3941⟩,⟨(R u90 Z472 90),Z1581,Z2795,Z4040⟩,⟨(R u48 Z777 48),(R u37 Z1879 37),Z3097,Z4132⟩,⟨Z1058,Z2217,Z3574,Z1058⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1393,Z2636,(R Z3963 u14 14)⟩,⟨Z535,Z1604,Z2889,(R Z4061 u56 56)⟩,⟨(R u65 Z849 65),(R u101 Z1941 101),(R u126 Z3194 126),(R Z4161 u63 63)⟩,⟨(R u71 Z1165 71),Z2252,Z3712,(R u71 Z1165 71)⟩⟩,⟨⟨Z290,(R u90 Z1433 90),Z2678,Z3982⟩,⟨Z598,Z1726,(R u57 Z2927 57),Z4080⟩,⟨(R u90 Z907 90),(R u121 Z2096 121),(R u126 Z3292 126),(R u90 Z907 90)⟩,⟨Z1217,(R u48 Z2340 48),Z3791,Z1217⟩⟩,⟨⟨(R u71 Z365 71),Z1534,(R u101 Z2734 101),Z4002⟩,⟨Z703,Z1799,(R u57 Z3014 57),Z4109⟩,⟨Z973,Z2158,Z3384,Z973⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u57 Z2493 57),Z3914,(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1364,(R Z2588 u122 122),Z3947⟩,⟨Z479,Z1585,Z2802,Z4045⟩,⟨Z796,(R u101 Z1891 101),(R Z3101 u122 122),(R Z4137 u60 60)⟩,⟨Z1103,Z2221,Z3614,Z1103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1402,Z2643,(R Z3967 u14 14)⟩,⟨Z545,Z1637,Z2903,Z4066⟩,⟨Z859,(R u37 (R u7 Z1974 7) 37),(R u126 (R Z3206 u122 122) 126),Z859⟩,⟨(R u71 Z1172 71),Z2265,Z3718,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1439,Z2684,Z3987⟩,⟨Z632,Z1750,(R u121 Z2937 121),Z4091⟩,⟨Z917,Z2117,Z3299,Z917⟩,⟨Z1224,(R u126 Z2374 126),Z3868,Z1224⟩⟩,⟨⟨(R u71 Z369 71),(R u126 (R u90 Z1539 90) 126),(R u101 Z2742 101),Z4008⟩,⟨(R u71 Z739 71),Z1818,(R u121 Z3028 121),Z4114⟩,⟨Z995,(R Z2168 u122 122),Z3433,Z995⟩,⟨(R u121 Z1276 121),(R u121 Z2523 121),Z3922,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1370,(R Z2593 u122 122),Z3951⟩,⟨(R u90 Z485 90),Z1590,Z2837,Z4050⟩,⟨(R Z807 u112 112),(R u101 Z1901 101),(R u126 (R u121 Z3136 121) 126),(R Z4143 u56 56)⟩,⟨Z1126,Z2227,Z3652,Z1126⟩⟩,⟨⟨Z158,(R u90 Z1423 90),Z2647,(R Z3971 u14 14)⟩,⟨Z570,Z1658,Z2910,Z4070⟩,⟨Z877,(R u101 (R u71 Z2000 71) 101),Z3257,Z877⟩,⟨Z1183,(R u101 Z2304 101),Z3763,Z1183⟩⟩,⟨⟨(R u71 Z320 71),Z1496,Z2691,Z3991⟩,⟨(R Z651 u69 69),Z1755,(R u121 Z2941 121),(R Z4098 u60 60)⟩,⟨Z945,Z2139,Z3308,Z945⟩,⟨Z1228,(R u48 Z2383 48),(R Z3897 u14 14),Z1228⟩⟩,⟨⟨(R u65 Z418 65),(R u126 (R u90 Z1544 90) 126),(R u126 Z2781 126),(R Z4013 u56 56)⟩,⟨(R u71 Z746 71),Z1849,(R u121 Z3038 121),Z4121⟩,⟨Z1017,Z2193,Z3439,Z1017⟩,⟨(R u90 Z1315 90),Z2537,Z3929,(R u90 Z1315 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
