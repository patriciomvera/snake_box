import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2486087 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9445872513899808129212) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (lf 1441185969645944864) (lf 6913040483)) (node (node (lf 2214731785) (lf 3424537) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 8560262142083443753096) (lf 131957033582792)) (node (node (lf 10256777031044749778962) (lf 3162439) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 925745) (lf 102762974726246480931749908) (lf 13503584176538450182190)) (node (node (lf 121506572230797) (lf 3285391) (lf 121506572230797) (lf 121506572230797)) (lf 105016045559979) (lf 14832853147) (lf 1728691))) (node (node (node (lf 4630814725) (lf 9445881521099734106334) (lf 4630814725) (lf 4630814725)) (node (lf 3020201989) (lf 1884262) (lf 3020201989) (lf 3020201989)) (lf 125908377215173) (lf 57731139018789)) (node (node (lf 1204243) (lf 3522851) (lf 1204243) (lf 1204243)) (lf 97318390292645) (lf 7315628109) (lf 68727060930667)) (node (node (lf 10330320810210796666888) (lf 3178833) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840803) (lf 9003002017000365523092) (lf 13577312605488510992432)) (node (node (lf 4228128799) (lf 3228023) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 8389369933) (lf 8523800631))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (lf 56628540203047) (lf 179227241136199) (lf 61029942616103)) (node (node (lf 46730922074131) (lf 3522861) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 5436416017) (lf 110016824881924623630434348)) (node (node (lf 119307817394313) (lf 3490135) (lf 119307817394313) (lf 119307817394313)) (lf 65425170161687) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 1135028616763637916) (lf 8523833451))) (node (node (node (lf 86321394720901) (lf 3326221) (lf 86321394720901) (lf 86321394720901)) (lf 3288637449) (lf 119310502125765) (lf 62129454243941)) (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 12470404365078758055954) (lf 130307497500845)) (node (node (lf 102815008792731) (lf 3424613) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925158) (lf 48933972287513) (lf 679987)) (node (node (lf 88521357631641) (lf 138550008840236) (lf 88521357631641) (lf 88521357631641)) (lf 105015911309487) (lf 6376104025) (lf 14020088513050675216444)))) (node (node (node (node (lf 1335443) (lf 69826975227999) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 6913024035)) (node (node (lf 5436088337) (lf 3195163) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 1794253) (lf 7315742763)) (node (node (lf 100615985504407) (lf 3375433) (lf 100615985504407) (lf 100615985504407)) (lf 97318457409680) (lf 119311307530389) (lf 140203907735783)) (node (node (lf 103914386137229) (lf 3408241) (lf 103914386137229) (lf 103914386137229)) (lf 138001528610971) (lf 14698569883) (lf 8389566549))) (node (node (node (lf 11074117765) (lf 9445881518900173848766) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 139654083887216) (lf 125905692565637) (lf 125905692565637)) (lf 117111747289221) (lf 107598678058756990325784612)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (lf 130303739125925) (lf 15906513101) (lf 68726792478765)) (node (node (lf 10330573015638421438472) (lf 3227987) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12550824099) (lf 65427317907527) (lf 13577312604388730732592)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 33539064438813) (lf 68725718556701) (lf 13798732086115580952630))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298467) (lf 15436792007) (lf 108202919607636519910162470)) (node (node (lf 46731190542357) (lf 3391797) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 132505178579089) (lf 132507057873069)) (node (node (lf 7969714099905612644488) (lf 3277149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437512784544503578646) (lf 9076798002144061571222) (lf 958563)) (node (node (lf 2214846493) (lf 3539327) (lf 2214846493) (lf 2214846493)) (lf 1564735) (lf 6376087583) (lf 8255135803))) (node (node (node (lf 95118293049477) (lf 3260687) (lf 95118293049477) (lf 95118293049477)) (lf 1333122667527847972) (lf 128107132035271) (lf 7047274569)) (node (node (lf 954846693886673028) (lf 3277119) (lf 954846693886673028) (lf 954846693886673028)) (lf 1450033) (lf 14698602707) (lf 9298240007368015970476)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653868811560468630) (lf 119311441666201) (lf 2007267)) (node (node (lf 88521156264080) (lf 125356540198966) (lf 88521156264080) (lf 88521156264080)) (lf 140200551866527) (lf 6376071201) (lf 141304224768237)))) (node (node (node (node (lf 1409359877) (lf 14093884496544902529086) (lf 1409359877) (lf 1409359877)) (node (lf 6778298403) (lf 138552827412566) (lf 6778298403) (lf 6778298403)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 10805715085) (lf 3375389) (lf 10805715085) (lf 10805715085)) (lf 837765199746654370) (lf 1679437) (lf 109412288176133265261609002)) (node (node (lf 118209782210711) (lf 3490121) (lf 118209782210711) (lf 118209782210711)) (lf 1466419) (lf 134704738771141) (lf 140203773452463)) (node (node (lf 8117288054694580748428) (lf 3506545) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029082) (lf 6241869909) (lf 958549))) (node (node (node (lf 13221798021) (lf 17249059056) (lf 13221798021) (lf 13221798021)) (lf 125355869642884) (lf 954875284611965060) (lf 9003074085041039229124)) (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (lf 130304812884109) (lf 15906611405) (lf 68727060930637)) (node (node (lf 101715631349911) (lf 3424597) (lf 101715631349911) (lf 101715631349911)) (lf 1387172460931465252) (lf 103366625961301253300994070) (lf 141303419363537)) (node (node (lf 10805829787) (lf 3391869) (lf 10805829787) (lf 10805829787)) (lf 1024061) (lf 121510733455517) (lf 16577781975))) (node (node (node (lf 109960827576452) (lf 3178761) (lf 109960827576452) (lf 109960827576452)) (lf 126456052375714) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 1946329093) (lf 3522869) (lf 1946329093) (lf 1946329093)) (lf 91277957943850287122169894) (lf 131955422757008) (lf 139104396091621)) (node (node (lf 7969822190145161560200) (lf 3408225) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957927) (lf 1777753) (lf 974947)) (node (node (lf 2214830105) (lf 138548666662936) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 12913288357382577635358) (lf 16980598971))) (node (node (node (lf 148437157003280) (lf 3178773) (lf 148437157003280) (lf 148437157003280)) (lf 1400875) (lf 128106595147913) (lf 7584161865)) (node (node (lf 30238247673875) (lf 3440961) (lf 30238247673875) (lf 30238247673875)) (lf 7583703087) (lf 1744981) (lf 62129856929839)) (node (node (lf 18143888236565) (lf 3539303) (lf 18143888236565) (lf 18143888236565)) (lf 67624193450027) (lf 1794139) (lf 2023651)) (node (node (lf 6644080675) (lf 125356808634426) (lf 6644080675) (lf 6644080675)) (lf 1144019321196232862) (lf 5973352481) (lf 141304224653501)))) (node (node (node (node (lf 2483134469) (lf 141304358887647) (lf 2483134469) (lf 2483134469)) (node (lf 6778363941) (lf 1867876) (lf 6778363941) (lf 6778363941)) (lf 11953940565911115702276) (lf 1053968771944571042)) (node (node (lf 11879587985) (lf 3522845) (lf 11879587985) (lf 11879587985)) (lf 90673421238059478307651620) (lf 5436448781) (lf 15772442795)) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (lf 417811) (lf 9003002018649834406084) (lf 1144046262788341934)) (node (node (lf 8117414157133615890572) (lf 3424627) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 68725718605853) (lf 138554908639444))) (node (node (node (lf 1677795333) (lf 3195139) (lf 1677795333) (lf 1677795333)) (lf 3691372583) (lf 1630279) (lf 9003074083391570215076)) (node (node (lf 7748434236364146507923) (lf 3326251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486540) (lf 5436448841) (lf 68726792429613)) (node (node (lf 119307817394325) (lf 3359063) (lf 119307817394325) (lf 119307817394325)) (lf 1387172460931350548) (lf 103367511432038389123694614) (lf 9445818464107210014928)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (lf 4094009373) (lf 139103053717661) (lf 8523849851))) (node (node (node (lf 24740957888517) (lf 3178765) (lf 24740957888517) (lf 24740957888517)) (lf 7046750245) (lf 99135754527523827993837576) (lf 9076843046387410583718)) (node (node (lf 86321931657363) (lf 3473719) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 6107603027) (lf 139104396091565)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 5973401625) (lf 1007699)) (node (node (lf 2214797329) (lf 100067101294636) (lf 2214797329) (lf 2214797329)) (lf 8523341871) (lf 140202699579551) (lf 16846250171))) (node (node (node (lf 11678236816) (lf 3277079) (lf 11678236816) (lf 11678236816)) (lf 58827831894059) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 47832447000599) (lf 3547567) (lf 47832447000599) (lf 47832447000599)) (lf 7583703085) (lf 102762974726248130400632900) (lf 69826438324327)) (node (node (lf 88521223397517) (lf 3309933) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124558541550600218) (lf 104576584825608357357961242) (lf 2056403)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 4228259873) (lf 1585318752055590944) (lf 139104127525053))))) (node (node (node (node (node (lf 141839281831940) (lf 9335178535360133824700) (lf 141839281831940) (lf 141839281831940)) (node (lf 15235080355) (lf 131955623329876) (lf 15235080355) (lf 15235080355)) (lf 175926021586976) (lf 7181475939)) (node (node (lf 3288473609) (lf 3473689) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 876621) (lf 131957033566408)) (node (node (lf 10256777044239291965458) (lf 3211591) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 7583703057) (lf 102762974726248130400518164) (lf 132507192090855)) (node (node (lf 103914654638221) (lf 3309935) (lf 103914654638221) (lf 103914654638221)) (lf 103916399648923) (lf 14967070931) (lf 9224480056518695862450))) (node (node (node (lf 9463472261) (lf 9445881521099734106302) (lf 9463472261) (lf 9463472261)) (node (lf 6778363941) (lf 139653412798566) (lf 6778363941) (lf 6778363941)) (lf 117111478853765) (lf 107598678076773038304280644)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (lf 103915728511147) (lf 7315496973) (lf 62129722712109)) (node (node (lf 10330573015638421454868) (lf 3211601) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550856883) (lf 9003002018649834291348) (lf 111225344864161882050265136)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 4094124077) (lf 6241755165) (lf 7986798679))) (node (node (node (lf 4899151881) (lf 3293443) (lf 4899151881) (lf 4899151881)) (lf 10847144912193109418018) (lf 127008023060679) (lf 65428391780391)) (node (node (lf 1946329107) (lf 3359023) (lf 1946329107) (lf 1946329107)) (lf 7449485359) (lf 7583965201) (lf 110016824868412175078228012)) (node (node (lf 119309428072601) (lf 3539287) (lf 119309428072601) (lf 119309428072601)) (lf 65424633159703) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 1826911) (lf 8523833435))) (node (node (node (lf 95117487743109) (lf 3162383) (lf 95117487743109) (lf 95117487743109)) (lf 7046733833) (lf 128106595147973) (lf 7047274597)) (node (node (lf 117108257235077) (lf 3440955) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 14430150867) (lf 139104127393965)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651925142) (lf 5973286937) (lf 111830139851395718072385586)) (node (node (lf 88521223381137) (lf 102266795671606) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309471) (lf 6376104017) (lf 14020088513050138345532)))) (node (node (node (node (lf 10872832132) (lf 69826975227967) (lf 10872832132) (lf 10872832132)) (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 7181459491)) (node (node (lf 5436219409) (lf 3244315) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 1925325) (lf 7449960547)) (node (node (lf 118208171548823) (lf 3408201) (lf 118208171548823) (lf 118208171548823)) (lf 131953275027628) (lf 121510330785989) (lf 140203907735727)) (node (node (lf 121506572181645) (lf 3441009) (lf 121506572181645) (lf 121506572181645)) (lf 102816351084699) (lf 16846119067) (lf 1024117))) (node (node (node (lf 13221601413) (lf 9408965512754617893054) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 2064508) (lf 94569074278532) (lf 94569074278532)) (lf 125907840311429) (lf 107598678076771388835266596)) (node (node (lf 3422740499) (lf 3424553) (lf 3422740499) (lf 3422740499)) (lf 130304812884139) (lf 14832738501) (lf 68727060930661)) (node (node (lf 84122774184073) (lf 3277139) (lf 84122774184073) (lf 84122774184073)) (lf 12550824083) (lf 52232641372183) (lf 141303419363565)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 68725718491165) (lf 17114783975))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 1646665) (lf 108203214755541699262988326)) (node (node (lf 1677893637) (lf 3424565) (lf 1677893637) (lf 1677893637)) (lf 4228243495) (lf 132505178546321) (lf 139104127639781)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437512780695877238806) (lf 9076770979996205891734) (lf 958547)) (node (node (lf 2214846489) (lf 125354526933016) (lf 2214846489) (lf 2214846489)) (lf 4228341815) (lf 8523604055) (lf 17114833147))) (node (node (node (lf 112710479093893) (lf 3293455) (lf 112710479093893) (lf 112710479093893)) (lf 1333122666856742920) (lf 114912455614601) (lf 62129454227529)) (node (node (lf 954848892909928580) (lf 3350935) (lf 954848892909928580) (lf 954848892909928580)) (lf 3288719405) (lf 14430134419) (lf 1957999)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515702) (lf 119311307448473) (lf 2007251)) (node (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 6376005665) (lf 141304224768221)))) (node (node (node (node (lf 2483101701) (lf 14093884496544902398014) (lf 2483101701) (lf 2483101701)) (node (lf 3020202019) (lf 139652339056726) (lf 3020202019) (lf 3020202019)) (lf 55531042021381) (lf 15772475619)) (node (node (lf 10805715081) (lf 3391773) (lf 10805715081) (lf 10805715081)) (lf 1053937981860438178) (lf 5436448837) (lf 16040960235)) (node (node (lf 819742003801809042) (lf 3539273) (lf 819742003801809042) (lf 819742003801809042)) (lf 450611) (lf 119311307415701) (lf 1144046262788374758)) (node (node (lf 8117414157133615939732) (lf 3539313) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150619963546) (lf 8389369947) (lf 16980549861))) (node (node (node (lf 7231862348606289805445) (lf 17249042672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 1026932878649892996) (lf 9003074085041039229092)) (node (node (lf 12013707411) (lf 3195179) (lf 12013707411) (lf 12013707411)) (lf 6936768500368374268044) (lf 14832738445) (lf 68727060930605)) (node (node (lf 119307817394327) (lf 3473749) (lf 119307817394327) (lf 119307817394327)) (lf 1387172460931465236) (lf 103367511432038939215151126) (lf 141303419363505)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (lf 4094009373) (lf 139103053766813) (lf 16577781943))) (node (node (node (lf 1155085) (lf 3211529) (lf 1155085) (lf 1155085)) (lf 126456052433063) (lf 48933166948361) (lf 9076870068535266394310)) (node (node (lf 5704491029) (lf 3359031) (lf 5704491029) (lf 5704491029)) (lf 11879702699) (lf 131955422724240) (lf 132507057823949)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (lf 101717107957911) (lf 5973401685) (lf 974931)) (node (node (lf 2214830097) (lf 102265050841116) (lf 2214830097) (lf 2214830097)) (lf 4228309039) (lf 140202699612375) (lf 17114816747))) (node (node (node (lf 1302673) (lf 3162391) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 128107668906181) (lf 13282160193960349040712)) (node (node (lf 47830433718291) (lf 3473729) (lf 47830433718291) (lf 47830433718291)) (lf 7583703087) (lf 46734814781461) (lf 69826572574823)) (node (node (lf 85837127663781805736280084) (lf 3228009) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94902964506261946789871642) (lf 6376104027) (lf 2023635)) (node (node (lf 6644129827) (lf 131953878499386) (lf 6644129827) (lf 6644129827)) (lf 1144019320927797406) (lf 1585318752055656528) (lf 141304224522429)))) (node (node (node (node (lf 4630618117) (lf 141304358887615) (lf 4630618117) (lf 4630618117)) (node (lf 303109) (lf 138553766936676) (lf 303109) (lf 303109)) (lf 117111747322053) (lf 1876069)) (node (node (lf 14027071633) (lf 3359011) (lf 14027071633) (lf 14027071633)) (lf 90673421238059478307651596) (lf 6241755205) (lf 9224444023324234498218)) (node (node (lf 13745439023113) (lf 3260747) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 8117540287063797563540) (lf 1144045712696983726)) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (lf 499771) (lf 6241820749) (lf 2023543))) (node (node (node (lf 40133852209157) (lf 3227907) (lf 40133852209157) (lf 40133852209157)) (lf 6912598055) (lf 56630687899719) (lf 9003074085041038983332)) (node (node (lf 1220629) (lf 3391789) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 62127843418185) (lf 59930162339885)) (node (node (lf 101715094446217) (lf 3408215) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 122610110882003) (lf 9445818464107210014896)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 8389107757) (lf 139103053652125) (lf 8389615723))) (node (node (node (lf 9887797112474236461060) (lf 3195149) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288653833) (lf 99135754527527676485877768) (lf 9076870068535266164902)) (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 5704933395) (lf 132507057627309)) (node (node (lf 10404224882845128286226) (lf 3539297) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642841255) (lf 48934106505241) (lf 1007667)) (node (node (lf 2214797329) (lf 125355869110316) (lf 2214797329) (lf 2214797329)) (lf 8523341855) (lf 122610177982622) (lf 16846119099))) (node (node (node (lf 1187857) (lf 3326231) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 47832446984211) (lf 3178821) (lf 47832446984211) (lf 47832446984211)) (lf 3288702993) (lf 102762089264516544363790356) (lf 69826438324271)) (node (node (lf 121506840682651) (lf 3162479) (lf 121506840682651) (lf 121506840682651)) (lf 94905178115550791936065562) (lf 14967087323) (lf 2056371)) (node (node (lf 12013838499) (lf 131954818023496) (lf 12013838499) (lf 12013838499)) (lf 1441185969645944864) (lf 1585318751787155488) (lf 9445872513900345131228))))) (node (node (node (node (node (lf 1204357) (lf 9445872510601273245884) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1736788) (lf 12013887651) (lf 12013887651)) (lf 175925887369248) (lf 6778806307)) (node (node (lf 5435957257) (lf 3490073) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 876635) (lf 1925227)) (node (node (lf 100615582834835) (lf 3227975) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849709) (lf 121510599237843) (lf 140203907735787)) (node (node (lf 121506840682637) (lf 3342703) (lf 121506840682637) (lf 121506840682637)) (lf 105015911276699) (lf 16846151899) (lf 2007157))) (node (node (node (lf 11074084997) (lf 9445881521099733975230) (lf 11074084997) (lf 11074084997)) (node (lf 6778298373) (lf 1966192) (lf 6778298373) (lf 6778298373)) (lf 125907571875973) (lf 107598678076773038304280612)) (node (node (lf 1812111379) (lf 3260711) (lf 1812111379) (lf 1812111379)) (lf 103915460059301) (lf 14027432133) (lf 68726792478821)) (node (node (lf 10330573011789929414664) (lf 3244369) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12282388643) (lf 1761367) (lf 13577312605488510795824)) (node (node (lf 2080595991) (lf 3277175) (lf 2080595991) (lf 2080595991)) (lf 4094124061) (lf 8389369885) (lf 7986798647))) (node (node (node (lf 9740205143287027277828) (lf 3326211) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 100617059360931) (lf 14362935495) (lf 108203214782563847118798918)) (node (node (lf 5704425491) (lf 3457327) (lf 5704425491) (lf 5704425491)) (lf 3154468903) (lf 12396716465226405969936) (lf 132507057873125)) (node (node (lf 119309428007049) (lf 3359067) (lf 119309428007049) (lf 119309428007049)) (lf 11437260579116744491030) (lf 9076798002144061571270) (lf 974965)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905906333) (lf 6376087639) (lf 8523833403))) (node (node (node (lf 95118293082253) (lf 3211535) (lf 95118293082253) (lf 95118293082253)) (lf 7046832137) (lf 110514274869385) (lf 62129454243913)) (node (node (lf 117108525670533) (lf 3522875) (lf 117108525670533) (lf 117108525670533)) (lf 16040583343) (lf 14698586323) (lf 9298240007368016167116)) (node (node (lf 120407060603027) (lf 3506533) (lf 120407060603027) (lf 120407060603027)) (lf 9076626847213796245654) (lf 119311441764553) (lf 2023669)) (node (node (lf 88521290514584) (lf 109963377180726) (lf 88521290514584) (lf 88521290514584)) (lf 140200551866551) (lf 6376103969) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1089541) (lf 69826975096895) (lf 1089541) (lf 1089541)) (node (lf 3020202019) (lf 131955757547606) (lf 3020202019) (lf 3020202019)) (lf 55531042054213) (lf 15504023779)) (node (node (lf 82209907429036952849055752) (lf 3277083) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167055019) (lf 1925339) (lf 7449960491)) (node (node (lf 118209782161559) (lf 3424585) (lf 118209782161559) (lf 118209782161559)) (lf 131953275027600) (lf 117112149942421) (lf 140203773485287)) (node (node (lf 121508719730837) (lf 3457393) (lf 121508719730837) (lf 121508719730837)) (lf 7010609527555859234970) (lf 9224371956933029675162) (lf 7852564565))) (node (node (node (lf 11074183301) (lf 141304359002353) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642914) (lf 2080894) (lf 125355869642914) (lf 125355869642914)) (lf 125908377182341) (lf 107598678076773038304034852)) (node (node (lf 5570256915) (lf 3457321) (lf 5570256915) (lf 5570256915)) (lf 130304007577765) (lf 15906480325) (lf 62129722662989)) (node (node (lf 101715094462613) (lf 3375445) (lf 101715094462613) (lf 101715094462613)) (lf 4093943829) (lf 65427317907479) (lf 132507192107217)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 499757) (lf 105181121517887267174711324) (lf 17114783959))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (lf 100067236438178) (lf 44535120453701) (lf 108203214782563847118569510)) (node (node (lf 46730922074117) (lf 3473717) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 131955422757064) (lf 130307900350637)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437512784544503480342) (lf 9076798002144061472918) (lf 958515)) (node (node (lf 270367) (lf 131951596797976) (lf 270367) (lf 270367)) (lf 4228341807) (lf 6376054815) (lf 16980599019))) (node (node (node (lf 112711552966797) (lf 3326223) (lf 112711552966797) (lf 112711552966797)) (lf 1333122667527847944) (lf 128107668906183) (lf 7584161893)) (node (node (lf 1237015) (lf 3375425) (lf 1237015) (lf 1237015)) (lf 3288719405) (lf 14698569875) (lf 62129856929895)) (node (node (lf 981886983952621714) (lf 3457383) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515672) (lf 119311374647496) (lf 2007219)) (node (node (lf 2617548835) (lf 1490998) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 6241853473) (lf 141304224719069)))) (node (node (node (node (lf 4630585349) (lf 14093884496544365527102) (lf 4630585349) (lf 4630585349)) (node (lf 6778298403) (lf 126459138850916) (lf 6778298403) (lf 6778298403)) (lf 11953868503918762827780) (lf 15504007331)) (node (node (lf 11879456905) (lf 3440925) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 6241787981) (lf 15906726059)) (node (node (lf 963857191877664914) (lf 3162443) (lf 963857191877664914) (lf 963857191877664914)) (lf 483379) (lf 134705007206597) (lf 1080995317913796782)) (node (node (lf 8117414157133615939724) (lf 3359091) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224218816401005428890) (lf 6241869853) (lf 16980549845))) (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (lf 3691307043) (lf 1026937276696404100) (lf 8707908163813707907236)) (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 8707854109071898083468) (lf 62129722466349)) (node (node (lf 119307280507017) (lf 3490133) (lf 119307280507017) (lf 119307280507017)) (lf 1387172460260261908) (lf 103367511405016791359471638) (lf 141303419347177)) (node (node (lf 12819112095) (lf 3441021) (lf 12819112095) (lf 12819112095)) (lf 8389107757) (lf 139103053717709) (lf 16577650871))) (node (node (node (lf 24740957921293) (lf 3227913) (lf 24740957921293) (lf 24740957921293)) (lf 3288653861) (lf 57729796874249) (lf 9076870068535266394278)) (node (node (lf 5704425477) (lf 3408183) (lf 5704425477) (lf 5704425477)) (lf 11879702695) (lf 1728595) (lf 132507057823917)) (node (node (lf 32437673631771) (lf 3473761) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091751) (lf 48934106603545) (lf 974899)) (node (node (lf 2214830097) (lf 1277980) (lf 2214830097) (lf 2214830097)) (lf 4228309023) (lf 122610245099679) (lf 17114816731))) (node (node (node (lf 1433745) (lf 3211543) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 128106595131529) (lf 132506789404901)) (node (node (lf 30238650343447) (lf 3506497) (lf 30238650343447) (lf 30238650343447)) (lf 401453) (lf 48933972254741) (lf 62129856897071)) (node (node (lf 85837127663781805736280076) (lf 3441003) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94905178124558541550665770) (lf 6241869851) (lf 2023603)) (node (node (lf 87650737709102135901454371) (lf 1523770) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228358193) (lf 12986931216839938277408) (lf 139104664527069)))) (node (node (node (node (lf 2483200005) (lf 141304358756543) (lf 2483200005) (lf 2483200005)) (node (lf 827429) (lf 139653278580836) (lf 827429) (lf 827429)) (lf 125907840344261) (lf 59930430971973)) (node (node (lf 14027202705) (lf 3391779) (lf 14027202705) (lf 14027202705)) (lf 90673421238057828838834188) (lf 7315497029) (lf 1941613)) (node (node (lf 18143619768329) (lf 3293515) (lf 18143619768329) (lf 18143619768329)) (lf 3691405347) (lf 9003002018649834406036) (lf 1974385)) (node (node (lf 2214846491) (lf 3162487) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 8389369941) (lf 8523800679))) (node (node (node (lf 4899020805) (lf 3252619) (lf 4899020805) (lf 4899020805)) (lf 6912663591) (lf 179226167279687) (lf 1892455)) (node (node (lf 15944596496403) (lf 3440941) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 7583965261) (lf 68726792233005)) (node (node (lf 119309428007061) (lf 3424599) (lf 119309428007061) (lf 119309428007061)) (lf 34638307581975) (lf 119311441748167) (lf 8892402629997261095088)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 8389107741) (lf 1135028616763703500) (lf 8389615707))) (node (node (node (lf 9887797121270329483268) (lf 3244301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7046832167) (lf 99135754527527676485861384) (lf 9076870067985174806694)) (node (node (lf 117108525670547) (lf 3522871) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 6107619411) (lf 139104127590605)) (node (node (lf 10404368998033204142098) (lf 3375461) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 5973385289) (lf 811091)) (node (node (lf 270361) (lf 131952938975276) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 139652943790238) (lf 2072701))) (node (node (node (lf 1140957193) (lf 3375385) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318609451) (lf 8560262138234951729288) (lf 131957033582820)) (node (node (lf 47832447049751) (lf 3227973) (lf 47832447049751) (lf 47832447049751)) (lf 7583703085) (lf 102762974726248130400632852) (lf 69826438291503)) (node (node (lf 121506572230805) (lf 3211631) (lf 121506572230805) (lf 121506572230805)) (lf 94905178124557991190806554) (lf 14832853203) (lf 1859795)) (node (node (lf 15235063971) (lf 1638472) (lf 15235063971) (lf 15235063971)) (lf 175926021685296) (lf 1585317652275527712) (lf 9445872513900345131196))))) (node (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 1613893) (lf 7181492323)) (node (node (lf 3288604689) (lf 3522841) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 181426532859980) (lf 7449976939)) (node (node (lf 118207768879251) (lf 3342663) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833297) (lf 119311307530437) (lf 132507192090799)) (node (node (lf 121508719763613) (lf 3375473) (lf 121508719763613) (lf 121508719763613)) (lf 105015911211163) (lf 14967070875) (lf 8389566565))) (node (node (node (lf 13221568645) (lf 9445881521099197104318) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 138554572243056) (lf 125905692565667) (lf 125905692565667)) (lf 125908377247941) (lf 107598382910851810972958756)) (node (node (lf 3422724115) (lf 3375401) (lf 3422724115) (lf 3422724115)) (lf 95119232770189) (lf 14832771277) (lf 59930565189677)) (node (node (lf 10330573015638421454856) (lf 3260753) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12282388627) (lf 52232641470487) (lf 13577312605488242360368)) (node (node (lf 4228112411) (lf 3342711) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 68725718556749) (lf 7986667575))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427555) (lf 15436677319) (lf 108203214782563847118798886)) (node (node (lf 1946361877) (lf 3375413) (lf 1946361877) (lf 1946361877)) (lf 4228243499) (lf 132505178579145) (lf 139104396091627)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437512784544503578662) (lf 8191327264458147414166) (lf 1007733)) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (lf 103916332482716) (lf 8523604059) (lf 8255266875))) (node (node (node (lf 112710479126669) (lf 3244303) (lf 112710479126669) (lf 112710479126669)) (lf 1333091880531165192) (lf 119311039013063) (lf 7584161895)) (node (node (lf 702645114753925252) (lf 3244351) (lf 702645114753925252) (lf 702645114753925252)) (lf 8781505959783715651750) (lf 14295916691) (lf 8855504637150434525356)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651826838) (lf 119311441764505) (lf 2056437)) (node (node (lf 88521290481808) (lf 117659958689846) (lf 88521290481808) (lf 88521290481808)) (lf 140200551866543) (lf 6376071249) (lf 14020088509751603462204)))) (node (node (node (node (lf 872488965) (lf 14093884496544902529118) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 1753174) (lf 303139) (lf 303139)) (lf 55530236715013) (lf 15772459235)) (node (node (lf 9731940489) (lf 3326235) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 15705260236) (lf 7181459499)) (node (node (lf 118209782145171) (lf 3457353) (lf 118209782145171) (lf 118209782145171)) (lf 131953275011216) (lf 134705007239381) (lf 140203773485231)) (node (node (lf 6936696433977169445004) (lf 3482023) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029098) (lf 1810525) (lf 958565))) (node (node (node (lf 13221666949) (lf 17249059068) (lf 13221666949) (lf 13221666949)) (node (lf 125355399856260) (lf 139654889193596) (lf 125355399856260) (lf 125355399856260)) (lf 1026937276964864197) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3506473) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 13758931085) (lf 62129722662957)) (node (node (lf 119307280507029) (lf 3391829) (lf 119307280507029) (lf 119307280507029)) (lf 1387141673934684180) (lf 103367511432038939215151174) (lf 141303419363561)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (lf 499741) (lf 139103053766869) (lf 17114783927))) (node (node (node (lf 83572548509828) (lf 3547567) (lf 83572548509828) (lf 83572548509828)) (lf 126455515504802) (lf 40136939708425) (lf 127008828350631)) (node (node (lf 5704458261) (lf 3506485) (lf 5704458261) (lf 5704458261)) (lf 7449600047) (lf 114912656949392) (lf 139104127639725)) (node (node (lf 7969822190145161576584) (lf 3375457) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091763) (lf 9076798001593970114710) (lf 1007735)) (node (node (lf 2214830105) (lf 1245208) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 8523603999) (lf 16980599003))) (node (node (node (lf 918820095555379332) (lf 3457297) (lf 918820095555379332) (lf 918820095555379332)) (lf 1333122667527831560) (lf 119310502125705) (lf 7047258185)) (node (node (lf 17044108140563) (lf 3408193) (lf 17044108140563) (lf 17044108140563)) (lf 401455) (lf 981902380739747986) (lf 69826572574827)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 119311374549144) (lf 2056439)) (node (node (lf 2885984291) (lf 138550679928886) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 6241787937) (lf 141304224653533)))) (node (node (node (node (lf 1409392645) (lf 14093884494345342271550) (lf 1409392645) (lf 1409392645)) (node (lf 368677) (lf 131956697071716) (lf 368677) (lf 368677)) (lf 11953940561512800755716) (lf 15772442787)) (node (node (lf 14026940553) (lf 3490077) (lf 14026940553) (lf 14026940553)) (lf 90671650296583557193433100) (lf 7315529805) (lf 16040943787)) (node (node (lf 963870386419851410) (lf 3195211) (lf 963870386419851410) (lf 963870386419851410)) (lf 417827) (lf 134704470204565) (lf 1144046262788374702)) (node (node (lf 8117414155484147122316) (lf 3391859) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227823600260169882) (lf 68725718605909) (lf 16443547861))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (lf 6912532515) (lf 1026937276964839556) (lf 9003056068993060733092)) (node (node (lf 14161240211) (lf 3309867) (lf 14161240211) (lf 14161240211)) (lf 8707655931444491223180) (lf 1712209) (lf 68726792429645)) (node (node (lf 119309428007063) (lf 3539285) (lf 119309428007063) (lf 119309428007063)) (lf 11363716799950563344404) (lf 103367511432038939215052822) (lf 141303419347153)) (node (node (lf 14966595743) (lf 3473789) (lf 14966595743) (lf 14966595743)) (lf 8389107741) (lf 121510330736797) (lf 2056315))) (node (node (node (lf 42333143965709) (lf 3326217) (lf 42333143965709) (lf 42333143965709)) (lf 2617548809) (lf 99135754527527676485877828) (lf 8781695141208057757862)) (node (node (lf 83418980732527781374738436) (lf 3424567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 5839167571) (lf 139104396091597)) (node (node (lf 32437539397651) (lf 3490145) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091735) (lf 5973401673) (lf 1007715)) (node (node (lf 270365) (lf 138548935098396) (lf 270365) (lf 270365)) (lf 8523341879) (lf 140202699612319) (lf 17114816699))) (node (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 47830836387863) (lf 3522881) (lf 47830836387863) (lf 47830836387863)) (lf 3288702993) (lf 51132995510293) (lf 69826572574767)) (node (node (lf 85837127663781805736230924) (lf 3178861) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178124558541550665754) (lf 6376087579) (lf 2056419)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 4228358177) (lf 1585318752055656480) (lf 139104664527037)))) (node (node (node (node (lf 4630683653) (lf 140203773386943) (lf 4630683653) (lf 4630683653)) (node (lf 6778298373) (lf 131956831289446) (lf 6778298373) (lf 6778298373)) (lf 112713432342661) (lf 59930430971941)) (node (node (lf 7674638256168252833928) (lf 3457315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238059478307602444) (lf 5167947789) (lf 62129722712165)) (node (node (lf 48930482233365) (lf 3342667) (lf 48930482233365) (lf 48930482233365)) (lf 3691405331) (lf 9002984002601856041108) (lf 62129856946257)) (node (node (lf 2214846487) (lf 3211639) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 6241820701) (lf 8523800663))) (node (node (node (lf 1677860873) (lf 3260675) (lf 1677860873) (lf 1677860873)) (lf 56628540137507) (lf 179227241021511) (lf 61029942616135)) (node (node (lf 1677893651) (lf 3457325) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 7583965257) (lf 110016382146554406048989228)) (node (node (lf 101715631349897) (lf 3473751) (lf 101715631349897) (lf 101715631349897)) (lf 65425170161703) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 103916399599773) (lf 995415378645057692) (lf 8389615675))) (node (node (node (lf 9887797121271134789636) (lf 3293453) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7046750217) (lf 114912455614661) (lf 1908841)) (node (node (lf 86321931657349) (lf 3359035) (lf 86321931657349) (lf 86321931657349)) (lf 16040452267) (lf 5839151123) (lf 139104127590573)) (node (node (lf 10404369013426501148690) (lf 3391845) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7010591510958326464662) (lf 5973385241) (lf 811059)) (node (node (lf 270353) (lf 1409068) (lf 270353) (lf 270353)) (lf 96114251522628260181950494) (lf 139652943757470) (lf 14020088513050675347516))) (node (node (node (lf 3288473613) (lf 3408153) (lf 3288473613) (lf 3288473613)) (lf 10994736881380318601250) (lf 8560262142083443769480) (lf 128108541542600)) (node (node (lf 10256632915856673923090) (lf 3342661) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 401425) (lf 102762974708232082422267924) (lf 13503521126143666995246)) (node (node (lf 103914386186381) (lf 3244399) (lf 103914386186381) (lf 103914386186381)) (lf 105016045559987) (lf 16846135515) (lf 1859763)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 175926021685280) (lf 1859683) (lf 9445872513900345000124))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1462518c2fd07f9 0x17142fb4a338842 0x168c2fe4a358b2a 0x1bd43234a37897a) (w 0x16ec2474a398482 0x140a51ec5b31477 0xd1a27dc4fb0e96 0x140e11e86470ebe)) (q (w 0xae240fc81f0e7d 0x232251fc3bf070e 0x1efc3ef4a419366 0x291642488ca9487) (w 0x121c41d89a31231 0x1d41f74a478006 0x26cc4974a4980e6 0x13e4526c8ef1497))) (q (q (w 0xf941e34a4f87fa 0x16bc2da848e94a3 0x23de42788f694a7 0x258a52ac3130665) (w 0x29664668a57931e 0x20f441d4a5b8c4a 0x219241ec0031077 0xc0388839135a)) (q (w 0x1640ab815514bb 0x23c202cc17702e6 0x26fc4694a5f9352 0x25a2531c8ed14c3) (w 0x13b43c14a65937e 0x29a64d989b094cf 0x29b63f08a6b91de 0xcca537ca6b07fd)))) (q (q (q (w 0x213449a4a71862a 0x29d652289b494e7 0x29de18a87e50666 0xcc253cc21d0661) (w 0x29f61dd8a7b8446 0xcc253fc065013d 0x211c4364a81842e 0x21b6483884780e2)) (q (w 0x1d8a541c0650579 0x139c28e4995932a 0x29cc4674a8581b6 0x187419884f9150f) (w 0x1f843f3875b0c3e 0xcc431084f88c3b 0x26d442488cb1262 0x26cc43f461d8c3a))) (q (q (w 0x138c2a2461f9192 0x232642788d08c43 0x24f2468c9bf11d9 0x2a2e4e18a899352) (w 0x200a46bc9a911ad 0x73c2024a8d8b72 0x6e405a8112951f 0x2a463e887828227)) (q (w 0x2a4e4b589a91385 0x17da54ac9bf1379 0x237254bc59f03ae 0x26a44b548dd909e) (w 0x234646889bc92d7 0x2a544c34a999022 0x2a7653489889537 0x254254fc4e30a95))))) (q (q (q (q (w 0x26c64d88aa19366 0x25644ab4aa38bee 0x17dc552c8f512af 0x2aa65358404954f) (w 0x2e2555c5b90ffd 0x6fc08a4aad82a6 0x245a0dfc36106ca 0x1c42438865135a)) (q (w 0x234c4df887c955f 0x261a558c12311a7 0x6f40b54ab3937e 0x2ade30b8782956b) (w 0x21ca55cca61114d 0xff2439c8fb1356 0x1d1c3a28a999532 0x22964c088a49577))) (q (q (w 0x258255ec569141d 0x18ac45e89619352 0x139c05c4abf853e 0x2b0e06d800a9583) (w 0x22ca562c56b1409 0xebc1fd48b3935a 0x2b2652088ee958f 0xebc5638acb865e)) (q (w 0x1e4c36f87fc958f 0x24ba567c7d1159b 0x26cc45d492f9542 0x22264d688889177) (w 0x13fa550c7ad0a91 0x2b0c28f4ad189ae 0x2b0e3cb877d0c22 0x2b4e1de85a502ed)))) (q (q (q (w 0x254a56ac7cd14a5 0x139428e4ad79092 0x257e4d9895e95b3 0x1ca43168adb9312) (w 0xa7c45d898895bb 0x22fe4c788be95bf 0x213c44c4ae1936e 0x2b8e42588cc9133)) (q (w 0xb5c572c1b500f1 0x2ba63ba836695cf 0xcd4575ca590c51 0x1e5c210863695db) (w 0x2bc64c789b695df 0x2b8614f8ae10fbd 0x2bce28087590fc1 0x1f7a57ac7bf0fc1))) (q (q (w 0x152a57bc7b90d72 0xe5a57cc4430f62 0x1e445004afb8fae 0x10742684afd8f1e) (w 0x208a23ec47d08fe 0x1f2c3fd447f8e12 0x12b425587fa95ff 0x101456483389603)) (q (w 0x224e4d988929607 0x18c2582c6df0c65 0x2b242024b078c1a 0x2c2e16e80789613) (w 0x2a586c7911409 0x2782587c32b0652 0x281a4f0c3ad0762 0x2c0a588c7910f16)))))) (q (q (q (q (q (w 0x2742589c3b10f16 0x2a1c27f49d18762 0x25a65598968962b 0x18a2559c59d0bf9) (w 0x1f3c2474b178c02 0x9fa58dc7cd1633 0x2c7614b829f0d12 0x2c2a58fc3e506c5)) (q (w 0x2c2e1c88395036a 0x172c4094b218362 0x1f443eb8a2e9647 0x1e54271851c945f) (w 0x2c9e0708b258b72 0xf241eb8a2f0721 0x2ca61428394945f 0x2cae1f383e900f1))) (q (q (w 0x2c0c202874d1595 0x225e42688969597 0xdda581c3e1071d 0x121a596c31b0796) (w 0x58c5604b2f922e 0x2cce221854e9663 0x2c0a59ac4210c61 0xf8c1c84b038502)) (q (w 0x2ce603c8b3782c2 0x1d6c3f04b3b9606 0x2cfe26a8548967b 0x200640087671009) (w 0x21344da893515e5 0x201646588cf1092 0x26d4424c9a91261 0x1d843f085011263)))) (q (q (q (w 0x1e2c40283370eb6 0x87450c49358b3a 0x2d0652c833095e7 0x1d5c3ad8b438c52) (w 0x1d9c0328b3a968b 0x1d6c4094b478eda 0x1f141ba4b498eaa 0x205c3a788149697)) (q (w 0x205e26b8532902b 0x2d360de85870bb9 0x7960f2807303d1 0xf5c37986670a05) (w 0x1b5c58c41e98f42 0x2c6640087ff0d8e 0x1c5c17282df071d 0x26a44da4b4f8d26))) (q (q (w 0x2d4e53a87de96a3 0xcde18a83a7066e 0x1ca25aac7b90fbd 0x20e25abc3030986) (w 0x18043124b59935a 0xc541cd833096b7 0x1bcc2e5881496bb 0x434221854a96bf)) (q (w 0x20dc48a848696c3 0x26416c8078906f 0x2d8e2658078922b 0x11fa5b2c41b0a31) (w 0x1ddc411447f8f96 0x2da6071851e96cf 0x2dae362860f0c61 0x231a5b6ca61135d))))) (q (q (q (q (w 0x14624dec9bd137e 0xf5c1fe4b6f89ca 0x1c14363873896e3 0x2dd6213848e96e7) (w 0x183421086770c6d 0x2de6272852096ef 0x2dee11482270015 0x35c41a89ab10e1)) (q (w 0x26403c40d78006 0x21a44c088e890e3 0x5aa474c07107be 0xcc25bec0b10b02) (w 0x8c25bfc78b0776 0x24e2116c22d000e 0x33c19c4231937e 0x16bc5bc49398f22))) (q (q (w 0x77455487de96f3 0x1ff42558b1a9703 0x19a41354b839632 0x1d5454c4b85847a) (w 0x8f41344a998eb6 0x1e1c57b4b878cc6 0x2e263ab87de95ef 0x8f41a34b8b8c4a)) (q (w 0x19dc32c4b8d8f4a 0x2e3e30687b10886 0x2e4633884bf08b5 0xaea5c9c3151501) (w 0x2e4a5cac3c10512 0x10e432e43a38746 0x1c9c22b8b938dd6 0x2e6652f8880972f)))) (q (q (q (w 0x22125cdc4250c6d 0x6e40b64b9d92b2 0x2e8603682bc973f 0x210624388411235) (w 0x18e248dc39d07f9 0x33c27f4ba3884e 0x2e9e0218128974b 0x7445d34ba98ac2)) (q (w 0x2eae1e48360974f 0x2eb62ae840d09f5 0x2ebe314875d09fd 0x2eb25d8c65108f5) (w 0x2e7a5d9c0d30b3e 0x7740914b9f816a 0x8cc1344bb58abe 0x2ee6086854a976f))) (q (q (w 0x28b25ddc7790ede 0x257c4544bbd8f96 0x246648c8486977f 0x24325e0c4bf0bf9) (w 0x297c4554bc394be 0x9b442688ae94bf 0x18ca426c233110a 0x26a445548858cea)) (q (w 0x297e52f826e9157 0x2e32425c84b1159 0x4a25e2c8f111ae 0x21940384bc78c3e) (w 0x213e427888690cb 0x2e9a440c9a91101 0x2bc44b148878ac6 0x3e43d3834892c7))))))) (q (q (q (q (q (q (w 0x2e9e54e872895e3 0x2b8c4564bc98fbe 0x2b8e11888a6915b 0xcd45e5c76109f9) (w 0x2f3e34e8638979b 0xcd2538c3a714e1 0x2f4e10e8bd18626 0x3d607a80f114b9)) (q (w 0x13f25eac31316fd 0x298c5784bd78eb2 0x2f661e5831b07f6 0x2f6e3c4859d09f9) (w 0x148a5eec9630c49 0x290a28dc51b0ed6 0xe9c57a45238742 0x24c649887e09487))) (q (q (w 0x11bc2a74bdf97b6 0x1d943b58be18a92 0x2f9616d836897c7 0xd941b182e115c9) (w 0x2f9e260845a95cb 0x14725f4c5af0b19 0xc4c1a54beb8aca 0x2e963c88ba497db)) (q (w 0x2fbe18a839b0665 0x2fc6094861f0665 0x198c5c38bbf0c49 0x2e642024bbf8c02) (w 0x8cc1b44bf3824e 0x874336826e97eb 0x157c0678bf097ef 0x2fee53183fe97f3)))) (q (q (q (w 0x121a59ec74d1679 0x31c5f8491f923e 0x2ffe2d287e097fb 0x138c2b74c018f7e) (w 0x13f2601c5210a36 0x301e1998c05950e 0x17725fcc79117f1 0x30262a5854d09d2)) (q (w 0x63c2be84b30b79 0x2b5c49e4c0b8326 0x8c4484493d8bee 0x194a484c4570a5e) (w 0x215256bc7ab0e12 0x19dc32948559346 0x23f2606c7650ed2 0x20d400148fd9346))) (q (q (w 0x78c0cc48359356 0x1db459d8b47181f 0x1946074c118ece 0x304e3dc8812981f) (w 0x137626e85c50a5d 0x1da438486790ca9 0x1a5c1494c158eca 0x3b42e18548982f)) (q (w 0x232c5a887e09833 0x2d463068ad69197 0x301a60dc8cb0665 0x18c260ec7550ea6) (w 0x12fc3944c1f8cf6 0x308e26b85349843 0x18d631d87690c69 0x209a31dc7510c49))))) (q (q (q (q (w 0x1e2413c8290ede 0x2a02414c3eb07da 0x3b41b34c258626 0x1e042a443678792) (w 0x12ac2538476984f 0x15f42bd85449853 0x232e3dc88ca9857 0x13f2616c63f0a5d)) (q (w 0x4342a44c2f89ae 0x1d7427986289863 0xcd4456826889e7 0x30d6143869a9867) (w 0x1cf432a83050499 0x30e63848740986f 0x1b6c39f4c3b8cf2 0x30fe032818e987b))) (q (q (w 0xe4253fc4cb14fd 0x2c3a2bfc57f0b02 0x15fc0c78c4180d2 0xc4c5c64c438b02) (w 0x311e10e89da988b 0xe361c9877b0719 0xe4e3848b6715ad 0x522434c98110d1)) (q (w 0x110c2a64b67806a 0x1ee43f04c498f62 0x151c3b9854c9897 0xef40698c1a8a8f) (w 0x1c34411454d8f16 0x3136375865c8ee7 0x313e30687b10cb9 0x31462f9844d0a5d)))) (q (q (q (w 0xe3a629c4f309f1 0x8043c14c558eea 0x1a5462a882298af 0x18d234ac7d90d26) (w 0x31662038c558daa 0x1cfa62dc21d142d 0xad262ec4a70962 0x208a62fc2710416)) (q (w 0xa241c74c618e0a 0x31961918c638fb2 0xc8c631c3bf18c5 0x1f8453a833898cf) (w 0x12c425982b898d3 0x31ae5e583328967 0x31b63da811106c5 0x25f2637c5c30a89))) (q (q (w 0x121c37f8917135a 0xc41d888a922f 0x1b5439d483b82ba 0x31c614382089117) (w 0xe3a53fc04d14fd 0xa141c74c738fb2 0x31de0628a5c98eb 0xc16183830500f1)) (q (w 0xd8a4cac9bf1329 0x1d7c3124c79821e 0x31f6308820898f7 0xda263fc36d06c1) (w 0x2b9a640c3610262 0x26fc46f4ae78132 0x239647c88e491bf 0xa641c5c31055)))))) (q (q (q (q (q (w 0x86c41e48399072 0x20aa642c319062e 0x1532643c7af0fae 0x2d6443a454d8b52) (w 0x21a40384b598006 0x194a644c87910d3 0x1f82645c7b10886 0x5f45be4bd797ae)) (q (w 0x305e16f8c1696fb 0x2dda5bcc79516f1 0xf946434b778f2e 0x2c0e1918b02990f) (w 0x2e525b9c82d16e5 0x1e2c5384b958d9e 0x290e3c58a4294e3 0x29f25f4c4e517d1))) (q (q (w 0x1e9451c4a7d8f0e 0x13ce3a584f29473 0xcda402c7891009 0x1d1c5a243378f16) (w 0x2d1e1df8b46968b 0x2cea60ec7451839 0x1e345d74b3b8646 0x30461df8c10975f)) (q (w 0x1872628c55718a1 0xea402c461d8f0e 0xea6422800280b3 0xa41fc83f0005) (w 0x219c03840039086 0x211643180709087 0x232038c86b00e1 0x22740fa408d90de)))) (q (q (q (w 0x219e44f81f490c7 0x7d2435c89b03e9 0x231416841f59142 0xb4646182d090df) (w 0x1382243c91d090d 0x24a4270489b9256 0x22764a3857889c3 0x1a422bcc9450af1)) (q (w 0x265c3b1469192ea 0x22864cc8762913f 0x1ea23b1c99b0ec5 0x26943d448c3933e) (w 0x24764ce87a8918b 0x1ea2494c9a70f51 0x26fc43547a99342 0xb464df82d090d7))) (q (q (w 0x243a2bcc9bf0af1 0x263c4b6490f931e 0x25164c7898c9257 0x219a046c98f0119) (w 0x263c4374867931e 0x24464ac891090df 0x23824a0c9591281 0x26cc43148e19366)) (q (w 0x22764d9889c90c7 0x243244fc9b3113d 0x26a4450490d9352 0x230647c88c09143) (w 0x7d2458c8f91161 0x26ac48041f591f2 0x24064d5897a91f3 0x2472422c9ab1089))))) (q (q (q (q (w 0x26b442d491d9356 0x20e64d6883890b7 0x24124a3c9ad165d 0x268c43b49059346) (w 0x228e4d188a290ef 0x13824acc9a312e5 0x268c3d444e19346 0x249e4c089268f53)) (q (w 0x217a41fc981107d 0x252c001485f9296 0x1c64a580708007 0x215a243c94b090d) (w 0x23ac430485791d6 0x21ee475887a90c3 0x22e2447c8eb111d 0x23ac1d448b991d6))) (q (q (w 0x23ae3e78be88753 0x2cea19bc7bf066d 0xefc621494b877e 0x25ce364848e92db) (w 0x1dc432d49758572 0xc4c1a346578cae 0x2606189834892f7 0x26363b687810a41)) (q (w 0x5440a38567022d 0x1d9c3bc851e931f 0x26661948394932f 0x26524cdc7970c71) (w 0x210444d83a90c0a 0x21062e385cb123e 0xc8c1f287d7071d 0x5841f1838c9137)))) (q (q (q (w 0x12c42568520933b 0xae42578520895b 0x20f24cfc4ad0966 0x28ca4d0c3170632) (w 0x132c04f49a38f2e 0xf9457d49a5809a 0x183c3c149a78646 0x1ec422349a98f2e)) (q (w 0x16324d5c5470a92 0x290446a49ad8fb6 0xa14639848e9367 0xe3c142824e937f) (w 0xd7c1b1876f0f66 0x184c34d4a338646 0xefc5414afb8e1a 0xbcc3508aae9507))) (q (q (w 0x1d9c3bc851c965f 0x6e405a81169677 0x16940eb817297d3 0x1eac38686529887) (w 0x32363d0834698e7 0x1ca2647cb990251 0x21b42204c9185fa 0x325611a80f49927)) (q (w 0x32525ecc1dd17b1 0x158c5c84c958472 0x1b8c2474b918086 0x20043e687cf192f) (w 0xbd448d4c998ffe 0x326e029829e9237 0x17f264ec69d0e51 0x12fc5d4845d09ee)))))))) (q (q (q (q (q (q (q (w 0x2ea62af80430ce2 0x2ea264fc77d0a89 0x9ea5d4c90d12ae 0x2aba001c003116e) (w 0x243c4414ca1897a 0x32965e1845c9947 0x260e03889830dfd 0xdf41648ca78d1a)) (q (w 0xcca654c7c51022 0x2a02655c791019e 0x572656c8ef1482 0x136c27e4caf8aee) (w 0x277436b848e9963 0x32d638087249967 0xbde17b8055053d 0x32de13a860910d5))) (q (q (w 0x32e6021867104dd 0x76e01f81db0251 0x32ee2e385cf155d 0x223413d815d06f9) (w 0xdf60388869116e 0x286265ec6d91001 0x10345d74cbf8f26 0x241421f4cc18cde)) (q (w 0x1bcc4084cc39086 0x1e7c5914cc58f3a 0x101c21c84569647 0x1a7437586310ca6) (w 0x243c4a287290e4e 0x1bbc4a34cc78c1a 0x130425c8cba9993 0x83c10d8c769997)))) (q (q (q (w 0x166c48f4c7783be 0x333e1d48ccd8b22 0x10343144cd189f2 0x1abc25f8adc99a7) (w 0x2a2c2974add85f2 0x3545234cd5901e 0x7dc3194cd7818a 0xb8c38b824d0d26)) (q (w 0x110c3068b8f0ca6 0x336e212863099b3 0x1de432c83590a95 0x1f1466243598eee) (w 0x337e3e28b2299bb 0x13f2670c2e1049d 0x3262af80c90b3e 0x1512671c9571321))) (q (q (w 0x1c82088c1110bba 0x213c5d44adb95b6 0x1c9c4c9898b1322 0x8c443e4991897e) (w 0x339610c86249753 0x339e3e283d11645 0x18a4674c95f1215 0x131441b892099d7)) (q (w 0x1804331862499db 0xf641ed884299df 0x33ce10b8aca99e3 0x33d64768a951029) (w 0x10e467bc6eb0ca5 0x446088854a99f3 0x2c2267dcac907fd 0x311a584cbef0736))))) (q (q (q (q (w 0xf4467d4c47842e 0x3b41b44cfd97de 0x20dc42c4cff8466 0xa6402d82771a03) (w 0x1d845d24d03853e 0x25944648a73066a 0x208a682c62912ce 0xcc2683c3c90dd6)) (q (w 0x1b2c4014d099592 0x2a6c3904d0b8f9a 0x34363cf8a0e9537 0x343e20e86770c61) (w 0x204a60fc41d183d 0x17ac40a43dd87ba 0x164427e4d118e4e 0x180c3124d1389b2))) (q (q (w 0x1e74407469f8d3e 0x228c1214d158de6 0x346647783fc9a2f 0x33f266ec3d119b9) (w 0x1e440678cfd8736 0x34761198c4c9a37 0xca68fc6eb0ca9 0x10444a34d21880e)) (q (w 0x3322691c69f0c5a 0x33263948721097a 0x84430284f31329 0x1f142e783dc8423) (w 0x3496190821087bb 0x68e0d081a31025 0x13f427f849b082d 0x219447d883909b6)))) (q (q (q (w 0x2d640814d27908a 0x16442e3857896b3 0x172c0814d2989b2 0x34b60678bee9a57) (w 0x34be36f87931005 0x34c617783cd07f9 0x34ce0e583cf07fd 0x33663d8867719b1)) (q (w 0x126e27e849b09fd 0x34d625e859b0be5 0x249431288fd082d 0x34de36f8a16924b) (w 0x1c0269cc4c50bf9 0xf4448d4d3b930a 0x219437889189a7b 0xffa69fc839107a))) (q (q (w 0x350e1cf8d4183ae 0x1ca466484c310c9 0x351641e8cf09993 0x276a5fac3c917e9) (w 0x34da4edc9dd0da2 0x1b742474d378db2 0x1e4c36887fa9a8f 0xc041cd83fc9a93)) (q (w 0x7741ff4d4b87a2 0x353e12182689a9b 0x1a7c69186ad128d 0x9b667f826c9a47) (w 0x247a378c6f10e41 0x1d643e387c90936 0x354633d843099ff 0x49a6a9c6110c71)))))) (q (q (q (q (q (w 0x764421426d84da 0x355e11c83469aab 0x32561a38c950691 0x3566106823504d1) (w 0x1e0a599c7b11665 0x19dc3194d5b89d2 0x6941bb4d5d8c1a 0xbfc0ec84049abf)) (q (w 0x1afc243897883b3 0x1afe18d8b8c890f 0x20e26b0c103024d 0x35964328d63841e) (w 0x1ecc30a82490ca9 0xff26b4c6791acf 0xffa6b5c2ef07b2 0x35ac55781cb07b6))) (q (q (w 0x35be0a981929adb 0x35c648c86051079 0x35ce38287d31041 0x192a378c2f10de1) (w 0x181c4ca4d758eba 0x35e616189169aef 0x9a20cec19d06ed 0x227a6bdc2cd0586)) (q (w 0xffa6bec3210c0a 0x17da0cec3cf033a 0x2a0cfc19f035a 0x180c6724d7f805a) (w 0x35b60ec8d6c9b03 0x2e026c1c4db09fd 0x212427c4d8585ea 0x12bc0cc4d87936a)))) (q (q (q (w 0x362e3b586309b13 0x444171848d0e2d 0x363622186530cb2 0x2a3a6c7c555185d) (w 0x15545684a8f8602 0x43c2758af895a3 0x364e4a088da9b23 0x365635982f91791)) (q (w 0x13642cb8d870fc1 0x223c48f4d878f12 0xdd41bb868902ba 0x365e1bb80a9111f) (w 0x19bc311875d09f1 0xb8c1264d99881a 0x367635c8ce49b37 0xea26cfca751485))) (q (q (w 0x13cc48f8211043e 0x1a943b0875309b6 0x36646c384f90d6e 0x26bc206866f175a) (w 0x1f844da89611092 0x8462ae859d0f12 0x13ec6898409155d 0x33e44074d878aba)) (q (w 0x1e7c1188a950a5e 0x366653a833099f3 0x1aac10e8da18fbe 0x172c4074da38f16) (w 0x26dc3ef4da58f3e 0x367435c8da794ae 0x36a644089529b3b 0x208a54eca9d0e41))))) (q (q (q (q (w 0x2aa43f34dab8e1e 0x1da43be851e9553 0x1e5c21086371b5b 0xc1c2648c3c9b5f) (w 0x2e343b0852e987b 0x25c44b788dd1282 0x36c63d2823d0c96 0x1d745c68d930a5d)) (q (w 0x1e943348db10ebe 0x3dc0798a5c9b27 0xc94193800a9b63 0x36d614782089b67) (w 0x36de3da810d153d 0x2cea6c0c6a71b01 0x10ca4cbc9970956 0x24ac46c4db9805e))) (q (q (w 0x8ec436843c9b77 0x3412436c6470c8a 0x2462682c78d043a 0x2eaa6dec43d120a) (w 0x216c4324bab8466 0x5cc0bb81a700ba 0x370658a83349b7f 0x874682875f0eba)) (q (w 0x86c6b24d058f1a 0xc4c1eb83489acb 0x37160ff82929b87 0x371e19581630721) (w 0x370263ac32918e9 0xcd26e0c013002a 0x2e926e4c78f044a 0x290452583350042)))) (q (q (q (w 0x32c6e0812910fe 0x371616d8dc49b83 0x2b2c2028013191d 0x131c25a4c8f8196) (w 0xb8417188229b97 0x373653587de85c7 0x2fe26e7c94511e5 0x78c0754bf983ba)) (q (w 0x402075c14f029a 0xd1c41f81ab10f2 0x7341ff4dd18696 0x147a6eac3d51ba7) (w 0x2ef46a44dd78ad6 0x297e52f84049bb3 0x32e26a3c6cb1a8d 0x243c4aa4cb98602))) (q (q (w 0x376e54d8da492ab 0x18c26eec8f107f5 0x1b443fe8b830eee 0x364e21d8d929bbf) (w 0x48a6f0c1d10245 0x18d25d4c5331752 0x2dc26f1c42d005a 0x2f1618083d7178a)) (q (w 0x34126f2c995118d 0x29046554d05819e 0x14bc525893a9bcf 0x37a62cf84d709fa) (w 0x1ff26f5c21d0c51 0x1d646d24ded8f9a 0x25ac4a089c30a5e 0x19124b7c64512de))))))) (q (q (q (q (q (q (w 0x774201496992d2 0x37c606a8a5c9bdf 0x29e26f9ca4b09f9 0x1abc3904df58626) (w 0x37e656483329bef 0x37ee0eb80d3080a 0x37f625f86710e4d 0x37fe20b83a911fd)) (q (w 0x38062018a631301 0x19124b4c9690e4d 0xc42184e038876 0x16442cd8cd69c0b) (w 0x14cc3ac8b2299af 0x23b41188a951c0f 0x33ba704c5591a9a 0x31c4434cef843a))) (q (q (w 0x2bc43b08532910f 0x3282705c0f90ab2 0x108c5b44ca18986 0x383e2d7851c9c1b) (w 0x2aba708c6130f05 0x138c28c4e138f86 0x2ae05580fe9c2b 0x384a70bc4d70a5d)) (q (w 0x24bc27c4e138f82 0x211442c805a925f 0x381670286309c33 0x30243c081c318d9) (w 0x9ba636c5470a96 0x22ac4408129065a 0x25044e18e06865b 0x17ca703c8db11ae)))) (q (q (q (w 0x2abc6648ca10942 0x77c37b86ef0f86 0x100c40a8b23039a 0x23c44a9898b1386) (w 0x23dc19684048def 0x3532664c95b12a6 0x2ac44c04e1b9bf2 0x387605d851e9563)) (q (w 0xda270fc4bf0bf5 0x388619287b30492 0x29ba711c3b507f9 0x2ee2712cb5507ae) (w 0x1f82713c77d0ee2 0x33c41ff4e298b1e 0x32c08f89a11c57 0x38aa716c3390662))) (q (q (w 0x47e05f811f107a 0x210c67881a307fd 0x47c19987551342 0x35ac716821b041e) (w 0x2a5447b88c903b2 0xfc208fc9af1376 0x15241b282e10386 0x38ae43b80fe8347)) (q (w 0x38b6332843b08b5 0x25a2717c0a301fd 0x38c6332843b0dea 0x19326f9cdf312a1) (w 0xb941f84e338466 0x26c43f04e359036 0xffc5cc81269363 0x38e646483309c6f))))) (q (q (q (q (w 0x213c1ff8367024d 0x2a54609436791ee 0x2a8e55187e09c77 0x38f626b859d17bd) (w 0x321619c8c850665 0x2abc71fc7bb0fbd 0x38fa720c2f3165e 0x1bd43934e3f8d42)) (q (w 0xf6c55746f58cce 0x2c5419c4e4387b2 0x3574318820b080e 0xc6441c4e458c1a) (w 0x391e432821b041e 0x3926336821d04d1 0x2d146d34e4b8602 0x34126d3c21d0c5a))) (q (q (w 0x1a9448c4e4d881a 0x32ac3ac8c049c9f 0x30160678b3d0fc2 0x26d4464884918d5) (w 0x30160678c051376 0x2d6a5d3cba70fcd 0xcc25adc6ab043a 0x29044af8e5198f6)) (q (w 0x1aac10e8bf71152 0x268405f83329ca7 0x395643288431072 0xcc472bc0cb1341) (w 0x163c28e4e598672 0x2f1c19c4e5b8176 0x2e9a72ec0c7039e 0x17145574e5f85f2)))) (q (q (q (w 0x29a449d4e618b9a 0x45e0e081169cc7 0xbfc732c1df0809 0xf4c0ef8aae9ccf) (w 0x39a61fe84051baa 0x8742068b450421 0x113c32542118cde 0x113e3d2823d170a)) (q (w 0x16843dd88f71cd1 0x2e9c5e489930b26 0x9541984ba78e52 0x164c48c4255868e) (w 0x39ae3f087df0942 0x164c736c7bd0fc1 0x137473187e09cdf 0x33a422b4e638f7a))) (q (q (w 0x38428d46238c46 0x237412a83fc99d3 0x95618988f71192 0x128437c8573090d) (w 0x20446098df51502 0x272452087df0fc2 0x2f1412a88d51376 0x1ee418983b112f6)) (q (w 0x2f1611e83d70f42 0x39c612a89bb0fc1 0x39ce66286f31535 0x204273ac597155d) (w 0x1d8429a4a9b9536 0x39e6170824c9cef 0xe4c56b865b0c2a 0x213c4e443938e12)))))) (q (q (q (q (q (w 0x196e0ee8b23024e 0x192a73dc8f71285 0x1d7c3254e7d92e2 0x24fc46e892b0696) (w 0x192a49fc7a51286 0x1d843ae834b1b76 0x156c21d893f0a6a 0x10c26ddc7a501f2)) (q (w 0x396c3f04e7f894a 0x8c429b4e5b8666 0x8e411a8a5c9d03 0x164c2d089469d07) (w 0xc0c3588b2e9d0b 0x3a1e4688d4c965f 0x10124b1c96316a9 0x1aa43ef4e8983ba))) (q (q (w 0x33ec1994e8b8f76 0x208a08ec11b023a 0x1c243d588210386 0x2cd63cb8b3499f7) (w 0x2d42746c4431b6d 0x5420c4b518cea 0x3a3e3c987fe8833 0x2d8e61d8cfb16c5)) (q (w 0x322a61dc7931bbd 0x377e3068b8f1b36 0x3a4638186130ca9 0x3a4e38186131915) (w 0x3a562dd86d71005 0x18c274bc21d0c59 0x3a6e3068e998f26 0x85441e4e9d8cea)))) (q (q (q (w 0xcc43af86289d3f 0x3a8e06183329d43 0x85411289a11072 0x20b43d5847e9d4b) (w 0x228e451884288ff 0x17dc04581af1085 0x532045c2c10bfa 0x1052753c1510366)) (q (w 0x1f7a754c83511f6 0x88c35c8b7f0eb6 0x16642d58e4e9d57 0xc5c59e883d0fbe) (w 0xcc406180d10eb6 0x39b2727c3bd0672 0x159c54f45998b32 0x35c2736c10d0f6a))) (q (q (w 0x171c2fb4d718c06 0x1a943ef4ead8b2a 0x2fc19a4eaf8f76 0x301a758c21d0632) (w 0x1eb46ad4c078f22 0xb841044d5b8faa 0x1f6c2474eb385ba 0x10c2b181289d6b)) (q (w 0x3ae6363848e9d6f 0x6c44384ebb8dae 0x1d5c3ae8cd490e3 0x1e7c2ab85cb12de) (w 0x2ba41af496f8876 0x2ba618083fc86bf 0x24bc2f94cd58762 0xe642c78c06925f))))) (q (q (q (q (w 0xcc43ad87e49d7b 0x1f963c58a4114d2 0x2ffa237c46f0889 0x16945514ebf8f72) (w 0x15843378e4c9d83 0x29cc4da8bd68ac3 0x1f825ebc8cf148a 0x1c1274e4d8b3a)) (q (w 0x3b1612483649d87 0x4a2763c32306c5 0x146a01dc0cb0076 0x1972764c0e10ad6) (w 0x452236c65508da 0x77475b41b98372 0x28b42e58a0e9d97 0x2972766c7af0f6a))) (q (q (w 0xfe41ba81ef057e 0x1b7c31a42bf83be 0x29763c48e3c87f3 0x18926f9cdf30bed) (w 0x1e1c35586010cc2 0x3b3e38588229c7b 0x38f635589631c79 0x2f7a768c6eb0cad)) (q (w 0xed457b4bdf8f12 0x38f63c38e3c9da7 0x37ce0eb859f1be5 0x3fa76ac4a909a1) (w 0x354062841710e6 0x1e4427e84f9033e 0x3b5e34e872490e7 0x1e741ec86fd1021)))) (q (q (q (w 0x19843798dda9db3 0x2d605a81b88cc3 0x1f8a0dcc6b316a9 0x269a3f1c7e70e8e) (w 0x16c424747e7816a 0x63a76dc5b71bb7 0x14fc4104edd80c2 0x3b7e56b8709088a)) (q (w 0x1a4637682770d21 0x14ba770c7b9101d 0x3b8e2e58b230eb2 0x102e205840f148d) (w 0x103e3c38eaf1cd5 0x3b961df8163032d 0x17f2773c4c10bf5 0x153a774c4c103be))) (q (q (w 0x25ba775c4eb021e 0x2a776c6650de6 0x146428e802f015e 0x3bc6464895a9ddf) (w 0xd763c0835d0a9d 0x36f2779c6cb0ff9 0x2a6dec5cb0b8e 0x1d3419c4ef581ca)) (q (w 0x36dc502432f865e 0x155c2ae89cf141e 0x17723a6c5510ac6 0x5aa6dbc1c30b06) (w 0xe4404f84b502f6 0x9415282a10552 0x3bde03180050062 0x3be650284e3141d))))))))) (q (q (q (q (q (q (q (q (w 0x3bee3c586ab1b4d 0x301277ec8f10805 0x157c3c8859d0762 0x36ee3348dba980b) (w 0x534049842100a1 0x1f8a77fc14b0a3e 0x1a743f14f0194ea 0x36ee11e8dba9e07)) (q (w 0x25ea5cccb990245 0x24ac6ba4bfb97f6 0xd2c49f88d90a6a 0x12fc3328456927f) (w 0x3e42ac8de09aeb 0x3c1e36787fc9e0b 0x35a784c4210a3d 0xa241ca4f0b8022))) (q (q (w 0x3c3e04980509e1b 0xcc2788c8b104d1 0x3c561348f13915a 0x3c5e333830104d1) (w 0x210a78cc1ff049d 0x10141e68f1b83be 0x1f6475a4f1d87fa 0x31ce3098c729e3f)) (q (w 0x276a57dc7d315f5 0x1b3c64b49db9a6e 0x342e3c98d0a992f 0x3a4a74ec6d11d39) (w 0x1ed47754e938cf2 0x2c860398b209dd7 0x307a659cc971965 0x18346874c1f8da6)))) (q (q (q (w 0x34a63e18d289a1f 0x22126dac3291b69 0x1ed45dc48858c1a 0x3abe3c38eae9773) (w 0x310a1aec77506b9 0xc8465b4c43876e 0x32de3c88d2c8643 0x37d2696c6771bbd)) (q (w 0xbc437a4ddf8f1e 0xeae1d58c0085e3 0x26fa37ac56916c1 0x1ed41ac49bf8652) (w 0x4463da811086b3 0xe4a5b0c3af1cb9 0x199c5ad43938f56 0x29762a98a5c96b7))) (q (q (w 0x3bba5ebc78917ad 0x1d1c67f4c018efa 0x36763c38d9c99ff 0x38c26e0c7911b81) (w 0x1e942814df58f46 0x382e3d38e0a8a07 0x3b8a5e2c78b1789 0x1e445e64e318f3e)) (q (w 0x39761d88efa979b 0x348a56ec67115b9 0xebc6fd4d238f1a 0x38262e58e089bf7) (w 0x113a729c78b1ca5 0x1e2c6d3444f8cd2 0x3b7e3d58ede9b4f 0x349249fc7a7127d))))) (q (q (q (q (w 0x19c44c84d258f1a 0x36363da8d8c9323 0x396a722c6771c89 0xc0c7204e5b8f16) (w 0x1bde2e586f69c83 0xc2e1858075061d 0x211449086f30989 0x210c482843f0926)) (q (w 0x6ac2fb85f30112 0x314459182cf102e 0x212427c89b912ae 0x1e7c2e5852f136a) (w 0x36942a9823109ae 0x1ee43f089af152a 0x36d2044c59d0f12 0x1e3c5e9430f8c2e))) (q (q (w 0x31463c78eb097a7 0x33ba37ac7b50de9 0x1e2c5ad4cef8f1e 0x30063b48c0096b7) (w 0x37ea56ec21915b9 0x1e7c7044db58f22 0x38263368e529bf7 0x39126d3c3b11b4d)) (q (w 0x16bc3fd4e458f22 0x3ac65de8e538f2a 0x2cd4210856b1b59 0x1e5c6d686309dc7) (w 0x362e3be8d8a9ddf 0x301a4d6c1671359 0x167c06984d70aa6 0x1b24381869a9df7)))) (q (q (q (w 0x70c2ee4f218512 0x3c960b381969e47 0x347a4b9c6db12e5 0x1e846e14d1f8466) (w 0x24ac22786289b87 0x235446c895f1096 0xc4c3d2823d0696 0x113e10e878f0c02)) (q (w 0x27d2793cb491719 0xf241e588250fae 0x11442b89069e53 0x83c41e4857887e) (w 0x395c2074f2b8436 0x290453483390662 0x2aba72bc3b10f0e 0x1f8435b8f2d8b26))) (q (q (w 0x3cbe3dc8eaf16aa 0x2e865d084c91ded 0x1adc77bc5a10fc5 0xec43c58e589e63) (w 0x353471d88ec9cb3 0x28741eb89e89c77 0x21a443c81029e67 0x3cde36387fc9e6b)) (q (w 0x1f6c79cc1670721 0x3cf636286329e77 0x35424ccc7d91331 0x354631c86330956) (w 0x3cfe4648a4b1799 0x31827a0c8b104dd 0x59c0ca4c618fa6 0x30e633a8c389e87)))))) (q (q (q (q (q (w 0x26327a2c9a11cd5 0x103456e4f47885a 0x1bcc56d4add8f1a 0x3060608cb095b7) (w 0x2ca2658c0cf09f9 0xefc0b387db161e 0x1b7c3e788029653 0x1440a44f49878a)) (q (w 0x15ec2ee8073036e 0x159c083851d1356 0x26824d5c0db09ce 0xbfc6788f4b81a2) (w 0x10141ff832f0662 0x2cf41994f4d875e 0x1e2c5208a691e9f 0x2f9e0208be69ea3))) (q (q (w 0x3d4e3a2874f0fbd 0x3d563fe84b10ffd 0x3d5e1fe8ac91bbd 0x3d6606381cf1595) (w 0x3d6e20d85b70a31 0x27ee50b866f13f5 0x3d76336867113f1 0x266424749fb93f6)) (q (w 0x14640be851e9ebf 0x198c3368a1e82fb 0x28543338a169ec3 0xb5c1f94f619ec2) (w 0x27a45e28a149ec7 0x3d9e1d88e3c9ecb 0x25d27b4c6e1091d 0x2efa7b5c2b90db6)))) (q (q (q (w 0x1b3c2474f6d8602 0x3dc664b88029edf 0x2ca41df87d10b72 0x3d9c5094f73800e) (w 0x28445068a091416 0xb94157869a9413 0x6ec4a583f31d66 0x2cac30b89990fb2)) (q (w 0xca40368065091e 0xa140038b29077e 0x7744e883fc855f 0x282e3668f6893a3) (w 0x6544cc85b7091d 0xa140038b29077e 0x27464e88402941b 0x2e8a508c7b91645))) (q (q (w 0x3daa509c2270dc2 0x1c5948ba3860a 0xe3c1ca81bb055e 0x3d9e1948285077e) (w 0x5240a8835717d1 0x2b9c16b8079012a 0x1e3c5df4f698376 0x28743dc8cc49eeb)) (q (w 0x23bc54a895f16b6 0xaea5adccd511da 0x27aa7bbc2271416 0x3de65148a1f178a) (w 0x28843dc83011ce5 0x288a739cf61144a 0x28ac7398a2916b6 0x1f443ca8aaa9447))))) (q (q (q (q (w 0x3dee1e48a229ce7 0x23b45308c4513d9 0x2894510830113a2 0x3dec59583e503c6) (w 0xae47b5869d0792 0xa141578f7715ce 0x27461df80071652 0x28944f6878f1ed9)) (q (w 0x288c1f28a191442 0xefc7398a238792 0x28943558a2a9edb 0x16dc25a4f7b9432) (w 0x3ddc7bd8f6c9efb 0x3d9c0038b29050a 0x39cc4e88a0d0712 0x3ddc57982af077e))) (q (q (w 0xefc0038b29050a 0x1e547b949d1855e 0xe247b388329edb 0xabc7b68ae7141a) (w 0x82c51149d193a2 0xae41598f6b0d3a 0x2ca41428f7713a2 0xabc7b683bf000e)) (q (w 0x3dce5e289ec93a3 0x7dc51283050565 0xdb41d883611c7a 0x1b43b780e11ee6) (w 0x2864142838d02c2 0xca45798f6d1456 0x1c59489bf1426 0x1f5c51687670eee)))) (q (q (q (w 0x289271ec3bf18ea 0x267c20383051cba 0x28ac3318e3d0a42 0x1de47b68a191442) (w 0x2ca44df8a130b6e 0x31d43b38777000e 0xefc4e8838d02c2 0x82c31249d1850a)) (q (w 0x38f615c82b30d3a 0xefc03682af137d 0x27b2157c0071652 0xd846d18e5d8626) (w 0x2894070836d0762 0x26fc1948f6b133e 0x1edc3b787790ece 0xa141578f771432))) (q (q (w 0xefc63a80071652 0x542288ea8933f 0x38245e48da70632 0x3dec1d8866d1b46) (w 0x267c1748305144a 0x3db427881eb1432 0x26fc2488c750f6e 0x3ddc3c5838d02c2)) (q (w 0x1c5948285055e 0x11467b68a2b077e 0x2894189866d1865 0x8cc50c8af313da) (w 0x12b405d8a2b0f16 0xacc15d82e9060a 0x58422881f70492 0x26fc1c687670ef2))))))) (q (q (q (q (q (q (w 0x2ca41428f7718ea 0xabc7b683bf000e 0xec47ab445193a2 0xba45158a1913da) (w 0x3ddc0fb82490566 0xefc0038b29050a 0xf244e882af1eda 0x3db4515499f88a2)) (q (w 0x1ee453683fc9b4f 0x2e2a536ca290762 0x2ba4477895f14d2 0x3dec704c3b10cda) (w 0x369c3c58a19144a 0x2b9c50681bb060a 0xefc0038b291eee 0x11441e482af1eda))) (q (q (w 0x18544cf82090416 0x2836194828513a2 0xf2450c8e091449 0x382450e4da78f16) (w 0x11447bb8da69ee7 0x18544cf82090416 0x2ca419489d11ed6 0x283415c869d000e)) (q (w 0x28ac14282af077e 0x2ae462244519eda 0x27b4510899f970e 0x100a4e8c89b15f6) (w 0x2836478898b1a22 0x13cc4fe840b09f1 0x273c5e686f5018a 0x2ae62018def0bd2)))) (q (q (q (w 0x1bd45e680cf139d 0x37f439389fd0bce 0x258455c88f3128a 0x283c5068a451092) (w 0x2a5469488150b96 0x20d442845e78cda 0x2f3406a80c5008a 0x37bc6fe87270be2)) (q (w 0x24b44c3826f0806 0x179c45388c711da 0x274451683f30e32 0x1dac5028a190cda) (w 0x1bac34283c915fa 0x179e062883887e7 0xfcc3fe881b1061 0x163c2dd848f0d36))) (q (q (w 0x1c5948f7703d6 0xba40fe820b08a2 0x1ec1ca81bb02a6 0xca41c782d7061a) (w 0xabc15c87d10576 0x19721f9c3bf050a 0x8f4510865508c6 0xc4c25a8c33086a)) (q (w 0x206c4e889ed091e 0x28641e480071136 0x2ec50c866d1062 0x200c0cc88010eca) (w 0x7f40fb820b07e6 0x2ca47bb8afd05d2 0x2745738451000e 0xca41c782d7061a))))) (q (q (q (q (w 0xabc15c87d10576 0xc3651283bf050a 0x1c5a1f9c2d90e2d 0x28aa21ac7d90fae) (w 0x1d441a3430d861a 0x2b6c67747178ebe 0x325c51549d18cda 0xc360038b29061a)) (q (w 0xc347b387d11455 0xe3c1e48e08861b 0x3d8a55cc6ab0f6e 0x2ca424789bf15f6) (w 0xabc1df82b9000e 0x257c31d4adb850a 0x1c843dc89891536 0x1a6c1e486eb1ee6))) (q (q (w 0x19b435587d918ca 0x258471e463b9136 0x1f7c6d189b50ebe 0x38241e48c750f6e) (w 0x2a6e33682850762 0x16f2688c61f0245 0x27044084da78966 0x3db65e989ec9ec7)) (q (w 0x924710812d06c1 0x11a404f4f738f66 0x4ee09d86831eff 0x4340958f7f0889) (w 0x359c32e813b06ca 0xf841c48079169e 0x6540cc80e91ee6 0x226c2288f770012)))) (q (q (q (w 0x3dac15c87b3133a 0xca430a8249055e 0xefc0038b29050a 0x11440038b291b4e) (w 0xa141df830d0fba 0x12cc0bd8f5e8257 0xa140038b29077e 0xd8409881148277)) (q (w 0x1ecc12480091c42 0x65c0f180e89b4f 0x369c1f0838900f2 0x2ca400484ef0f06) (w 0x267422882af000e 0xa1430a87b3077e 0x4ae095813b0652 0x1de417286f518fd))) (q (q (w 0x110c32e8b4f086a 0x11447bb87990256 0x1ecc44d830d0fba 0x9241578f6b0572) (w 0x2ca414283290c2a 0x1962095c3bf000e 0x3dac7bb87b30d06 0x1c59486150492)) (q (w 0x4ac14282af077e 0xd84086836c8277 0x2d3c21a82e51c42 0x4ec22286831ace) (w 0x3ddc15c8f6b0256 0x226c0038b29055e 0xa1412487b3077e 0x1674536412b8652)))))) (q (q (q (q (q (w 0xf2450c863b1406 0x1a0c6b383f318ca 0x2bf4105889b061a 0x1c59482af1eee) (w 0x82415682e908a2 0xc1419486150492 0xefc142899d0256 0x2d3e1d880888277)) (q (w 0x28b45028c7f941e 0x18ec1f9865d0886 0xba457e820b1136 0xab409d899d060a) (w 0x92410487b30256 0xabc7bb83290c2a 0xefc0038b29050a 0xc14512830d08a2))) (q (q (w 0xefc142899d0256 0x2ca41578f771432 0x4ae1df8285000e 0x29845348f53068d) (w 0x8cc1fe88ed11de 0x4ee159820905d2 0xcbc52288f107f9 0x82c0c780bb0762)) (q (w 0xe3415d83c915ce 0xc1424781610db6 0x3d9c7b587d905d2 0xa140038b29077e) (w 0x368a156c30d055e 0x28644f683131572 0xfce1d88afd144a 0x291452b89b51715)))) (q (q (q (w 0xab41f9463b919a 0x3ddc228830d0256 0xa140038b29055e 0x31d2156c329077e) (w 0x4ec1e48f330fae 0x27a434e83b10626 0xab4105821d0576 0xa141578f770652)) (q (w 0xc341df80071652 0xd1209dc12b0c2a 0x288a156c34d0eaa 0xc343ee8f7715e6) (w 0xefc1578285137e 0x2ca424786c90d3a 0x28521a6c13b000e 0x2852511cb5b1c12))) (q (q (w 0x2e2e5ad8ab9843a 0x26640b0812b15b5 0xefc0038b29091e 0x27a256dc34d050a) (w 0xcc439083130d56 0x23bc4798a41128a 0x285a704c3b119aa 0x3cce50f89eb133e)) (q (w 0x3d8438c889b1c12 0xb5c3758afd15b6 0x1a6c10582e9060a 0x5841a682bb0572) (w 0x185c4cc87d90792 0xabc7bb848f137e 0xefc0038b29050a 0x28521a6c30d08a2))))) (q (q (q (q (w 0x26665ad8a230d56 0x114438e832907e5 0x1c59482851eee 0x26fe18683bf055e) (w 0x8f41898f131e2d 0x33545318c44942b 0x28743eb838f0792 0x2ae410e8f6513d2)) (q (w 0xabc7bb8329137e 0xefc0038b29050a 0x3d4468c49bf861a 0x63c2c780bb0762) (w 0x3ccc7b38389032a 0xa141578f770416 0xc341df80071652 0x2b9c17483c9137e))) (q (q (w 0x1e1c62d8bbe832b 0x1b6c50b8a1f13d6 0xba40ca82bb0d3a 0x2ca414282af1eee) (w 0xd3418683bf000e 0x82c1f94195937e 0xca415c82b30db6 0x2ca414282af1eee)) (q (w 0xc3422883bf000e 0xc147bc4389869a 0x31d41c687d702c2 0xefc4df8389032a) (w 0x29520cac30d050a 0xec44b143899592 0x285c50f8a2919de 0x2e2c62d43f39446)))) (q (q (q (w 0xcbc06a89a092c7 0xff44778a410662 0x1a941d885971232 0x266450b8a0314da) (w 0x1a7415c82e915fa 0xefc57e896307e6 0x11440038b291eee 0x226c1a68491061a)) (q (w 0xefc1578285032a 0xc1436d82b887e7 0x2409680e892c7 0x30144e64999800e) (w 0xec455449bf9406 0x167454d8a00939b 0x1a744df8301139a 0xacc57e820b0572))) (q (q (w 0x66460781c7050a 0xda417380791332 0xacc25981f706c2 0x1c5948f770652) (w 0x226c389830d08a2 0xf2463a876f0916 0x6544ce896307e6 0xefc14282af069a)) (q (w 0x280406789ca8e27 0x18a427b8a029333 0x1f843af89990d56 0x257c53483310fbe) (w 0x2c4c20288ef1482 0x6624cccafd0762 0x240748999038e 0x20473a40e9800e)))))))) (q (q (q (q (q (q (q (w 0x26d4352826f0fc2 0x2334522863b1096 0x71c0cc80bb065e 0x20f4534840e9333) (w 0x297c00880c511de 0xec44cc8b13080a 0x280c51483d907b6 0x266657e81eb142e)) (q (w 0x26fe43882d51901 0x1aac55785971401 0x1f8471f80810596 0x26d413782690fbe) (w 0x6844668a451096 0x66405d8b13065e 0xec41e480e9137e 0x3d844cc82e915fa))) (q (q (w 0x3ddc579408185d2 0xefc0038b29055e 0x198450c40e9850a 0x3dec5128a2d1442) (w 0x1f741b6810d1412 0xaec0fb836106d2 0xca407480810962 0x2ca47bb849108a2)) (q (w 0x1edc3b7838d000e 0xba41f983c918ea 0xd344ce89630e26 0xa140ca889b055e) (w 0x48a040c30d077e 0x4ec04040e98356 0x388c5358af6832b 0x167455442af876a)))) (q (q (q (w 0xcc21a6c3b50f12 0xc4c70d43f38626 0x33ba330c3ad0f1e 0x2d72389c21d1682) (w 0x266610e8cef14b2 0x267618f80f10695 0x26fe5b88a6b16a9 0x272e17a82170531)) (q (w 0x273618983d71919 0x2d52500c0a30695 0x8741354a038762 0x287673d852e9413) (w 0x211a50fc5670c41 0xbd47444a2383be 0x298e1e483fc9453 0x58c6e383570171))) (q (q (w 0x2a6e64f865c94db 0x210a55cc9a11085 0x2b9e0228adb90aa 0x1d5c19a84f70c51) (w 0x13de2e58b231692 0x350a589c3af1a81 0x85c1974b298796 0x2dc61da8d9c96b7)) (q (w 0x1c9a5c5c1d117f9 0x2aec6564bbf9b9e 0x2a661d68a9907fa 0x387a55dc1ff0499) (w 0x24625fec72919c6 0x332470f4c819e56 0x77418086710086 0x90e4518242991b))))) (q (q (q (q (w 0x298a451cf4b065d 0x16ac3f14a6391ee 0x1a40cb45ab8d62 0x332635887e2993f) (w 0x2cba671c6b11ded 0x10ec2974b2f8b26 0x35061d489069a33 0x36760ef83030809)) (q (w 0x35d2518c3ad1461 0xf044014d758876 0x2efe5df84029c13 0xffa703c5cb1c0d) (w 0x39cc4fa4e758736 0xebc1cd8a2b13aa 0x281273dc3990762 0x1e5c799ca2b180a))) (q (q (w 0x15ec6004f4b8f26 0x159457c86210222 0x3d4e30a877d0886 0x39d27afc32306c9) (w 0x3a5c50c4e7587a2 0x101c418869d0da2 0x14841e18aab1006 0x28144ea87950b72)) (q (w 0x2ec06780c71df2 0x1b0c3904f658fa2 0x1314431825f0c52 0x10c41c827d082a) (w 0x40c2d68127090a 0x25244908977116e 0x1c443288fd10ee 0x1d146788869108a)))) (q (q (q (w 0x1e7c3d087510eaa 0xf6440581dd12be 0x7d220ac49507b6 0x120c41c81f584fa) (w 0x28aa13ec7510eaa 0x1b6440148639eca 0x277c51287950fa2 0x275a7b2ca051456)) (q (w 0x28124ebca071db6 0x56a4ebc9d714a6 0x22744be81a51112 0x2a5440a8d790dfe) (w 0x32ec2fb894f12a2 0x1e743a9874f024e 0x20f445981f482b7 0x1bfc12d897f12fa))) (q (q (w 0x2a54427881502b6 0x32ec2fb894f12b6 0x3d942c789d70d0a 0x1d443aa80cf017e) (w 0x24820adc9f50f3a 0x205426286ff1202 0x34e20d2ccbb0bf6 0x21144a489210b5a)) (q (w 0x249c4a441f590d2 0x67c2fd85ad098a 0x24920fac1f50b9e 0x17ec40a84c50d0e) (w 0x27f22d6c7510e8a 0x288450789019666 0x28ac3e888030ed6 0x23f420b86250d3a)))))) (q (q (q (q (q (w 0x16b42e185cf1086 0x7d45d28cb10b1e 0x3b413281a5090a 0x295c76581230252) (w 0x2a545ce8a7312ae 0xcd446388cf119a 0xe6c1fa89f502b6 0x1d141cc83b1075e)) (q (w 0x1e743a987510eaa 0xbbc17a81dd0f3e 0x35820adc2ff0602 0x3adc02181a5817e) (w 0x17ec43b8921098a 0xf6c4068cf1108a 0x2e744ab88f11a9a 0x56c19888cf148a))) (q (q (w 0x1e7c3d087550e8a 0xbfc18082ef03ba 0x17dc24a85fa82b7 0x23c46a6880d03eb) (w 0xcc44678a4512ae 0x12160ee87550e8a 0x22cc13e825d10c5 0xcd437f80bf12fa)) (q (w 0x2a54464895f102a 0x7d44a7895b12a2 0x1e7440387550e8a 0x12564fa84830f3e) (w 0x40c13e825b024d 0x1c44328877116e 0x17f44ad884f1086 0x33c05f8f650b1e)))) (q (q (q (w 0x9f64fa879f0f42 0x17f42d6c58f1ec9 0x233c53989570936 0x1d543a2827d066a) (w 0x12542e789f50ea6 0xe641d8839b07ea 0xc0417f815b090a 0x9f60ee82f505de)) (q (w 0x28845078ef91201 0x29cc091849b01da 0x1d1419a88cf173a 0x1e7c3ce87530eaa) (w 0x27542dc8a2a90c7 0x24967b28901940a 0x9f425c8863019e 0xfd44fa84950b86))) (q (q (w 0xe641d883af0736 0xbd40ee815b090a 0xcd20adc30105de 0xe406581290c3e) (w 0x27b213ec7550e8a 0x3b41e4836d1d8e 0x2e7447881230806 0xcd44fa88cf148a)) (q (w 0x1d543cd87451612 0x9f40ad87a10232 0x3d4c6c6448583ba 0x3be450289fd0aca) (w 0x12565108a0f13da 0x125230fc4210a35 0x1c7465c82690cbe 0x17ec2618414892b))))) (q (q (q (q (w 0x100c1d8880d0bee 0x23c44c5833116ba 0x22ac5208b9d12ae 0x1d543a288a9115e) (w 0x33c0ee827d02b6 0x105624280bf018e 0x283c4fe8b8f1431 0x125411988639442)) (q (w 0x368c51544959972 0x20c42b28e7b164a 0x283c50289d513fa 0x1d3c3aa879b092a) (w 0x1e7c3d0879d100e 0x368a24accb90e3a 0x22be3a787550762 0x1d14493cd090809))) (q (q (w 0x203420149498eaa 0x23c44bfc5f712fb 0x275e4678a4512ae 0x33c05d84150929) (w 0x9f40ad8485018e 0xa244ec441583ba 0x70c1c8838d0646 0x1f642468b4d0bba)) (q (w 0xe6420a8924892b 0xe6c4fa83b1075a 0x121406780c71292 0x56e0ee827d02b6) (w 0x2fc4199826113ad 0x1f844068a6e84fb 0x1d3c3a283b11546 0x7742c78901082b)))) (q (q (q (w 0x31c1d7827c890b 0x56c0ee87550e8a 0x17dc130897c84fb 0x23dc42789530252) (w 0x33c65889371092 0x1d142c7827d090a 0x9f60ad81dd0ea6 0x212447b895312fd)) (q (w 0x1d4c3a28cb1126e 0x20c4400448583ba 0x1c8434e8a2b124b 0x98c49084c50e3a) (w 0x3b2c09481db108a 0x130c693497d83ba 0x3a74515497f9322 0x26465108a251432))) (q (q (w 0x1d145d2840712fe 0x25fe067879d0ea6 0x24cc427894512f9 0x201c2fd897f126e) (w 0x56c107821b043a 0x166c60280cf04fa 0x202c2028399090a 0x100c40683db07b2)) (q (w 0x76c693427d83ba 0x25444278a4b1d96 0xf641ed827d12b6 0x86c10e87450806) (w 0x774067815b041e 0x1a24378899084fb 0x3bc69386fb10de 0x23f441b883519e2))))))) (q (q (q (q (q (q (w 0x105c131825711f6 0x48c09481db080e 0x22044a28ba51d96 0x23bc47888f31496) (w 0x12142cd859104fa 0x8743ce87530e8a 0x33c0ad820f0436 0x2642077c1dd180a)) (q (w 0x21fc5258ba5080e 0x3bc18082610252 0x1e743a980cf180a 0x3be0ad821d03ba) (w 0x18ca131c6d51109 0x183436a86751e96 0x28844ef8a251432 0x82c3ce830104fb))) (q (q (w 0x12160ad8217043a 0x12fc4068809177d 0x2ddc4fe8c8d0ce2 0x28845028a1904fa) (w 0x87410581dd0f3a 0x1214077815b042e 0x3abc4778d6c81df 0x268c5798a191cae)) (q (w 0x312c2c785a10b26 0x3be450289fd023e 0x1e7c3a787450762 0x3bc2af85630aa2) (w 0x14740178db2823f 0x16142bd87830a32 0x110c7a986210222 0x281451589fd0f2a)))) (q (q (q (w 0x288450789ed1df2 0x15442b1855f023e 0x1e74403879b01de 0x2a3a077c79f0f42) (w 0x1d1406383af1bf2 0x3c4c13741118eaa 0x34ba08fc7550e8a 0xeb44fa89df0fa2)) (q (w 0x27d20adc3990736 0x1e5c28e427d8646 0xcc41998af30176 0x3c1a242c7550e8a) (w 0x19b467246f18f9a 0x19b4312480d8d5e 0x1d443a2880c8c4b 0x20d627489ac901b))) (q (q (w 0x2bb24bec5651345 0x3c824bfc0bb080e 0xcc24c8c6130fb2 0x232e3aa87451196) (w 0x1d1428c897f0a39 0x1e0a4bfc7510eaa 0xec446545858b0a 0x14745808db893af)) (q (w 0x184c52989d98a32 0xc8c3e887830c1a 0x31c59289d4940f 0x3c8c1b44aed8176) (w 0x10cc08784890a92 0x146428e802f0016 0x1834309861514a6 0x10ce19187d10f06))))) (q (q (q (q (w 0x2c9628c802f0a39 0x277a684c3c31ce5 0x107c23b4d278782 0x34e62e1881488ef) (w 0x123a6b0c0cf1769 0x10ac31a457f8afe 0x3636214851a9adb 0x138c0be4db981ca)) (q (w 0x12cc016819882fb 0x15226fcc06d0566 0x16040b64ec7969a 0x35b276dc18f0332) (w 0xe6c4fa4d6d8dc2 0x296c1984f078fae 0x183436a8b3494b7 0x3d2e271897c9e27))) (q (q (w 0x2ffe3a7874517fd 0x3d4e3be850b0c71 0x2aae3e583c51555 0x23c43938d0707f9) (w 0x341e4668a45128a 0x1d545208a691cb5 0xf145664e5b8e9e 0x3de638486549ecf)) (q (w 0x3dee10b82f5023d 0x368a7bfc2fd1d11 0x2bfa7c0c74f0eaa 0x9327c1c7130d3a) (w 0x1ea44214f8583ee 0x3e260b2858c9f0f 0x327205ac0b50721 0xe6419688031316)))) (q (q (q (w 0x49c6518b90865b 0x158c021852d0a52 0x32761e483fe8a5b 0x2e2a651c57b1041) (w 0x1e25c5c7550e8a 0x209441185d90e16 0x3bc5164f8b9052 0x13942d789a281df)) (q (w 0x19dc3068b351a8e 0x1b3c272848e9f1b 0x200c4ef897f0dc6 0x4441cc83ad1202) (w 0x13c4180866d1292 0x3e3e0ee87950fba 0x2d8c52282e91bb9 0x39ec1e483eb0662))) (q (q (w 0x3776512882d08fe 0x3e3450c8af31f1e 0x7743e587550e8a 0xc040ad89489f23) (w 0x82c6a38a250b5e 0x10845bb8b351d3a 0x123a7c9c6770c1a 0xc8c1f28f399e72)) (q (w 0x277c4fa86e30d9e 0xe641d6839b1006 0x4444a489d51202 0x7743e587dd0602) (w 0x3e4c5798ddd0223 0x1e8c3d38a2113da 0x1d543a28a0f03ba 0x37763ca87cb09e2)))))) (q (q (q (q (q (w 0x266c19283271afd 0x1e9430789a913da 0x16bc510848f1a8e 0x25f47c6851f0b6a) (w 0x138c2b287950842 0x19e41c94d7f8f36 0x20b42218f910727 0x2bcc50c8f8f144a)) (q (w 0x3e463e585651afe 0x208c39f830514a1 0x1cc265848f0e0a 0x16d42dc85af0ffa) (w 0x27b44bf869d1f16 0x28843d2866319de 0x23344168a571f22 0x2bcc7c78335144a))) (q (q (w 0x1d145768d7f1432 0x15943ca87cb0eaa 0x1e6c0778ddd09c6 0x1b5c263873895db) (w 0x28942968c8c8daf 0x7742228a0f16a2 0x56a296c9fd0ac6 0x37763ee83af1202)) (q (w 0x19c425f8ca51d11 0x32962b180430602 0x28947c7c82d1a91 0x24042908407194a) (w 0x37745f88b8b0176 0x1d543a2852d09c6 0x1e543e587dd09e2 0x27f42b1804303ba)))) (q (q (q (w 0x12fc19689489f23 0x158c02181dd0602 0x2aac7bd89de865b 0xcb4512882d1cf6) (w 0x19bc5b089d51202 0x158c7c88a1915e6 0x13c43a289fd0086 0x3bc3ca87cb0fba)) (q (w 0xf14697432d95da 0x3dec4ea890113be 0x10c2b186691716 0x1f744fe8a211bba) (w 0x2bb407787cb09e2 0x39ec7c14aab865a 0x24040888a25105a 0x158c3d28b6113da))) (q (q (w 0x288450c8af30086 0x13c43aa874513fa 0xcb455587950fba 0x3682088caed01de) (w 0x2ddc59a820b0d3a 0x1d543a286770c1a 0x2ec60d432d8e9e 0x25f4555c51f0b1e)) (q (w 0x1e8c5078ef90aca 0x1e5c210832d1442 0x13c43a787550e8a 0x108c072851a865b) (w 0x371c2fd800b0aa2 0x13143eb8451077e 0x6740d7892313ea 0x164c4ea8aaf128e))))) (q (q (q (q (w 0x2ffc757858f0b42 0x26d44ef83c90fc2 0xbd417783ff11be 0x25444638a4505fe) (w 0x395c198894911de 0xcb450c8af31b46 0x1d3c3aa87450896 0x266a491c3b103ba)) (q (w 0x2524203869d0416 0x1d141808ca51702 0x25f61d881dd0e9e 0x14fc6d98e791055) (w 0x1e5c290851d085a 0x20aa576c20109c6 0x26ec2e188f7193a 0x2bb42c787e11546))) (q (q (w 0x1d3c3cd87450f06 0x138c3cb83b103ba 0x16dc213852095db 0x306e3e987d5091e) (w 0x19d4384865515da 0x138c4be8a2516a2 0x27543cd852d0c1a 0x158c5f880bb1716)) (q (w 0x10c3a2875503ba 0x1e5c1d8892313fa 0x2c2e98f888a5b 0x26a43c1848f0c22) (w 0x148421684271b66 0xd741b3497d8f2e 0x123c4dd85c31352 0x16c42db87e11546)))) (q (q (q (w 0x1e6c3a2897d0b1e 0x3be460d81dd0e9e 0x1e943d189ed141e 0x1e5c29684471442) (w 0x2754278811906da 0x158c5f880bb1716 0x10c3a2875503ba 0xec4077892313fa)) (q (w 0x8cc1af89ec86bb 0x9ac1e4834101da 0x21fc45483ff024e 0x2bcc3378e5711de) (w 0x10c2b1835d1432 0x7741d8892313fa 0x4641b6874f1456 0x146a088c11101de))) (q (q (w 0x1e9451043418846 0xa2444d8afb13da 0x16ec2d986df091e 0x56c4ea89df13ea) (w 0xe641d783ad0736 0xb040d5884686bb 0x1d543a2811d080a 0x35845d2841711fe)) (q (w 0x10c5ce8a7311e2 0x233c522859b007e 0xd746558c1d17f2 0x7746e080cf0c36) (w 0x28ac3aa87530abe 0x1894512411d980a 0x1ffc401882d0d3a 0xd9e3e587510e8a)))))))))) (q (q (w 0x28921c9c82d0725 0x283c22183931c96 0x1e943d383431442 0x1db458f434393da) (w 0xe641cd836713ea 0xf2423f43938f36 0xbd47bf83fb144a 0x9c471e442383ba)) (q (w 0xdd403282e904ca 0x27d41e4882907f6 0xd9c3b68b1f06c6 0x1d543cd8745078a) (w 0x296c7510e9e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32038231518424479794610180),(29,10330573038178879610885),(44,47189459978138878384724701075998933008),(56,222654191878160),(64,1035930730243580061),(68,572025877991956540),(69,119696643064055728278216736),(70,128451320029296518781566984),(85,10256632927401948676119),(90,619034704184649047666267979927),(96,102762974726248130400165907),(100,12544308434414017421337),(107,25388696716618210033680388),(116,84628054283725385901482004),(117,4381525416581650894388878852030596),(119,17046626329),(122,16624427273292065200537604),(136,14295162905),(137,100065961246871),(139,1004420376862843026),(142,1148543807047507993),(143,4390793496892690169864),(149,8523238035801056239773),(157,1040434329870950557),(173,139103590645821),(190,73752444958323253211013275),(202,102815948365981),(206,96725650673920767422775327),(207,1585317652275126295),(209,345767762934076717123186942083479788470422),(210,46528618580245311527752238998231359496),(220,114852638899398226502713389),(223,609131183648982553635815882898),(236,175925887180817),(237,1261056275853246481),(242,10805805208),(244,13209264942487096320055),(250,1585318751787130912),(264,563005484463366204),(278,15302230181),(280,3383639),(289,30829600855720030204313616),(298,15975411856364337070135),(305,9003096602489419833508),(310,3300891446511098657377077607826040265222856712),(318,12282388538),(342,1396149973036613654),(343,4686036000205145767981),(351,427414924796725098334176883054661710528516),(360,124825649438156246720266278),(369,9445881521099733590183),(376,1657386792192180271),(379,90673421238057828436123665),(386,132503030833310),(389,16107577516),(390,842268249014116476),(391,1058448727910678691),(400,124825391170226766032961571),(406,8449568162988912730172),(407,169328817504276),(411,563009331008929812),(416,8117540287063193190533),(417,732937581612903380235848556567),(422,4612172453919609692192),(428,621516025942167204275607249079),(430,1148557008569294909),(431,855785096552431766),(435,7221169244793591307493965673832484),(446,234973840362461255965449623938842395960839134672732176),(452,1445719256087322644),(454,855787295844155546),(457,484604464769776395123792320621786117414948),(465,169332575789101),(468,224852409729028),(469,1711436585662636061),(494,1720444884563222559),(505,1387172460931506212),(508,9335097462317819207844),(517,32040260867454665727688722),(519,14611532742964030513212),(522,4686036010102764011552),(524,11953940565911115702281),(529,96723474548185629192462361),(537,23204159871774093140157262497945878121142245843110),(538,1130535463905878190),(551,3837386693623442497558),(552,959369536578281629),(566,74357719596934553291792550),(567,119311374540937),(571,70125667467949770584670341),(574,594281345004101854236406579336),(575,1148557009375518910),(578,93095405650613510249308220),(579,33853944816854227697106988),(586,76775460519649679629533228),(589,102762974708232082422341652),(598,9003078578194030895252),(601,8154384221869138354346),(622,12618104421207048380486),(624,14647120165776485146642),(633,107598235323379625314517013),(635,4259926946187698427377743816636622631556595748),(637,12544200349672429617172),(641,108210298332288151586324535),(653,990910679573102740),(657,1711436585663037499),(662,146465976907035163748321978396584561863280835763719560022053879817),(675,999917878962077846),(678,563017029335269405),(688,55531042054169),(700,124826092304153396034289690),(703,70730314827175176548343986),(706,74357940935343790536409266),(716,14020088509750462349341),(725,14020088508100255383581),(726,56826413162679071270404140),(755,1769961385082658820),(782,2535561198393480275393586401869874),(783,8449599696438547783828),(784,9076798002144061595846),(785,19275996696640531701773554442528407620),(794,1062977070777794724),(797,765084727490359038091123458084),(811,1071984270166769830),(813,314473645463003640241206771720),(816,3726521556305816264724),(840,8518914125059426593619907929661485),(842,77380661362296176107815099),(847,107598678099292685909925924),(863,1396172513494917175),(875,77380587593335931865243849),(888,9445872510601205874861),(890,8523364151435908800665),(891,1039908020563924778795517067312),(905,4280131070491999305778),(907,1396170314471628838),(934,108863932801097),(945,130568490055422470280331314),(953,77380661420849021597835454),(980,14647282313506220326966),(1009,1711436585126035516),(1010,15385147566806989766692),(1011,77076917049169904617586839),(1024,1153060608667254972),(1026,93394131665626430660116500),(1030,1603346895869878317),(1034,1720444884026638398),(1035,103367511432038939215175702),(1039,633902378027508749007809142960),(1043,1153061708313116862),(1050,8191345281056015605917),(1051,213862125879372),(1052,216056316706820),(1053,27202085455049552476389380),(1054,218255339962372),(1055,220454363217924),(1056,37726427277001441794079887782655982980371147014148),(1057,217706389553168),(1058,213858098855952),(1059,224853215133712),(1060,3449173),(1061,3481897),(1062,1265603311491743752),(1063,3547417),(1066,3252489),(1067,30830265051088426887094276),(1069,3219725),(1071,3318029),(1072,3350797),(1073,747653619948109896),(1074,215507366297616),(1075,128451984121095870547787811),(1076,220455168622608),(1077,124825206662251983023669283),(1078,59485346408086460724119711791028879376),(1079,128452426897000134244384806),(1080,97318457319579),(1081,3925393955577618296118720583930890728740421655),(1083,3252503),(1085,3350807),(1088,3449113),(1090,9003096605238333579428),(1091,153936527073305),(1092,3219739),(1093,77380144857964065217446061),(1095,3501383072076922298810711849723603158101622802),(1097,3416349),(1099,3514653),(1100,3547421),(1101,1148521271623344298),(1102,126035018123768025208995866),(1103,126035018231867610875183154),(1104,127243944051482240049889330),(1105,14648101936199385776157),(1106,3285287),(1109,3449129),(1110,2531625),(1111,68727463616613),(1112,3547433),(1113,3219755),(1116,3350827),(1117,3416365),(1119,3481901),(1120,3547437),(1121,14462814872769124810806),(1122,14757962777948477636662),(1124,3547445),(1125,4686036010102763782180),(1128,3137857),(1129,2547993),(1131,3449143),(1134,3547447),(1135,3383611),(1136,3416379),(1138,3547451),(1140,38083487868852574695440400),(1141,1139532766214004890),(1147,3547457),(1148,3187015),(1150,3252549),(1152,121504357056540),(1154,3252551),(1156,19608222541185615862841066156418711620),(1158,3449161),(1159,3481929),(1160,3514697),(1162,131403519107230),(1163,33854018603831622046941230),(1164,217710416576588),(1165,175926021677101),(1166,14352134408326867501110),(1167,224307486343244),(1170,9372085532107411783868),(1171,4279914868569270419488),(1172,15053110683127830462518),(1173,3481959),(1175,287230502265566440626716278852),(1176,12581242475301330190396),(1178,4612068861783136567316),(1180,1387155418501120025),(1182,1544786355409322016),(1183,2109625641027444592700024500305942),(1184,3514711),(1186,3481969),(1187,216061149134924),(1188,535961344227442720),(1189,9224214310602019152016),(1194,2892105),(1195,3514721),(1196,3252585),(1199,3416421),(1200,3449189),(1201,72845344643623477803466892),(1204,2393604140929073032062179803185200),(1205,3449191),(1206,547235693063366998711170474132),(1207,4685968447862754435145),(1209,132507057733805),(1210,596752992919840645363476545676),(1213,1396180759832092710),(1215,4949452702198146668750810301374500),(1216,1396180759832092694),(1217,33854018603831619093774352),(1222,990909029164671124),(1223,4320608862524291282464005604655240),(1224,1085496718316232877),(1226,124826092412252981700476978),(1227,1130522268021661844),(1228,522476937315917883),(1229,8707894651364685938852),(1230,11437512780695071825939),(1231,3800484176835083894820),(1232,26642636804),(1233,8449599696438547857609),(1234,72845197015620544632070284),(1235,1148520721598988442),(1236,75566940582470409327886514),(1237,628947292365029000405580931204),(1238,8191345281055680061597),(1240,13023964333070359429180),(1241,2548021),(1246,3137845),(1247,38388006981259838114684976),(1253,1351139265865949226),(1254,170432825581606),(1256,4685981960860659916848),(1259,572025880139497508),(1260,42540427933790804335931922703894331592),(1261,1139541005369638956),(1264,16912842813),(1277,131956697792617),(1280,93696104699460626340290579),(1281,1711437685778710636),(1283,348491185552484631611894406340446743126199),(1284,1333122671084617736),(1285,130307497607341),(1286,1039985090101474589961687121968),(1288,1720444885033214014),(1289,73752924623208766164541603),(1290,4280153588487384653860),(1294,97020650879062136047943750),(1295,9076798001594171441305),(1297,224853215158302),(1300,175925887344665),(1303,56826413405896542972796983),(1304,175929444253741),(1305,470474041341877438548679172246),(1306,12986917703841965408285),(1307,12987016783033096470557),(1308,108203030288100962167349295),(1309,1139539363418030237),(1310,139103926198429),(1311,584365431650461100515561529484),(1312,3416373),(1313,208915598639163),(1314,3449141),(1315,3911115109376611991556),(1316,105015844192401),(1317,3416405),(1318,2793793),(1319,2352987321590326626495392056311856),(1320,9408699769036830245020),(1321,139103926198485),(1322,1387172460931506196),(1323,3481957),(1324,2924853),(1325,287234733948715503538361745444),(1326,4612235505416387657748),(1327,3837193009699924213768),(1328,3383607),(1329,238057085698096),(1330,3383655),(1331,75566940623001157109170323),(1332,3416445),(1333,3121473),(1334,41542634639817366758522530703934128275),(1335,209461126332448),(1336,169333179768852),(1337,3514709),(1338,3121461),(1339,309521886338974379356543475732),(1340,1387172463683010610),(1341,11363716822491222917165),(1342,1387177411485253677),(1343,596747853952022052270171693201),(1344,1387172460931465261),(1345,71333523232275341860118673),(1346,9003002018649833939091),(1347,2793781),(1348,3449175),(1349,3137879),(1350,76473782561670215822180509),(1351,1441214007192297497),(1352,76473634987712128386293938),(1353,3137895),(1354,3383679),(1355,1585318751787196445),(1356,572017629976723501),(1357,609138438938069845619039060134),(1358,14056927951404959334448),(1359,9076770979996407218326),(1360,9408839395470833500310),(1361,309521886338911328963639345184),(1362,2892097),(1363,1445707163607171104),(1364,37783211994021603643359264),(1365,332152314419747398962576184555116555632690),(1366,7748434234164989026331),(1367,3911115109377417396240),(1368,292180447927025247431390576660),(1369,12987070826229162180640),(1370,1004422574141300882),(1371,75566940623006104307515555),(1372,229708871776731140),(1373,100067236470951),(1374,119310501748822),(1375,19275996689211983664765799015047790604),(1376,7859114700806403817619),(1377,69219378967641615043338372),(1378,119310501748820),(1379,18740195094626698633912340),(1380,2629941),(1381,270242368337477652),(1382,9445872513899338105005),(1383,9445872502351714541741),(1384,102762974703728481855021076),(1385,10478313601414578995212),(1386,139105067049173),(1387,9408924972660920434886),(1388,9003002020299303198868),(1389,145688377933840),(1390,508962288934920237),(1391,111527391626411831571283980),(1392,2535603292888877971567018068181004),(1393,2810153),(1394,74355727132375418508853392),(1395,21762361988639290457923588),(1396,175929444253756),(1397,93393799678285097522987044),(1399,8560320698775009566884),(1400,11437373172956055093273),(1401,1867813),(1402,14020088509750529458235),(1403,14020097521898190503981),(1404,8523368657784919367830),(1405,1148547663124029610),(1406,15302557813),(1407,9445881522748867313884),(1408,9445872513900344877253),(1409,9224218816401341014189),(1410,76473561146694288360710308),(1411,9003074085041173471428),(1412,522449995589484564),(1413,75564800543957035869487248),(1414,1736821),(1415,12550824068),(1416,16913170549),(1417,21475344413),(1418,93393799606218706318295060),(1419,107598678058758090038738980),(1420,9445872510601608790204),(1421,16980598988),(1422,49852094148566569341403767552728121356),(1423,77078097640791172657332374),(1424,9224218816401005355167),(1425,1720444884831887422),(1426,9003002018649834406021),(1427,9335025397028340605081),(1428,175925820317725),(1429,140200551866512),(1430,11585104750433446322202),(1431,4612194985114906009630),(1432,64382199778489626327679123),(1433,8523395679382683590806),(1434,8707908163813708046537),(1435,75564800543959785789448349),(1436,619026846056118565188167508112),(1437,1130524467246309524),(1438,1711436584052031539),(1439,9076798002144061079635),(1440,1607848842672619556),(1441,287233524912201897175373201444),(1442,4538367472023697326116),(1443,9039746869864923635853),(1444,1720444882952634419),(1445,94905362591999278646181930),(1446,17047478427),(1447,69827377684565),(1448,1148550411634647238),(1449,11400650854583919018044),(1450,14020097521899197530172),(1451,1657386792527921169),(1452,25993897523213369436422148),(1453,169328817578004),(1454,169332575789092),(1455,14093884491596093382718),(1456,4280040961660980240392),(1457,633902378359572664730294550702),(1458,73752592536779443454714057),(1459,7969714099905612644361),(1460,73752444949314404688797829),(1461,9003096604688644874436),(1462,3121463),(1463,9003002020299303198916),(1464,4612235514763310546989),(1465,9408979020804519690448),(1466,1053968221517553861),(1467,1040457422299799716),(1468,1139531116543770772),(1469,125905692565650),(1470,121506639339669),(1471,1387177408062660644),(1472,37783433390988081269964825),(1473,77380587606848380283166908),(1474,10920936402533539414024),(1475,10920936417926702301220),(1476,14020088509751603519548),(1478,1396172513494884402),(1479,1040457422434017446),(1480,1477242805084012569),(1481,9076838540034976899143),(1482,9335110950025413558412),(1483,33618195315699561233697301178373920229802589585456),(1484,11843206029682604687380),(1485,73753035317191153861034117),(1486,3514649),(1487,119859250946199),(1488,12555680973090837332392359946497614183779656799573017430728837),(1489,72845824258969394251808908),(1490,12544182333624451366937),(1491,2535588436701712380468724194795568),(1492,2393557092557860895820887300947988),(1493,9076626847213795401767),(1494,12544240884268099248148),(1495,7221379649562506678158901750562836),(1496,591805464999282041184293544072),(1497,1531279404348022813),(1498,1261054626585821204),(1499,1333157305902301220),(1500,7969961829224420925593),(1501,9261238420732495978649),(1502,16980598910),(1503,34156213156227836159590432),(1504,12987016785232858259488),(1505,2695489),(1506,69827377815607),(1507,11400484171913575432200),(1508,2535603292889062655211325952065584),(1509,102762974726248130400378900),(1510,102770058275972434868076564),(1511,9003042556542897651821),(1512,1387172460595806228),(1513,169331569123348),(1514,1387177408398204964),(1515,93394131665628081068408852),(1516,3210003717242388611097),(1517,12544348968460132958228),(1518,115154464449364470646194212),(1519,309521885453440587979123294228),(1520,74357129229057803381031049),(1521,9039904513445946638473),(1522,74355948493304303963168918),(1523,12101532535098123534353),(1524,117659959255191),(1525,73752592532275843827310740),(1526,1396180759362191382),(1527,169332575789076),(1528,287228687696074232038819004424),(1529,26598581857001062967459848),(1530,9076622340863509913639),(1531,1333127618887024648),(1533,4353710857561391284256),(1534,2292179711696664094272386117271584),(1535,1711436585863970845),(1536,8375812720143709257879),(1537,73752592523261496807063700),(1538,8389304345),(1539,27808540860944496229498900),(1540,76775866316508947994099862),(1541,623985860653643997702262046868),(1542,9039976579837957054662),(1543,66497856833785376866992273),(1544,606657117069821676722653962388),(1545,14093884498194169839678),(1546,9408942992007232037030),(1547,131403183644834),(1548,9076770979996205047831),(1550,4390739469092807737364),(1551,9003096601389707141321),(1552,13577312604388730675248),(1553,103367511405016791560798230),(1554,1387172460931506221),(1555,9076798002144061317270),(1556,8560284664479895593158),(1557,9076793500193768792262),(1558,6936876271849708409218719309029458),(1559,102762974726248130534875156),(1560,74357129233564152391721113),(1561,35062685916797949851238420),(1562,75566645439072129009426595),(1563,334877896871374332132493052628172214214818),(1564,77380661380308378211451056),(1565,9445872508951737442492),(1566,9445818464105129156753),(1567,56825896815999337094086801),(1568,842271548220088461),(1569,1279091015596326932),(1570,170431215026231),(1571,15302230053),(1572,8523395679932774949014),(1573,14020097521899197399100),(1574,9076838540037124833391),(1575,8781690636508180562086),(1576,169331568877587),(1577,484618585038254266976980523600410250084373),(1578,8892375604548789969060),(1579,75566940623001156505100451),(1580,8892375604547246391365),(1581,131956697071653),(1582,9445818464106203160752),(1583,8707709976289487446053),(1584,9445881518900375281854),(1585,8670825501388973645981),(1586,8670825501939333521581),(1587,8670825501389309190301),(1588,37783433390979285176844308),(1589,841892318282227918028407275540),(1590,628947896864841301969411170454),(1591,9076770979996205891679),(1592,71032730632416633300484259),(1593,1148547113166889158),(1594,9224227824150619988131),(1595,3136153678456662769685),(1596,74356870862036485904154771),(1597,107598678076773038303895588),(1598,8449410519962276364451),(1599,117656268021845),(1600,477431043625099282),(1601,9408965512754617630815),(1602,1788098384641884180),(1603,1148548761762881719),(1604,153384959328272),(1605,8781695141208057897161),(1606,508958440845549593),(1607,3246897199340950069253),(1608,13577312604388730732589),(1609,3763523139640452431888),(1610,767558489956258392607069175812),(1611,139104127500461),(1612,9445872510600199241901),(1613,90674638939347722522959908),(1615,66497856833785376934101125),(1616,4169441591702319382558),(1617,77380661420849021799080155),(1619,33854018585786434057388048),(1620,4259869748676089753491601264028093835280334864),(1621,1387155418501234713),(1622,1445719256087281709),(1623,10404391516031340994578),(1624,102762974726248130400632857),(1625,9335119983066211024940),(1626,61151911480016112704244389577857826862),(1627,169330495414297),(1628,1333127617007878169),(1629,4685950428514630352912),(1630,9445872508950931800237),(1631,16980549732),(1632,881516070392496665598707925012),(1633,3763460089245669244944),(1634,14093884496544566927422),(1635,4739243233082967583489882727107168707923222576),(1636,14020088508101262155836),(1637,4685950428514966118446),(1638,224307486367829),(1639,3911128625123296428036),(1640,56494542842842836025028943149267042308),(1641,881448370657337264749968695332),(1642,175930249977918),(1643,477432693496496149),(1644,628947293287447284831430975670),(1645,73753182904656193365024901),(1646,1720444884228038715),(1647,1720444882482872379),(1648,126456656355490),(1649,1711436585461456956),(1650,107598678076773038304280621),(1651,210015244443707),(1652,8117540287062857719961),(1653,99438428776358243396517924),(1654,33853834064321745101848592),(1655,195720318345317),(1656,217711825641488),(1657,270242368941457428),(1658,1445725306757038142),(1659,9076843046387410583663),(1660,562187348620351752458918858299258488676434),(1661,9445881521099398504607),(1662,572020928310149140),(1663,123322977940653436698058772),(1664,147891428212812),(1665,3345258796717459880927393157022775789674954756),(1666,3837377679278167588889),(1667,51346624265475897394114980924596125744),(1668,1153060607123480733),(1669,1139539913710731452),(1670,14362337399),(1671,9003074084491283243209),(1672,11400484171913575448596),(1673,12544308437712955416596),(1674,14093884496544566927454),(1675,14647174191377277050914),(1676,846786653983331405525146026057),(1677,572003885879918617),(1678,9076838540037124382759),(1679,9076843046387409870887),(1680,6051198665896525602885),(1681,973128469445687188618243383332),(1682,68628616122308218668019060971625799701),(1683,139100906020908),(1684,1860056471199981594),(1685,84025030364083103295791122),(1686,8523427204579471048866),(1687,9335178527112722612397),(1688,175925887459375),(1689,1441184870067068953),(1690,12987016786332369985613),(1691,1139541009463378020),(1692,1720497661725753406),(1693,15053110678730052517934),(1694,175930383753261),(1695,2292187135104995111894308496736260),(1696,179772432990212),(1697,175926021677085),(1698,4685756740191656214532),(1699,139104127590618),(1700,9445872513900143747292),(1701,175930384195643),(1702,175926021685273),(1703,6004321182859828938082193600970786),(1704,4949504701725016120719537022992516),(1705,9003074083389556687011),(1706,1783450743420993561),(1707,11437512784544503578671),(1708,10920940896237092446243),(1709,9408938480160462266546),(1710,9003074084491283210404),(1711,777463219196383572383053897751),(1712,153937332346902),(1713,216056518033412),(1714,207185925837570064),(1715,1071984270166646947),(1716,8892402627246401446051),(1717,175930383761455),(1718,8560320687227452817541),(1719,8117414157133615890459),(1720,3726688208735562776580),(1721,9445881518900375281886),(1722,99136086636479396654424132),(1723,1022575349041176431039519277106),(1724,33854018603831622046941233),(1725,1333126519576715300),(1726,1032478869355459469938767912995),(1727,76473782494104676539637879),(1728,13134604256868827963437),(1729,102762974708232081482350611),(1730,37783433390988081269940249),(1731,56494542842844044950808013286899089424),(1732,66498484131187316948705428),(1733,1062977070777917636),(1734,8117540287063461625989),(1735,102762974726247580644352020),(1736,8523368657784315240595),(1737,31133308239327159508254775),(1738,309521886338996903953092280365),(1739,3501383072076922298810711849723603158101622807),(1740,1715935233729511460),(1741,131403854700706),(1742,175929444237329),(1743,169882935853115),(1746,1720444884832075863),(1747,571992982691782074273155522718),(1748,2892057),(1749,77380661420849021597499567),(1750,1022435876964696212),(1751,70126147119328882098208916),(1752,26295833830209098598187012),(1753,12282388612),(1754,46732600016925),(1755,139652943732927),(1756,8117540287063461699717),(1757,463918595274367001),(1758,4685950428514630565959),(1759,3166831054731319291781066349023288816226664452),(1760,26599504347337031850074117),(1761,170432825581590),(1762,128654404575399),(1763,9224227824150619857043),(1764,1387164213922922501),(1765,72846488485888830138253452),(1766,11843372712352948256828),(1767,3023169),(1768,51509978373941032304083220645420351492),(1769,175926021685279),(1770,175925887426591),(1771,73752334255334215747051668),(1772,9445872508951536042110),(1773,1053963823135424669),(1774,139103589531709),(1775,169331569164343),(1776,10330573013989154013204),(1777,8707908163812835106949),(1778,93394021102272623158116402),(1779,1878047777884618777),(1780,2393611563733015098010212258521108),(1781,13134604255219359170628),(1782,9445872510601273368764),(1783,175926021586969),(1784,25691370920404532655702032),(1785,35062317153073605418131476),(1786,279805582334304714428468559919),(1787,111225344864159682825420845),(1788,507612242114560930430376452229),(1789,4685864841978694541334),(1790,1657386792661884976),(1791,30225949719762041823182852),(1792,4353710854812142403606),(1793,886400735498763035597200875593),(1794,4949492321115697447297210518143141),(1795,93998668479505280939835414),(1796,76473782561670216291934381),(1797,103374594981762692249215001),(1798,73752444949314405024342149),(1799,76473561088140345507201172),(1800,75566940623006105717063858),(1801,4686026979260921790480),(1802,9003002018649968648388),(1803,103367511432038939215175750),(1804,22971287808256118655918084),(1805,4279923881266217426964),(1806,9002984002601856040981),(1807,12987016786332369887264),(1808,1040435979809480854),(1809,1441220604396437549),(1810,38388006981259838114684960),(1811,8375794705194437501081),(1812,14020520860264573075516),(1813,14646958005399547207698),(1814,812122821726039217393512292360),(1815,10256632915856673923093),(1816,115465033918149040544464958),(1817,108205022599515166275854406),(1818,1157556508693053598),(1819,26598655698020553334112264),(1820,1950122414352777252),(1821,38388006990259340922290201),(1823,14020088509751939129404),(1824,7707625169460474244519336627019806),(1825,4685950425765851422736),(1826,40546241092103912486792272546697281556),(1827,229708872246607888),(1828,1333127618887024678),(1830,14020088513050675159100),(1831,114859316620752908554895389),(1832,881506399539432153216383942692),(1833,9445872513899808121045),(1834,6247269378149413246612630575120388),(1835,15385147574504174944281),(1836,1788098385245667353),(1837,1032515745208956463665793392700),(1838,1490995),(1839,2535588436701712380475322606780461),(1840,3911137633424881598480),(1841,2535593389367973532348041669427260),(1842,175925887369233),(1843,21475328017),(1844,96717976684279712333619248),(1845,119697676230361338971242556),(1846,968391031162069145),(1847,1711436585662898236),(1848,309521886412797384448534872119),(1849,9445872493555621519517),(1850,175930383753248),(1851,103367511405016790554009622),(1852,105015575634082),(1853,17181614141),(1854,130568342418412338995052582),(1855,954878033391034500),(1856,124825944730198607066087446),(1857,2029317504987400634372),(1858,216062424334429),(1859,210560637960217),(1860,175925887369241),(1861,14020088509751536091181),(1862,69823436044575708728975513),(1863,9445872513899338367164),(1864,9076883580983483097254),(1865,1085496718316462281),(1866,76473782561672964064379037),(1867,13134604257418583777348),(1868,9335115478367811158212),(1869,9335115478367945400516),(1870,1139543212379906244),(1871,1787984579886465028),(1872,881506399539414137166392426532),(1873,11363716799950563287059),(1874,983043179518085898077542326301),(1875,7969822189595405746312),(1876,25390246441303525124358148),(1877,114859316620752908555092013),(1878,12987079835077885296669),(1879,1711436585059000380),(1880,9445872506202085826686),(1881,8338788606713825362083),(1882,138004414431419),(1883,1261048029985841172),(1884,1139543212782469324),(1885,139104396091610),(1886,66800124799331626069147668),(1887,14020097521899197136925),(1888,309521886338911326762736812061),(1889,126455515504773),(1890,74357461130824696754102422),(1891,76775866316508948799381654),(1892,8117526769666905841817),(1893,153936527040532),(1894,16577388639),(1895,77380661420849022000152751),(1896,1044962120431878255),(1897,1711437685778587693),(1898,131957301846160),(1899,13577871053491706396720),(1900,1720444884832018479),(1901,465521675725584822268471689356),(1902,56825417187140972093513861),(1903,5192928283521619273990668616933576),(1904,14093884498194169970782),(1905,71335183677954748685951124),(1906,66497819940297229112336524),(1907,12986931214639907995665),(1908,1585317652275470353),(1909,999917328065290387),(1910,572019281995948105),(1911,71335183677956398759051412),(1912,2892085),(1913,77380587633871627247984828),(1914,959355791609077906),(1915,1711436585125912636),(1916,14160674900),(1917,391859900852355101),(1918,230901602975776),(1919,40546099078093650375733214431224692868),(1920,1391681011582730300),(1921,1711498158918041660),(1922,10330568524683446263828),(1923,17114816573),(1924,73752924578172770226610324),(1925,25388696716618210033680393),(1926,75566534542408513138040986),(1927,109961968427140),(1928,1950115816477605924),(1929,72846340961489031307796653),(1930,35062685961835046307676196),(1931,1333127619021160484),(1932,126455515537575),(1933,217706389577758),(1934,14611262491248032088094),(1935,16845996219),(1936,75566756115030772616224941),(1937,139652943790271),(1938,66499000599488434212601996),(1939,115463853326536569940066359),(1940,9445881518899098804279),(1941,26642522130),(1942,37782842991577338009075728),(1943,7707630123940825210168592992288784),(1944,1711436584656150588),(1945,16913170457),(1946,25993897577256564964868112),(1947,77380587633871627650687164),(1948,619040749330264962625623703709),(1949,8080529691580627828893),(1950,73753367385609378811625636),(1951,130881604972220631862247444),(1952,1950115816477589512),(1953,66499000599488434414002316),(1954,940872213290279995905092771844),(1955,8449599694786998206597),(1956,76473561133178541206511773),(1957,1031445275377049801),(1958,96725429335540665826934813),(1959,114859316620752907951112212),(1960,1878069770264739860),(1961,73753182891140995564069028),(1962,9445872513900344877244),(1963,454897651251863600),(1964,270242368337453081),(1965,73752444949314405293170845),(1966,125357748265065),(1967,9076640358562769715350),(1968,131956832239721),(1969,15348263093557152038974),(1970,66497856896817626956333100),(1971,9445872513899337982109),(1972,65289890325938369132175508),(1973,72845824258971043720675468),(1974,169337005318164),(1975,1139541012484030637),(1976,76473782561661420064702637),(1977,69822476669749443752566933),(1978,3984960646211910893604),(1979,69219046800125506727731340),(1980,77078097884011944036024486),(1981,535985534288633864),(1982,71334482607099957166186636),(1984,563015381947293756),(1986,100067236438181),(1987,311996859206572494787130408976),(1989,633902378359595188226929123472),(1990,9335092958719534342345),(1991,9408979025752724644060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2486087,get4 s2486087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2486087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf243318bb706bd 0xbd421183fb1442 0xd0c1c9852d13be 0x32c407689d50b1e) (w 0x23c46b081290192 0x2e74539884b14ae 0x233c4668a4511be 0x158419a89fd118e)) (q (w 0x28ac08e8a1915e6 0x157c0ee80cf180a 0x1d4c3aa8745140a 0x444077811906da) (w 0x1c2433c87388193 0x44631d833081df 0x1b446ec8ebd0ff9 0x1d4c3aa87cb0f26))) (q (q (w 0xd0e1918b1e823b 0x123a1c9c7971cb5 0x1e543ff8f550b5e 0x277c154889a8847) (w 0xe9c1dd8b3513ea 0x18345bb86770732 0x16dc6dc42a9865a 0x14b63088782865b)) (q (w 0x3d6a312c4eb0f05 0xe42414c4e30aca 0x2440f3489b8786 0x6ce0c981970366) (w 0x248e11182fd1291 0x18da4becdb30f05 0x26c45e04aed96ea 0x2de24d8c74f0e8a)))) (q (q (q (w 0xc8c1b44b1f880e 0x29643154b8b87ca 0x14742308520976f 0x306e3e989a897f3) (w 0x288264ec5d3091d 0x18e2652ca0f0f46 0x1ae45a94da18d96 0xe6c4fb4da394fa)) (q (w 0xebc1cd89d29b73 0x36e61d88db893a7 0x38f638686130cb9 0x2a725c0dd1de9) (w 0x2c1a72dcdb318f2 0x3af6592842d0fde 0x1f3c3f48b751d35 0x3af46d987830f9a))) (q (q (w 0x3caa75ec4e30c1a 0xccc1988cf1018a 0x23cc4668ae91b3a 0x115a77ac7550e8a) (w 0x33ae2ae840d19d6 0x252a7adcc0f1295 0x19bc5a14f7f83c6 0x37c1174f83881a)) (q (w 0xa2451e815b181e 0xc1c0328a830572 0xc3436c87d11296 0xe6c4ea89df13ea) (w 0x1f741cc83af075a 0x3644124800a845f 0x34f44ef4a83971e 0x3e261e183c513ea))))) (q (q (q (q (w 0x200c0cb87791d8d 0x2ec06989d51f12 0x157425584af09fe 0x281454189fd0862) (w 0x1d4c3cd87451d7a 0x283c086879d1442 0x28b406489cf0f3e 0x66275ec4070f26)) (q (w 0x13fc06989d51f12 0x10c450284ab095e 0x50c55e8567027a 0x29cc4788ebd0aa2) (w 0x82c19888cf148a 0x19d444284070062 0x1d143688e9d0f26 0x3244e787530eaa))) (q (q (w 0x1e7c507879d1442 0x11dc0054ebd945a 0x13a41248731091e 0x19e471386590ca6) (w 0x110c6c88e9315f2 0x36cc7084477821a 0x16bc2da80e3091e 0x1e5470a851f0fd6)) (q (w 0x101c2068a051df2 0x11dc4fe866f0c52 0x283c3a8879b0e8a 0x334e3378cd28fd7) (w 0x2af42b389fd140a 0x233452b87eb1b23 0x3af450c8af30662 0x1d543a28831045e)))) (q (q (q (w 0x288406489cf0ea2 0x28b43cf8a0f0f3a 0x277c56789f49c4f 0x2b3e1cc83ad0736) (w 0x3024025807308f9 0x43422186771506 0x24040b885f888fb 0xddc24283330b1e)) (q (w 0x23d446f8a4112ae 0xf446a588ed11de 0x281c2a489f50b86 0x1e6c3a284f109c6) (w 0x1e74510874f0eaa 0x273c3cf8a0f021a 0x2b3c3c987dd0192 0x333a0b8c9fd097e))) (q (q (w 0x17cc10d820f018a 0x29044ab83310666 0x1bbc57488ef11ea 0x25146fe88091016) (w 0x281477a855d0ddf 0x11f44fe84bf02e2 0x273c3aa879b0e8a 0x283c3ce8a210192)) (q (w 0x28941808a2d0f3e 0x1bbc77a4171959e 0x159c4fe8a05097e 0x2b3c0b88551157a) (w 0x3244e787550e8a 0xc04516879f141e 0x12fc6754171944a 0x302421c844313fa)))))) (q (q (q (q (q (w 0x27d43e8894b00e6 0xe6c50289d513be 0x1d1473d83af075a 0x1e7451087510f36) (w 0x28b43cf8a0f021a 0xda2377c0c9139e 0x37c11983c91b66 0x27540a48e4915d2)) (q (w 0x75c01a884b11e2 0x47c4668a45038e 0x1d1437783311292 0x283c08687550f36) (w 0x28b406489cf0f3e 0x28643368af30602 0x3b42377ca2502e2 0x115c6fe82330872))) (q (q (w 0x22c4488898b1c92 0x18a44b3896512c2 0x1a0c50284bf081a 0x154455e856713fa) (w 0x2864579866d0dde 0x1d14512830102e2 0x288406489cf0ea2 0x28b43cf8a0f0f3a)) (q (w 0xbd469389f482e3 0x27540eb89491cea 0xcc452288f11f12 0x19d43198b830416) (w 0x1b443068e9d0f26 0x1e7451087550e8a 0x123c61487fa8ddf 0xd643b584e91d76)))) (q (q (q (w 0x110c7498af90cf2 0x27d40eb8cfc86b3 0x147c50389010176 0x281477c87951c2a) (w 0x19bc3148407081a 0x1d141ac880993fa 0x1e7451087510f36 0x273c3cf8a0f021a)) (q (w 0x295c6c887dd0192 0x28645798331119a 0x389c0b8822f0dde 0x273c3a887550e8a) (w 0x28b43cf8a0f0192 0x26ac73f873c86b3 0x19441fe800b05d2 0xd9447883c90492))) (q (q (w 0xcc46d98a4506c6 0x19d4319820b0062 0x1b443068e9d0f26 0x28843aa879b0e8a) (w 0x1e7c507810d0f3a 0x3244e7822f145a 0x2bcc5a087ea8ca3 0x11dc63686511432)) (q (w 0x28843aa879b0e8a 0x1e7c507810d0f3a 0x3244e7822f145a 0x12247918eea88ef) (w 0x924218800b1cb6 0x194431986590062 0x183474e87930cea 0x1e74510879b0da2))))) (q (q (q (q (w 0x1946516879f141e 0x194450c8af31f05 0x2af42b389fd140a 0x1d14418822f08ee) (w 0x3244e787510eaa 0xd64516879f141e 0x31b4221880888ef 0x28843a8879b0e8a)) (q (w 0x1e7c507810d0f3a 0x1f7451680c9139e 0xcc44668a571b22 0x8bc3778a1915e6) (w 0x1d141ac847702e2 0x3244e787510eaa 0x5c6516879f141e 0x262466a880b1bf9))) (q (q (w 0xe4a1acc30111de 0x312c2ce8a051df2 0x11f44fe835914d2 0x3244e7879b0e8a) (w 0x1e7c507879d1442 0x28944578a190762 0x29a46254393945a 0x27f450283590b3a)) (q (w 0x28941c98abd0ace 0x283c06489cf0e8a 0xd661d88a2d0f3e 0x1dac2748c1f091d) (w 0xe4e3068e9315f2 0x147423bc0e113a9 0x277a23ec58f0b4a 0x85c44286518daa)))) (q (q (q (w 0x138c23e88cb0416 0x288406489cf0f2e 0x1bbe3cf8a0f0f3a 0x23dc7958d6b1085) (w 0x26ec06281cd03be 0x232c6258c1d082a 0x28142ce855d082b 0x1d141c989fd0dde)) (q (w 0x283c086879d1442 0xec406489cf0f3e 0x20541e889f48727 0x277c48b85c31822) (w 0x3abc2a4847d01c2 0x3be44ea8d6b1da6 0x2a5447889b5140a 0x16742c985a50b42))) (q (q (w 0x275c4638a450b1e 0xe4c50c8af30662 0x1e743aa879b0e8a 0x273c3cf8a0f021a) (w 0xe4e38e83b10192 0x159c502859d0829 0xec41ac83930aa2 0x273c3a281711456)) (q (w 0x28b43cf8a0f0192 0x1d443a28cd282e3 0x19dc5cd8a8286b3 0x1a1c6bc43938c1a) (w 0xff45fa8266882b 0x24cc48784568ddf 0xebc0eb89488f3b 0x20262ae84f88fd7))))))) (q (q (q (q (q (q (w 0x202e3a98745081a 0x5c451687a113d9 0x17bc76b8afe82e3 0x23e447d48af8b1e) (w 0x3542988417087e 0x22bc60e84f910e6 0x209437585c31a6a 0x23c457483c91046)) (q (w 0x8c45398957128a 0x231c46788cd148a 0x1e6c3a283311292 0x1f2c06487530eaa) (w 0xb2c42245318602 0x1147248ae910a2 0x37f2439c84b11e2 0x2a743ef48af8602))) (q (q (w 0x23e60f181509197 0xafa47dc04d00f1 0x13447c42bf839a 0x37c02381509357) (w 0x1d543a28b4293af 0x2a0e2068a078ea2 0x101247cc04711f1 0x71c70f8a9d954a)) (q (w 0x1174294803502a2 0x117625f855708ae 0xcc400e80c51ac5 0x14a63aa87450666) (w 0xc0425f86711a0d 0x2be64d48b74954b 0x138c4d184211555 0x2aae3a787550e8a)))) (q (q (q (w 0xec42ce89311015 0x3e32498c74f0e8a 0x35b42474b438ad6 0x139c005820b13be) (w 0x1e0c1988a8109ca 0x331c1248351119a 0x155c25f8c730cb2 0x2d0c4fe84450ce2)) (q (w 0x273c3aa879b0e8a 0x32943068a0f0192 0x6c68143518f96 0xb3c10b829f11d2) (w 0x1b7c2f7872513be 0x13f4689849b0d3a 0x1d4c3a28e4509fe 0x1a3443544ff8342))) (q (q (w 0x34fc32a8aaf0466 0x1d543cd86eb059e 0x20f478e486b8ea2 0xf0c11589f503d6) (w 0x35744018425078a 0x85c4354b839d36 0x1a7436f872513be 0x16442cd85ef1706)) (q (w 0x6846ce860d0b1e 0x21ae180840515d2 0x82c4ef8c9b0331 0x1a743f786df0fe2) (w 0x13e42038e9b0c6e 0x2ec06a80c510d6 0x367420281c709fe 0x22fc4a288f115d2))))) (q (q (q (q (w 0x233c4668a4514e6 0x18343a98745118e 0x277a27fc9d50602 0xcc4540820b160a) (w 0x37f2435c7550e8a 0x25144fe844519ee 0x3bec43588cd09fe 0xc041a88a050aa6)) (q (w 0x1f2c1ae882d144a 0xcec40387550f36 0xd46652860d141e 0x1114582cb511065) (w 0x28ac65281710552 0x82c62c89de9707 0x21241988a8109f2 0x1f844dd89b51192))) (q (q (w 0x1d142ce85531066 0xec43a9874f0eaa 0x92432c4b9b9456 0x31665cd8a0497eb) (w 0x283c0b883511706 0x1e4c3cb8c5886a3 0x27d21a8ca0f06a2 0xeb41cd89df1eb6)) (q (w 0xf144ef4c598732 0x295c40683671937 0x38462c8331119a 0x1d543a28a051202) (w 0x2bcc50c80c9139e 0x20364ea87cb0fba 0x28f460780df0015 0x4ac632894b1b8e)))) (q (q (q (w 0xe6c4ef89f507ca 0x331e3e58399075a 0x10340e681df10e5 0x47c4668a450826) (w 0x21ce1988a071292 0x1d144068ccf998e 0x19b406489cf0eaa 0xc043f589d51432)) (q (w 0x4ac005480d95e6 0x277c4fa80df01b2 0x334e1d6839b18b2 0x1fb43ca8a0510e6) (w 0x19b43f589d5101a 0x1f2c4168a250602 0x3244e787550e8a 0x3d6a439caf31432))) (q (q (w 0x2522675c7d7077e 0x67442382ff03be 0x38467589f51a62 0x164c4ef8a05123e) (w 0x1adc35c858f0b3a 0x1f7c75787e113aa 0x23c44da8ceb97fe 0xcc44638a4511be)) (q (w 0x2bcc4398a2b0762 0x1d3c3aa87451432 0x22ba439c0c9139e 0x212c4a282691a3a) (w 0x1e6c3a28331119a 0x38f2681c3010eaa 0x139c247800b0492 0x109c6d9878309ca)))))) (q (q (q (q (q (w 0x20aa683c60d085a 0x1c3471e85c306aa 0x34bc2c78a3d125e 0x281477d89d5078a) (w 0x1b7c31c84071a0e 0x340c105821713be 0x20cc3e5835d0f26 0x1e6c3a28557097e)) (q (w 0x183450787530eaa 0x2894652817110e6 0x358e3ea8b74925f 0x24ba683cd070fa6) (w 0x19dc33a89fd088a 0x329443983510cbe 0x19c4681435182e2 0x2d0c51289fd088a))) (q (q (w 0x3244e7835d105a 0x18da497cca50c1a 0x24bc222820b1a0e 0x1e6c3cb8b831686) (w 0x21cc30680c9139e 0x22ba497cca502e2 0x25144fe844519ee 0x3bec51288cd09fe)) (q (w 0xd74416879310d6 0x28145cd85530f96 0x201c3aa879b125e 0x21cc3068a0f0676) (w 0x117227fcca502e2 0x13e405d8933121e 0xf14697858f180e 0x28142b68db513aa)))) (q (q (q (w 0x1b7c31c84071a0e 0x340c105821713be 0xc043e5835d0f26 0x111451288330aae) (w 0x197c33b867513fa 0x1d543cd874509fe 0x283c06489cf0ea6 0x32940b888730c1a)) (q (w 0x1b7c31c435186a2 0x340c540820b13be 0x341c5128aa50ce2 0x2d0c4fe844516a2) (w 0x1d543cd87450f96 0x329430680c9139e 0x2f3a22ec7971cf6 0x12fc6818bc90416))) (q (q (w 0x341c51283010ce2 0xaa44fe844516a2 0x39ec3cb845d1456 0x18343a7879b0e8a) (w 0x2a9429842a9994a 0xcc43e585530f36 0x3ba22ec7450eaa 0x1b4474e844508be)) (q (w 0x3d9c4ef40ef96a2 0x3bc512845d042e 0xd743c98efb13aa 0x18f450787550f96) (w 0x34d2077c61b194a 0x1f5c20b88250b86 0x3c7416789f5115e 0x10141e481a11086))))) (q (q (q (q (w 0xec41808cd51b3a 0x289433a8c54882f 0x101c1d488ff082e 0x82c1078f2b13be) (w 0x255c1988a8109f2 0x23dc4648849128a 0x26ec4da89b71372 0x29743f080d5018a)) (q (w 0x3bc51583b10b3a 0x1d141548a050aa6 0x1d4c3a787550f36 0x186c5078ca50676) (w 0x27546678a0481df 0x19b440687eb0f2a 0x273c3aa87450602 0xaa65798a190192))) (q (q (w 0x294431580e1163d 0x3ac4211869d0db2 0x1f2c40387510e8a 0xba41fe4417891a) (w 0x28141ac89fd16c6 0x291452b88f1082e 0xfac19885db119a 0x8bc67d88210792)) (q (w 0xaa4512870908fe 0x273c3aa879b0e8a 0x2bcc50c8ca50192 0x275220bc7cb01de) (w 0x33aa22ec3af198e 0x237c06489cf0e9e 0x29144da88f1118e 0x1d143aa83b10662)))) (q (q (q (w 0x2bcc20b8a2b09ff 0x5c41a880ef1432 0x2c006804481df 0x371c4578e2104ce) (w 0xb3c1e482cb0786 0x3c744218ae913ea 0x2754425894511e2 0x233452281cd03be)) (q (w 0x1d1419889490fd6 0xd4618080c90eaa 0x281477c842d12f9 0x3142ae8b14882f) (w 0x27f420384170a52 0xea436f8d5d0c72 0x85c10d820f13be 0x1e4c51283510416))) (q (q (w 0x1d143e5835d105a 0x1ea449487530f36 0x18f448e88511186 0x21cc306833b100e) (w 0x1e5c2b3847c8a63 0x14942ce8a051df2 0x277c3cb8262901b 0x14a4540820b140a)) (q (w 0x1f844dd88c90662 0x1d543a28833101a 0xec406489cf0e9e 0x43443985311456) (w 0x18f446180c9139e 0x201c07785250676 0x38c6d9426382e2 0x105c2b387830a3e)))))))) (q (q (q (q (q (q (q (w 0x105e2928a051df2 0x1ce4298c09d0e75 0x19d43688f8b10d7 0xe4a439c7cb0e12) (w 0xd444fe820b0ad2 0x14a44398a25154a 0x1e6c3068793082e 0x214446187a9021a)) (q (w 0x201c292863d123a 0x273c22e87cb0676 0x197c6a743518192 0x1ce417a827304ea) (w 0x123c61e84c913be 0x3aec1ba827115f6 0xf241f285d313ea 0x3e2c46f884b1042))) (q (q (w 0x231c466870908fe 0x2bcc1548331144a 0x1d543cd874506a2 0x18f446288a50e9e) (w 0x1f2c292833b100e 0xaa606489cf08ba 0x147c2e987d316e9 0x1e5c2b38549082e)) (q (w 0x14a405d8a051df2 0x1f844dd88c90666 0x1e6c3a2860d101a 0x273c086874f0eaa) (w 0xcec31e88c30192 0x13fa1a8c8070a4a 0xec41a88a1915e6 0x5c413182a91456)))) (q (q (q (w 0x93c5c5426381de 0x277c4fa80811606 0xebc1d6839b13aa 0x346d942a98732) (w 0x22bc1b48855008a 0x8ec32183c91086 0x23c478b8ae90466 0x7340ef884b128a)) (q (w 0x252408f88cd148a 0x1d543cd87450662 0xd4633383010192 0xe4e7368d7f088d) (w 0x2c1b481ff0d35 0x151c275881d1032 0x10942398bb91b66 0x18cc31c868108c6))) (q (q (w 0xf144018a3d0c1e 0xe4c5028db513aa 0xc043aa87930dbe 0xd4410b89df0416) (w 0x1f2c154882d144a 0x273c0868a210f36 0x28941a88af30192 0x1f2c1548a21105a)) (q (w 0x1e6c06489cf021a 0x27540698500882f 0x2dcc2408a3d080e 0x15a433d84cb009a) (w 0x3244e787530e8a 0x7e4148445d8b1e 0x183c38286390d36 0x27541e28a3d0786))))) (q (q (q (q (w 0x47427c80d3080e 0x1d422e89fd0aba 0x1b447c5858f0ffa 0x29cc1a88a251bb2) (w 0x1e6c3a28331119e 0x43440387530eaa 0x1e4c3e580c9139e 0x127c0ab8dfe823b)) (q (w 0x29cc0bb81730a02 0x3074467855d112e 0x163c0eb80d30666 0xf1457f89f513aa) (w 0x277c36f8acd0782 0x47410b821b041e 0x186c3c98393140a 0x273c3a987550e8a))) (q (q (w 0x4763e58a210192 0x36cc0058ab7091d 0x25fc07180db0b6a 0x159c3ca8eb10a3e) (w 0x273c3cd8a051df2 0x29fa1c9c5250192 0xfea22ec30703c6 0xda442283c9039a)) (q (w 0x114119823b10a2 0x277c17a8f7b04d2 0x52406f8db308ba 0xd44512879b03c6) (w 0x291447888cd1096 0x1ec3a287550662 0x3244e789fd009a 0x36fc1ba89f48c87)))) (q (q (q (w 0x8cc11d86891716 0x1bac4bc86490d82 0xc1c02e873f10be 0x1d3c3aa879b052a) (w 0x5dc03d869d0ea2 0x8ec0d38ada8c93 0x3dec1348ac7008a 0x5cc32489df05ea)) (q (w 0x27540eb859f01a6 0x13423c84390c86 0x104c4fe85690996 0x3e2c03d839306b2) (w 0x299444b884b14ae 0x233c4668a2511be 0x101c34e849d118e 0x281c389833106a2))) (q (q (w 0x47450c8af30cc6 0x201c3aa879b0e8a 0x288406489cf021a 0xaa420b87cb0fba) (w 0x273c086879b0f96 0x20343f0411d8192 0x13fc5228a19136a 0x1d3c3aa87450662)) (q (w 0xaa61d880c9139e 0x159c7368aab088d 0xbfc78e43518f2e 0x1d54698819d10ca) (w 0x2c0c12743938e9e 0x1f5c0408b8b077e 0x2754795839313ea 0x28142a68529018a)))))) (q (q (q (q (q (w 0x23dc464833306a2 0x1f844d789bb11be 0x2bcc10b880d13be 0x1d543cd87450552) (w 0x3244e7810d0e9e 0x98c08e8a2b0762 0x3862077c17101de 0x2a08ec49f0036)) (q (w 0x3c52131c0df01b2 0x1d1410e83010cda 0x1d1472642a98eaa 0x73420143518e9e) (w 0x9a468f88ae8727 0xc04338884b128a 0x1041c98c92882f 0x2fdc22b833f0472))) (q (q (w 0x23dc45889111c92 0xd642ae896712ca 0x8741808671081a 0xcfc1544359897e) (w 0xf043fe42a99eae 0xf4c3588f2c8727 0xff43ef87e11c7e 0x7340ef88f1136a)) (q (w 0x1d141988949148a 0x2dd227fc74f0eaa 0xcfc7c346438b62 0x9a46fe83fd1af6) (w 0x734425894511e2 0x25244668a450082 0x1d543a28331023e 0xa2457d411f8602)))) (q (q (q (w 0x1b0605280d68c93 0x37543ef8b2f0fc1 0x13fc52288f1136a 0x1d3c3aa87450662) (w 0x1ea60f1807889ff 0x1d543a28b150665 0xbcc1fe48518ea6 0x38f451e485f87a6)) (q (w 0x295c72483670466 0x28840b8879b1096 0xc0407789ed0f4a 0x22a44af836690e7) (w 0xcfc1c6826902f6 0x71c03c84030502 0x2c02581511d4e 0x2ec4d58b2b1b8e))) (q (q (w 0x21cc47988cd17a6 0x273c2b4836b02e2 0x1e9c50784430192 0x3bc4f687a51442) (w 0xcfe180866d032a 0xe3c32e82811575 0x1dac2a2881d1032 0x289419f87690eda)) (q (w 0xd744168a1915e6 0x28ac4ea89df13ea 0xec41d783ad0736 0x5c43cd83991e0e) (w 0x110c06489cf0ad2 0x1e9451087a7141e 0x357219fc0ef13da 0x8040fb8d5b1a8e))))) (q (q (q (q (w 0x18346968793171e 0xd9c1548a1886cf 0x5c44168a250602 0x1e9c50787a51442) (w 0xaa619f80ef13da 0x281240ec4431609 0x1df43f0835108fa 0x19e456b89b50ed2)) (q (w 0x3e046ef8a25148a 0xaa4515881d1432 0x1d142b48443067e 0x3244e781710e9e) (w 0x1e9c50787a51442 0xdd2154c0ef13da 0x192413889f50796 0x29042428a5315f6))) (q (q (w 0x101447688ef11be 0x138c59389d503ae 0x273c0b8874f0eaa 0x283c3d28a210192) (w 0xcfe07789ed0f4e 0x240c27c84410f39 0x31469788390b1e 0x15744ea8851078a)) (q (w 0x1d4c3aa87451b6a 0x3bc4f687a70f4a 0x11060b8835d0f96 0x11045028567067d) (w 0x277c36f8639080e 0x82c10d820f042e 0x18343c9835d023e 0x3244e78171100e)))) (q (q (q (w 0x1e9c50787a51442 0x19c418080ef13da 0x159c593411f897e 0x1fac502833f93aa) (w 0x47c50c8af306b2 0x5c44168a250602 0x283c3d280c9139e 0x27f407789ed0f4e)) (q (w 0x121641984418552 0x101c3cb88091409 0x82c36a8c55110a 0x212454083f313be) (w 0x1f844dd89b51192 0x1d142428675101a 0x273c3a9874f0eaa 0x283c3d28a210192))) (q (q (w 0x27f407789ed0f4e 0x110451583b10552 0x1e7667489d4890b 0x1f845ff85670b1e) (w 0x101c20689b5140a 0x19bc6ef8a07148a 0xec42428a1915e6 0xaa44fe84411456)) (q (w 0x3244e7874f0e8a 0x3bc4f687a7141e 0x11063248a3c8553 0x12fc206855d0c45) (w 0x10e422189fd0cd6 0x123c2e984e90a8a 0x1d1434e86e30d9e 0x36fa242c7510f36))))))) (q (q (q (q (q (q (w 0x14041ff849f0036 0x225c53988f102ee 0xbcc19988cf148a 0x36d4069859f0606) (w 0x1d4c3aa874503ae 0x18ac42f811c8607 0x22fc52b88f1053e 0x77c0eb88cd148a)) (q (w 0x248c17e8331039a 0x1d543a282230d5e 0x368c4ef411d8ea2 0x110622088008c47) (w 0x110436c84851449 0x27d4502835d1432 0x39ec51589d513be 0xec41d783ad0736))) (q (q (w 0x1e9451081710732 0x3bc4f687a7141e 0x47c4fe435d8552 0x1e94510817106ce) (w 0x3bc4f687a7141e 0xa0c0e183ee823f 0x2bec32488231042 0xd9e3e5870d0d9e)) (q (w 0x110c5808c9d0c41 0x138c52989d90a32 0x28f44ea44418f96 0x12141818aff0a33) (w 0x277c1b38441140a 0x1e6c08f8a19023a 0x283c3d28a2102e2 0xaa407789ed0f4e)))) (q (q (q (w 0x274267444186ba 0x322c39c873b1602 0x188630686751d3a 0xb7410283810521) (w 0x184c57d83670f06 0x1ff457f84e314a6 0x317424742058f96 0x33ec3848367060a)) (q (w 0x30a4247466b8f96 0x27f42218e930cf2 0xcc44678a731016 0x281433589df0446) (w 0x163c3108a19040a 0x20842e98ebb15fe 0x1104512870908fe 0x28843aa879b0e8a))) (q (q (w 0x27b43d38a0f0f4a 0x1f2c1ae82a901de 0x28f4400420582e2 0xd9c24289d5078a) (w 0x1e6c08e89df0606 0x283c3d28a2102e2 0xaa407789ed0f4e 0x28143c98a1906ba)) (q (w 0x2a0a08ec2050f2a 0x197c33c89fd15e6 0x3bc4f687a51442 0x27403c43039432) (w 0x195439c873b05c6 0x20842e98ebb0606 0x474512870919f6 0x1da43c98795140a))))) (q (q (q (q (w 0x5c43cd87cb040a 0x1e9c50787a51442 0xd7415480ef13da 0x4760f68344813b) (w 0x282c2e98f2919a9 0x23dc15481710f36 0x283c40687e11376 0x1d3c06489cf0f4e)) (q (w 0x3bc4f6835d0e8a 0x277a102c09d1456 0x1a1c38042e3842e 0x12fc18088af1792) (w 0x18cc6ae865f13fa 0x211c4c282e3040a 0x25146ce885f1baa 0x1f844dd89b711ee))) (q (q (w 0x1d3c3a2860d101a 0x3244e78171100e 0x1e9c50787a51442 0x3bc4f684ff0416) (w 0x2bcc1ae809d1456 0x28ac07789ed09fe 0x2192102c35d013a 0x217c6ea83458a52)) (q (w 0x26ec47b88c91b3a 0x20343cb87e1140a 0x3244e7874f0e8a 0x3bc4f687a7141e) (w 0x8141ae809d1456 0x3bc4f684ff15e6 0x81604e8a2b06ba 0xd9e3ea85d31041)))) (q (q (q (w 0x1b4c220c6c5091d 0xfcc1058885090b 0x20343f089bb1192 0x3244e7874f0e8a) (w 0x1e94510870906ce 0x27b43d38a0f0552 0x14a63cd817101de 0x29f4310c97313bd)) (q (w 0x1a743ef89bb1192 0xd9c3a787550e8a 0xaa43d28a210e12 0x3bc4f687a7141e) (w 0x11f23a8c79b02e2 0x1f841a88a051df2 0x377a3a9c74f0e8a 0x28643a989bb1192))) (q (q (w 0x1e9c06489cf0a52 0x289404e8a2b06ba 0x1d4e07789ed040a 0xff425b82e91871) (w 0x157447b89570be6 0x28144fe89bb1372 0x20343cb8c8b0fc2 0x1da43a787450cea)) (q (w 0x20842e188230792 0x1fae3cd87090ece 0x1a946ea8f2d0fc1 0x18ec47889b50d6e) (w 0xbbc32f8a4505fe 0x1cec5798ddf1eae 0xaa43a78745060a 0x27b43d28a210e12)))))) (q (q (q (q (q (w 0x28643a8817101de 0xf243f58a190c46 0x1d4c3b38cfb1046 0x28ac1028a250e12) (w 0x1e6c3a2835d013a 0x273c0b8874f0eaa 0x283c3d28a210192 0xaa407789ed0f4e)) (q (w 0xec45678a2a813b 0x232442f8344840b 0x26ec0e681df11ee 0x28ac2ce83511362) (w 0x15441548205023e 0x15a44fe8567140a 0x27b43d38a0f013a 0x47e06489cf01de))) (q (q (w 0x1e9408f83591431 0x15a44fe8567140a 0x27b43d38a0f013a 0x47e06489cf01de) (w 0x14a476f87cb1455 0x5c430682050cea 0x15a415487a51442 0x27b43d38a0f013a)) (q (w 0x289406489cf01de 0x88c71c4345823e 0xe6440589df126e 0x2bfc3fe858f0cd6) (w 0x24c451587cb1d76 0x1c241b383451432 0x1e6c3a2811f144a 0x1e9451081710eaa)))) (q (q (q (w 0x27f42b38a050552 0x1e9c507809d0ad2 0x3244e780ef13da 0x3ca4080811c823f) (w 0x21942e188791072 0x217c6ea85f310d2 0x255c25f84ff1b3a 0x3540628a6111ee)) (q (w 0x26bc4dd89b9144a 0x16741a887eb183a 0x1e6c3c982051456 0x1e9451081710eaa) (w 0x159c50285510552 0x283c04e856913fa 0x273c07789ed0f4e 0xd6208ec11f0192))) (q (q (w 0x277a1a2c7a70f4a 0xe641d688010cd6 0x3b7c1b383031d76 0x1e641a28a250e12) (w 0x1da43b3811d1432 0x15a450289fd023e 0x283c154809d0ace 0x27b43d287a71442)) (q (w 0x1e6c0b880ef139e 0x1340a8409d8192 0xbc01686388193 0x2c6a38047028e) (w 0xbe3c984e909d6 0x3be21682291335 0x371a08ec13b13e9 0x9241b0411f8fae))))) (q (q (q (q (w 0x20aa0b8cdb30016 0x1f7a154c7d50ba6 0x1f4c3b9430397ba 0xd462168b68868b) (w 0xd421acc3270c49 0x78c0a443518f2e 0xd9e06f804706bb 0x13fe34e83010e51)) (q (w 0x2e2294c0d31be5 0x3434516462382c6 0x94018847a8c4b 0x19ae30a8bf48c77) (w 0x2e2394c7cd1c21 0xc9c275810f1d8e 0x1d3e6af8d968e8b 0xebc1cd811d13a9))) (q (q (w 0x1a3c0ef837c823b 0xdf61ff8577014a 0x204c66086291ad6 0x23c41bb819d1696) (w 0x237c54a8a7314ae 0x231c46788cd148a 0x4ec4fa831516ba 0x2d1414a81eb02de)) (q (w 0xffa347c40d0cde 0x27540eb8bb3149a 0x89c50c811d0d1e 0x2a444fa47518416) (w 0x290432e8b5d0a7a 0xff454c88ef0dd6 0x1d444ef83ad05ea 0x18541248e210792)))) (q (q (q (w 0x1d4e10587b30aa2 0x3c844648b5d13e9 0x1ff427c8831126e 0x184c39486cf09aa) (w 0x1d562c78a3d0f9a 0x664607814315c9 0x1d563d985510eaa 0x23243b9c3af065d)) (q (w 0x27545d980d3126e 0x8a450c840d0eaa 0x37b23ccc0290416 0x6642c08a3d1a8e) (w 0x78c572479b831e 0x1e6c3f5c1430f4b 0x34c565479b821a 0x1e6c404c9d503ae))) (q (q (w 0xeb417a8e9d1062 0xa43cc89df045a 0x82c3a9800b0062 0x2c34502810d0f66) (w 0x28b42b489fd0ace 0x1a7456f84fe8ea7 0x1e6c029802b0c72 0x289441884bf0ce2)) (q (w 0x13fe17a856913fa 0x183427f86d11109 0x3c4449b44ff8f66 0x14f432e84f90466) (w 0x184c394870309aa 0x14f62a8858f147a 0x13a43cccebb1005 0x1a7455f480b8ef2))))))))) (q (q (q (q (q (q (q (w 0x1f3c3c188030bfe 0x2076029806b091e 0x1ca440e87eb0331 0x2b74512853d1016) (w 0x13fc50c866f081a 0x159c502810d0f66 0x202417a856913fa 0x28141d682f5042e)) (q (w 0x10343aa44ff8ace 0x20c229eca1915e6 0x1b7c3cd8755910a 0x4343d980690a7a) (w 0x277c2b489fd140a 0x14f62b38b0d09fe 0x2ecc3cdca87065d 0x20260698a1915e6))) (q (q (w 0x1d5636f87551599 0x33f44fa87d11012 0x27541d781d701a6 0x281427f89df0a7a) (w 0x15a44fe8567161a 0x35ec65d44ff945a 0x128c3438b4917ce 0x272c19884390cbe)) (q (w 0x243432e8d67052e 0x2a5445d8a411156 0x23b447788f10dd6 0xbd410b83fd1532) (w 0x92430a87b3075a 0x207651e81928a7b 0x275446f88ed1a85 0xc540dd881d06ea)))) (q (q (q (w 0xa1c4fa83f10f8a 0x14f44ef811d050a 0x9c416e83c90286 0x9241048e2106ca) (w 0x1d4c27f800b0c2a 0x2c3408687b30aa2 0x28b42b489fd0ace 0xf747958f1a89ff)) (q (w 0x27041988d6b07fe 0x237c4708a4511da 0xe6c1e8837711c6 0x202229ec7c5062a) (w 0x27543068753875e 0x27d43e881630f06 0x13ac05c81530a7a 0x4343d984ff0142))) (q (q (w 0x159c5868a05145a 0xda227fc56913fa 0x14f63d9824b07c2 0x66401985bb085d) (w 0x2ce2217c04700c2 0x2b2469e48518a7a 0x78c217487396ba 0x9c417482b2885f)) (q (w 0x23c40348b4b07fa 0x231c52289df11be 0xe6c1e88b5d10e6 0x21444fa8315114b) (w 0xe1c40e48c3885e 0x9241048e21061e 0x2314311800a918b 0x2a462c85103c6))))) (q (q (q (q (w 0x237c3478377155a 0x2d7443988c713be 0x1f1418a839b07a2 0x281446188c513ea) (w 0x2832347ca1913fa 0x1bac22b89c5121a 0x10e418084bf082e 0x289434183c90d36)) (q (w 0x3c8463282890a9e 0x30443fa8a3d092a 0x28b408687b30676 0x19bc3b587670ed2) (w 0xa544fe87931432 0x34941be8628882f 0x20444098d7b1982 0x23c40ce8b4b06ee))) (q (q (w 0x2a54539884b14ae 0x233c4668a4511be 0xe6c1e88b5d118e 0x105c4fa87c5062a) (w 0x5bc347822d052a 0x1da45168b0d021a 0x19bc579876b0ece 0x27f43c98a19081a)) (q (w 0x1d4c4ea437d940a 0x154427f879306fa 0x15a44fe8567140a 0x85c3aa89de86fb) (w 0x105e51688a515e6 0xffc0a981c7031d 0x291446f88f106ee 0x82c0148331118e)))) (q (q (q (w 0xf441cd87c5082e 0x34c67e4417945a 0x27d420b89d503ae 0x1db43bd8db30646) (w 0x2c34502837d0622 0x13e21beca2d0ace 0x135402380611a42 0x12563d9878310a2)) (q (w 0x18e40a084b10331 0x506035842b0066 0xafa24acf1f0929 0x2d745f783fd018a) (w 0x237c18a83d11cea 0x26ec46488f7135e 0x1ee41d8859d0fc2 0x15440a0849489ff))) (q (q (w 0x33c471141418c1a 0xcc44ef89a105ea 0x27d40a0820b0452 0x232447b800d09fe) (w 0x1f844da88491376 0x5063dc83b10b3a 0x82471083871815 0x13ac00581e30492)) (q (w 0x4343d9878310a2 0x33c42e78c12892b 0x35441c883d10ca 0xcc419780a7062e) (w 0x26ec46489af152a 0x1ee41d8859d0fc2 0x2c3bc86228d1f 0x18340868141092a)))))) (q (q (q (q (q (w 0x255c77482111432 0x1ee41d887e11372 0x28ac2ce856913fa 0x5062a88567140a) (w 0x16f4023842b0065 0x63c0b181670016 0x2d1c608885103c6 0x43409d81410ece)) (q (w 0x28ac1d882111432 0x15a44fe8567140a 0x15340698bca8283 0xc8c0a089d4892b) (w 0x277c27f89f5092a 0x1a3c10582170436 0x21244ab8d6b1dd2 0x26ec4da89b911ee))) (q (q (w 0x16741d887b90fc2 0x28142a8837d1456 0x15a44fe8567161a 0xefc4fa4141945a) (w 0x85c10d89df09fe 0x255c6b58ee90d1e 0x1f844dd89b911ee 0xdf61cc859d0f72)) (q (w 0x27d424ac21710e5 0x28ac1e283c313be 0x2f7a1bec37d0ea7 0x34c3dc854d0ec2) (w 0x1fd617a8cf28eab 0x1d5451583c113be 0x34c2cf8cfd13ea 0xe641be89d503ae)))) (q (q (q (w 0x36cc762800a86fb 0x21ce3d980d901be 0x1e0c1f1802f00f1 0x1e4c3e883630492) (w 0x28ac191853d1ebe 0x33f43aa860d13ea 0xebc0eb859f1012 0x4e409e887313aa)) (q (w 0x27f41be81410176 0x15a45168a05161a 0x1ecc2a8810d0ace 0x4e601e89a0805f) (w 0x304c3778a8119e2 0x2a5447b88c91162 0x2a8c4d789bb03be 0x1e2c3dc83b10fc2))) (q (q (w 0x3624290414185ea 0x1f643ed848f0b6e 0x1e2c08848a58ef2 0x2dc435c875f0223) (w 0x41459848c38762 0x4dc71048c58646 0xbd454c83c906c2 0x4ec32e89df0dd6)) (q (w 0xc8c3d986150492 0x1e0c309848e91ff 0x66428285b70b62 0x22944288061121f) (w 0x247619187b30fd6 0xcc34e805315c1 0x248e306842d1336 0x230e10b866f1185))))) (q (q (q (q (w 0x1e0c01485050331 0x230c50c860d1246 0x1e2c1d882f5042e 0x277c034890e8a0b) (w 0x4cc09a88a50a0a 0x4d619187b3123a 0x286460888c313bd 0x2c09a87970a1e)) (q (w 0x4d63dc88c511fe 0x164c282c5a1090d 0x290c501821d0d12 0x2ba469e833106ea) (w 0x23dc46488e514d2 0xf4467389c91382 0x111409a89f5062a 0x2245628a0513fa))) (q (q (w 0x283c1d887b90f16 0xc5c06a8d44826b 0x2a0419783fd014e 0x85c17a88c711da) (w 0xd543be8c4c814f 0x33c46e38a6d102a 0x10fc47f89050016 0x8c454a852f0872)) (q (w 0x1ec0268147014e 0x18f42a887eb10a2 0xc8c22584d70f66 0x5c453189428a1f) (w 0x3b40828137102e 0x1ecc2a882f50a1e 0x1940b1818e82e3 0x6544a5800b03c6)))) (q (q (q (w 0x277c1d681708a1f 0x104452741718a1e 0x1e4c4a38cf11432 0x10fc3948903120a) (w 0x14bc34284ef1a52 0x163c51e85b302a6 0x29c0cc818f0462 0x1fac428807b00c2)) (q (w 0x172c3d9863d0aa2 0xc8c5078a0509ae 0x1409a8a2b0fa2 0x399405348a585ea) (w 0x250c118890591ee 0xbd445280ed102e 0x281450785cb0aa2 0xff43758cf4914b))) (q (q (w 0x319414483c90d36 0x28f418086130d9e 0x252c22e8c0f144a 0x5c422588a513be) (w 0x281409a8a2b0fa2 0x14ba452ca0f0b96 0x22ac5448bf710ae 0x1ec1e4866d0dee)) (q (w 0x2b3c4a58c651432 0x20c44ef8a3d0602 0x8bc1d68cd3144a 0x1f440b8800d114a) (w 0x172c31e85510232 0x135c51681351456 0x15b42258a0f140a 0x1bde0628df082e3))))))) (q (q (q (q (q (q (w 0xcc40ce81f103be 0x227c6b58e7517de 0x270447b88c911ca 0xc541cd8ce71392) (w 0x135c0b889f50f8a 0xbc5078a05161a 0x13944d64171945a 0x200c2ef8ebb03e3)) (q (w 0x39cc3e88831166e 0x215e2dc87950646 0x39d41bb81c71add 0x339c4e488f711ca) (w 0x1f1418a839b07a2 0x5c42dc885713ea 0xbc50781351456 0x4bc4394135945a))) (q (q (w 0x14a2097c135027a 0x4d65028b0d09ae 0x1ee42d2878b1545 0x26842608cf082e3) (w 0x255c54085fb1692 0x23d40688a951482 0x101456588ed11de 0x75c1d782f5042e)) (q (w 0x31945298f648a53 0xffc20283c90602 0x21ce4ef8a2b09e2 0x255c2fb8e1f0b59) (w 0x16b6278887311ea 0x387c67c86751449 0x23d450c89570c1a 0x1d1c3a5878f11da)))) (q (q (q (w 0x172c17a8529080a 0x339a452c1d7075e 0x24766a1890f91a2 0x16b4491c9f507a2) (w 0x15ac4fe8171114a 0x27541d781d7026a 0x172c3d98551025e 0x4be516802f141e)) (q (w 0x281458680890ea5 0x1acc37f47538732 0x26d47708a031d16 0x2dfc4638a45152a) (w 0x211c42189851342 0x388c20283db03be 0x85c17a878b1ad6 0x24a67458f448dff))) (q (q (w 0x23bc5208a691502 0x1ee43c5800d0dfe 0x23fc51589df0016 0x18f41e183bf118a) (w 0x223a47fc0e10732 0x280c05285930b42 0x28ac3c58a711486 0x29a47c4819d06ee)) (q (w 0x270447b88c911ca 0xc541e88ce71392 0x111447f89f50f8a 0x172c0b787530ad6) (w 0x248a47fc399141e 0x27f445289df0782 0x4d40b8856b1456 0xe6447f89d503ae))))) (q (q (q (q (w 0x28b450785cb025e 0xbe01787b30aa2 0x71c5348e290331 0x1ee450883ff1382) (w 0x13bc394848e825f 0x63c2d985bb02c6 0x98c03281e3181e 0xc8c3d981951296)) (q (w 0x4cc3d248ff8fa2 0x31406a82be8267 0xafe1fe8bef16ba 0x23dc46488e51cea) (w 0x2d723d2cce71392 0x24be6a589239592 0x22120b8c1d702e1 0x3a7436884310062))) (q (q (w 0x24ce0e685f69263 0x2b324a4c8310ff9 0x25ce74e89659062 0x257c5258c531759) (w 0x181466b4979881a 0x18a44bc8cc10c06 0x16ec035819892f3 0x1f3c3e6848f12fb)) (q (w 0x292c10e897892ff 0xcba4bcc40d12be 0x1b6441849b181aa 0x281e3ff8803138b) (w 0x25cc498c4ab1261 0x33c4177840292e7 0x25cc6974a0d9086 0x293617f8d6492e7)))) (q (q (q (w 0x385a451c8a30661 0xf6c6e94a4f8b96 0xf6c055899494a3 0x1f046d28b230d16) (w 0x16444a340ab952a 0x34ba345c5f703ea 0x3cac4514a638782 0x7240e9884294db)) (q (w 0x2a0e17f8cf094ff 0x3b9a543c0a31e55 0x28c06b41d583aa 0x167c0698c2e9523) (w 0x2aae17a8404954b 0x2ab60eb83b71d81 0x18c434d872f1061 0x20c255bc6cb0ffa))) (q (q (w 0x1b3c15c87fd060a 0x123c3be8ab7045a 0x59c1c385bb0a9e 0xc40c78199169a) (w 0x2afe1e187d10052 0xda41c782db049d 0x1a6c3978680958f 0x1df436586330ffa)) (q (w 0xe1c215854f091e 0x63c0198b4d02ce 0x111c03c842f00c2 0xff2217c3c30fa2) (w 0x63a56bc3ad05ea 0x93a56dcedb0376 0x2b6c76d836900ee 0x2b762d9819295b7)))))) (q (q (q (q (q (w 0x274e0eb89d307fd 0x16ec51e8431156d 0x2ade1e187d1000e 0x342c033c067091d) (w 0x1e0c2748ab70332 0x1f4411681fd03f2 0x19c0cc41fd8786 0x207451e816700cf)) (q (w 0xf8403c81fd061e 0x1f4459b87b506aa 0x7fc1c741fd8786 0x1b7c6a9430f86d2) (w 0x20c4399869a956f 0x200c3fe82b5147a 0x1cce3c184e9192e 0x153c3b58abf085d))) (q (q (w 0x1e4030818f169a 0x1ed459b8ac707c2 0x18ca030c97f088e 0x1e2217c6d10cf6) (w 0x33b24bfc163187e 0x100c0fa85fb05fe 0xd7c16d838e957f 0x3a54418435f87c2)) (q (w 0xa3c51e848f0ffe 0xc3c1c781670eca 0x2b7e1e187d11136 0x281a4e2c9c50ffd) (w 0x272a582c7650ede 0xc3c56349cb875a 0x2c7e56f8ac6861f 0x200c3ff86d11061)))) (q (q (q (w 0x7840c74b2f8f26 0x304c1fb85f69663 0x137c7158cf09673 0x28f4144869a9687) (w 0x1ff44008b478ed2 0x1c6450c89d10d3a 0x20c45818301159e 0xe6411789df144a)) (q (w 0xe6c4fa87d1075a 0x2b3e017822f9442 0x4f40a280610a1d 0x204581824f06ca) (w 0x1fac3e885690ace 0x1863da810d0646 0x4f63e88323163d 0x51641c85cf10c9))) (q (q (w 0xc5c18c8b4901aa 0x2a545208a81065e 0x23b447786fd00f6 0xf8456b8a9900f2) (w 0xbd410b813d0792 0x1f4459b806113be 0x288408687b50646 0x1862b38b0d140a)) (q (w 0x2d2c1748d3718bd 0x25e41fe8ae90662 0x270447b88c911ca 0x2a6618a83d11392) (w 0x2b6c58fc0690015 0x1de461a4adb8f02 0x28f460380bb15b6 0x13543f5880b0b1e))))) (q (q (q (q (w 0x3bac3be87810ed6 0x1bac2e186d90a9e 0x33744088813144a 0x111c08687b51532) (w 0x28141be8a210cd2 0x15442b489fd0ace 0x27d418a83d10f8a 0x1fac24a89de8fd7)) (q (w 0x2c341be806113ea 0x159c2b489fd140a 0x186567802f0aa2 0xd843f5c2db1e31) (w 0x2a02405c323071e 0x23bc54a8a411692 0x2b6e278856c9533 0x1a744928b470ff9))) (q (q (w 0xc045668a1913a2 0x117451288310e32 0x1f44510894b1606 0xff454c88ec88bb) (w 0x4dc405471985ea 0x247a4e8c7d1027a 0xea42c786f9113a 0xc5c18c81991b4a)) (q (w 0x2a0402984a30eb6 0x22ec52082971396 0xea610b82f50b96 0x2ac7178ccd180d) (w 0x33c442388771342 0x101440b81df014e 0xbd426b88ef1276 0x172c38c83d907b6)))) (q (q (w 0x2a5448240ab8f22 0x227617a87911392 0x2ec1d4817b1005 0x272c19780170d3a) (w 0xbd445d8a41052e 0x2a482c153042e 0x205c00680ed15be 0x2274482893b0156)) (q (w 0xe3c13889d10eca 0x1c641e48dc71136 0xc8c3e8845d13be 0x2b3c2a8833b0232) (w 0x172c0178a210f22 0x4e8cabd09ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32038231518424479794610180),(23,9371986440267668594806),(29,10330573038178879610885),(44,47189459978138878384724701075998933008),(48,5152358502579561328392082358788214),(51,579422437349263954096176660625),(56,222654191878160),(64,1035930730243580061),(68,572025877991956540),(69,119696643064055728278216736),(70,128451320029296518781566984),(78,119),(83,124524045415765817266905104),(85,566250962444416925717621825014084801855492),(90,619034704184649047666267979927),(96,102762974726248130400165907),(100,65289410679057909309145233),(107,25388696716618210033680388),(116,84628054283725385901482004),(117,4381525416581650894388878852030596),(119,8707894651364685750405),(122,16624427273292065200537604),(136,37782916828106973583392804),(137,100065961246871),(139,1004420376862843026),(142,127005204176957),(143,9408695264887715373203),(149,8523238035801056239773),(151,435592669701406959098163188620142766964796),(153,609132090343347264607361409177),(154,954814803955343389),(156,218257957478409),(157,1040434329870950557),(158,42208120924936822410957596802585698454),(160,22472628434454268768203798320138035433079856013348),(162,38386899861322756876533764),(173,139103590645821),(184,4686035996358599999517),(190,73752444958323253211013275),(202,102815948365981),(206,96725650673920767422775327),(207,1585317652275126295),(209,345767762934076717123186942083479788470422),(210,46528618580245311527752238998231359496),(217,66497856761726133494538388),(220,114852638899398226502713389),(223,609131183648982553635815882898),(234,12986931214639907971089),(236,175925887180817),(237,1261056275853246481),(242,10805805208),(244,13209264942487096320055),(248,8191345281055881388189),(250,1585318751787130912),(254,12756621794395209432516905205357226894368862747808964508098708),(258,17181745213),(264,563005484463366204),(278,15302230181),(279,628950013001390323904189292605),(280,3383639),(289,30829600855720030204313616),(298,15975411856364337070135),(305,89070979195029),(310,3300891446511098657377077607826040265222856712),(318,12282388538),(340,9408947493956786774206),(342,1396149973036613654),(343,4686036000205145767981),(351,435613608104920041537416089875550992482337),(360,124825649438156246720266278),(369,1409061),(376,1657386792192180271),(379,90673421238057828436123665),(385,2535603292888878169754542287585316),(386,132503030833310),(389,16107577516),(390,842268249014116476),(391,5071211536932491250450796931072150),(400,124825391170226766032961571),(406,972894631258988677),(407,169328817504276),(411,563009331008929812),(415,1139528917520162844),(416,8117540287063193190533),(417,9408947465916891193494),(418,9445881518899972595902),(422,4612172453919609692192),(424,8449581680390569140357),(428,75566940623001156840775827),(430,65287787225962336526409864),(431,619026846056123071536842530966),(435,7969700589106730508421),(446,57126430981274484341383241),(452,1445719256087322644),(454,855787295844155546),(457,77380587633871627314749613),(465,169332575789101),(468,20942753183129328476438431743592744765248261555143287570120708),(469,1711436585662636061),(494,1720444884563222559),(505,1387172460931506212),(508,9335097462317819207844),(517,32040260867454665727688722),(519,14611532742964030513212),(522,33854018617342420929052721),(523,2832539047512037476907096647868296213329043506),(524,11953940565911115702281),(529,9445872513899673854140),(535,76473561187226685007274148),(537,23204159871774093140157262497945878121142245843110),(538,1130535463905878190),(544,1085497817693896908),(551,3837386693623442497558),(552,959369536578281629),(558,345768926292492094405359532852323797901439),(566,74357719596934553291792550),(567,119311374540937),(571,117108257234972),(574,73752444949314401802887261),(575,1148557009375518910),(578,132507057823962),(579,33853944816854227697106988),(586,69826773475373),(589,102762974708232082422341652),(598,9003078578194030895252),(601,8154384221869138354346),(622,12618104421207048380486),(624,14647120165776485146642),(633,107598235323379625314517013),(635,4259926946187698427377743816636622631556595748),(637,12544200349672429617172),(639,4686036008453026570244),(641,108210298332288151586324535),(642,309518863766161922952679604268),(647,5071067922891723263494123972362372),(652,139103926198300),(653,990910679573102740),(657,1711436585663037499),(660,38387674840776325296660509),(662,75566940623002805772632227),(664,77380144857966264442298513),(670,8523238035801391882390),(675,999917878962077846),(678,563017029335269405),(688,55531042054169),(700,124826092304153396034289690),(703,70730314827175176548343986),(706,74357940935343790536409266),(716,14020088509750462349341),(725,14020088508100255383581),(726,289951817267804235811218015752797395714080),(755,1769961385082658820),(782,2535561198393480275393586401869874),(783,8449599696438547783828),(784,132507057733676),(785,63475505413778654446649491),(786,17047404663),(794,1062977070777794724),(797,8560226109437932511365),(801,8634107672321068671133),(804,9408902456312050704557),(808,132507057823788),(811,1071984270166769830),(813,314473645463003640241206771720),(816,3726521556305816264724),(821,9076843046385531412643),(837,118789948762398451393273888),(839,314474553264303612670647762960),(840,8518914125059426593619907929661485),(842,77380661362296176107815099),(847,107598678099292685909925924),(863,1396172513494917175),(864,25388696716619859502473220),(875,77380587593335931865243849),(887,53175124033761130062968698505982672904),(888,9445872510601205874861),(890,8523364151435908800665),(891,3136153676807193927696),(895,6490685547721798776230345018023940),(905,4280131070491999305778),(907,1396170314471628838),(908,4685995463960208834605),(916,76473634987717077598093490),(921,23204159877218943581587307789663039574909755097245),(930,76775866316508946987384979),(934,108863932801097),(935,427414925790639929054041973843213276119063),(936,314449654937357180488991062847358709080126),(937,954867035388502103),(938,38388006873162453619277853),(945,130568490055422470280331314),(953,169327206834196),(972,76473782561672965071257788),(973,187470759362580),(974,8117540287062857687068),(978,2576168112095406661761505042063410),(980,783714856452989081),(1009,1711436585126035516),(1010,15385147566806989766692),(1011,77076917049169904617586839),(1013,15436439719),(1018,32988368994324),(1024,1153060608667254972),(1026,93394131665626430660116500),(1028,1026867449184092189),(1029,619044377066954498346044555447),(1030,1031442522436509789),(1034,1720444884026638398),(1035,103367511432038939215175702),(1038,76473192013616492783550612),(1039,633902378027508749007809142960),(1043,1153061708313116862),(1044,9002979499001893167261),(1050,8191345281056015605917),(1051,213862125879372),(1052,216056316706820),(1053,27202085455049552476389380),(1054,218255339962372),(1055,220454363217924),(1056,37726427277001441794079887782655982980371147014148),(1057,217706389553168),(1058,213858098855952),(1059,224853215133712),(1060,3449173),(1061,3481897),(1062,1265603311491743752),(1063,3547417),(1064,5071174386037480880101553681383568),(1066,3252489),(1067,628950012411229638579017146525),(1069,3219725),(1071,1441214007192510511),(1072,3350797),(1073,747653619948109896),(1074,215507366297616),(1075,128451984121095870547787811),(1076,220455168622608),(1077,9445818464107210014865),(1078,59485346408086460724119711791028879376),(1079,128452426897000134244384806),(1080,97318457319579),(1081,6490898492451683536058271578554400),(1083,3252503),(1085,3350807),(1088,3449113),(1090,9003096605238333579428),(1091,153936527073305),(1092,3219739),(1093,77380144857964065217446061),(1095,3501383072076922298810711849723603158101622802),(1097,3416349),(1099,3514653),(1100,3547421),(1101,76473782318448895560229018),(1102,1724948481976008749),(1103,126035018231867610875183154),(1104,127243944051482240049889330),(1105,14648101966986315333661),(1106,609136319480359199408298237981),(1109,3449129),(1110,2531625),(1111,202317723713609),(1112,3547433),(1113,3219755),(1116,3350827),(1117,3416365),(1119,3481901),(1120,3547437),(1121,563017030409199661),(1122,64382199801007624665858195),(1124,3547445),(1125,2535603292889062664220725840674864),(1128,3137857),(1129,2547993),(1131,3449143),(1134,3547447),(1135,3383611),(1136,3416379),(1138,3547451),(1140,38083487868852574695440400),(1141,1139532766214004890),(1147,3547457),(1148,65288783368158364619120773),(1149,905319193217540233),(1150,3252549),(1151,344406301463627685819413937146568146919577),(1152,121504357056540),(1154,20942753231776324883657733490511786134052385649809399084326954),(1156,19608222541185615862841066156418711620),(1158,3449161),(1159,176480139796539),(1160,3514697),(1162,131403519107230),(1163,33854018603831622046941230),(1164,217710416576588),(1165,175926021677101),(1166,572004985593094173),(1167,224307486343244),(1169,176479401369636),(1170,9372085532107411783868),(1171,4279914868569270419488),(1172,940872213290279970615721304068),(1173,3481959),(1175,572020931934248996),(1176,5132053817309347941822091868307653),(1177,1585318752055656479),(1178,4612068861783136567316),(1180,1387155418501120025),(1182,1544786355409322016),(1183,2109625641027444592700024500305942),(1184,3514711),(1186,3481969),(1187,216061149134924),(1188,76776124724064312996233404),(1189,9224214310602019152016),(1194,2892105),(1195,3514721),(1196,3252585),(1199,3416421),(1200,3449189),(1201,72845344643623477803466892),(1202,76776124724062113234387117),(1204,2393604140929073032062179803185200),(1205,3449191),(1206,547235693063366998711170474132),(1207,4685968447862754435145),(1209,345768926698246765341662114594259375456429),(1210,596752992919840645363476545676),(1212,126034796807880084569104457),(1213,1396180759832092710),(1214,76472122102460217629507717),(1215,3813556047655863219273580453986451),(1216,1396180759832092694),(1217,33854018603831619093774352),(1222,990909029164671124),(1223,4320608862524291282464005604655240),(1224,1085496718316232877),(1226,124826092412252981700476978),(1227,1130522268021661844),(1228,522476937315917883),(1229,8707894651364685938852),(1230,11437512780695071825939),(1231,3800484176835083894820),(1232,26642636804),(1233,8449599696438547857609),(1234,72845197015620544632070284),(1235,1148520721598988442),(1236,75566940582470409327886514),(1237,65289410679056260041703569),(1238,8191345281055680061597),(1240,1387155418501120005),(1241,2548021),(1246,3137845),(1247,38388006981259838114684976),(1250,628950013739534850414802862253),(1253,164933992292394),(1254,170432825581606),(1256,2832539042028099744218216999585490284646940757),(1257,1441254145809432605),(1259,65288783381671362860032133),(1260,42540427933790804335931922703894331592),(1261,1139541005369638956),(1264,16912842813),(1277,131956697792617),(1280,93696104699460626340290579),(1281,1711437685778710636),(1283,76776124724064311653662893),(1284,1333122671084617736),(1285,130307497607341),(1286,14611262528079859531792),(1288,1720444885033214014),(1289,73752924623208766164541603),(1290,4280153588487384653860),(1294,97020650879062136047943750),(1295,9076798001594171441305),(1297,224853215158302),(1300,175925887344665),(1303,56826413405896542972796983),(1304,175929444253741),(1305,470474041341877438548679172246),(1306,12986917703841965408285),(1307,12987016783033096470557),(1308,108203030288100962167349295),(1309,1139539363418030237),(1310,139103926198429),(1311,584365431650461100515561529484),(1312,3416373),(1313,208915598639163),(1314,3449141),(1315,3911115109376611991556),(1316,105015844192401),(1317,3416405),(1318,220701672991866898),(1319,103367843581518657043996742),(1320,175930383761439),(1321,139103926198485),(1322,1387172460931506196),(1323,3481957),(1324,2924853),(1325,287234733948715503538361745444),(1326,4612235505416387657748),(1327,3837193009699924213768),(1328,3383607),(1329,9335178527112722604205),(1330,3383655),(1331,75566940623001157109170323),(1332,3416445),(1333,3121473),(1334,14648101966986315276306),(1335,209461126332448),(1336,169333179768852),(1337,3514709),(1338,3121461),(1339,309521886338974379356543475732),(1340,1387172463683010610),(1341,11363716822491222917165),(1342,1387177411485253677),(1343,217706389577757),(1344,1387172460931465261),(1345,217711825641521),(1346,9003002018649833939091),(1347,218255541329941),(1348,3449175),(1349,3137879),(1350,76473782561670215822180509),(1351,1441214007192297497),(1352,25388696716618210167922692),(1353,3137895),(1354,3383679),(1355,1585318751787196445),(1357,609138438938069845619039060134),(1358,194067829227552),(1359,9076770979996407218326),(1360,9408839395470833500310),(1361,309521886338911328963639345184),(1362,12544308436063620866077),(1363,1445707163607171104),(1364,37783211994021603643359264),(1365,175925887344672),(1366,4612235521359910469661),(1367,3911115109377417396240),(1368,292180447927025247431390576660),(1369,12987070826229162180640),(1370,1004422574141300882),(1371,76473561133165343979896995),(1372,229708871776731140),(1373,100067236470951),(1374,119310501748822),(1375,58492522462940075744841401230483243040),(1376,7859114700806403817619),(1377,69219378967641615043338372),(1378,119310501748820),(1379,41543364910550968323692928459343151254),(1380,2629941),(1381,270242368337477652),(1382,9445872513899338105005),(1383,5152358502578380619675573867692093),(1384,102762974703728481855021076),(1385,10478313601414578995212),(1386,139105067049173),(1387,21475344429),(1388,9003002020299303198868),(1389,119311374549077),(1390,76472638611294281497002132),(1391,5152358494418279028336753238057110),(1392,2535603292888877971567018068181004),(1393,2810153),(1394,74355727132375418508853392),(1395,21762361988639290457923588),(1396,175929444253756),(1397,93393799678285097522987044),(1398,604185469892033728732838142116),(1399,8560320698775009566884),(1400,11437373172956055093273),(1401,1867813),(1402,14020088509750529458235),(1403,14020097521898190503981),(1404,619044377030187124733630783666),(1405,1148547663124029610),(1406,15302557813),(1407,9445881522748867313884),(1408,9445872513900344877253),(1409,9224218816401341014189),(1410,9372085535954628477101),(1411,9003074085041173471428),(1412,522449995589484564),(1413,75564800543957035869487248),(1414,1736821),(1415,12550824068),(1416,16913170549),(1417,21475344413),(1418,93393799606218706318295060),(1419,107598678058758090038738980),(1420,9445872510601608790204),(1421,16980598988),(1422,49852094148566569341403767552728121356),(1423,779211806514233485),(1424,9224218816401005355167),(1425,1720444884831887422),(1426,9003002018649834406021),(1427,9335025397028340605081),(1428,175925820317725),(1429,140200551866512),(1430,11585104750433446322202),(1431,9372085537604500160700),(1432,56825380293652825009979532),(1433,8523395679382683590806),(1434,8707908163813708046537),(1435,75564800543959785789448349),(1436,7748752016770601999920721910497341),(1437,1130524467246309524),(1438,1711436584052031539),(1439,9076798002144061079635),(1440,1607848842672619556),(1441,2576081446318133089976850302820368),(1442,4538367472023697326116),(1444,1720444882952634419),(1445,94905362591999278646181930),(1446,17047478427),(1447,69827377684565),(1448,1148550411634647238),(1449,11400650854583919018044),(1450,14020097521899197530172),(1451,1657386792527921169),(1452,25993897523213369436422148),(1453,169328817578004),(1454,169332575789092),(1455,14093884491596093382718),(1456,4280040961660980240392),(1458,73752592536779443454714057),(1459,7969714099905612644361),(1461,9003096604688644874436),(1462,3121463),(1463,9003002020299303198916),(1464,4612235514763310546989),(1466,1053968221517553861),(1467,1040457422299799716),(1468,1139531116543770772),(1469,125905692565650),(1470,121506639339669),(1471,1387177408062660644),(1472,37783433390988081269964825),(1474,10920936402533539414024),(1475,10920936417926702301220),(1476,14020088509751603519548),(1477,9408947465916823945366),(1478,1396172513494884402),(1479,1040457422434017446),(1480,1477242805084012569),(1481,9076838540034976899143),(1482,9335110950025413558412),(1483,33618195315699561233697301178373920229802589585456),(1484,11843206029682604687380),(1486,3514649),(1487,119859250946199),(1488,12555680973090837332392359946497614183779656799573017430728837),(1489,72845824258969394251808908),(1490,12544182333624451366937),(1491,2535588436701712380468724194795568),(1492,2393557092557860895820887300947988),(1493,9076626847213795401767),(1494,12544240884268099248148),(1495,7221379649562506678158901750562836),(1496,591805464999282041184293544072),(1497,1531279404348022813),(1498,1261054626585821204),(1499,93393799696299496032469028),(1500,7969961829224420925593),(1501,9261238420732495978649),(1502,16980598910),(1503,34156213156227836159590432),(1504,12987016785232858259488),(1505,2695489),(1506,69827377815607),(1507,11400484171913575432200),(1508,2535603292889062655211325952065584),(1510,102770058275972434868076564),(1512,1387172460595806228),(1513,169331569123348),(1514,1387177408398204964),(1515,93394131665628081068408852),(1516,3210003717242388611097),(1517,12544348968460132958228),(1520,74357129229057803381031049),(1521,9039904513445946638473),(1522,74355948493304303963168918),(1523,12101532535098123534353),(1524,117659959255191),(1525,73752592532275843827310740),(1526,1396180759362191382),(1527,169332575789076),(1528,287228687696074232038819004424),(1529,26598581857001062967459848),(1532,73752592523266994701131924),(1533,4353710857561391284256),(1534,2292179711696664094272386117271584),(1536,8375812720143709257879),(1537,73752592523261496807063700),(1538,8389304345),(1539,27808540860944496229498900),(1540,76775866316508947994099862),(1542,9039976579837957054662),(1543,66497856833785376866992273),(1544,606657117069821676722653962388),(1545,14093884498194169839678),(1546,9408942992007232037030),(1547,131403183644834),(1548,9076770979996205047831),(1549,77078097856988695796269234),(1551,9003096601389707141321),(1552,13577312604388730675248),(1553,103367511405016791560798230),(1554,1387172460931506221),(1555,9076798002144061317270),(1556,8560284664479895593158),(1557,9076793500193768792262),(1558,6936876271849708409218719309029458),(1560,74357129233564152391721113),(1561,35062685916797949851238420),(1563,334877896871374332132493052628172214214818),(1565,9445872508951737442492),(1568,842271548220088461),(1569,1279091015596326932),(1570,170431215026231),(1571,15302230053),(1572,8523395679932774949014),(1573,14020097521899197399100),(1575,8781690636508180562086),(1576,169331568877587),(1578,8892375604548789969060),(1579,75566940623001156505100451),(1580,75565981117551809362296893),(1581,131956697071653),(1584,9445881518900375281854),(1585,8670825501388973645981),(1586,8670825501939333521581),(1587,8670825501389309190301),(1588,37783433390979285176844308),(1589,841892318282227918028407275540),(1590,628947896864841301969411170454),(1591,9076770979996205891679),(1592,71032730632416633300484259),(1593,1148547113166889158),(1594,9224227824150619988131),(1595,3136153678456662769685),(1596,74356870862036485904154771),(1597,107598678076773038303895588),(1598,8449410519962276364451),(1599,117656268021845),(1600,477431043625099282),(1601,9408965512754617630815),(1602,1788098384641884180),(1603,1148548761762881719),(1604,153384959328272),(1605,8781695141208057897161),(1606,508958440845549593),(1607,3246897199340950069253),(1608,13577312604388730732589),(1609,3763523139640452431888),(1610,767558489956258392607069175812),(1611,139104127500461),(1612,9445872510600199241901),(1613,139100905775148),(1615,66497856833785376934101125),(1616,4169441591702319382558),(1617,77380661420849021799080155),(1619,33854018585786434057388048),(1620,4259869748676089753491601264028093835280334864),(1621,1387155418501234713),(1622,1445719256087281709),(1623,10404391516031340994578),(1624,102762974726248130400632857),(1625,9335119983066211024940),(1626,61151911480016112704244389577857826862),(1627,169330495414297),(1628,1333127617007878169),(1629,4685950428514630352912),(1630,9445872508950931800237),(1631,16980549732),(1632,881516070392496665598707925012),(1633,3763460089245669244944),(1634,14093884496544566927422),(1636,14020088508101262155836),(1637,4685950428514966118446),(1638,224307486367829),(1640,56494542842842836025028943149267042308),(1642,175930249977918),(1644,628947293287447284831430975670),(1645,73753182904656193365024901),(1646,1720444884228038715),(1647,1720444882482872379),(1648,126456656355490),(1649,1711436585461456956),(1650,107598678076773038304280621),(1651,210015244443707),(1654,33853834064321745101848592),(1655,195720318345317),(1656,217711825641488),(1661,9445881521099398504607),(1662,572020928310149140),(1663,123322977940653436698058772),(1664,147891428212812),(1666,3837377679278167588889),(1668,1153060607123480733),(1669,1139539913710731452),(1671,9003074084491283243209),(1672,11400484171913575448596),(1673,12544308437712955416596),(1674,14093884496544566927454),(1675,14647174191377277050914),(1676,846786653983331405525146026057),(1677,572003885879918617),(1678,9076838540037124382759),(1681,973128469445687188618243383332),(1683,139100906020908),(1685,84025030364083103295791122),(1686,8523427204579471048866),(1687,9335178527112722612397),(1688,175925887459375),(1689,1441184870067068953),(1692,1720497661725753406),(1693,15053110678730052517934),(1694,175930383753261),(1695,2292187135104995111894308496736260),(1696,179772432990212),(1699,139104127590618),(1700,9445872513900143747292),(1701,175930384195643),(1702,175926021685273),(1704,4949504701725016120719537022992516),(1705,9003074083389556687011),(1706,1783450743420993561),(1707,11437512784544503578671),(1708,10920940896237092446243),(1709,9408938480160462266546),(1710,9003074084491283210404),(1712,153937332346902),(1713,9408970009756571443397),(1714,207185925837570064),(1715,1071984270166646947),(1716,8892402627246401446051),(1717,175930383761455),(1720,3726688208735562776580),(1721,9445881518900375281886),(1722,99136086636479396654424132),(1723,1022575349041176431039519277106),(1725,1333126519576715300),(1726,1032478869355459469938767912995),(1728,13134604256868827963437),(1729,102762974708232081482350611),(1730,37783433390988081269940249),(1731,56494542842844044950808013286899089424),(1733,1062977070777917636),(1734,8117540287063461625989),(1735,102762974726247580644352020),(1737,31133308239327159508254775),(1738,309521886338996903953092280365),(1740,1715935233729511460),(1741,131403854700706),(1742,175929444237329),(1743,169882935853115),(1744,76473561160205087243010212),(1746,1720444884832075863),(1747,571992982691782074273155522718),(1748,2892057),(1749,77380661420849021597499567),(1750,1022435876964696212),(1751,70126147119328882098208916),(1752,26295833830209098598187012),(1753,12282388612),(1754,46732600016925),(1755,139652943732927),(1756,16912957501),(1757,463918595274367001),(1758,4685950428514630565959),(1759,3166831054731319291781066349023288816226664452),(1760,26599504347337031850074117),(1761,170432825581590),(1762,128654404575399),(1763,9224227824150619857043),(1764,1387164213922922501),(1765,72846488485888830138253452),(1766,11843372712352948256828),(1767,3023169),(1768,51509978373941032304083220645420351492),(1769,175926021685279),(1770,175925887426591),(1771,73752334255334215747051668),(1773,1053963823135424669),(1774,139103589531709),(1775,169331569164343),(1776,10330573013989154013204),(1777,8707908163812835106949),(1778,93394021102272623158116402),(1779,1878047777884618777),(1780,2393611563733015098010212258521108),(1781,13134604255219359170628),(1783,175926021586969),(1786,279805582334304714428468559919),(1787,111225344864159682825420845),(1788,507612242114560930430376452229),(1789,4685864841978694541334),(1790,1657386792661884976),(1792,4353710854812142403606),(1793,886400735498763035597200875593),(1794,4949492321115697447297210518143141),(1795,93998668479505280939835414),(1796,76473782561670216291934381),(1797,103374594981762692249215001),(1798,73752444949314405024342149),(1799,76473561088140345507201172),(1801,4686026979260921790480),(1803,103367511432038939215175750),(1804,22971287808256118655918084),(1805,4279923881266217426964),(1806,9002984002601856040981),(1807,12987016786332369887264),(1808,1040435979809480854),(1809,1441220604396437549),(1810,38388006981259838114684960),(1814,812122821726039217393512292360),(1816,115465033918149040544464958),(1817,108205022599515166275854406),(1818,1157556508693053598),(1819,26598655698020553334112264),(1820,1950122414352777252),(1821,38388006990259340922290201),(1822,9408947492308324499622),(1823,14020088509751939129404),(1824,7707625169460474244519336627019806),(1825,4685950425765851422736),(1827,229708872246607888),(1828,1333127618887024678),(1829,117108861280405),(1831,114859316620752908554895389),(1832,881506399539432153216383942692),(1833,9445872513899808121045),(1834,6247269378149413246612630575120388),(1835,15385147574504174944281),(1836,1788098385245667353),(1837,74356870862036485904023684),(1838,1490995),(1839,2535588436701712380475322606780461),(1840,3911137633424881598480),(1841,2535593389367973532348041669427260),(1843,21475328017),(1844,96717976684279712333619248),(1845,119697676230361338971242556),(1846,968391031162069145),(1847,1711436585662898236),(1848,309521886412797384448534872119),(1850,175930383753248),(1851,103367511405016790554009622),(1852,105015575634082),(1853,17181614141),(1854,130568342418412338995052582),(1856,124825944730198607066087446),(1857,2029317504987400634372),(1858,216062424334429),(1859,210560637960217),(1860,175925887369241),(1861,14020088509751536091181),(1862,69823436044575708728975513),(1863,9445872513899338367164),(1864,9076883580983483097254),(1865,1085496718316462281),(1866,76473782561672964064379037),(1867,13134604257418583777348),(1868,9335115478367811158212),(1869,9335115478367945400516),(1870,1139543212379906244),(1871,1787984579886465028),(1872,881506399539414137166392426532),(1873,11363716799950563287059),(1874,983043179518085898077542326301),(1876,25390246441303525124358148),(1877,114859316620752908555092013),(1878,12987079835077885296669),(1879,1711436585059000380),(1881,8338788606713825362083),(1882,138004414431419),(1883,1261048029985841172),(1884,1139543212782469324),(1885,139104396091610),(1887,14020097521899197136925),(1889,126455515504773),(1892,8117526769666905841817),(1893,153936527040532),(1894,16577388639),(1895,77380661420849022000152751),(1897,1711437685778587693),(1898,131957301846160),(1900,1720444884832018479),(1902,56825417187140972093513861),(1904,14093884498194169970782),(1905,71335183677954748685951124),(1906,66497819940297229112336524),(1908,1585317652275470353),(1910,572019281995948105),(1911,71335183677956398759051412),(1912,2892085),(1913,77380587633871627247984828),(1915,1711436585125912636),(1916,14160674900),(1917,391859900852355101),(1918,230901602975776),(1919,40546099078093650375733214431224692868),(1920,1391681011582730300),(1921,1711498158918041660),(1922,10330568524683446263828),(1924,73752924578172770226610324),(1925,25388696716618210033680393),(1926,75566534542408513138040986),(1927,109961968427140),(1929,72846340961489031307796653),(1931,1333127619021160484),(1932,126455515537575),(1934,14611262491248032088094),(1935,16845996219),(1936,75566756115030772616224941),(1938,66499000599488434212601996),(1939,115463853326536569940066359),(1941,26642522130),(1943,7707630123940825210168592992288784),(1944,1711436584656150588),(1945,16913170457),(1946,25993897577256564964868112),(1947,77380587633871627650687164),(1948,619040749330264962625623703709),(1949,8080529691580627828893),(1950,73753367385609378811625636),(1951,130881604972220631862247444),(1952,1950115816477589512),(1953,66499000599488434414002316),(1954,940872213290279995905092771844),(1955,8449599694786998206597),(1956,76473561133178541206511773),(1957,1031445275377049801),(1958,96725429335540665826934813),(1959,114859316620752907951112212),(1960,1878069770264739860),(1961,73753182891140995564069028),(1962,9445872513900344877244),(1963,454897651251863600),(1964,270242368337453081),(1966,125357748265065),(1967,9076640358562769715350),(1968,131956832239721),(1969,15348263093557152038974),(1970,66497856896817626956333100),(1971,9445872513899337982109),(1972,65289890325938369132175508),(1973,72845824258971043720675468),(1974,169337005318164),(1975,1139541012484030637),(1976,76473782561661420064702637),(1977,69822476669749443752566933),(1978,3984960646211910893604),(1979,69219046800125506727731340),(1980,77078097884011944036024486),(1982,71334482607099957166186636),(1983,75564763632451741161857177),(1986,100067236438181),(1988,1441290981664333951),(1990,9335092958719534342345),(1991,9408979025752724644060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2486087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f141e883150f49 0x1d4c4e889f50f4b 0x13c43c88adb157a 0x15b24e8c061159e) (w 0x2a6656283c310ae 0x24047c480e10325 0x2b140b787dd0ada 0x39d41bb81c702a6)) (q (w 0x339c4e488f711ca 0x27d43e283d1062a 0x1844e88a0f1532 0xebc4ea4061959e) (w 0x29045258c6a93a3 0x31d45634a998f22 0x27f43da810d06fa 0x1e4427885510ada))) (q (q (w 0x172c55e4acf8646 0xbd41e489df159e 0x254420283ff0bee 0x27d43e88a9911de) (w 0x75c2cf80d319fa 0x27443c8855113aa 0x277c1e085ac959f 0x1d2c50e45ad8fba)) (q (w 0x75c17a8529080a 0x39d2294c5cb075e 0x16b44fa8ce711a2 0x283c2e5843b0a52) (w 0x288450289fd0ace 0xebc0eb8ac50aa2 0xe4e3e883928a53 0x184567852913a9)))) (q (q (q (w 0x2f6a030ca2d005e 0x86c79585e709b6 0x1a3c4328843041e 0x255c76c8a511dd2) (w 0x26e454a88f71092 0x27f44d789bb136a 0x2242ce8abd1896 0x288451583b10f72)) (q (w 0x123a294c7910aa2 0xc147b58a1d8512 0x6640b081670b6e 0xefc0058069031e) (w 0x10452f4acf8102 0x16842c98aaf03be 0x85c38c814107b6 0x4dc56789df05ea))) (q (q (w 0x1e2c1d885510286 0x25bc37e86f90b96 0x283c7768a250cd2 0x23141918a210ace) (w 0x2b8c134414181c2 0xd8407682330a6e 0x85c38c83c906c6 0x4cc56789df05ea)) (q (w 0x1e2c1d885510282 0x289421d85cb0cd2 0x28842b38a0f1dda 0x4ce07088c50646) (w 0x2a0413781391cd5 0x24ec46488b114d2 0x4e610b878b1286 0x21dc52289b51cd5))))) (q (q (q (q (w 0x1d8426f80ff16fe 0xf6c09c852f0a6e 0xec417a82170e32 0x4e62e5878b0f72) (w 0x23143b78f7f159d 0x3bb451280e10266 0x25bc37c813913be 0x19a42b38a0f0876)) (q (w 0x46419d85511442 0x4e61d881708267 0x2fbc7358a870a6d 0x2324534894116ba) (w 0x339c4e489c1138e 0x4e44ea813313ea 0x25bc2e5843b0df2 0x1ee43c58669141e))) (q (q (w 0x28ac4fe85670762 0x2b142a88a21140a 0x33841b141338a52 0xaf20a0c3231ebe) (w 0x29720a1c6d5060a 0x5c60698efb0eb6 0xbc03081331459 0x2242ce8b38805f)) (q (w 0x4ce2d4875480c3 0x181c37c889f1ec5 0x3b6437c8cba8eab 0x13c4586476f9022) (w 0x1ea60f087a8913f 0x2abc70986f91b49 0x3ab40ea81f507b2 0x23dc4a783ff14a2)))) (q (q (q (w 0x75c2e589430462 0x5d444c895a94bb 0x57c2d1805703ea 0x21e4444894710d2) (w 0x369407f86f910ea 0x1d6426f83db07b2 0x14dc26e852f1c62 0x75c2e5843b14ba)) (q (w 0x14bc0ea8b4280af 0x255c1ff8a510a6e 0x27244e388f71282 0x75c2e5843b00ae) (w 0x1e440698de880af 0x1862e5806081ff 0x14d20eac1ed0c95 0x1420f6c4df0146))) (q (q (w 0x36dc0a483691d86 0x1e0403b807303c2 0x111c5dc8c090a8e 0x38ca028c10d0f6a) (w 0xf84476836914ca 0xc044fa84050646 0x8163798205125e 0x197c33d8831144a)) (q (w 0x137e44f8a190416 0xf242e18c2706d1 0x1d5c1198cc5101e 0x299454a86450c9a) (w 0x812297c6f30f6a 0x20c451287b505c6 0x1a450c865f0cf6 0x10e444f84df0066)))))) (q (q (q (q (q (w 0x8163da8c0908c6 0x25d2171c9231ce9 0xefc14087db12c6 0xc1417189f51296) (w 0x1e41058029045a 0x2f941c644df8c36 0xb8c4fa832307c2 0x60c0bc8069188e)) (q (w 0x186c33e84df0066 0x71c44f863d040a 0x1ed4604807908c6 0x2bcc3088eb2840b) (w 0xf844fa82e30416 0x36cc005824506d2 0x7840f18079040a 0x43444f8149038e))) (q (q (w 0x18f402887b50e8a 0x22c41354205805e 0x34c413d8b4a89bf 0x204c4e488f711ca) (w 0x125418a839b0eaa 0x22cc4fa87c507a2 0x112c44f843d1206 0x19ec4f8453783d6)) (q (w 0x180440983d113e6 0x2a54297864b0eae 0x31da297c65f14ca 0x39d45f78b5d1a62) (w 0x231c47689f50736 0x3c641cb85370a5e 0x2d346db83690466 0x2c03b819b0b86)))) (q (q (q (w 0x30242a3878109aa 0x12c2388bb91776 0x1d14086889f040a 0xbc31e80510f6a) (w 0x137c33189f0840b 0x35ac51144df96ba 0x204c4e488f71cea 0x27d43e283d10736)) (q (w 0x36dc1b48f19072e 0x1dc0cd85c3169a 0x30242a389070f02 0x10e421e8bb91776) (w 0x144225810d0f6a 0x110476a419b8c7a 0x65a21ec6310952 0x252c4fb816d078a))) (q (q (w 0x1de4274843d045a 0x163c2a4877d0ed6 0x12dc2fd85fd0b86 0x1ed401880290902) (w 0xc424084b71566 0x11061d68aaa887b 0x252c1df87db1ed5 0x3c5c512844113be)) (q (w 0x10f44ad88f71162 0xb5416d800b0052 0xf841b48233048a 0xb8c03c89f50646) (w 0x5240e381e103c6 0x1ed43a2810d113e 0x10f6105863d00a2 0x1cf43a086d9105d))))) (q (q (q (q (w 0x125449789df144a 0xb5c17283e113ea 0x36cc005824506d2 0xbc60488fb08d6) (w 0x14be025810d0f6a 0x89c4ca86011431 0xc545ae89df118e 0x13544fa87c5092a)) (q (w 0xda41f181c30a92 0x14bc6d9800b03ee 0x227c105843d0096 0x1443da8745021a) (w 0x2c2a21ec02f0c7a 0x60c0bc85379e3e 0x18d424080330952 0xefc1594179884a))) (q (q (w 0x5e450c418380d2 0x23c445582690cc6 0x71c10b82f50882 0x5e40c189de82f3) (w 0xda411982d505b6 0xfe20bcc32307c2 0x277c5798a2b084a 0x27d424a82e309fe)) (q (w 0x71c44f800d02f2 0x27d20bcc7b500f2 0x17ec4ad88f71cea 0x122421b8481096e) (w 0x18442a485c30bba 0xda41f08eb30efa 0x5e40058db3048a 0x71c0f081e300f2)))) (q (q (q (w 0x1d1408684f10292 0xbc31e80510f6a 0x2a4c40a4179887a 0x316c7b086f30c8a) (w 0x6440c982b10e7a 0x170c5a685dd0af6 0x1df43088be1188e 0xb5c1728eb30bfe)) (q (w 0x2c12283690792 0x23ec297846b1b66 0x1d14086889f1812 0x12c09f843d0f6a) (w 0xbc31e805102f2 0xac646484de8307 0x2f8a16bc3c50e65 0x18d431b8a0b0baa))) (q (q (w 0x1c6c3a08a2485cb 0x1f6444e8d1508d6 0x20bc4f087b71776 0x2b7c1cb830913be) (w 0x2c78c85c30102 0xf8c0b08369038a 0x4fc3da8745021a 0x36cc0c18077009a)) (q (w 0x18f402881790096 0x228447143f9805e 0x9c450c8b4b0c02 0x135423282090c6e) (w 0x15242a38be30efa 0x1f143da83690386 0x13fc06a8c06886f 0x135416b8a2b0b3a))))))) (q (q (q (q (q (q (w 0x1ed45dc8bbb0ed6 0x39f216bc39b062a 0x2bcc30086630562 0xb5c23282e51432) (w 0x10dc1198f190406 0x125418a839b13be 0xfe400589f507a2 0x12c0c180771b66)) (q (w 0x66c21e8179006a 0x227c31e8051040a 0x1ed40178745021a 0xffc54c88ee82f3) (w 0x60e1d780d30b3e 0x277c1e483c1061d 0x1f44191844107fe 0x2a6451589f511de))) (q (q (w 0x34c2cf813319fa 0x4ce4ea81d7075e 0x1ed444f863d02f2 0x12dc2fe4179821a) (w 0x5e60bc8a0e8337 0x8c44ef83ad014d 0xe1c5128a4f1ed6 0x63c776843b02ce)) (q (w 0x134047809513fa 0x1e403d81e30292 0x1d4c44f83e307c2 0xe6c3d2404d89e2) (w 0x319c48289de8407 0x24ec544848f1386 0x10ec5128a4f1d2a 0x226c0b384d71dda)))) (q (q (q (w 0x28ac3e8838f04e2 0x80c4fa8323169e 0x2ac44e8904840b 0x8144fe845d13be) (w 0x371c138800b001a 0x1f4444d8765071e 0x28ac1178adf027a 0x27d4191804d169e)) (q (w 0xcec08c87530406 0x227c278863d005e 0x2752026c17909ae 0x172c278804d026a) (w 0x25e465f404d82f2 0xea2102c669040a 0x11744ef82171362 0x9c40a9820513fa))) (q (q (w 0x3e243e8838f0722 0x28ac4ea89f5045e 0x270c54b806119ce 0x2a2447b88c9129e) (w 0x14cc4a1893b0462 0x3b4098835306ae 0x5e42e584d7009a 0xd72026c89f0c7a)) (q (w 0xf8c1f0807911f6 0x82c2178af280c3 0x1524171877d0ed6 0x33742e185e9144a) (w 0xffa0bcc7c51026 0x23dc46488e5057e 0x28aa102c39b062a 0x204c0bc85e11486))))) (q (q (q (q (w 0x5e610289bb1392 0xf2403089f50f8a 0x1ed42ae89fd113e 0xac62a98a0f021a) (w 0x1a3a09ec3c30279 0x23dc10b844103be 0xec42ce87e11376 0x17742a442bf8f72)) (q (w 0x93c3bc87db00ee 0x2041df8ac705af 0x2a5476c82bf13be 0x16741d887e1135e) (w 0xda409e8a2b0f72 0xb963da863d0646 0x227c3e283d102f1 0x15744fe8553141e))) (q (q (w 0x227c15882e482f3 0x1ed4086817913ea 0x1340178553141e 0x3b642e788428563) (w 0x643ad8b491342 0x29040bb8333065e 0x23bc03d8a951126 0xf841ff807911da)) (q (w 0xebc0eb83c907c6 0xc3e191830e85cb 0x210a1a9c7d10782 0x2934202435785fe) (w 0x23246b58a511e9a 0x15344dd88ef0632 0x28ac3dc8c4b1ea2 0x1fd44ef835d86a6)))) (q (q (q (w 0xebc069859f05ca 0x27d415889d503ae 0x283c3da810d02f2 0x18f4017804d0aa6) (w 0x2b7c515404d913e 0x2b5c6b583c9057e 0x85c1978a4511e2 0x2c04089df075a)) (q (w 0xc8c05d80df01b2 0xe1e2a981348563 0x13c43da8ecd141e 0x1fd417289df06ba) (w 0x27540eb83af0b3e 0x2ec44f863d0562 0x13f2172c04d025a 0x5e42e185e5167e))) (q (q (w 0x24dc4e487b51026 0x80c67e8205141e 0xb944fa87c507a2 0x4b405d889f005e) (w 0x18409e404d809a 0x2d9a09ec7b500a2 0x110437782e5838e 0x9ba1aec2f5042e)) (q (w 0xbd410b844105ca 0xda416b830e85cb 0xc8c3da805100c2 0x36ba030c3bf0102) (w 0xc6478542d78cf6 0x2a04137832f062e 0x3c221d4c2f5042e 0x1e543c143f98f2e)))))) (q (q (q (q (q (w 0x6dc0a444378fa2 0x147c2bd84650bba 0x138c22385490a3a 0x3d3221ec7b5153e) (w 0x3afc4dd88f71192 0x277c03089d503ae 0x1ee4300866316e2 0x28ac50c8af31cf6)) (q (w 0x1e143ca8797105e 0x2752030c63d087a 0x215a117c3af045e 0x349c439445d8786) (w 0x2c5a26fc7dd0882 0x101c2108a1915e6 0x17dc4fe858f0a36 0x13f60eb85cb00ae))) (q (q (w 0xcc4512875b1a29 0x3d4c6c5820b0cf6 0x146c5bc851f1a8e 0x3aa227fc7950842) (w 0x34418b852f893a 0xcbc19886290186 0x2864579860119de 0x13f43a689fd09fe)) (q (w 0x18f42248a050676 0x286227eca0f0b96 0x19a433189fd09fe 0x283c2e58a0509fa) (w 0x13fe33d8ee289fb 0x27f402bc55700ad 0x286451286d109fe 0x13f43a3878f1a2a)))) (q (q (q (w 0x2a54520895f12ae 0x137c47688ef11ea 0x8bc22e89d503ae 0xbc27ec33b0232) (w 0xdbc0268a050c7a 0x11022a3ca0f0b96 0x164c2438aaf03be 0x1ee462587df0b42)) (q (w 0x17565288d6b0f16 0x1a421682290065 0x1144567800b027e 0x35c0088266827f) (w 0xcbc18b83190c82 0xbd410b8a8105ca 0x2324458813f13be 0x46450c85d51376))) (q (q (w 0x27543c58a050c7a 0x252a09fca250df2 0x2c0f1832d1d6a 0x277c2288c67159e) (w 0x4fc300866316e2 0x3b8468a83c9144a 0x23143dc863d1826 0x25ba172ca0513aa)) (q (w 0x27f43348eed027e 0x4fe5028a190842 0x4fc30086631bd5 0x312c2c7851b080e) (w 0xb944e0895f14d2 0x2754462878b0b96 0x5c58e413f940a 0x1fd418b89a105cb))))) (q (q (q (q (w 0x252c4ef82171502 0x22e403d82ff03be 0x39ac48f8aaf1676 0x1be42c785a10b26) (w 0x3b8476c8c4b07b6 0x22ec5208a691826 0x4fc47688ef152a 0x172c1b78a0513aa)) (q (w 0x222a09fc78b0f72 0x277c1748af30cf6 0x10147a686eb144a 0x23247708d150882) (w 0x26ec4fe8a9511ee 0x75c75f8057135e 0x39ec3dc878b027e 0x172c2a3882f1456))) (q (q (w 0xcec08c8061141e 0xdbc0268a05005e 0x1d8431f853880c3 0x22c409fca810752) (w 0x26bc4dd82311192 0x178476985d48bc3 0x1be45128acf13be 0x281431e8ee11a2a)) (q (w 0x27543c587b90b96 0x135421d85388bc3 0x1e5c210847d13fa 0x1804331862888fb) (w 0x101c23e8a1915e6 0x2504625858f0a36 0x27044e3895f14d2 0x277a23ec78b0b96)))) (q (q (q (w 0x8c452088ab027e 0x23b447788f1159e 0x281431e89d50bc2 0x34545128ee10f16) (w 0x1cfa09fc5cb0f72 0xba457984b70daa 0x10147a685f913be 0x23dc46489570882)) (q (w 0x3afc2d289bb1372 0x1bac512813f03ae 0x1e2c23e8ee11a2a 0x20bc5158e7b0f72) (w 0x4c450785470b96 0x184076810d020a 0x134502802f0232 0xcbc5978af280c3))) (q (q (w 0xe5452083e316fa 0x137c1e088ef18ea 0x277c14283230fa2 0x391a098c0bb0fea) (w 0x14e6197833305fe 0x232476c8a51080a 0x26bc4dd8a9511ee 0x28ac3dc878b1d7e)) (q (w 0x2c0eb83af0262 0x38407180db13aa 0x13450280610176 0x3e247b889de80c3) (w 0x339c4e488f71a7a 0x2cec28e8a0f09ca 0x1f744ea8901164e 0x10f22a3ca050f2a)))))))) (q (q (q (q (q (q (q (w 0x339c50785e1821a 0x5bc4e988ed152a 0xf4450287950a8e 0x26f45ae463f93ea) (w 0x1e5c2e18af31026 0x434271843d0a92 0x10f61e887c50f6a 0x16842f681390e9d)) (q (w 0xddc52187df0aea 0x23dc4728a691cea 0x339c4e489c108fa 0x1e2c21e8a0f0b96) (w 0x18f4017863f1456 0xc541e887c5140a 0x152209cc9f50736 0x283c77c85c31d9a))) (q (q (w 0x23b454a8ce71026 0x4b407089d513a6 0x27d43e283d10272 0x1340178a0500c2) (w 0xf1459d8802809b 0x2b92030c7950b72 0x4340a6814b0126 0x24c03c41398f6a)) (q (w 0xc8c0a6814b06be 0x11040ef80a68127 0x252c47c850e814f 0x8c447b80a713be) (w 0x24c07688171286 0xf0c59b85cb0aa6 0x227c11789d5141e 0xc8c09c87d10c7a)))) (q (q (q (w 0x24e502802f009a 0xd7e50785cb070d 0xc8c09c8093140a 0x36ca049c04d005e) (w 0x14409c814d0096 0x5e40994051821a 0x283c3da810d00a2 0x281458689f50406)) (q (w 0x13431e802f0126 0x281463f8a2a8127 0x10f61918139070f 0xc444ea87c50a99) (w 0x14450289f51456 0x10f431e83870272 0x146017804d0126 0xf8c03c88fb01d5))) (q (q (w 0x111c0048007048a 0x31b40a08f5f06c6 0x24e19187b5021a 0x29a075c3ad16b5) (w 0x277c4a1823111ee 0x2c0768081102e 0x275406f80d90562 0x172c44f8135045e)) (q (w 0x24c5078a050aa6 0x144026863d005e 0xedc5378ebe8103 0x71c0f189d50127) (w 0xf8c03c88fb029e 0x50422382450792 0x4346368f5f06c6 0x1e24191863d0f6a))))) (q (q (q (q (w 0x2045028a2b070e 0x9ea040c04d005e 0x2d2c37c88b703d6 0x204476c80710016) (w 0x77c06f80d911be 0x4cc46389c9039a 0xc5424a8cfd02f2 0x227c1178bef040a)) (q (w 0x1f1405d863d005e 0x281408687b507a2 0x29e040805113ea 0x2724464889f17dd) (w 0x27d40538a0f19ce 0x20402880bb140a 0x11ac2388740814f 0x10040da82e9029e))) (q (q (w 0x2f6c17085e907e2 0x1e0426a836306ca 0x170c3758a250a92 0x111c6098811198a) (w 0x31b454a88f71092 0x26ec4da87b5021a 0x2246258a0f135e 0xf441d087890b3a)) (q (w 0x28144fa8a2b0f8a 0x2ec04080a7105e 0x13431e802f00a2 0x13c431e84fc80a3) (w 0x283c2e5836f00a2 0xbc02683230272 0x3b423e813e8103 0xec427881190296)))) (q (q (q (w 0xea43b08c2c8113 0x29044558ee116fe 0x23bc4788231152a 0x277c10b844111da) (w 0x2a8c2c78b3b1296 0xec43dc85cb09e2 0x123a053c16f0f16 0x252c63387db132e)) (q (w 0x1a7427f8a188267 0x34545aa8ed3144a 0x23b44778a9514d2 0x27f409989df0882) (w 0x1e41f080a70e9a 0x2240e381e103c6 0x112408c816f118a 0x4e450785cb0c7a))) (q (q (w 0x1e2c1d887b90646 0x82c16b8af28113 0x232468a8f4d144a 0x26bc4dd8a9511ee) (w 0x75c02b8ebf13fa 0xec43c5808913aa 0x172c1b7833b0232 0x1ee41918139141e)) (q (w 0x13401780811456 0x294429c405780a2 0x23bc46484051ad6 0x169475f8f511376) (w 0xebc0988a2b0f16 0x36c4ea800b03ae 0x15c05d80e101c6 0x1db409c405780a2)))))) (q (q (q (q (q (w 0x68c1b140818bc2 0x1ed408684e31b66 0x52c076847c8113 0x39d431f81c71456) (w 0x272447b84f10736 0x18f40408a0f19ce 0x283a040c9f5005e 0x38c4ea8089123a)) (q (w 0x27d41e8808101c2 0x134017805100ae 0x1462d28f50809b 0x29fc1ff8a830809) (w 0xc6475140579ad6 0xebc02b808194da 0x15243b581fc8113 0x2c5a68e21061a))) (q (q (w 0x5240478047031e 0x14f4221807903c6 0x1d1409e8b271812 0x2cdc3ee87b5021a) (w 0x23e1e183230fa2 0x1e4053c1611661 0xd72098c06906ce 0x20c209ac8b111ee)) (q (w 0x4f6566879312e6 0x31245a68db70721 0x4fe08683230dea 0x4e209ac3ad0269) (w 0x4fa047c323011e 0x81209cc4431776 0x78440e413f87a2 0x1f3c2a48b4d0bba)))) (q (q (q (w 0x28fa0a7c7790f9a 0x1b3c03483951ed2 0x28f44ef8c670512 0x1f441918c59075a) (w 0x3c8451e41798786 0x23fc3b48c110347 0x2b5c57489df144a 0x30420fec3c30fa2)) (q (w 0xf0c47f8c65147a 0x33c44d08a80845f 0x110405581df1482 0x7f41e4822f13be) (w 0x283c2a9833b0232 0xd9c42840ab940a 0x23b4118881701da 0xc8c00681790156))) (q (q (w 0x154c2e583c30fa2 0x19a055ca05141e 0xa3c6d38079147a 0xe3c0b3800b0516) (w 0x1c641e4889b1b8e 0x2ac28789df075a 0xf0c5078b370b96 0xbc19187d1011e)) (q (w 0x19e586804d1442 0x82440182871479 0x2c3a88249192e 0x13a44fe84170aba) (w 0x31243be87810ed6 0x204c0a785c30a92 0x27240868745078a 0x12541028a0f13be))))) (q (q (q (q (w 0x1f141e88203062a 0x1ecc017806713ea 0x2814586804d1442 0x23e4b9896480cf) (w 0x28144fe813d1011 0x2ac09c835e8157 0x277c4fa83c10fa2 0x34c1d787f519fa)) (q (w 0x2ae5028b0d03ae 0x2b5c09ecac9065d 0x329a0a7c3ad042e 0x20441ba8d6b1a96) (w 0x29144e488df11e2 0x8140e681df118e 0x1f1418a8cfd17de 0x277c095811d13ea))) (q (q (w 0x2c7b983c9029e 0x2ec06f80d91b66 0xbc05589d500ce 0x2814586804d1442) (w 0xefc098800a80cf 0x2ae19181950a7a 0x86c4d085e70665 0x1a3c4328843041e)) (q (w 0x4e44fe855d1dd2 0x277c09f89f5077e 0x294404482bf13aa 0x23dc46489571ad6) (w 0x312c50789bb1372 0x1ee45a783b10b3a 0x2c3450280671456 0x19e0268a21005e)))) (q (q (q (w 0x312a08ecb2708b9 0x4d450c89bb101a 0x2ac4fe89df1186 0xc8c3d9810d1d1a) (w 0x1e2c3dc80e1118a 0x29a44948b7e8157 0x1ee437f88ef1482 0xcba095c2170f16)) (q (w 0x446488c105ca 0x2bdc35985d48263 0x4c44dd8b551d16 0x11040ef88651166) (w 0x4c610b82f50f16 0xea4375865f1acd 0x2a5452088ab101e 0x4c447688ef11e2))) (q (q (w 0xf64095800d0016 0x1ee4510871907b6 0x376c607412b8f16 0xcb41df813318ca) (w 0x38446284510016 0x2844468812e8263 0x2c03481310792 0x4ac4ef8451077e)) (q (w 0x1e2c0558a0f0b96 0x4744178a2b1cf6 0xbc08c836f118a 0x3840b784f11442) (w 0x312c4068af28157 0x27044648a690662 0x15242e18c131392 0x4763c5810d09c6))))))) (q (q (q (q (q (q (w 0xddc107821b0d81 0x2324472833114e2 0x4745078cdf1392 0xe6c2a38a2b0f16) (w 0x27d43e283d1062a 0x4640b780e10156 0x13c451087b3005e 0xc5c02a8b1c8157)) (q (w 0x1c6454083d919e2 0x22ec1d782f5042e 0x27f208ec8b51482 0x2bcc0fa8f8d0aae) (w 0x1f043e183311232 0x4ae2e58b231692 0x294c418871d1ec9 0x4ac1e48c650846))) (q (q (w 0x20408e89df0782 0x1f443ee836f09e2 0x23bc52088ed152a 0x75c26f88f512ae) (w 0x16b208ec5cb075e 0x3e344fe8557114a 0x172c08e878f1432 0x4761d781d70f66)) (q (w 0x3a3421b864f0865 0x283c77c810d153e 0x13c43d98795023a 0x2324044411d8646) (w 0x1e2c75f89bb11ee 0x170c6184089875e 0x339c4098a0f1df2 0xf4473a88ed152a)))) (q (q (q (w 0x28ac08e89f50f8a 0x2ac4ea81d70112 0x1ecc017806709e2 0x13ba017c04d1442) (w 0x6ac299404d8b12 0x18459d89c480cf 0x1e5407083c50b72 0x29045a4833080c3)) (q (w 0xffc47688ef152a 0x4763c78b5c8157 0x296a097c60f0d35 0x4c63c7875b0eae) (w 0x2a099c9bb1895 0x1b3c211413581c6 0x4e64ef83c10726 0x2ada0a7c5531409))) (q (q (w 0x34c46b241798f26 0x8be111832e83fb 0x3982017c02f1459 0x3a1443242459af6) (w 0x29940f489ec8517 0x1bcc457898714c2 0xa3e275862283d3 0x1bf401e80410289)) (q (w 0x2e1418e831f1692 0x2a544588b8d0a06 0x25744b38a6114ca 0x2bf420686010c52) (w 0x19a45028a1913da 0xac655e89fc828b 0xafe5308a951e4d 0x3a0a16bc4130c51))))) (q (q (q (q (w 0xb961a3834901f6 0x272218ec3ad0e31 0x7dc6cd435d84aa 0x2b721afc6590ca6) (w 0xbd4711436582ce 0x27d41cd8b4a86cf 0x183c34d82710512 0x3d9c597872f147a)) (q (w 0x77c3b743878da2 0x27d42478e750922 0x1f443e787cd1026 0x8a421843a98f6e) (w 0xe1c30786330c62 0x2cbc51285bb147a 0x277c1d481e913b6 0x238447689c315ae))) (q (q (w 0x311446a8a6111ae 0x186c51089fd0626 0x5144fe41e9805e 0x14a20a2caf31442) (w 0xbc4f6814503d2 0xf8633489fc870f 0xdf44fe43f19442 0x15441c3837d913e)) (q (w 0xe1c3c98528870f 0xe1e0178a05028a 0x33342f9849309f1 0x10060ef88471c26) (w 0x1f043e186fd157e 0x3f45918b5f102a 0x23b4496894f1386 0x311415f88d71c0e)))) (q (q (q (w 0x227c4f684d71442 0xac415fca050b96 0x154401783870896 0x105e1138c36870f) (w 0x10ce40a87c1122d 0x10f61d68cad15ad 0x221437584a5082d 0x20c440886751d3a)) (q (w 0x123c1028c991392 0x1f3c3e689f5147a 0x1b7c04787b70fa2 0xc4c21e89df0c1a) (w 0x67c080408f93da 0x20fc50388790b1e 0x27d406280d50fa2 0x3342102cb5d17a6))) (q (q (w 0x13cc06280d50c06 0x29cc52b8baf0c52 0x8d410288cf119a 0x23544a8898112f6) (w 0x2bcc337840d12f2 0x27f408c808f1432 0xc4c21e89df06fa 0x23e44f802f13da)) (q (w 0x100c70985eb1025 0x116422b825b0972 0x816774819f1926 0x115c12d85ef0805) (w 0x1bac69c437d88b2 0xdf421c865d0a9e 0x3b41198239040a 0x25444e0898112f6)))))) (q (q (q (q (q (w 0x25e447788d51216 0x1e4c50c866f081a 0x18f404787690ed6 0x27b444f87b10a4a) (w 0x39c2047c9fd005e 0x28ac3dc83b10b3a 0x227c4f6808f040b 0x15b41c38551005e)) (q (w 0x68c418437d940a 0x1f443068f67165e 0x1b3c79089488347 0x1f445038a3d0c26) (w 0x3546a0843e882f 0x23244a08bd3149e 0x1bac40a89c9138e 0x3ec119823508da))) (q (q (w 0x18f42a8898112f6 0x330a21fc5cb0896 0x13dc6bd85f703be 0x197c22ec5cb102a) (w 0x205421c86eb0ca6 0x255c4e180fd149e 0x29044af884b1282 0x236446d88d71c0e)) (q (w 0x1da43b2843f11aa 0x68c50c8af3082e 0xc7451589f513be 0x1d4c2e58b4f0406) (w 0xbc44f8abd13da 0x2814225863d0aa2 0xa3a1bec38706fa 0xf5c4f6428f820e)))) (q (q (q (w 0xa3a1bec02f06fa 0xe6c12a428f8656 0x10fe1d88254870f 0x1de43e78b750a41) (w 0x11ae3ca8b2f1a16 0xf5c18e8a0713bd 0x27241c389f4863b 0xc743db87d11646)) (q (w 0x286218ec5cb07ae 0x11ac18e83878f1e 0x283a18ec795141e 0x243c7c4446d8ace) (w 0xc7423683c313ea 0x159c07089ed0b72 0xd72070c02f06fa 0x28ac73d8a110f16))) (q (q (w 0x20bc4f6846d07ae 0x3861be802f01c2 0x60a18ec02f13d9 0x154450289d503ae) (w 0x60e070831d07ae 0x29521aec1cd1445 0x10cc591437d81a6 0x8e470f8ead03ea)) (q (w 0x9545fd895b1392 0x172c6c981d7075e 0xebc1ff443387ae 0x1d1c59189c911ee) (w 0xf5c0eb8a0f0866 0x3844ea89ed13fa 0x15440c185670ad6 0x73420040e1805e))))) (q (q (q (q (w 0x1f0c37e86f3157e 0x204c40a87590f82 0xa3e06c828e8307 0x183466c835f085d) (w 0x100622187b10cee 0x1e4c1eb808f03d1 0xa3c4fa41e9940a 0x10bc1058b7b16ba)) (q (w 0x2b3451e88310c1e 0x23b44e183a9165e 0x235453088d71482 0xea62008a21188a) (w 0xc4c21e89df03d2 0xf5c0178793161a 0x10061198b9283d3 0x2a6a217c0df193d))) (q (q (w 0x2d2440885c30dd6 0xab41a482330eb6 0x23c0a242ad8f62 0x23e50283d7005e) (w 0x60c34384111b79 0x33bc314864b0c8e 0x24ac4ab88ed1386 0x298446b8a4b12be)) (q (w 0x180446a88d911b6 0xf5c11e8663188a 0x22340548cae828b 0x21a465482ad1026) (w 0x27241778a6111be 0x3d5c46381cd03be 0x2d74171892f027e 0xc4c1eb87c50736)))) (q (q (q (w 0x5445a68b0a827f 0x37c02585451356 0x4ec005876d0ed6 0x27d43e8828f082e) (w 0x28843d88443027e 0x23c22581450277 0x2bcc189843d13be 0x7a457e8a051432)) (q (w 0xbc1b583d701c2 0xc4c21e408f863a 0xf1409fcb0d13be 0x23e18e83d7011e) (w 0xf5c01787930751 0x13d43144145878a 0x2354520895f17a6 0x4ec3318c450c02))) (q (q (w 0x27f40a28a1915e6 0x2c3409f855d078a 0xf5c070808f140a 0x23e18e802f06d6) (w 0x4ce21f83b10265 0xf5c5028b0d0409 0xafa047c08f063a 0x172c1eb8a211b26)) (q (w 0x4ee5028a0f0aa6 0x27044bd8d1d1029 0x27f4337897911aa 0x283c2a985cb088a) (w 0x293c2008814828b 0x29841188a9512f6 0x100a0c1c5530b96 0x52c17281c705fe))))))))) (q (q (q (q (q (q (q (q (w 0xf5c6e180ed01fa 0x19b455f41e98626 0x11743e087c3038e 0x3f45278b230296) (w 0x381c4a089c301da 0x3540f488db11ae 0x253c4ae8bd30176 0x60c45388c711da)) (q (w 0x1da43b281450896 0x68c20b8a1915e6 0x27d4515813b0c7a 0x154c3a98203169e) (w 0x283c586813f0b96 0xdac1eb80e1140a 0x23e047831d005e 0x110c62480ed0559))) (q (q (w 0xb5a09dca9514c2 0x23c4ea413f843e 0x5161c483fe811f 0x281458683af01a6) (w 0x23c0eb831d07ae 0x60e26d8c06811f 0x1a41148b95091d 0xf0c69785b30b76)) (q (w 0x3c3424741a38fa2 0x2a420f4c32b02c6 0x16cc75c4203846a 0x8163ff8f550ffa) (w 0xf5c21f89c91825 0xa3e1958a66843f 0x2f020b5c1bb02d5 0xf1465e41bb8aba)))) (q (q (q (w 0xafe0258032855b 0xccc07680bb1dfd 0x23bc5308a411b86 0x75c1d783ff11da) (w 0xc4c1eb836b13aa 0xbc3ca8b2713da 0x38404784e306a2 0x204c3d88c1885af)) (q (w 0x298454a8a211b86 0xffc5fd88ed047a 0x1d1c4ea8ddd03ae 0xf5c27184f105ae) (w 0x23c0708b2713da 0x2c9c4ea42d7805e 0xfca172c08f01c2 0xffc4778a4115e6))) (q (q (w 0xf5c17281d7075e 0xe1c16b802f13da 0x2f1451542d785ae 0x163c0998a2a85cb) (w 0x4ce3cb83d70a3a 0x1e2c515431d88ee 0xebc05d81448713 0xf5c18e813303ae)) (q (w 0x39047ab41338712 0x2fec50c8239122e 0x204434385a10bca 0x26ec4e48a031896) (w 0x87c21f85c70b9e 0x28ac1eb87b90762 0x138c4f682e50266 0x23c07082d70712))))) (q (q (q (q (w 0x1844ef4133805e 0xc4c1eb843d13aa 0x4aa16bc02f13da 0x29045078a210102) (w 0x256c4e488ef047a 0xebc12a83ff17f6 0x27b41eb82d703ae 0x1844ea412b805e)) (q (w 0x2b5c1ff89df03ae 0x283c59189c911ee 0xf5c09587471bba 0x186278802f13da) (w 0x38404781330255 0x23c0708061070e 0x172c10f40618266 0xe244f68a2b141e))) (q (q (w 0xbe017813300c2 0x17f2030c5af16e9 0x23e76c85f71996 0xffa049c1d70125) (w 0xe52070c1d7076e 0x3a5a095c38f02d6 0xcb450e41338f1e 0x1394273800b071e)) (q (w 0x11441df87810ef2 0xb5e3c38f2e82d7 0xb9631387490c59 0x2a0218ec32b0f05) (w 0x1aac4df4387875a 0xd921d4c7870602 0x88406b43658786 0x3146c144018426)))) (q (q (q (w 0x3546e444178f22 0x60e06281828867 0x10ca228c5cf1265 0x10ce06a8413162a) (w 0x11760b385b3085d 0x228a0aec0a502b9 0x11b643288431d4a 0x11c63ca84e51c1d)) (q (w 0xd5a23ec60f1b41 0x23dc46484050102 0x124e20f803286af 0x3a0a017c02f1459) (w 0x8f478b44958082 0x137e57583f2894b 0x23b2277c0e31585 0x375407e85cd1d02))) (q (q (w 0x29f435c8f0089e7 0x16cc0f4800a89eb 0xe640ad81a30b76 0xe6c4fa830d0fa2) (w 0x40c6b0415b8fba 0x13de464884f18a2 0x40c4678b9d1ac1 0x13dc49b80c1179a)) (q (w 0x17dc50685cb10ee 0x157c06781dd08a2 0x256c79f89508183 0x56c50c8af30182) (w 0x157c3e8894b00f6 0x273c50289f5019e 0xe6c1d6802f13be 0x101c5d8873c88a3)))))) (q (q (q (q (q (w 0x341436c86790996 0xba41808265144a 0x3d7c0a083c91bde 0x4a407680351466) (w 0x157c06781dd1ac2 0x15844fe87d11606 0x9962e78b488283 0x104c4d08a0d19e2)) (q (w 0x292c19a8761174a 0x21f443f8a951482 0x2bcc4a5807b0282 0x2c1418687d11432) (w 0x56c0ee80cf0abe 0x273c50289df13ea 0xe643ee84510b1e 0xbc1b6839b075a))) (q (q (w 0x20520a0cb0d0676 0x3334161887b1a56 0x11462cd87c11c26 0x204408182c31911) (w 0xcc2228c4511646 0xf5c06044f79342 0x170c5998a210ede 0x17f42fb80ed010a)) (q (w 0x255c4788bb50252 0x233c5228a95173a 0x283c20889fd118e 0x2eb45e684d50eb2) (w 0x7746588d8f09f6 0x27b2042c55f019e 0x23dc4648bd10282 0x33c5868085126e)))) (q (q (q (w 0x286401789cf140a 0x27541d689df02b6 0x277c0ad8af3075e 0x2161d783ad13aa) (w 0x40c060c3190305 0xf5c04585cb10ee 0x35342028bb50bee 0x23bc43f895114a2)) (q (w 0x33c0ee80851532 0xbc4e78a050abe 0x173c37d8864810b 0x2d2441c88111232) (w 0x31443ad83171342 0x23bc54a8a41066a 0x2c340a0803911da 0x28642c8859b019e))) (q (q (w 0x1ec2c783c3165e 0x346c4fa87d11296 0x277c01789cf03ba 0x2142cf89d5075a) (w 0x157c0678129140a 0xbc4e781dd13da 0x104c55c4141940a 0x20445d285cf0586)) (q (w 0x100c3ad87611692 0x2a5452088f1066a 0x50443e887f1102 0x28642af80cf161a) (w 0x1ec2c783c3165e 0x27d43e889ed1296 0xbc4e781dd1a36 0x167c4ea83ad13be))))) (q (q (q (q (w 0x2e820a0ca05010a 0x123c3718925060a 0x226c1c7800b02ce 0x1f741868dc718ce) (w 0xf0c503876d166e 0x11420adc7d11296 0x2ed418c8b490b9e 0x23244278403066a)) (q (w 0x24b449b8a9511ee 0x1ec0678b0d0282 0x56c1e487d11296 0x27541d689df13da) (w 0x27d4042858f0b3e 0x273c50281dd1a36 0xf0c5978af3005e 0x2142c7859f13aa))) (q (q (w 0x77468d89f50fa2 0x50601789cf140a 0xd1c094825b0805 0x29145308b9d11e2) (w 0x2f4c1eb88c7119e 0x157c06781410626 0x27541e18b2f1432 0x1f44042858f0b3e)) (q (w 0x28140ee8d1b13ea 0xa720a0c02f139e 0x9c4353800d1c32 0x2b7c1c789df0016) (w 0x27b4557832302b6 0xf241eb83d91b8e 0x29446a680ed0106 0x22fc4788bb50252)))) (q (q (q (w 0x233c4668a45173a 0x157c06783391596 0x27541e18b2f1432 0x77468d89f50fa2) (w 0xf0c597814115e6 0x167c2cd859113aa 0x27d43e880850b1e 0x273c50281dd1a36)) (q (w 0x28aa042cb0d005e 0x301451541418762 0x21401789cf02b7 0x1b8c4014085940a) (w 0x18ca12dc5bb0307 0x16cc7a1429d8c1e 0x1b3c14482b48587 0x24dc4648bd0856b))) (q (q (w 0x35244988e9c861b 0x1f441e1820488a3 0xe601c812889fb 0x140e10e8217090d) (w 0x17c40785e30119 0x39ac2d08e8b0d0e 0x2e0454a8a691896 0xfc47688ef11e6)) (q (w 0x33c406581d905fe 0x77472c832f10ba 0x1b74401405f8f72 0x143e1658646811b) (w 0x1e64294c5b31069 0x1bc451e45338fa2 0x3c70c45399932 0xbfc4408efc8a8b))))))) (q (q (q (q (q (q (w 0x100a2a3c1dd03b6 0x16ec046454d9732 0x66e0cd873e811b 0x16b6275810f0a91) (w 0xe22e7c2290285 0x2a2c5a44039819a 0x107e20f84b4819b 0x2122eac02b0861)) (q (w 0x7a2042c80709e2 0x2e4036877909da 0x6ce0b181b31dca 0x1776300866319c9) (w 0x1f822f0c0b1072d 0xed40dc45978b2e 0x85c7a089ba8373 0x49a0dcc3010372))) (q (q (w 0xf241fb8361109a 0x7a43ec848e87ef 0x179601089a083d3 0x20f22f3cf1f1e71) (w 0x72c6aa4235846a 0x11642958c128bd3 0x27a22cc9131392 0x6b44c1452b808e)) (q (w 0x3d5c409881105fe 0x29844e6823907ae 0x32aa2f6cddf118e 0x1b641c945ef8626) (w 0x189e58f81988c47 0xcca0e9c1d30809 0x18fe062862d8632 0x2882046c7930119)))) (q (q (q (w 0xb6c55d46418f66 0x19362258f5c85b7 0x38f2327c7b30cd5 0x1eac1a2466b8f56) (w 0xd0e3d78342868b 0xaa233ec7af1715 0xc8c29e42a98f5a 0x11f63c9847c8a7b)) (q (w 0x25ea2d6c7b50b59 0x2744c0468f813a 0x1b563088a128d83 0x3c4a377c5b31e91) (w 0x1e2c50146f18cea 0x1bfe3e8889a8df7 0x7a238cc5651d19 0x15ac70641e9877e))) (q (q (w 0x1cce1918b368e37 0xb0a15ac3c10569 0xf1412d42c38786 0x18fe3c8863e84b7) (w 0x3dd2227c669089d 0x1e445524741843a 0x4fe3c6813e8e8b 0x14e222ec3bf08b9)) (q (w 0x2747004539878a 0x1d4e04e8ab08ea3 0x3d62348c7c70d21 0x1e3c3894755875e) (w 0x1dbe3da8e5a8e27 0x1fd23c2c3bf12fd 0x154c07f4799875a 0x5c61de817081ff))))) (q (q (q (q (w 0x13d22a2c07d0a89 0x1e3421944f58776 0x95604e82548867 0x2fea3d2c7871d55) (w 0x1e544ec47b3813a 0x10fe04e843e8f6f 0x87a26fc78f09bd 0x164c731421f8f16)) (q (w 0x14ce1e185328f83 0x196a279c7a709e5 0x1e8409d465b8ab2 0x1f0e3c38e4e8277) (w 0xd5a236c78f08d9 0x1e5c36a4357875e 0x1bbe3c986ee8dab 0x1d120bcc22702f1))) (q (q (w 0x1a8c34847458aa6 0x1fd63c789988d23 0x1e9207fc09d01fd 0x158c64647a58776) (w 0x10fe3c5843e9013 0x295210fc7a1043d 0x189a406c0d3075e 0x23ec23c462784c6)) (q (w 0x205604e8084901f 0x277a026c0b70099 0x20d61e0881d8f32 0x7a241fc4a1111d) (w 0x1512426c5b70b62 0x36540dc8ae10976 0x1ee41d886b3042e 0x6e633883010f16)))) (q (q (q (w 0x298475785ed0d81 0x10fc46389bb1392 0xf5c04e8ddf0752 0x12521d4c7b90762) (w 0x2b241f94495807a 0x17b605d84708977 0x2904325875f0661 0x9a445388a914ca)) (q (w 0xec404e82f5042e 0x1b644ef48518f16 0x2a42bc7430db3 0x18c432788738062) (w 0x21d63068675110a 0x146a43dce6d141d 0xd02445c42d01c6 0x1f44531434181c6))) (q (q (w 0x224e3e88e08911f 0x1e5c4458a850015 0x2bbc2778dae9117 0x4d606d813489df) (w 0xba44dc60f1e79 0xbe40389cf013a 0x1e1c1da86b91b09 0xea65e283a8913b)) (q (w 0x2ab2450c5cb1c75 0x37ea451c7b90b96 0x229e1eb88a581f2 0x22d659280dd0015) (w 0x22e62fd895508b5 0x230e26e85931279 0x390c55780f70cb5 0x22e425c84c11186)))))) (q (q (q (q (q (w 0x10ec4b786f90dfa 0x7743cf87b90cc6 0x130602185590b96 0x1aac18084bf17f9) (w 0x3b41fb465b8cde 0xfde1e483f506c6 0xc045c88bc31bdd 0x1bf673b8af08df3)) (q (w 0xffa3cfc2f514bd 0x4f60e780c7027a 0x17a44548a411cb1 0x22e61d88a5f04de) (w 0x22044d088f100ad 0xec404e88a080af 0x1b6e36d87429143 0x26ec42188c91cb1))) (q (q (w 0x3cd23a1ced305f6 0x3b2c09381d9017e 0x233c5228b9d11e2 0x230e2b181dd0086) (w 0x1472072c0e50331 0xebc0a248b5916a 0x35320a2c1cf018e 0x15a25dc3d70976)) (q (w 0x2d845f881290436 0x321202bc1cf018e 0x231672c8f2b017e 0x23dc46481d919e2) (w 0x8c437e48d18762 0x20fa37ec0f914c2 0x290c0d48577017e 0xddc6098a710df6)))) (q (q (q (w 0x237c54a8a4114d2 0x2743dc88ed11de 0x6a618a83d10762 0x20fe0e780c719f9) (w 0x1a1c46bc6070c89 0x17e564805e91b3 0x23163c583b11189 0x6a246dc7db0f05)) (q (w 0x18c20d4c78b107e 0x1a1c735483f8da6 0x3cc205845891c3 0x19bc1ff8e3711ee) (w 0x1e7a205c55b0086 0x39642f444598432 0x1d0c47b88c9080a 0xec476982231376))) (q (q (w 0x3b922f4c3d907b6 0x179a47cc00b01ba 0x23ee1df832318ce 0x1d0c47b81cb07fd) (w 0x88c15789bb05da 0x102a0e5c3b11da6 0x312c2b985271afa 0x2a545348c131d5e)) (q (w 0xffc71b88ed11de 0xe841e887870f72 0x283c312855b0086 0x23e2157c02f100e) (w 0x6542db806d065a 0x16c42ef89ac8817 0x23ec24783e309ca 0x281451289910816))))) (q (q (q (q (w 0x21432d8a2113aa 0x15bc2e584c11146 0x4644038a0f0c4a 0x27f42b181dd0f0e) (w 0x28643dc889d13be 0x3b2a260c02f1456 0x21dc4dd884f034a 0x7747338a0d05ae)) (q (w 0xf641ed80430ac6 0xb5c17f826c834b 0x23c453488811156 0x158c0ee81a511de) (w 0xf2419d80430cde 0xfda0d2c3d907b6 0x158c08c81a506da 0xc8c01780430cde))) (q (q (w 0x103a0d2c7b50a4a 0x23bc5208a69118a 0xec401787b91a9a 0x28644fe84c1034a) (w 0x99408141a59456 0x1adc2c980a30e9e 0x2d546258ecb10ee 0x2a545348881081e)) (q (w 0x23b447788f111be 0x24c6a68e370a4a 0x27d41e883a1055e 0x1e1c3dc833b034a) (w 0x158c0ee8a2b1432 0x28e4fe802f0086 0x286405183a913d9 0x102c47d40a39456)))) (q (q (q (w 0x1a9405f88408207 0x386c47682250d6e 0xffc25d8e251c76 0x1e1c3dc83b10626) (w 0x6963d083d703ba 0x26a2132cf33005d 0x14115426d8fb2 0xfc443a88850c9e)) (q (w 0x6e445c8a250cbe 0x28c14a821705ea 0x283c2ad8057088a 0x27f4021878b0762) (w 0x300a0dcc02f1456 0x65447d8e4b084e 0x15c4ea81b913be 0x27f40218a0f0ab6))) (q (q (w 0x1e5c1ec83db0792 0x1bec34e81190146 0x23444dd8c4b0b1e 0x9941d8878b005e) (w 0x231454141b99456 0x7742b188c317e6 0x14943da836301da 0xf641b683b10372)) (q (w 0x28ac08c83c907b6 0x27f401780430676 0x205450241b98646 0x1af4354891e855f) (w 0x231447086fa8753 0x2a545208a691022 0x1e2c6a688ed11de 0x1ee40dc809d0762)))))))) (q (q (q (q (q (w 0x35320dcc02f1456 0x27d41e883a10352 0x6e6515802f0372 0x283a1f8c5930751) (w 0xbc51583b1114a 0xfde0dc89ed07ae 0x10e433a86f91449 0x18343d88c4f0caa)) (q (w 0x2e341a38a210466 0xfdc01780a313fa 0x2a5440886eb14c2 0xf5c51587b90f42) (w 0x1052051c1b913da 0x2d5462584a10ae6 0x23b466a83fd0f16 0x26ec4e480a31022))) (q (q (w 0x10fc5e2821f0626 0xf5c51583b10f72 0x28e0dc89ed0f42 0x16320dcc6d30c69) (w 0xcba089c54f0226 0x88c3aa421f978e 0xebc09e43f785fa 0x87e063821e8817)) (q (w 0x339a08ec21d0239 0x1e3c0a244159d0e 0x15ce0428a048983 0x177e017880913f9) (w 0xf0c7b283ad08b1 0xb8c4ea890113ea 0x177c579878f16c2 0x15cc27881dd0b96)))) (q (q (q (w 0x28c3ee80430cde 0x283c2ad88070c4a 0x116650c89fd005e 0x381c57880cd1c15) (w 0xeb411180aa819b 0x31c40e40ab8f1e 0x177e1e189d50ae7 0xbc0ee80a30782)) (q (w 0xecc06381728c9f 0x31941c889df02a6 0xf241eb89ed0646 0x172c2fb895b1132) (w 0x23dc589802f03ba 0x294c48085f712b6 0x28143278b2f0b1e 0x1f4404281dd0b96))) (q (q (w 0x201c31280a30fba 0x27f40178a0f0ab6 0xf4420a408588b2 0x2144fa839b082b) (w 0x20c2042c02f141e 0x2a409144598a66 0x5bc41d4533817e 0x156e14a8275078e)) (q (w 0xf140f7813d13a9 0x14cc2ad89df0006 0xec34682c90b8e 0x2d2c1ee88111026) (w 0x237c54a888106ee 0x158c6a688ed11e2 0xf443e2831503ba 0x28c1cc864f13ea))))) (w 0x156e017809d13fa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32038231518424479794610180),(23,1040408),(28,10330573044775949377541),(29,10330573038178879610885),(38,117661972979867),(40,1878069768117002260),(43,38387674813739331416694792),(44,47189459978138878384724701075998933008),(47,53337849506410090575361184745002336281),(48,9335106469518751998149),(51,846786653651262990050518360095),(56,222654191878160),(64,1788098384641884189),(66,14362935423),(68,8523849757),(69,119696643064055728278216736),(70,9335178527111715979421),(71,63477776521383864446304517546530381856),(73,572025879937925149),(78,119),(81,16913072255),(83,56826413320329801267052684),(85,4685927909965798154272),(90,619034704184649047666267979927),(96,414379549934452755),(100,65289410679057909309145233),(102,2576158201926037273334191726206998),(107,25388696716618210033680388),(112,175930249560093),(114,66498779238544706290942085),(116,84628054283725385901482004),(117,20669898772),(119,8707894651364685750405),(122,16624427273292065200537604),(127,423386199433461789),(129,65289853427952121523052701),(136,37782916828106973583392804),(137,41543364890752995782598201984075350168),(139,1004420376862843026),(142,20670357563),(143,9408695264887715373203),(149,619035913036677177452637946002),(151,9224444023324234522794),(152,4538385488073688842276),(153,1603340847951945796),(154,117108861247637),(156,77380587633871625771245612),(157,8377207161709642681213409225588791),(158,279256164661960729),(159,13134550210374361849861),(160,2064445),(161,72846230087339015459291276),(162,522451645326663705),(167,14227808343),(173,16912130073),(174,10404368998033204142101),(181,65289853522529363233710237),(184,68725315903517),(188,1139536612960870563),(190,73752444958323253211013275),(193,76473782561661419192287405),(202,102815948365981),(205,7140042078632064448836949584314400),(206,96725650673920767422775327),(207,1585317652275126295),(209,9335083928427649278085),(210,4686036000206622220313),(212,1445725307763384345),(217,4462595634781988683334969271156883),(220,8892375604549394137252),(221,12987016785232656932896),(223,609131183648982553635815882898),(229,4686036000205145743385),(233,1441184869328855057),(234,886400735277397600362400358435),(236,175925887180817),(237,1261056275853246481),(242,10805805208),(244,8043699253277296402579),(246,103367511405016790553763859),(248,8191345281055881388189),(250,1585318751787130912),(254,96716279444191900116074512),(257,207990550768935739068799688708),(258,77380587633871627650302109),(264,563005484463366204),(271,26598581802957867707473928),(278,15302230181),(279,1387164214594215956),(280,3383639),(282,1787959291253243908),(289,30829600855720030204313616),(290,6003868097409987370354217159262224),(298,1950122414487076919),(301,9335178535358053064861),(305,89070979195029),(306,16913170559),(310,74357608907455764484284594),(318,12282388538),(325,4612163451118267121680),(327,75566940623001157109244051),(334,9003074086690508021924),(340,1148548761561784510),(342,9445872508950931677341),(343,1736831),(344,119307279974472),(346,9335110950025614958756),(351,60755754297986471634763909),(353,9335038892430503157900),(360,124825649438156246720266278),(363,940872817863802688377819742224),(365,12215214247),(369,572020928310181920),(370,13134568226422339960868),(376,1657386792192180271),(379,90673421238057828436123665),(385,2535603292888878169754542287585316),(386,132503030833310),(389,16107577516),(390,1535791248299032596),(391,619044377066954498346044547222),(398,75566940623001156505264275),(400,124825391170226766032961571),(406,972894631258988677),(407,169328817504276),(411,563009331008929812),(415,1139528917520162844),(416,8117540287063193231493),(417,1148520721666203798),(418,1153061708111863998),(422,4612172453919609692192),(424,8449581680390569140357),(425,626472017302666779445414961302),(427,15975402810680161845277),(428,75566940623001156840775827),(430,27447902241),(431,74357498236005667501949093),(434,9335038892430503157908),(435,175930249560109),(446,11363716813695129935901),(451,169332575715373),(452,2064501),(454,855787295844155546),(457,9445872510601272975533),(465,169332575789101),(468,1837537374759501869),(469,1711436585662636061),(494,1720444884563222559),(496,13422633063),(504,1837537374759526445),(505,1387172460931506212),(507,508962286250205209),(508,8449581680390569533588),(512,25389102585522427514757138),(517,34087276617753),(519,14611532742964030513212),(522,572004985458876441),(523,1531272257522401299),(524,11953940565911115702281),(527,71334740861516989435314309),(529,9445872513899673854140),(535,66497856833785376934142085),(537,3726638666391285547013),(538,1130535463905878190),(539,76473634906640188268044466),(542,63775835570221),(543,238052656529463),(544,21475205152),(551,463926291855761430),(552,5192923331761572853466408125366472),(556,5213208218151997373787435882209437),(558,76472638606797828695203973),(565,76776124629475524869587092),(566,93091014622870604204974096),(567,119311374540937),(568,1139531116745236628),(571,117108257234972),(574,1139539913710534820),(575,1148557009375518910),(578,132507057823962),(579,33853944816854227697106988),(585,61964864585039088589013125),(586,2693472354183590068233),(589,102762974708232082422341652),(594,1333127619021299748),(598,9003078578194030895252),(601,8154384221869138354346),(605,4685995445268041203737),(608,454897650916106265),(622,12618104421207048380486),(623,31435797993673398776422436),(624,14647120165776485146642),(631,574473397201542202150675054745),(633,3247018808627396272159),(634,563005484932939821),(635,14648101966986315333636),(637,12544200349672429617172),(638,9445872510601608519837),(639,72846488526425624830746772),(641,4132561623150479638565),(642,309518863766161922952679604268),(647,886400735498763035597200678959),(652,139103926198300),(653,990910679573102740),(657,1711436585663037499),(660,9335052420825262547101),(661,62870636594534725597626501),(662,75566940623002805772632227),(663,32946327961800136819097604),(664,77380144857966264442298513),(665,10330573015638555697171),(667,61662153618388800360366224),(668,1153060609203740829),(670,1040434330542137494),(674,2804112281281264459785),(675,396350853746950161),(678,26598655643977357805666324),(685,13423321215),(688,55531042054169),(697,94560147709977),(700,124826092304153396034289690),(703,70730314827175176548343986),(706,74357940935343790536409266),(715,114852565098911131306205244),(716,14020088509750462349341),(725,14020088508100255383581),(726,999917878961954963),(743,72846230087339015056490629),(746,954875284611965069),(750,13134604257418516668461),(751,9334903784442486325273),(752,75564874330933331311632531),(754,218257689042981),(755,70729687574825176061591709),(756,4686036000205212852249),(758,1139531116745236501),(759,1387155418501275673),(782,2535561198393480275393586401869874),(783,8449599696438547783828),(784,132507057733676),(785,9445872510601608519853),(787,544750443182392329141432295570),(790,1387172460931219475),(794,1062977070777794724),(797,8560226109437932511365),(799,169330495422483),(800,16577388646),(801,8634107672321068671133),(804,9408902456312050704557),(806,125351909728329),(808,132507057823788),(811,1071984270166769830),(816,3726521556305816264724),(821,1148547113099509926),(830,1148520721598955670),(837,118789948762398451393273888),(839,170428463505446),(840,126941380505638513257439277),(842,77380661362296176107815099),(847,107598678099292685909925924),(863,1396172513494917175),(864,170428463505430),(874,1031441426414936227),(875,77380587593335931865243849),(876,139104396091436),(877,77380144830929271703077037),(887,1139536614504374429),(888,8892371100950303678637),(890,8523364151435908800665),(891,3136153676807193927696),(893,208915733127276),(894,1022574139008421547254860931097),(895,9334908288042517373082),(905,486445391383330866),(907,1396170314471628838),(908,8523364153085176242329),(909,9002970490153102155909),(916,76473634987717077598093490),(921,9224218816401340883101),(928,486445391383289904),(930,186922815889437),(934,108863932801097),(935,427414925790639929054041973843213276119063),(936,279253416688222230),(937,26598655675502555197259796),(938,26390695223321),(945,130568490055422470280331314),(951,7932955736791659593860),(953,169327206834196),(962,463042169349179571497212215443),(972,3020161044),(973,187470759362580),(974,8117540287062857687068),(975,3837193008050656772104),(978,1711537191580901421),(980,95668317429913),(985,279256165937102880),(987,5192923331760982463072209833967816),(992,309520677413078201336492245052),(993,14020912673430744367133),(1009,1711436585126035516),(1010,15385147566806989766692),(1011,77076917049169904617586839),(1013,15436439719),(1018,59380540940347),(1024,1153060608667254972),(1026,93394131665626430660116500),(1029,619044377066954498346044555447),(1030,1387172462609227805),(1031,534852968530387177594783252633),(1035,103367511432038939215175702),(1038,11542986772),(1039,633902378027508749007809142960),(1043,1153061708313116862),(1044,9002979499001893167261),(1050,1139514622123180052),(1051,213862125879372),(1052,216056316706820),(1053,27202085455049552476389380),(1054,218255339962372),(1055,73753367372096930460573892),(1057,217706389553168),(1058,213858098855952),(1059,224853215133712),(1060,3449173),(1061,3481897),(1062,8154420250116200046739),(1064,4612154449418181255206),(1066,3252489),(1067,77380587593332631719510060),(1069,3219725),(1071,1441214007192510511),(1072,3350797),(1073,747653619948109896),(1074,215507366297616),(1075,128451984121095870547787811),(1076,220455168622608),(1077,9445818464107210014865),(1078,59485346408086460724119711791028879376),(1079,128452426897000134244384806),(1080,97318457319579),(1081,108312969625746),(1082,604187585659801015770750050450),(1085,959375584563241046),(1088,3449113),(1090,9003096605238333579428),(1091,153936527073305),(1092,3219739),(1093,8449599696438547464345),(1095,1139536614571597997),(1097,9335151509363249078445),(1099,3514653),(1100,3547421),(1101,9003096604688644874404),(1102,563017030408970265),(1103,958549),(1104,572025877991768089),(1105,4686036008453228126237),(1107,572004985458843673),(1109,3449129),(1110,2531625),(1111,202317723713609),(1112,3547433),(1113,3219755),(1114,73752592536779443454361757),(1117,3416365),(1119,3481901),(1120,3547437),(1122,218273728667673),(1124,3547445),(1125,2535603292889062664220725840674864),(1128,15975452393712409632793),(1129,2547993),(1131,108203214782565496453390406),(1132,108203214778061896826019910),(1133,74357940935341590908985522),(1134,3547447),(1135,3383611),(1138,3547451),(1140,38083487868852574695440400),(1141,1139532766214004890),(1147,3547457),(1149,7527127368819316990109),(1150,3252549),(1152,121504357056540),(1156,19608222541185615862841066156418711620),(1158,3449161),(1160,3514697),(1162,131403519107230),(1164,217710416576588),(1165,175926021677101),(1167,224307486343244),(1171,4279914868569270419488),(1178,4612068861783136567316),(1180,1387155418501120025),(1183,2109625641027444592700024500305942),(1186,3481969),(1187,216061149134924),(1189,9224214310602019152016),(1194,2892105),(1195,3514721),(1196,3252585),(1199,3416421),(1200,3449189),(1204,2393604140929073032062179803185200),(1205,3449191),(1206,547235693063366998711170474132),(1214,76472122102460217629507717),(1222,990909029164671124),(1223,4320608862524291282464005604655240),(1224,1085496718316232877),(1226,124826092412252981700476978),(1229,8707894651364685938852),(1230,11437512780695071825939),(1231,3800484176835083894820),(1232,26642636804),(1233,8449599696438547857609),(1234,72845197015620544632070284),(1235,1148520721598988442),(1236,75566940582470409327886514),(1238,8191345281055680061597),(1241,2548021),(1247,38388006981259838114684976),(1253,164933992292394),(1256,1278013),(1259,65288783381671362860032133),(1264,16912842813),(1277,131956697792617),(1280,93696104699460626340290579),(1283,76776124724064311653662893),(1284,1333122671084617736),(1285,130307497607341),(1290,4280153588487384653860),(1295,9076798001594171441305),(1300,175925887344665),(1303,56826413405896542972796983),(1304,175929444253741),(1306,12986917703841965408285),(1307,12987016783033096470557),(1308,108203030288100962167349295),(1309,1139539363418030237),(1310,139103926198429),(1311,584365431650461100515561529484),(1312,3416373),(1313,208915598639163),(1314,3449141),(1315,3911115109376611991556),(1316,105015844192401),(1317,3416405),(1321,139103926198485),(1322,1387172460931506196),(1323,3481957),(1324,2924853),(1327,3837193009699924213768),(1328,3383607),(1330,3383655),(1332,3416445),(1333,3121473),(1336,169333179768852),(1337,3514709),(1338,3121461),(1339,309521886338974379356543475732),(1340,1387172463683010610),(1341,11363716822491222917165),(1343,217706389577757),(1344,1387172460931465261),(1346,9003002018649833939091),(1350,76473782561670215822180509),(1351,1441214007192297497),(1354,3383679),(1356,15384998937023700500500),(1358,194067829227552),(1360,9408839395470833500310),(1361,309521886338911328963639345184),(1363,1445707163607171104),(1364,37783211994021603643359264),(1366,4612235521359910469661),(1367,3911115109377417396240),(1370,1004422574141300882),(1374,119310501748822),(1376,7859114700806403817619),(1377,69219378967641615043338372),(1378,119310501748820),(1380,2629941),(1381,270242368337477652),(1382,9445872513899338105005),(1384,102762974703728481855021076),(1385,10478313601414578995212),(1386,139105067049173),(1387,21475344429),(1388,9003002020299303198868),(1395,21762361988639290457923588),(1396,175929444253756),(1398,604185469892033728732838142116),(1399,8560320698775009566884),(1401,1867813),(1402,14020088509750529458235),(1404,619044377030187124733630783666),(1405,1148547663124029610),(1406,15302557813),(1407,9445881522748867313884),(1408,9445872513900344877253),(1411,9003074085041173471428),(1412,522449995589484564),(1413,75564800543957035869487248),(1414,1736821),(1415,12550824068),(1416,16913170549),(1417,21475344413),(1420,9445872510601608790204),(1421,16980598988),(1422,49852094148566569341403767552728121356),(1424,9224218816401005355167),(1428,175925820317725),(1429,140200551866512),(1430,11585104750433446322202),(1431,9372085537604500160700),(1434,8707908163813708046537),(1438,1711436584052031539),(1440,1607848842672619556),(1442,4538367472023697326116),(1445,94905362591999278646181930),(1446,17047478427),(1448,1148550411634647238),(1449,11400650854583919018044),(1451,1657386792527921169),(1452,25993897523213369436422148),(1453,169328817578004),(1454,169332575789092),(1458,73752592536779443454714057),(1461,9003096604688644874436),(1462,3121463),(1463,9003002020299303198916),(1466,1053968221517553861),(1467,1040457422299799716),(1468,1139531116543770772),(1469,125905692565650),(1471,1387177408062660644),(1475,10920936417926702301220),(1476,14020088509751603519548),(1478,1396172513494884402),(1479,1040457422434017446),(1482,9335110950025413558412),(1483,33618195315699561233697301178373920229802589585456),(1486,3514649),(1487,119859250946199),(1489,72845824258969394251808908),(1490,12544182333624451366937),(1491,2535588436701712380468724194795568),(1492,2393557092557860895820887300947988),(1493,9076626847213795401767),(1497,1531279404348022813),(1499,93393799696299496032469028),(1500,7969961829224420925593),(1502,16980598910),(1503,34156213156227836159590432),(1504,12987016785232858259488),(1508,2535603292889062655211325952065584),(1513,169331569123348),(1514,1387177408398204964),(1515,93394131665628081068408852),(1516,3210003717242388611097),(1523,12101532535098123534353),(1524,117659959255191),(1525,73752592532275843827310740),(1526,1396180759362191382),(1527,169332575789076),(1528,287228687696074232038819004424),(1529,26598581857001062967459848),(1532,73752592523266994701131924),(1536,8375812720143709257879),(1538,8389304345),(1539,27808540860944496229498900),(1542,9039976579837957054662),(1546,9408942992007232037030),(1547,131403183644834),(1549,77078097856988695796269234),(1551,9003096601389707141321),(1552,13577312604388730675248),(1553,103367511405016791560798230),(1554,1387172460931506221),(1556,8560284664479895593158),(1557,9076793500193768792262),(1561,35062685916797949851238420),(1565,9445872508951737442492),(1568,842271548220088461),(1569,1279091015596326932),(1570,170431215026231),(1578,8892375604548789969060),(1579,75566940623001156505100451),(1581,131956697071653),(1584,9445881518900375281854),(1585,8670825501388973645981),(1586,8670825501939333521581),(1587,8670825501389309190301),(1588,37783433390979285176844308),(1591,9076770979996205891679),(1592,71032730632416633300484259),(1593,1148547113166889158),(1596,74356870862036485904154771),(1597,107598678076773038303895588),(1598,8449410519962276364451),(1600,477431043625099282),(1601,9408965512754617630815),(1602,1788098384641884180),(1603,1148548761762881719),(1605,8781695141208057897161),(1607,3246897199340950069253),(1608,13577312604388730732589),(1610,767558489956258392607069175812),(1611,139104127500461),(1613,139100905775148),(1616,4169441591702319382558),(1617,77380661420849021799080155),(1621,1387155418501234713),(1622,1445719256087281709),(1625,9335119983066211024940),(1626,61151911480016112704244389577857826862),(1627,169330495414297),(1628,1333127617007878169),(1631,16980549732),(1632,881516070392496665598707925012),(1636,14020088508101262155836),(1637,4685950428514966118446),(1638,224307486367829),(1642,175930249977918),(1645,73753182904656193365024901),(1649,1711436585461456956),(1654,33853834064321745101848592),(1656,217711825641488),(1661,9445881521099398504607),(1662,572020928310149140),(1663,123322977940653436698058772),(1664,147891428212812),(1668,1153060607123480733),(1669,1139539913710731452),(1671,9003074084491283243209),(1672,11400484171913575448596),(1673,12544308437712955416596),(1675,14647174191377277050914),(1676,846786653983331405525146026057),(1681,973128469445687188618243383332),(1683,139100906020908),(1686,8523427204579471048866),(1687,9335178527112722612397),(1688,175925887459375),(1689,1441184870067068953),(1693,15053110678730052517934),(1695,2292187135104995111894308496736260),(1699,139104127590618),(1700,9445872513900143747292),(1702,175926021685273),(1704,4949504701725016120719537022992516),(1705,9003074083389556687011),(1707,11437512784544503578671),(1708,10920940896237092446243),(1709,9408938480160462266546),(1710,9003074084491283210404),(1712,153937332346902),(1713,9408970009756571443397),(1715,1071984270166646947),(1716,8892402627246401446051),(1720,3726688208735562776580),(1721,9445881518900375281886),(1722,99136086636479396654424132),(1723,1022575349041176431039519277106),(1725,1333126519576715300),(1728,13134604256868827963437),(1731,56494542842844044950808013286899089424),(1733,1062977070777917636),(1734,8117540287063461625989),(1740,1715935233729511460),(1741,131403854700706),(1742,175929444237329),(1743,169882935853115),(1746,1720444884832075863),(1748,2892057),(1749,77380661420849021597499567),(1750,1022435876964696212),(1752,26295833830209098598187012),(1753,12282388612),(1754,46732600016925),(1756,16912957501),(1757,463918595274367001),(1759,3166831054731319291781066349023288816226664452),(1760,26599504347337031850074117),(1762,128654404575399),(1763,9224227824150619857043),(1765,72846488485888830138253452),(1766,11843372712352948256828),(1767,3023169),(1768,51509978373941032304083220645420351492),(1769,175926021685279),(1770,175925887426591),(1771,73752334255334215747051668),(1773,1053963823135424669),(1774,139103589531709),(1775,169331569164343),(1776,10330573013989154013204),(1777,8707908163812835106949),(1778,93394021102272623158116402),(1779,1878047777884618777),(1783,175926021586969),(1786,279805582334304714428468559919),(1787,111225344864159682825420845),(1788,507612242114560930430376452229),(1790,1657386792661884976),(1793,886400735498763035597200875593),(1794,4949492321115697447297210518143141),(1803,103367511432038939215175750),(1804,22971287808256118655918084),(1805,4279923881266217426964),(1806,9002984002601856040981),(1807,12987016786332369887264),(1808,1040435979809480854),(1809,1441220604396437549),(1814,812122821726039217393512292360),(1818,1157556508693053598),(1820,1950122414352777252),(1821,38388006990259340922290201),(1823,14020088509751939129404),(1824,7707625169460474244519336627019806),(1828,1333127618887024678),(1829,117108861280405),(1832,881506399539432153216383942692),(1833,9445872513899808121045),(1834,6247269378149413246612630575120388),(1835,15385147574504174944281),(1836,1788098385245667353),(1838,1490995),(1839,2535588436701712380475322606780461),(1840,3911137633424881598480),(1843,21475328017),(1844,96717976684279712333619248),(1845,119697676230361338971242556),(1846,968391031162069145),(1847,1711436585662898236),(1852,105015575634082),(1857,2029317504987400634372),(1860,175925887369241),(1861,14020088509751536091181),(1863,9445872513899338367164),(1864,9076883580983483097254),(1865,1085496718316462281),(1868,9335115478367811158212),(1869,9335115478367945400516),(1870,1139543212379906244),(1871,1787984579886465028),(1872,881506399539414137166392426532),(1879,1711436585059000380),(1883,1261048029985841172),(1885,139104396091610),(1887,14020097521899197136925),(1892,8117526769666905841817),(1893,153936527040532),(1895,77380661420849022000152751),(1902,56825417187140972093513861),(1906,66497819940297229112336524),(1908,1585317652275470353),(1911,71335183677956398759051412),(1912,2892085),(1913,77380587633871627247984828),(1915,1711436585125912636),(1916,14160674900),(1917,391859900852355101),(1920,1391681011582730300),(1921,1711498158918041660),(1922,10330568524683446263828),(1927,109961968427140),(1931,1333127619021160484),(1934,14611262491248032088094),(1938,66499000599488434212601996),(1941,26642522130),(1944,1711436584656150588),(1946,25993897577256564964868112),(1947,77380587633871627650687164),(1949,8080529691580627828893),(1954,940872213290279995905092771844),(1955,8449599694786998206597),(1957,1031445275377049801),(1959,114859316620752907951112212),(1960,1878069770264739860),(1963,454897651251863600),(1968,131956832239721),(1970,66497856896817626956333100),(1974,169337005318164),(1975,1139541012484030637),(1979,69219046800125506727731340),(1980,77078097884011944036024486),(1982,71334482607099957166186636),(1986,100067236438181),(1991,9408979025752724644060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2486087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd460085430cad 0x3714401883106d2 0x305c52984230c32 0x1e541c782070d32) (w 0xc8c3da84370fa2 0x1164684420789c6 0x4f42e189d51202 0x27b410383c90156)) (q (w 0x28643c782230976 0x1e5427887dd100e 0x2142ad82af03ba 0xeb414a802f0146) (w 0x10de2b98900810b 0x201c14a8085165e 0x7743e884f10fba 0xbc051855b055e))) (q (q (w 0x2a544a9808e810b 0x15c43e88810e8e 0x264451080431d96 0xebc06383931062) (w 0x294c48086850d9e 0x2144ef8a070b1e 0x201c3e881dd0ac6 0x156c4fe87dd005e)) (q (w 0x28c157879509e2 0x20f42d1891880af 0x11ac50c40859076 0x2d74197878f0176) (w 0x17f42c7808503de 0x1a3416485c71996 0x2044409803b0a66 0x255c1bb8b4b07ba)))) (q (q (q (w 0x237c54a8a411102 0x23b447788f111ea 0xc540ee85631a9a 0x27d41e887c50736) (w 0x2742ad82af00ae 0xbc40380a313fa 0x15e56484408077 0x1014236807f15a5)) (q (w 0x26ec47788c91132 0x31c2d28ebf1ea2 0x21620a89f480ff 0x332047c7330229) (w 0x28e07c85590b96 0xf641ed81dd00fd 0x33659e834880ff 0xf241e888fb13e9))) (q (q (w 0x72e2f481ca822b 0x10542c781b313e9 0x7743dc81191546 0x228c4ea85cb005e) (w 0x156445141b39456 0x26841058e388593 0xb5c67880331376 0x5840f3807b0092)) (q (w 0x2c0cb8199001a 0x392c0d9841b00da 0x6541df81150646 0xf644ea89f50b1e) (w 0x228c20a8aa307b6 0x159450785cb1142 0x1ee401d81190aa2 0x27b41d8878703ba))))) (q (q (q (q (w 0x277c13284f1034a 0x1260178a2b0396 0x1fc4fa810313a9 0xec43c383c907a2) (w 0x99427881a513da 0xbc51581cb13be 0x2bcc72b40498092 0xec402483ff11de)) (q (w 0x77451587b91432 0x85c02f4049805e 0x2741d881dd0882 0x28ac1c482c91142) (w 0x1a1c243405f805e 0x17ec37d8da50e3e 0x17c4ad89bb1392 0x2a8c2d0859311a2))) (q (q (w 0x159450785cb1142 0x9943dc803b0aa2 0xec430d802f03ba 0x1fe1c48a2b0092) (w 0x3872044c0891455 0x13c402f87991df2 0x10843cb802f03ba 0x1fc132803b0092)) (q (w 0x20a41368dda80bf 0x283c77c87b51e96 0x456191879709e2 0x2754081805f13bd) (w 0xf241e889f50112 0x27d202fc07f04ca 0x24c0d489d5022a 0xe2402f88a107fe)))) (q (q (q (w 0xbc0ee82650076 0x17e51580490762 0x163c5108b3d1719 0x3d2c5308a690276) (w 0x23b447785c30aca 0x229c6a68e3b141e 0x17c4f683d70f42 0x28ac13280490762)) (q (w 0x2c6a024c03b005e 0x1e54503877916ca 0x20c41fb813880bf 0x1e540178807144a) (w 0x1fe02487d1055e 0x172c2fd81f50989 0x20d402440898ab2 0x73c0638cfd13ea))) (q (q (w 0x24e50c878f005e 0x211450789210111 0xf241ed8957040e 0x4f446782fb05da) (w 0xa5411183391596 0x12401d844b100e 0x1fc38e83af055e 0x73c0638cfd13ea)) (q (w 0x24c50c878f005e 0xc1410582b48113 0x31941e483e3027a 0x2244ef8f6514a6) (w 0x27d403f871d0126 0x1e3c1d780c719fa 0x1243ee802f039e 0x1fe50c82af09e2)))))) (q (q (q (q (q (w 0x27d43c7822305c5 0xbc0ee80490786 0x170c1e480aa8113 0x3aec27289ad1e76) (w 0xc8c68488031062 0x88c17189f50fa2 0x1e5440380890f1e 0x1fc48089d51432)) (q (w 0x1243ee82af09e2 0x372a044c02f03ba 0x1fa458d841b00da 0xf1429c8a071062) (w 0x2754480808913be 0x1f7401d880700fe 0x124157879509e2 0x283c3e8808480ff))) (q (q (w 0x1fc4038f4b165e 0xbc01d8049055e 0x10542ef89f4810b 0x12414a81dd141e) (w 0x2072044c3ad005e 0x1594271851f0176 0x77421087950112 0xec02482af00fe)) (q (w 0x212044c295005e 0xa541d68089086e 0xabc0ee84f10fba 0x294a044c02f0092) (w 0x283c1058f4b08fa 0x27d41e88415027a 0xbc1e283c113aa 0x108404489df1bba)))) (q (q (q (w 0xabc27880490076 0x19ec418409380fe 0x2c6c3078acd166a 0x24c04285b514a6) (w 0x2244ef86df1bba 0x12401d880700fe 0x2faa03fc2af09e2 0x386c5078ef90176)) (q (w 0x1e54278803b114e 0xf5c0178049055e 0x27b4189878f0732 0x514480408580fe) (w 0x1f74017878f010a 0xf5c15784f10092 0x277a042c07f13da 0x147402f80bb0cc2))) (q (q (w 0x28c5078ef90aca 0x1e54278803b100e 0xf5c0178049055e 0x21403f89ed0f42) (w 0x17c260890080bf 0xabc27887dd005e 0x1fc4f683d70092 0xf5c051802e80bf)) (q (w 0x283c03f89ed0f42 0xec02f8a191e96 0x82c09e4085855e 0x214529890108fa) (w 0x17c50c84211bba 0x13c403f89ed07ae 0xec02487dd055e 0x71c202402f805e))))) (q (q (q (q (w 0x12606987728077 0x2dfa02fc41d0371 0x1fe41e89a10426 0x1fc06a8221065d) (w 0xc546f28a70810b 0x24e70286328113 0x7a2051c4af0ba9 0x14da055cee500da)) (q (w 0x65c0c9806d00ca 0x4562f289388207 0x332209dc7bd0b2d 0x1e2409d413d8b4e) (w 0x51635e87e28277 0x16a0d2c6971b89 0x6614d82990032 0x2ad20a2c5a70289))) (q (q (w 0x282c4ef41a98b0e 0x155407c8d108367 0x2ea20dcc0cf0bde 0x3a20e5c1a10356) (w 0x3d4447740e98342 0x72e0d781ca840f 0x1b6a132c36d0685 0x27da136c4c9060e)) (q (w 0x5ca14dc7cb0fae 0x174c29442af8b3e 0x83411b8320856b 0xb266d485f6841b) (w 0xb5e34b82df0e29 0x17f2102c82d0409 0xc5c5ac42e38986 0xc864d08de685f7)))) (q (q (q (w 0x180c206845509bd 0xc0450c84c5043a 0x2ef479d848f011a 0x20c4228921005e) (w 0x28921e0c3c30d0a 0xf043b682050602 0x7d434589d50786 0x57c2e882af0bf6)) (q (w 0x21944238889129a 0x2ef420289f50106 0x225c1898bf1005e 0x344c52288f112ae) (w 0x48c078879114e6 0x33c2f788cf173a 0x56c1e583d307aa 0xc8447740f18792))) (q (q (w 0xf7c6ce803711ce 0x2c2201bc02f11d2 0x3a43c880370602 0x32aa01bc0cf0252) (w 0x23bc520863f05f6 0x35da0facc8f080a 0x231c6668a210f8e 0xc6426d80c108fe)) (q (w 0x3cd44748a250c7e 0xb040418037108e 0x3a4091812903ea 0x1e4406783c9005e) (w 0x2bca01bc09d02b6 0x291c342848f011a 0x2e941e18f3b0042 0x1d8418b89f513aa))))))) (q (q (q (q (q (q (w 0x344c2cd859f0622 0x18fc49c8cab196e 0x21fc5208a4b1532 0x1e4406783c9006e) (w 0x3c4017815b177a 0xab43828a3c806f 0x2332074c82d1046 0x854302833510ce)) (q (w 0xa0403c807b01ea 0x28bc1c7816104e2 0xcf418983d30792 0x19247b08c3281e3) (w 0x123c5ca86cf0416 0xcf4078876d04b6 0x1a4006831307ea 0x65400581a31432))) (q (q (w 0x27541cc83c9023e 0x277c1cd89f5075e 0x29045e940f1875a 0x3c407ac12310fe) (w 0x68c50c80e9056a 0x27d408f81950016 0x1eb41e489d513be 0xe6c1d683af0732)) (q (w 0x2ef43c880cf180a 0x3c601b802f02b6 0x17ec4fe84b7083d 0xb2c72441f59c3e) (w 0x254c0fa81af11d2 0x48c44188811096 0x289450c826501da 0x234371806d00f6)))) (q (q (q (w 0x3a408f800b0b76 0x27d40ca88fb1296 0x4644f689d513be 0xeb41cd80f10792) (w 0xdc1cc83f5075e 0x56c5de80cf0f5a 0x157c0ee8a0f005e 0x23608c8264806f)) (q (w 0x48c07681b913da 0x3c601b8555019e 0x7cc557857506f5 0x126c67f89950c16) (w 0x237c5398db1108e 0x233c6e08c070106 0x32dc18a8b09118e 0x4a407889f5079a))) (q (q (w 0x135c0e587910246 0x33c01b8555013a 0xb0447383de81e3 0x32dc5688405022a) (w 0x290452588f11956 0xbc078887f1102 0x27426b81cb0f22 0xdc0dc80cf0aaa)) (q (w 0x27b407c80f481e3 0x23207ac555019e 0x68c50c80f5011e 0x27d46e381950016) (w 0x2ef408c89d513be 0xeb41cd8525005e 0xf240788399075e 0xde0ee803702b6))))) (q (q (q (q (w 0x23658086dd1d35 0xde01780371459 0xd82047c02f1459 0x17bc4f640f187ca) (w 0x2263df808881eb 0x44a08ac7a70df9 0xb42089c4e90ba6 0xc544f1411f84e6)) (q (w 0x23c46a641b98626 0xdc4fa8cb7148a 0x23bc52080f48397 0x99207ac0371a9a) (w 0x23c44408d6101da 0x4640e580f51a9a 0x3aec40f40f5806e 0x2cac76741cb8ba6))) (q (q (w 0x32fc51541f380f2 0xbc07a8a2c83eb 0x13a42e9854881eb 0x77407c8752842b) (w 0x9962aa80cf006e 0xe44f683131929 0x3b453088810686 0x151c2a688ed11e2)) (q (w 0x28940ee83011bde 0xe6401b82050abe 0x274017815b177a 0x27d408c836d019e) (w 0x3db201cc0f50736 0x23bc0768a410686 0x77418084030a9a 0xc1426581ca840b)))) (q (q (q (w 0x28f41f48b2b1ae6 0x289441682ad01d2 0x2ef401b855f040a 0x4641b680cf005e) (w 0xe6c4fa83ad13be 0x15844fe876501ea 0x56c3ee803903ea 0xd0c1f280b4806f)) (q (w 0xdc507826513da 0xdb44fa80390eda 0x3d41cc81190736 0x2744017815b177a) (w 0x1b1c4ee403781ea 0x64a01ccc971966 0x18e2067c1970122 0x89474f40e99416))) (q (q (w 0xbc01b8a2c81eb 0xccc05f807e806f 0x56e3e58f8e80ff 0x72e3c7822307e5) (w 0x39aa03fc9a100fd 0x1ba2102c9190f7a 0x3cdc21142258962 0x29d453842658f2a)) (q (w 0x26e47a742739486 0x310c44a8897148a 0x2dd441f42ad834e 0xeac53580e0856b) (w 0xefc05a42d18796 0x1f5c19183e50686 0xbee1938c78816b 0xa72190c32b0bc1)))))) (q (q (q (q (q (w 0x1e3c50d429d8d9a 0x190c28e43358f16 0x16c479243c18a3e 0x22d42db857e87a3) (w 0xc8c0ca83bf18ce 0xf4c1768e2287af 0x1fc1108e5885db 0x88610e826e80ff)) (q (w 0x5f20d6c1ad0d81 0x13940b6417d8ace 0x1f542c6416d89ce 0x1e0a1ecc4e50b62) (w 0xf6e2908c1b1ac6 0x1d5c477895f0c55 0x86435c889d1452 0xf2c35f43dd8f0e))) (q (q (w 0xf8e7458e6a87bf 0x3de21fac7d10ffd 0x1fac33e43f78f56 0xecc2024415934e) (w 0x724720441d83ae 0x107e2cc83fd07fe 0x246221bc6ed11ad 0x115674587e30b42)) (q (w 0x1f8425088d9090d 0x1ebc07844598fbe 0x29a459e834681e3 0x11ae47688ef14c2) (w 0xe42058c0b10721 0x2cac0f98825037a 0xe44151839688db 0x126e29f844488ff)))) (q (q (q (w 0x3c12257c78f14f5 0x1bac39144bb818e 0x131616e869a8983 0x9a2264c43b127d) (w 0x1d7c1814529842e 0x4463c381110262 0x1aec14f849f05c9 0x8be1d6822e8263)) (q (w 0x123a181c7d31b55 0x6e4198449f8836 0x2abc72081d28373 0x74e71f85990b56) (w 0xd2c1a381ab0201 0x65c62081028203 0x2b54132410382ce 0x152a132c7951632))) (q (q (w 0x2462083c4eb020e 0x51674581450276 0x87a299c0bf0c59 0x3d472c421f83a2) (w 0x1f841f887de81eb 0x1e5c3be80e887e3 0x14de5058d5281d3 0x39229cc59d09e9)) (q (w 0xebc20240e580d2 0x101c172453f83ae 0x143407445438d3a 0xb4c14940e989ca) (w 0x9404f42a18542 0xb4e33d8b34813f 0x210a286c82d15fd 0x1e545464547918a))))) (q (q (q (q (w 0x7f673381fc8a97 0x13be210856b09dd 0x291431889b51e05 0x2ec071832f1586) (w 0x1fc1f1454d8f2e 0xf8e18a837a80ff 0x155627185670a39 0xcc22adc84d0325)) (q (w 0x224a2afc315074e 0xc0474445618f2a 0xeec3598e5e8ae7 0x165e180853e8aff) (w 0xf3c1e6828b1485 0xf161e2854a8517 0x2f022d3c59d15e9 0x2f5c52a45c7953a))) (q (q (w 0x8a431c45cb8f22 0x88c3578c7a8ba3 0x3352257c78f095e 0x38c6c645d58796) (w 0x1fe1dd807e8bbf 0xe32089c7ad0225 0x34c60345e182f6 0x1a022f2c313075e)) (q (w 0x19d451045e98c7a 0x111e31e84468bdf 0x1122128c63d04a1 0x183451044498c7a) (w 0x18163098a208c07 0x2882305c7091441 0x1964510460d8ca6 0x186632a8a208c27)))) (q (q (q (w 0x2882312c6571441 0x18f4127462d8cba 0x94e31e8252849f 0x2882321c6791441) (w 0x18f433f464f8cee 0x19563d88a208ca7 0x288232bc7ab1441 0x1c0c51046158c2a)) (q (w 0x196e3868a208cb3 0x288232ec7111441 0x92451044438886 0x92e1258a208493) (w 0x2882123c2471441 0x2e5c5104661971e 0x19de5bb8a208ceb 0x288233ccc151441))) (q (q (w 0x31cc510467d981a 0x1a0657d8a208cff 0x2882345cd671441 0x3574510468d9ad2) (w 0x1a666878a208d2f 0x288235fcb511441 0x3a7451046c799f6 0x1b6e4428a208da7)) (q (w 0x288237cce911441 0x34b451046fb9d26 0x1c0e7108a208dfb 0x2882384cc8b1441) (w 0x264451046f58dea 0x1bc63788a208e1b 0x2882388c63d0fd5 0x2c1c510466b8cd6)))))))) (q (q (q (q (q (q (q (w 0xd161a28a208e2b 0x2882324c6491441 0x14f4510471f8e52 0x1c6638c8a208a7b) (w 0xc3a1afc35f1441 0x18f4405430f8c7a 0xd4e31e83528e47 0x2882228c4511441)) (q (w 0x234510472990ea 0xfde1fb8a20811b 0xb5a20ac63d0829 0x31c6f042d78c7a) (w 0x1cce2148f7c8c7b 0x9323a1c3b916b5 0x12c42ef475385aa 0x138c32a87828bbf))) (q (q (w 0xa140ca812a8ebf 0x20c573412b8012 0x6ac5c38a090582 0xc4c04e834b188a) (w 0xb40734083847a 0x105c06a8d708583 0x5ae0b583d6882f 0xeb461288ad0949)) (q (w 0xeb425743d7842e 0x14a617c8528895f 0x11402d885b10a5 0x1e863c98ef28ee7) (w 0xffa041c4130105 0x152a0e4c3cf0392 0xe9419847ab8786 0xc943c147b1862a)))) (q (q (q (w 0x20823dcc6150c82 0x110c08347c58c16 0x1f7e43e81268f8f 0x1e0a3f4c78b0a45) (w 0x180c1fb47eb8c06 0x184400548078bde 0x12ac25384809013 0x3c619180f09017)) (q (w 0x2bba16ac2d51f09 0x2c2c0c948118cf6 0x58c2ad4813819e 0x19a420684de8ab7) (w 0x137a40ac601043a 0x180440a86630106 0x212c4638a61043a 0x1c8a041cddf119a))) (q (q (w 0x35427b44df87ca 0x320227bcc851e56 0xfcc09d813d1c7e 0x1e245208a690c7e) (w 0x87408847238762 0x2b0a355c6ab0cda 0x147a40ac4210ad6 0x1e7a22fc46708be)) (q (w 0x16842fe4467842e 0x31c63444b98972 0x3dba3cfc78b0b4a 0x27d240ec3c504b6) (w 0xc4418a87830fb6 0x1fe3c5807e903f 0x2d4a414c6cf0c91 0x1b7434c48358776))))) (q (q (q (q (w 0x1b2c59a483f8f26 0x2116416808e9083 0x7c21a0c56b0681 0xeb40e541f18b62) (w 0x157e3c5855e8397 0x28a23e3c5690f8d 0x1e8c68c484f876a 0x7261cf81c88f47)) (q (w 0xad2044c09d0111 0xed41ee42b58912 0xf763c78ea0873f 0x107a2bfc78b0afd) (w 0x154c70b441f876e 0x193c3018b3490cf 0x16242c5878290eb 0x160e2c185848b13))) (q (q (w 0x19d22c2c02f1779 0x24115458b8466 0x7dc1274005800a 0x82c3cd84fa8013) (w 0x1e4c74c8633080e 0x3c24c805c8ceb 0x1f1632b87c48f37 0x21de3cb889b15d9)) (q (w 0x1c3400281f910e5 0x2dac36287d90d36 0x21f630186591136 0x204e3ed81671025) (w 0x295c4da8b890c55 0x1e2c1f988cd148a 0x220e3eb894a8c57 0xdd40d380a51075)))) (q (q (q (w 0x83c281868907c6 0x1efc53b40a5803a 0x20ee03a84ce8a07 0x1cfa442c5851a91) (w 0x110c6154889860a 0x123437248998caa 0xf3c6e944898912 0x55c0ac8a468dcb)) (q (w 0x1f1436385da9137 0xea61d48ef68f8b 0x2d7244ec3cb0f65 0xff2450c3df1366) (w 0x399c42182ef07a6 0x18fc04248a39baa 0x8400f832e810b 0x229635c87e28043))) (q (q (w 0x2fb2453c1ed01ad 0x88c08848ad813a 0xbce1798df48447 0x188a111c6b90445) (w 0xbfc11048b9908a 0x2cc05848c38082 0x23462b589a28163 0xf9c1f481e30f09)) (q (w 0xefc06c8dc71656 0x150c3fd47858fae 0xf1e14a83c68a87 0x21653480850289) (w 0x115a0a2c4e70015 0xf6a24bc49d092e 0x1e5c06e84e7064e 0x73c0638b0887b7)))))) (q (q (q (q (q (w 0x236609a8a0491af 0x1f8a470c57b0bb5 0x134423c48e78b4a 0xdcc3ad837888f3) (w 0xde6222862c86e7 0x992268c6050d35 0x159422448f9908a 0x1f9c1a148fb8902)) (q (w 0x81e10385968fcf 0x1eda47fc5af16dd 0x1ede2d787cf09ca 0x23820ddc1d70375) (w 0x1bb446549038386 0x8f445649058f76 0x1fae3c987ea920f 0xc5c18c80210a5d))) (q (q (w 0x14be19883dd1ca2 0x2462485c1d91ca9 0xef42cc80811c7e 0xc94296490f8b56) (w 0x14b62c287ea864b 0x28023f5c5851d1d 0x74135431f863e 0x1ef448c401d8022)) (q (w 0x1494080426b8f76 0x20aa080c233088a 0x211444249138c16 0x208c0e185da922f) (w 0xca43c1491d9042 0x196c41549218c22 0xd9406f8b0e9247 0xb8e0ef82e286cb)))) (q (q (q (w 0x67c492c3d50691 0x9041e987169253 0x9065328a611472 0x1c5e210864f0e29) (w 0x6f62c381bd0bb5 0x273a089c5670225 0x139c0df492b8ac6 0x1e863e687a0837f)) (q (w 0x924320868d06f1 0x3c3c0a6468d8c2a 0x14c4267414d8296 0x1ebc3d689e68a63) (w 0x143e167850e925b 0x2192497c59109f1 0x251a0efc1cd03be 0x210a353c6a70d76))) (q (q (w 0x210a35dc83d01fa 0x154c27c493187aa 0x9b613689de9267 0xe3a49cc1d71551) (w 0x169449c493d87ce 0x217c12088ec9273 0xe4e1c989de8483 0x24e202ecd0100b9)) (q (w 0x24544154939875e 0x12242bd896d057a 0x11aa244c7d70b7a 0x8e642f83d30472) (w 0x2aba056c0ad09c1 0xf940b5446b9d5e 0x13862e889de82d7 0x277a228c58508a1))))) (q (q (q (q (w 0x2cac41545d198aa 0xa241f749158fae 0x1da4367869b05ba 0x173403342dd8ece) (w 0x1a46303869080cf 0x77449fc3010b8d 0xe9477d49418ac6 0x128c3b94947862a)) (q (w 0x1dce14b8299001e 0x26d458e8e8b0515 0xcbc4668a45117e 0x1e2c0008011001e) (w 0xea473449498762 0x23a41d4c3f10f7a 0xd743c58e8b0516 0xec41fe8405039a))) (q (q (w 0xcc452289b5005e 0x210c45989491342 0xff410b878b10ca 0xec420281cd1cce) (w 0x1ef41f8494985ea 0x21844d08d99106e 0x1aa402d885d10b2 0xa5c14c800f0946)) (q (w 0x3e10b878b117e 0x2cf42c985a1148d 0xcc40088319062e 0x26dc4668e8b01d6) (w 0x85c3c582c7001e 0xec473383fd083a 0x23a2007c94905ea 0xff446483a3184a)))) (q (q (q (w 0x23dc20281cd1cce 0xea2008c2f5076a 0x11b202dc3b51d16 0x2d741cc89f5019e) (w 0x250c13188c907e6 0x23842c38e1713aa 0x170c3e2855301fe 0x195c12c88210d8e)) (q (w 0xfdc30a877f0eee 0x283c3c687a70872 0x289430586250886 0x27f4119865f0cda) (w 0x33e11e8a190cde 0x28ac1d8859d0c39 0xc4c067882d0aa6 0x18942218a0f09ae))) (q (q (w 0x197c3368a250c16 0x286433789fd0466 0x29a406640cf847a 0xedc47688ef14c2) (w 0x2b041e480ed01c2 0x15ec2c089d51226 0x2c24f8a2b0b62 0x1c6c6d6858f14a6)) (q (w 0x281446c8ac517f2 0x19e432b86f9019e 0x18543bf877d0eee 0x110c50787a707ee) (w 0x19b4512860b0c4a 0x19bc4fe82330cbe 0x2fca066c23d1432 0x156451581dd0762))))))) (q (q (q (q (q (q (w 0x33e4e78a25105a 0x15640ee81150fbd 0x33c41183c901f2 0x283c06689cf01f2) (w 0x1ddc31284390886 0x28944fe83f70c16 0x8cc50c866d0cde 0x195c12f825d0cbe)) (q (w 0x12b46ed40cd847a 0x74405d89d517f2 0x157a067c127024a 0x3c045ea40ff9b3e) (w 0x3bea08ac6b30776 0x12c424741258772 0x49e1fc861f09ca 0x23c4611833d07f9))) (q (q (w 0xfcc4638a450462 0x89c4ef4263813a 0x14c16189f4844f 0xa7c1e581c713aa) (w 0x23041fe8405083a 0x1bbc4ef431991ee 0xcf61d783ad13aa 0x75c50285ed1595)) (q (w 0x13944d143a99df6 0x2c340a782628773 0x275451e83b9140a 0x964189833d0752) (w 0x218c309843904ba 0x20cc41f848f0c36 0x201c512867113fa 0x33430186190cb6)))) (q (q (q (w 0x8f432f86570466 0x96444f8262867b 0x180c309843904ba 0x19c443186570cbe) (w 0x3344038a250c36 0xcf42a88233047a 0x273c5ec89f48753 0xea45028ac503e2)) (q (w 0x186c431825d075a 0x196c41f848f1032 0x1c5436f89df0c32 0x19c44fe833d08c2) (w 0x195c3018613144a 0x201c41987930cbe 0xfc60668233047a 0x13944e780f9019d))) (q (q (w 0xea44408a05158a 0x275420e83b311e2 0x1c5436f89df07e2 0x123c19e855108c2) (w 0x9744198793107e 0x186432d861304be 0x218c32f86570c06 0x289433889fd0c36)) (q (w 0x8cc11e80cd100e 0xb405980e6819f 0x294c5bc88d10167 0x28aa073c4e50842) (w 0x23bc53480e711ce 0x39e4ea81d7080a 0x39c2d88e4b17f1 0x1f54272878303f6))))) (q (q (q (q (w 0x15645f940e78f2e 0x24e219ec1dd01f2 0x273c76489d50f16 0x351c2588a2b067a) (w 0x180c32b80e7091e 0x1e5c38b869d0842 0x28ac3e5842281cf 0x2bbc07383990762)) (q (w 0xecc4ea40e78c06 0x2b3424785b313be 0x7d43e5808d0ffe 0x186c1cc83b11456) (w 0x16cc2f289d483eb 0x5c27d433d8b1e 0x23bc45d829f0036 0x3ec26184051d06))) (q (q (w 0x308c39285e30bd6 0x24dc4a189931c2e 0x1a7436f89df0632 0x234247833d0ff6) (w 0x1bac12c87930f96 0x13cc50284d70f4e 0x33c073814f03ea 0x97c30c865b13fa)) (q (w 0x186c338886304ba 0x197c30186130872 0x3344038a250cae 0x98a00bc233047a) (w 0x281421c82590f12 0x184c4fe80e7029e 0x19c4431825d04be 0x7d430d8807144a)))) (q (q (q (w 0x180c30c865b019e 0x197c06686570466 0x5c515401b847a 0x20d45bf40178036) (w 0x5c047401b8d66 0x22140308450802f 0x115a030c6d30f26 0x1432066c45b0832)) (q (w 0x3402067c7950b6a 0x1f43cd84990aee 0x5dc0b985f70bfa 0x2e7444b89570252) (w 0x7bc13d40e783a2 0x237c52283e3065e 0x1f240b98891112a 0x2abc45b859502b2))) (q (q (w 0x382038c3a500e2 0x23bc4a884050116 0x22e7a88bd7190a 0x1d644a782310f45) (w 0x16940eb8aad0bee 0x163c3f9819a82b3 0x7be69789de8337 0x2920fac6430e11)) (q (w 0x1e5447f42598b42 0x97e16588e884bb 0x1e0a131c6af1921 0x37da13dc145064e) (w 0xc7c6e842cb85f2 0x7418f80d68633 0x35e534890e803b 0x205218fc53713bd)))))) (q (q (q (q (q (w 0xcf63cb877d0e36 0xcc452a821b0631 0x83c19843198626 0x1b0a18cc3130632) (w 0x17e21d2c83712ee 0x21e2618727010e 0x6b2159c2b313bd 0xa044ef41ad835e)) (q (w 0xea64a185348503 0x31c21f1c8c907e5 0x298445643f18c2e 0x143c08f4419918e) (w 0x29946bd82eb0476 0xbae3e8838e823f 0x277a1dfc3bf13bd 0x8a44ef42a5854a))) (q (q (w 0x108e36f89de8453 0x277a228c6c913bd 0xaf44ef4457947e 0x8b614a822c857b) (w 0x277a22dc6e313bd 0x1b44ef446d8dc2 0xae615c89de80db 0x277a15bc2b713bd)) (q (w 0xa5414842bb8576 0xa4e14a82928523 0x8aa184c2950611 0xa144ef422b852a) (w 0x1a603489de850b 0x277a24cc2950dcd 0x1b3c4ef449f8d9a 0xaae15589de8947)))) (q (q (q (w 0x277a261c2950dd1 0xa244ef4287850e 0xc1e18389de8513 0x277a151c2a313bd) (w 0xa0c4ef42a7854e 0x18e03189de8507 0x277a032c06513bd 0x319c4ef450f972a)) (q (w 0x15de63289de8a6f 0x305a182c30513bd 0x12cc4ef4587852a 0x178e5bd89de8967) (w 0x277a2f2c2951b89 0xa5418545eb9dca 0x17b67bb89de8617 0x277a30ec6d513bd))) (q (q (w 0x37e44ef4195832a 0x19e614a89e08c4b 0x277a0bcc17913bd 0x50c4ef41e983d2) (w 0xd4e1a989de8287 0x277a0d1c1a313bd 0x173c4ef442f885e 0x117622e89de8b9f)) (q (w 0x277a12dc25b13bd 0x189c4ef46c39126 0x1b1e44789de8c4f 0x277a0d2c2950349) (w 0xa744ef40b5816a 0x1b2642689de853b 0x277a366cc9713bd 0x40c4ef43f187e2))))) (q (q (q (q (w 0x15862b089de8207 0x277a112c2950449 0x1bc44ef40e581ca 0x1b4e38689de8d9f) (w 0x277a324c64913bd 0x318c4ef40e981d2 0x1614a80048dab 0x277a14ac55b13bd)) (q (w 0x20744ef43c5878a 0x11fe23f89de8ab7 0x277a095c12b13bd 0x220c4ef46df9052) (w 0x188e31189de8dc3 0x277a371c8b913bd 0x3bc4ef40ab8156 0x60e0c189de81df))) (q (q (w 0x277a373c78513bd 0x12244ef46e99112 0x1bbe5d189de8913 0x277a0b5c16b13bd) (w 0x6cc31942dd85ba 0x2ae40980aa8de3 0x123c27186931239 0xa1c34d46f98f06)) (q (w 0x2415b46178c2e 0x19a470140098e22 0x1c5618288568e1b 0x2d72028c0c700a1) (w 0x31447b88c903fa 0xec42d382731376 0x51418e41fd8b3a 0x29040528b5c863b)))) (q (q (q (w 0x296063831511de 0x9ba392ca450a8d 0x291442588f1001e 0x85c17a8b7f119a) (w 0x2654056837a8eef 0x1a1c30386890e1a 0x211c2d08593123e 0x399c52187e91086)) (q (w 0x23c44da86e51a62 0x231c52288df14ca 0x1e2c3df8315013a 0x10bc00540ad8abe) (w 0x59c37383bf032a 0x157e6df8b12885f 0x181e2d38a750239 0x1104176835d00b5))) (q (q (w 0x3f4492405b85ea 0x3bbc0168ac281fb 0x1a1e32885d10c62 0x9ae2078f3104d5) (w 0x3e4612823d0831 0x12ec4698906881f 0x3d4135441981f2 0x2fc07aca4114d2)) (q (w 0x7747448acb11de 0x14dc1df85e684d7 0x290429980f48977 0x9643f440f58f0e) (w 0x1efc5ae8bef1486 0x1e2c7378259862a 0x225452283388a67 0x69c0908c4304c2))))))))) (q (q (q (q (q (q (q (q (w 0x257c29741218356 0x3cc05e81228357 0x3ce113831e817b 0x6aa130c83b0e79) (w 0x297c47780431482 0x77401b83010ae6 0x6ae3c7821d0cda 0xc7e520895f095d)) (q (w 0x4f471f84f71231 0x1b6a09ec63f0276 0x184416944af8ca2 0x295411e801c89ef) (w 0x93c3858c86803b 0x138c17d83250352 0x3c438887e7072e 0x34c4699890a8353))) (q (q (w 0x93e5ae821b041e 0x375a17dc3b51149 0xa1c2f64537828a 0x27d410e87b0850f) (w 0x17b60eb87988bcf 0xef43c58a4101ad 0x18fe2ab8d7481af 0x4f20d0c1a111d1)) (q (w 0x338c102413d94d2 0x290453488c51c7e 0x1e2c1808e8911de 0xc543df801a840b) (w 0x1a4019401b8f16 0x7be2c281ee8e1b 0x26ec53088c90631 0xf5420f4785935e)))) (q (q (q (w 0x26d442f85ab03a6 0x29fc20241d391e2 0x17e40d68494883f 0x298445589570a52) (w 0x23c447a8a5f0186 0x10740eb85ed11da 0x12fc2c785b913aa 0x51445a41ad842e)) (q (w 0x163c2d2879c8b57 0x1e766ef89e48f37 0x11be0a5846f028d 0x1ec6271856507f1) (w 0x2aa326c64d1841 0x37414a40ab8d92 0xa56387891481bb 0x23a2f0c1870bc1))) (q (q (w 0x28623e2c7a90e1e 0x1f7e5158a050a72 0x12344198451090a 0x94418582e68fcf) (w 0x1a6c18887e684a3 0x1554181877b0efe 0x1dd43e289150bb6 0x178406f81e1091a)) (q (w 0x78c0178a2d1656 0xb9e3b687a9051a 0xb9c41682510945 0xbc5168b2b0606) (w 0x78c19483230eea 0x1dec3bf87c50d36 0x72a128c7a9051a 0x128c4f68a1900ae))))) (q (q (q (q (w 0x1a6c0e383230d96 0xa343bd877f0f8a 0xec450d40578f52 0x1aae1d886aa85cf) (w 0x1f9e5128a2b1432 0x23c181cb2b0605 0x78c3ba87e99066 0x10123f9c0570f52)) (q (w 0x2c4440ac2f5195a 0x1cd40f9808e903b 0x1dec3ba877f0c32 0x1dd4630808e8e6b) (w 0x176c2aa87de9053 0xc44414882f122a 0x1b4c24687750eda 0x121439a82e10bc2))) (q (q (w 0x1a6c12880570fe6 0x1dfc246828d0f8a 0x1ea40f080df0ef6 0xa04377405783c6) (w 0x8445024251877e 0x19e45158a1913fa 0xb84025849285c3 0x1ac2aa8251045a)) (q (w 0x37c3b6848f0bb6 0x1c2c48a81e100ae 0x1dd404781e30f52 0x29041c48a808097) (w 0x124e17a840511de 0x12c2178679038e 0xb82025c08f0622 0x8b42db84ab057e)))) (q (q (q (w 0x6142bd8251091e 0x1dd438589150096 0x78c02b87a901be 0xae2025c08f03c2) (w 0x12c3f3425185b2 0xaec236848e8097 0x1a41408229085e 0x263440e42bf877e)) (q (w 0x10b440e42e18622 0xc4415f867905c2 0x15c3d481c701be 0x20cc41142bf8096) (w 0xafc2f082df05c3 0x1ea43bd87751656 0x124a15fc08f03c6 0x1a42e742df8cf2))) (q (q (w 0x12c15f82df077e 0x12e0f081c70622 0x68c1d68b0d1029 0x68e02581c70622) (w 0x1dec3ba882d03e5 0x117412d848e83e7 0x249a12dc77b0eda 0x2bf410b82f5075a)) (q (w 0x96c0e383110346 0x12620d1c0570096 0x3d1c256808f03e6 0x96c0d187ab0b72) (w 0x1e043bd876d0096 0x15c0f181e101be 0x27e44fd8c208097 0x26dc4a284890e36)))))) (q (q (q (q (q (w 0xb9c4df87e3145a 0x1db450b89e91436 0xe142c787810eea 0xacc174869d0dde) (w 0x143c19a80a70646 0x1604258848f093e 0x63c1c582bb0332 0x1a41df804b01be)) (q (w 0x1e743268c5a80af 0x26dc46489450662 0x16f438d87e31376 0xc441d883350b1e) (w 0x1a7437787810eda 0x29c19182b305d2 0x12c4247849f0a1e 0xe2c15d81990b02))) (q (q (w 0x1a41df804b031e 0x27fa0d1c05701be 0x2584231898b1842 0x19b4172862d0c32) (w 0x27bc513821d0e82 0x1dd43bf80570346 0xacc174869d0dde 0x12c424786930a1e)) (q (w 0x93415d81990b02 0x63c1c583230652 0x11c01984070096 0x1a41df80a700f2) (w 0x1d43f4405781be 0x12c4247850f00ae 0x29c37787750576 0x6640c785810716)))) (q (q (q (w 0xefc03480df0096 0x1fbc0be85bc80af 0xa54181869b11c2 0x1dd43b6877f0e1e) (w 0x1d41c585810ef6 0xdac4c7417d8916 0x122c01285810b7a 0x6640c7832b00ae)) (q (w 0x37c03480a70096 0x1a6a0d1c323077e 0x7ce3bd877f04a2 0xe2c0f984a30345) (w 0x37c1df8069031e 0xb8404741a38096 0x96c247862505b2 0xe143bd87750346))) (q (q (w 0x16041c580a70dde 0x37c0258199031e 0x20920d1c3bf00d2 0x51c5f485411066) (w 0xbc516836b13ae 0x1604377877b0eea 0x1a406f8199031e 0x15c012838500f2)) (q (w 0x63c1c583230346 0x1a406f80a70096 0x113c4fe41f3877e 0x2fa42b489ed1432) (w 0x19244eb814701da 0x1604377883106d6 0x1e402b80250452 0x1db41c981990346))))) (q (q (q (q (w 0xc8c0f9825b0946 0x29c025818f0716 0x15e1df806901be 0x2cac1bf83851db9) (w 0x18c421580928347 0x642049c76d0efe 0x45a0f9c1990706 0x45e0a881470a82)) (q (w 0x1dec3b686950ff9 0x2d340be807884a3 0x8c0cc818f014e 0x25f42478027008e) (w 0x12c1b280df0786 0x11e1b58116804f 0x37c1958323004e 0x8c02340278096))) (q (q (w 0x94023402381be 0x10ac2588639008f 0x8c0f9857b0b7a 0x28ac50285391432) (w 0xcac3b683110efe 0x12c1918057004e 0x197c3bb40a781be 0x286421680470c6e)) (q (w 0xc443bf8a2b09ea 0xc8c02b80270656 0x7cc2c7876d014e 0xc8c01180df0096) (w 0x1cca011c04b0656 0x1cc4382848f00d6 0x209441588330e56 0x7c43bd87750346)))) (q (q (q (w 0x8c02580df011e 0x286466d8092804f 0x1cac5158a050a72 0x209441588330e5e) (w 0x9c0178a2d0346 0x1dd43b683110efe 0x15c02580df0ef6 0xf5c51240278046)) (q (w 0x248c4168b0d13da 0x1dec3ba81a304a2 0x123c01180570646 0xd9406f83c312fa) (w 0x8e047804b004e 0x16e44c6802b03e5 0x12c06f80270046 0x8e19583290016))) (q (q (w 0x2054202875b1b99 0x1e445208084804f 0x11e38384c48057 0x1382025c7af13d9) (w 0x18240ea4057884a 0x24e1258618810b 0x1dac27484850e51 0x190422187c70dea)) (q (w 0x45e2d889d4814f 0x372a0bec32311b5 0x27520d1c5b700da 0x41405c41d58b66) (w 0x16a41de8f5083e3 0x19bc50c41f381a6 0xb6c34d425193fa 0xb541308f8484b7))))))) (q (q (q (q (q (q (w 0x2e428985ac84c3 0x43c27185890b06 0x27f43388a24852b 0xb5624f80ee857f) (w 0x2ce0fd8e4b0165 0x27d20d1c41b0345 0x16bc48b42d9872e 0xb8647d847a85bf)) (q (w 0xb9673482ef155d 0xb9e3c483a10b4d 0x2a0ccc19913a9 0x3aec06740338066) (w 0xc0e2988738819f 0xcd63a28bb30561 0x6a21b2ca5513d9 0x1f5c1f287af06da))) (q (q (w 0x290453485328353 0x353447688ef11be 0x399c14583fe86ff 0x26d4478839b1d5e) (w 0x3092145c11d148a 0xa2426843838776 0xe2e1f28576870b 0x16647578f3100b9)) (q (w 0xe4e140893c80bb 0x2abc42d82770031 0x7347338d3103be 0x35c4774019880a) (w 0xefc4ea43a18b2e 0x3334351801887ff 0x211c20e85910b36 0x367417e83fd079a)))) (q (q (q (w 0xf3c20140198dca 0xf2c1a34403839a 0x106e1cd86e4868f 0xa6414b86b51c31) (w 0x3864241827e883b 0x21944598b1d083a 0x183c32c861884ff 0xcf41f0442b8bde)) (q (w 0x122c15a442f8c06 0x1ec02742b58f2e 0x18d431d847b19da 0x1aa435e84b70b8a) (w 0x1f8c2fe85f70d3a 0x23bc47a8a6912ae 0xed60ee884f076a 0xaa4100835b1cf1))) (q (q (w 0x10b46d942019ab6 0x21dc5b58c1b04c2 0x138c100848f090a 0x182c35f82b5088a) (w 0xf8430183f70cae 0x8063cb808f0cbe 0xe1c52289b508a9 0x19cc32b8959103e)) (q (w 0x23c2b8844b0e3a 0x1cdc65142a98776 0xb417085210e5a 0x8ac3ea84e5004a) (w 0x1f54272878303f6 0x140c0fc82d886b7 0x2ec46c858f0b02 0x3e44e78dd711a2))))) (q (q (q (q (w 0x298434788ad0792 0x1e2c1dd8383118e 0x1394210879709e2 0x27b4507801713da) (w 0x1f543ba87af0f5a 0xd6c15440f9811e 0x1394515838901f2 0x123c34e80f98da2)) (q (w 0x13bc15a82d30d0e 0x186c047842f158a 0x8042108b6b09e2 0x1942154c7970cbe) (w 0x2044247869d01f2 0x186c04782b505a6 0x197c100842116d6 0x23bc42740f98f2e))) (q (q (w 0x8041dc858f0fca 0x85c34e82a9139e 0xb7c51586510776 0x197c2c783b485b3) (w 0xd6e4e7844b0e3a 0x54c4fa80ed0829 0x225c0b985030c7a 0x233c0e885a5173a)) (q (w 0x2ec725832f13aa 0x1e5c047835b0a42 0x1df415489cf0842 0x85c34e83890c22) (w 0xb7c51586510776 0x15942248a0f0aa2 0x3e4301820105b2 0x5cc20789ec82e7)))) (q (q (q (w 0xeec16c8565141e 0xaa44e782010ca2 0xe2451580f90c06 0x15441ad417385be) (w 0xfe4290845f141e 0x946f182e10f62 0x1df415487970456 0x28ac07c86110c06)) (q (w 0x197c0b9863505be 0x148216cc2010842 0x8521adce4b0b62 0x8563d88565015e) (w 0x12dc04485270be9 0xd40d482e113ea 0x255c10f89ed0c7a 0x233c2ac8419173a))) (q (q (w 0x31c10a832f141e 0x27540e883bd0b4a 0xb64114800b06b6 0xe240b986350416) (w 0x23c32f82df1456 0x273c10084210f2e 0x1df43b885ff0552 0x3e430886030efe)) (q (w 0x283c0578aa08113 0x20642a885591dde 0x275439e83bd043e 0x13c0d1826d060e) (w 0xd4012800b0456 0x17c51582e10416 0x123c24280cf098e 0x1df430186110112)))))) (q (q (q (q (q (w 0x2dac15489cf01f2 0x23c32f82010842 0x9f44f640258f2e 0x89408a8c1b0036) (w 0x28943cb85210b1e 0x351c51581b30842 0x1dc1498396809f 0x273a02fc5db037a)) (q (w 0x28941dd8077840a 0x20cc37c40899456 0x13c40448ac50bbe 0x1de43c08d470c06) (w 0x6cc115802d009e 0x1e5c38b86770416 0xafc51286670cae 0x1da027c08f004a))) (q (q (w 0xeec278861f158a 0x28946a38a2b0366 0x5c1628d1680ef 0x99c14c8e6f08aa) (w 0x291442588bf136a 0xd41dd832f119a 0x1f5c49085090902 0x1dc05d833713ea)) (q (w 0x28ac105869d0842 0x8940f582f90712 0x186432d84c30952 0x195c33b804f03ee) (w 0x351c047865f0c06 0x289433387170366 0x5e01282bf0f2e 0x7ec27888d90165)))) (q (q (q (w 0x9cc58789f4809f 0x28ac4e78229018e 0x2de46eb858f044a 0xd6c4ea804f0a42) (w 0x13943ea878303f6 0x1c5c33b8017091a 0x199c21086030cae 0x1e5c0128a25057e)) (q (w 0x39bc1724017811e 0xf4c6ab40259e62 0x1b3c13084ae80ef 0x201c30585ef0ca2) (w 0xfc49886c08113 0xc4c04e80770236 0xfc11a834a807f 0xfe189809d0236))) (q (q (w 0xaca03bc32b0155 0x146c24780310512 0xc603483d1065a 0x50437f8b2b011d) (w 0x2ae1d789d50046 0x58403c8393011d 0x1f441d683990156 0xebc4ea80230282)) (q (w 0x189a055c39b13ea 0x1b9c0f181950732 0xebc4ea80ab13ea 0xb0c51d83ad0736) (w 0x2ac4fa81e300ca 0xe6c1d789d50282 0x2862057c08f075a 0x1b7c1c589ed133e))))) (q (q (q (q (w 0xf24174802f145a 0x7a415c820b0bc6 0xa24251850f0daa 0x8c16180af0916) (w 0x2ac03281e313ea 0x27541cd83ad0732 0x273a011c141075e 0x152c055ca05006e)) (q (w 0x6547258102815f 0x123c2d980ab13ea 0xa6c05784a308b6 0xec41cd83ad0732) (w 0x8c0a083af13aa 0x1e542ad4023811e 0x1e542da8182811f 0x82c210847c8157))) (q (q (w 0xc045658a1913fa 0x289406381ab1282 0x163c057c1d7139e 0x2ac24784a30ac2) (w 0x1e540118d270dc6 0x2ba059c08f13aa 0x163c057c8450046 0x27543ca88030ffa)) (q (w 0x1c2067c4a3011e 0x1c606380e70b46 0x24b4512884518c1 0x7241e480710ab2) (w 0x29144788b131652 0xc0417f82ef119e 0x1a1401188d717de 0xbc51680c703ae)))) (q (q (q (w 0x255c043886c80e3 0x23cc47a8a65128a 0x28942b9866711da 0xb22043c023013a) (w 0x2a9a073c8870ac6 0x289404385730ab2 0x208c2e186eb01ce 0xf241e78345104a)) (q (w 0xbc51681d70046 0x226c25e82f0810f 0x55c51286810006 0x25141ba837704e2) (w 0x86c47688f311be 0x8c2058b13041e 0x28b418a84a30d0a 0x2bc0434003805e))) (q (q (w 0x5c6e78b56810f 0x286455783a50ae6 0x1f742ca85a3144a 0xf2c0258086815f) (w 0xc1e683cf015e 0x1d243a386850046 0xbc51680710f1e 0x22044a9819a8007)) (q (w 0x27f415188870ac6 0x286430782d30d36 0x1e3c001850d0e0a 0x28b40eb879500e2) (w 0x2f02001c4a3005e 0xc4e740718aae 0x23c06789f513aa 0x95c32340038166)))))))) (q (q (q (q (q (q (w 0x76c09480f71a7e 0x154405e8a350c7a 0x180c7a589a3141e 0x221c4cd89fd0efa) (w 0x22044ab8b75002e 0x82c107821b14ca 0x23c447a8a190e92 0x6ac584875511da)) (q (w 0x27d451283010ae6 0x73c4228023013a 0x1e543fd89d5018e 0x124422d85b5139e) (w 0x23c0598003091e 0x28640d58a248007 0x273c01184230db2 0xf3413c886e810f))) (q (q (w 0x3dc6d88d3f04ae 0x76c09480bd148e 0x15445078a370c7a 0x221c4fe83b91e96) (w 0x83c10d888112ae 0x23c447988f51432 0xc0454781ab0eaa 0x27d40ee80c7144a)) (q (w 0xf142b0850d13aa 0x8c0178a2d010e 0xc2d785710f2a 0x4643e58003939e) (w 0x266a043c037140a 0x28b2047c77d0a0e 0x8c10240af9906 0x27f432884f68167)))) (q (q (q (w 0xa2c75b884f1432 0x29145ce88f103ba 0x2ec3c58bef119e 0x281472580b3144a) (w 0x23c474440bd806e 0x65417a80eb148a 0x2ec01180bd13ea 0x2f601b8a051c96)) (q (w 0x310c79881a7155d 0x1eec3de8897136a 0x291420582ff05de 0xce4135879f119e) (w 0x1e2c0118a1915e6 0xc8415280b0819f 0x1f5c33d86350582 0x221c4fa83c913fa))) (q (q (w 0x23bc43f82731a9a 0x17b402885a50ca2 0xbc51681190046 0x289405e89d5019e) (w 0x482058c0bb0166 0x3a2443f81dd0f16 0x8c02888ef1a9a 0x26740af8c42817b)) (q (w 0x8f44468e6f112e 0x23a443489bb119e 0xbbc05e83570a8e 0x23547448d4d03b2) (w 0x8c04e805111de 0x39e0ee878b005e 0x4a400580350e19 0xefc0ca855100ee))))) (q (q (q (q (w 0x22042c789d50a36 0x23c41058f5100a2 0xc042b98acb11de 0x2c401b8a050046) (w 0x27d451281dd0f32 0x966ea802481d7 0x28640788eaf13da 0xaf415c82290e22)) (q (w 0x26d474481d905d2 0x3de0178a2d11e2 0x29541b2804b09bd 0xf4431080f7148a) (w 0x65403b800b00d2 0x8c07389d5077e 0x1f5c3c58037140a 0xdb40ee879913ea))) (q (q (w 0x39e08c802f145a 0x27f4105867715e5 0x22045228eb70672 0x77401b8a050046) (w 0x1dbc2a0832c81ef 0x2f44ea80b50976 0x92403c807b11d2 0x3c464381c10496)) (q (w 0x27b41f283230686 0x1e644fa8037140a 0x353408c836d03ba 0x3dc4788e8905de) (w 0xbc51680230f16 0x2f67578024816b 0x3adc4fe86cf1432 0x76452a88cf173a)))) (q (q (q (w 0x3dc47889b5016a 0x1e6407580e70c16 0xdc502802303ba 0x2c43c5802f145a) (w 0x39e5348f44816b 0x9c477875b0d52 0x8c17a884f102a 0x123a013c1dd0f16)) (q (w 0x3ae22b84b50daa 0x81407586211449 0x21c459081e70136 0x2c03480e5032e) (w 0x6541c980771026 0x8c4c68027077e 0x2c401b8a050232 0xbc51689f50fae))) (q (q (w 0x2d406389d50196 0x27ac62d83e2804f 0x2aa43f183011376 0x8c34e81b308a2) (w 0x29a459e40eb8f16 0x3a2449380f191de 0xae415d82e90416 0xe2c005806901d6)) (q (w 0xefc0ca86c90512 0x1e2c0178a2d0046 0x16dc247858f03ba 0x3ae01b8a050b62) (w 0x3ac42780f11029 0x27540ee80270b1e 0x8c4fa80b5018e 0x232412740278f16)))))) (q (q (q (q (q (w 0x1e2c01189bb11ee 0xdec0ae8122816b 0x1a2444680ed173a 0x2abc4348363119e) (w 0x4641b689ed049e 0x34c469981d9062a 0xbc516804b0046 0xf241e5872511c6)) (q (w 0x35340ec8d331a62 0x8c73781dd0f7e 0x26342d0878b0a46 0x290c2c7851b0aa2) (w 0x28140588027016a 0x81405240b1806e 0x23bc46f8a4114e2 0x8c73787bf11da))) (q (q (w 0x290c2d0878b0a46 0xeac05840a5816a 0x9c3c580b5014a 0xbbc1e683fa804f) (w 0xb6c1ed800a8163 0x19fc317868103fe 0x183c21686570cd6 0x353405289f481e3)) (q (w 0x28b401183c907ca 0x2a052ca2b005e 0x17ac1df81950062 0x2864145839f13ea) (w 0x281428885170a2a 0x28ac0138407006e 0x10a4005403183ba 0x65425d851300ee)))) (q (q (q (w 0x1de191816b077e 0x9c203839f1431 0xa2c50c40f79456 0x29407b807713ea) (w 0x28b401b8a050062 0x7745158027005e 0x79c048809903ca 0x26d401240f78232)) (q (w 0x18ac4778a450d4a 0x8744f680f51bbe 0x9c203878b0046 0x3dc50c80259456) (w 0x3d608c81e700f6 0x283a059c0b31455 0x111c6dd83c10226 0x20545f880890176))) (q (q (w 0x27f4189892b0086 0x4640118a2513da 0x109c3cb81dd0f16 0xbc51687d509ca) (w 0x10840598b750b62 0x28ac0138037140a 0x16342e9856e8087 0xc942d5800b02ca)) (q (w 0x1f542d880430f5e 0x10842168b7509ca 0xdc50280f50f2e 0x28ac013802f145a) (w 0xfc2044c11903ca 0x12340d980090bc6 0x2904534807e8013 0x213c40a88ef0eb6))))) (q (q (q (w 0x1114078800900ff 0x139c28584e30016 0x8c3d78db315f2 0x1f4c24681dd0f16) (w 0x1084216802f145a 0x28ac0138037140a 0x8f444e89f48013 0x1a6c40a85ef0512)) (q (w 0x1b1438283130e7a 0x1e2c0118a2513da 0xbc51687d303ba 0x2451580b30c1e) (w 0x24404c807503ca 0x22408c81e70136 0x1dc14589f48013 0xe7c0128031014a))) (q (q (w 0x26404880091432 0xdc50281e700f6 0x9c203802f145a 0x4640f281dd1456) (w 0xbfc37080248013 0xe7c145826b13ea 0xbc5168023043a 0x7745158027080e)) (w 0x24039811903ca 0x4b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1139548158973640748),(2,11074166829),(4,138549270921241),(7,175930249420809),(8,15975447890112782123053),(11,15369674857),(12,792372298748497515280517783597),(13,563012079788072996),(14,28320028940960748656506195068957144309219425746968),(16,169329421680645),(17,61),(18,138549270454297),(19,13154361369),(21,1878069769794977837),(23,127),(25,59243416422837519587049608),(27,696345),(28,1139541012483276844),(29,175932665462832),(31,93693780274583405854793732),(33,9298212981368715190297),(35,75566756119536571266883759),(36,169330495225885),(37,17114783798),(38,117661972979867),(39,117110002196629),(40,1878069768117002265),(43,73753182891143743537193004),(44,47189459978138878384724701075998933008),(45,14020966716627279601709),(46,63140865388216577126694785105728217092),(47,41543121504313027393634024478764974125),(48,77380587593333732640620646),(49,79724056453164),(50,86321394720812),(51,103367511405016791359414303),(52,86321126219820),(54,112710479093804),(56,12987016785232791150624),(63,4612208468972531875865),(64,1788098384641884189),(65,3800484189479803215896),(66,108203214755541697383669795),(67,140204711444505),(69,2535588430354113872149582729945108),(70,633901773896676368766224408678),(71,8707894646416883736740),(73,74357719601438150637248614),(78,119),(79,62870636617056572025176197),(81,116561655931021),(83,72846230208951599836110950),(85,9335178518315622957100),(86,37782732270578850777751588),(87,9224480053217744371807),(88,1441184870067200032),(89,16912359449),(90,209465354182681),(94,940931148534666670770837970960),(96,414379549934452755),(100,65289410679057909309145233),(102,54504919585414888494128214616442478662),(103,1026889436463570964),(107,229256563925021),(110,64382236712511820130312236),(112,175930249560093),(114,66498779238544706290884652),(115,1032479776197398136247627964420),(116,8449568168489088360492),(117,8154303140029991845913),(119,8707894651364685422636),(121,9003042552144851132460),(126,11437512798288398925855),(127,68725651234852),(128,51513223841771471174822294297757548562),(131,9076770979995400216723),(136,4612172464368527048740),(138,4612194975766507003940),(139,121510733455388),(142,20670357563),(143,68627399167824247976234917494486573092),(146,391859900181225501),(147,71637488919836350890975380),(149,75565907353110007013204012),(151,9224444023324234522794),(152,7221280614359363798183568682098724),(153,1603340847951945796),(154,117108861247637),(156,77380587633871625771245612),(157,1711436583985127484),(158,126041880452188229226635324),(159,13134550210374361849861),(161,72846230087334067254165548),(162,117112149655684),(166,65289373785565913398018180),(167,14227808343),(172,309520072470566558904338685981),(173,1148557009375502556),(182,959382731590189211),(184,68725315903517),(188,1139536612960788524),(190,74357940935341590908985527),(202,102815277228076),(204,8117414157133011845148),(206,96725650673920767422775327),(207,1585317652275126295),(208,38083487868852574695464976),(210,131403116503085),(213,62129185456153),(214,42041318306616984226974264098537472045),(217,130307497607212),(220,11364032118999117955108),(221,12987016785232656932893),(222,14967029915),(223,4990002665218210316289738322264216),(229,169331569123373),(233,126941823268034173940981789),(234,139103053766684),(239,26307051553),(242,10805805208),(246,103367511405016790553763859),(247,1139536614571606060),(248,63475357839824415704121491),(249,229256563695645),(250,8892402624498562048102),(254,563013730800459806),(257,207990550768935739068799688708),(259,4612194975766842417172),(262,1860043274912636963),(264,563005484463366204),(272,1333122671084699656),(273,563007134804443181),(275,125905155678252),(276,125905155432492),(277,90720582008877),(278,15302172717),(279,169331569041428),(280,3383639),(284,37783285803515896618475567),(288,4169432591648481009711),(289,30829600855720030204313616),(290,6003868097409987370354217159262224),(291,96218475946086),(292,100616522457190),(293,100617059360870),(296,15302459497),(297,100067236438119),(298,1950122414487076919),(300,63144699239007897999250239040722001948),(301,75566645439072129009500327),(302,1139531116745236676),(303,38083487868852574225678352),(304,4888650045273935978539749444214949),(305,13577312602189506150445),(306,1153060609002741948),(313,68725651234836),(317,5071211541165059897263096381726852),(319,27404415773735552634190824313439394347311194832900),(320,102816082649132),(321,129204361715756),(322,102815814148140),(323,71032841493033306788298796),(324,129205167022124),(325,68726255214624),(327,75566940623001157109244051),(328,837765199679471661),(330,40878710337944548478050622164568522899),(334,9003069581441411350572),(336,1053939631060721826),(337,103915728494636),(338,103915325792300),(339,94019318292524),(341,130304812867628),(342,309520072064598562297358819348),(343,85836869409364773802557460),(344,119307279974472),(346,8892375604550803562701),(347,8707655929794820931628),(348,8707709976289286914092),(349,8707709972990349377580),(350,8707709976288884260908),(357,13577312605488242532397),(360,563013729055596573),(361,8892393618949313044681),(362,8671001163217266319404),(363,131957435752551),(365,12215214247),(366,626471715366562445149661806636),(367,1139543212245606613),(369,1585329197416120337),(371,208915598581819),(373,9334908288592877338794),(374,1441220603926667309),(377,34155954874793055960506415),(379,90673421238057828436123665),(381,1711436584656273453),(385,77380144857966264442257608),(386,132503030710316),(387,132503030603820),(388,97318457180205),(389,16107577389),(390,1535791248299032596),(391,619044375591205964700001157223),(396,6288309583863809336272204022988824),(398,5071211541165059897265295404982404),(399,1878063174000615469),(402,75566940623002805772673187),(407,169328817504276),(410,12544763335361052712989),(414,1031449123533430937),(415,1139528917520162844),(416,990909029500002437),(419,11437512782895236136998),(422,4612172453919609692192),(424,8449581680390569140357),(425,626472015826913740548530298924),(427,15975402810680161845277),(428,75566940623001156840775827),(430,27447902241),(431,74357498213472275128426598),(435,175930249560109),(441,11584834534455803985946),(444,74357719574409956944035942),(446,11363716813695129935901),(447,37783064212885838854586393),(450,75566645439072126391599148),(452,2064501),(454,855787295844155546),(464,8389533725),(465,169332575789101),(466,37480722275698115221225516),(468,130568342346345947790360598),(476,8449599698088016650441),(479,103916399468588),(483,103916332351533),(491,522479686094610477),(492,9408839397119966290074),(494,107605761608481292780273700),(495,170431215001655),(496,13422633063),(504,8670771446647633502252),(505,1387172460931506212),(506,9445872510600199241915),(508,8449581680390569533588),(511,103916398542876),(512,25389102585522427514757138),(513,175925820260383),(523,6896269359053738436716436407222293),(525,21475319839),(526,3345265597379625373367773092593013946969096196),(527,14611262491247293874205),(529,139104127590444),(533,9076883580983281238118),(537,3726638666391285547013),(538,1130535463905878190),(539,108203214796076295335501894),(542,63775835570221),(543,238052656529463),(544,21475205152),(545,118210990497894),(547,13423403111),(548,14362927207),(552,132507057872940),(556,284382461052198403030191067489101960800954919919517740),(563,468407349615525896),(565,7707625164926153807677894766608400),(566,130307497500716),(567,64684873982274299883602068),(568,1139531116745236628),(571,117108257234972),(572,594276508378418636390417957000),(574,1139539913710534820),(575,75564874330933331781435436),(579,33853944816854227697106988),(586,2693472354183590068233),(587,99135939067030405934293062),(589,122610110759111),(591,130307900350508),(593,139104127639596),(594,1333127619021299748),(599,9003096601385545547820),(601,8154384221869138329644),(604,12987070826228625252384),(608,111229993457179255739383856),(612,2109625641027444606210823382417430),(622,12618104421207048380486),(633,3247018808627396272159),(637,12544200349672429617172),(638,9445872510601608519837),(639,72846488526425624830746772),(642,309518863766161922952679604268),(652,139103926198300),(653,990910679573102740),(657,1711436585663037499),(660,1333127619088326694),(661,62870636594534725597626501),(662,9335160512713541959782),(663,7221300425026880611675883656675364),(667,604179121887633965383240810628),(670,842273747377504358),(671,21475229725),(673,59155838735760517916978286298338730020),(674,2804112281281264459785),(678,315820090035538133399380426651949542637604),(682,9003002018100078125204),(687,3568505807821385451963328367152592356148117508),(699,8670825501939333521452),(700,124826092304153396034289690),(703,4612194982366060085293),(705,9076897086833958805682),(706,2072827),(707,131403116462125),(709,33618195315698728174134142503306874507028446183463),(715,21475762205),(723,14020088509750059696187),(725,73752592536779440233095300),(726,999917878961954963),(739,34155549001379740152889376),(741,37782326460230224746831892),(744,8892375604548789895212),(746,1441220607819079735),(750,13134604257418516668461),(753,125905155538988),(754,128654337433645),(755,1387210947596951581),(756,131957033336935),(758,3020136468),(759,132506789388390),(769,15369789542),(770,15772442726),(771,4612208491515204829243),(773,140203907735654),(774,9076870068534930620518),(777,9076843043636752203878),(778,15235047526),(779,9224444023324233981996),(780,9076870068534930358374),(782,1031441426414854188),(783,8449599696438547783828),(785,9445872510601608519724),(790,9076870065234516426854),(794,1062977070777794724),(799,12101573075742046625860),(800,16577388646),(801,132506789159014),(807,128108474212454),(808,132507057823788),(809,128108407095399),(810,16577650790),(811,17114783846),(812,132507192090726),(813,140203773485158),(814,140203772993638),(816,1031442525658071142),(826,42041622589837823844735035772766748692),(827,1031441426146426982),(830,9039976578736566354022),(835,4949504700516090256064512454238252),(837,1071984266945257574),(838,8892402617899344486502),(839,170428463505446),(840,15495773987504701005869),(843,9003074083389892231270),(844,9003074083390160969830),(847,107598678099292685909925924),(851,1769974583719051309),(853,8389533797),(861,215418191262929458797800980484),(864,170428463505430),(865,9335151509363249078316),(867,1139536614571597868),(870,139104127500332),(871,8892362084954149797932),(873,1085496715362746412),(875,77380587593335931865243849),(876,139104396091436),(877,9003096605238198829158),(881,1139544862318092332),(882,175925887459359),(884,77380144857966262831267884),(888,73753035317191155001884716),(890,7933045818130055766118),(891,3136153676807193927696),(893,1085496717242605670),(894,8449577170191993028710),(897,855784545454309478),(900,8781695138458540515430),(904,11476983911),(905,486445391383330866),(906,77380587593332631719362604),(908,7933059328928937877606),(911,76473634987717076188545126),(913,1878069771674230839),(916,604187585659791991528058142822),(928,486445391383289904),(929,169327810813972),(930,186922815889437),(934,108863932801097),(935,427414925790639929054041973843213276119063),(936,279253416688222230),(937,100067437764770),(943,75566866754954021261688934),(945,130568490055422470280331314),(953,408350804574151652463742444436640946585609),(955,68726456467501),(962,943345977527170368691396460568),(972,3020161044),(973,7969952814325564416093),(976,1153060608600219836),(977,103366958029716727928602697),(978,1711537191580901421),(984,1031442526463664276),(985,279256165937102880),(987,77380587534778690275287240),(988,9224471030624857383014),(992,309520677413078201336492245052),(993,14020912673430744367133),(995,9076766468696171503718),(1009,1711436585126035516),(1013,1153060608197492924),(1018,59380540940347),(1024,1153060608667254972),(1026,93394131665626430660116500),(1028,125909316288644),(1029,8560284664479895593096),(1030,1387172462609227805),(1031,534852968530387177594783252633),(1034,522450545479622688),(1035,103367511432038939215175702),(1043,1153061708313116862),(1052,216056316706820),(1054,218255339962372),(1055,1139536613565079654),(1056,76473229105300961589108937),(1057,217706389553168),(1058,17249050865),(1059,224853215133712),(1060,3449173),(1061,3481897),(1063,175930249420825),(1064,4612154449418181255206),(1066,3252489),(1071,1441214007192510511),(1073,747653619948109896),(1074,215507366297616),(1075,12618104422856248696902),(1076,220455168622608),(1077,9445818464107210014865),(1078,59485346408086460724119711791028879376),(1081,108312969625746),(1082,1062975420436652134),(1083,72846340952480183121256612),(1085,959375584563241046),(1086,73753367385609378811306086),(1090,1153060609002873052),(1091,153936527073305),(1093,8449599696438547464345),(1099,3514653),(1100,8154447287659701805158),(1104,522474185583681572),(1105,217724777627703),(1107,465525885845849117605229356811302719365124),(1109,3449129),(1110,170427993604118),(1111,202317723713609),(1112,3547433),(1119,3481901),(1120,3547437),(1121,1333122671084904465),(1124,3547445),(1125,2535603292889062664220725840674864),(1128,8449599694789079015577),(1134,3547447),(1135,3383611),(1136,122610379309214),(1138,3547451),(1140,38083487868852574695440400),(1141,1139532766214004890),(1147,3547457),(1148,139104395894972),(1150,3252549),(1152,121504357056540),(1153,122610379309247),(1154,2535588436701712393992720102162480),(1156,19608222541185615862841066156418711620),(1158,3449161),(1160,3514697),(1163,139104396026076),(1164,217710416576588),(1165,175926021677101),(1168,75566940623002805772705955),(1172,871603483761773828233398468639),(1175,102762974721744530773262404),(1177,102762974726247580644819012),(1178,4612068861783136567316),(1183,4169378540207487811616),(1186,3481969),(1187,47834460545053),(1194,2892105),(1195,3514721),(1199,3416421),(1200,3449189),(1204,2393604140929073032062179803185200),(1205,3449191),(1222,990909029164671124),(1229,8707894651364685938852),(1232,26642636804),(1234,72845197015620544632070284),(1236,75566940582470409327886514),(1253,164933992292394),(1290,4280153588487384653860),(1295,9076798001594171441305),(1303,56826413405896542972796983),(1304,175929444253741),(1312,3416373),(1313,208915598639163),(1314,3449141),(1315,3911115109376611991556),(1316,105015844192401),(1321,139103926198485),(1322,1387172460931506196),(1323,3481957),(1324,2924853),(1327,3837193009699924213768),(1328,3383607),(1330,3383655),(1337,3514709),(1340,1387172463683010610),(1344,1387172460931465261),(1346,9003002018649833939091),(1356,15384998937023700500500),(1367,3911115109377417396240),(1374,119310501748822),(1376,7859114700806403817619),(1378,119310501748820),(1380,2629941),(1381,270242368337477652),(1387,21475344429),(1388,9003002020299303198868),(1396,175929444253756),(1401,1867813),(1404,619044377030187124733630783666),(1414,1736821),(1415,12550824068),(1430,11585104750433446322202),(1438,1711436584052031539),(1440,1607848842672619556),(1442,4538367472023697326116),(1454,169332575789092),(1461,9003096604688644874436),(1462,3121463),(1466,1053968221517553861),(1468,1139531116543770772),(1475,10920936417926702301220),(1478,1396172513494884402),(1487,119859250946199),(1491,2535588436701712380468724194795568),(1493,9076626847213795401767),(1497,1531279404348022813),(1499,93393799696299496032469028),(1500,7969961829224420925593),(1502,16980598910),(1503,34156213156227836159590432),(1504,12987016785232858259488),(1508,2535603292889062655211325952065584),(1523,12101532535098123534353),(1527,169332575789076),(1539,27808540860944496229498900),(1551,9003096601389707141321),(1552,13577312604388730675248),(1556,8560284664479895593158),(1557,9076793500193768792262),(1565,9445872508951737442492),(1569,1279091015596326932),(1570,170431215026231),(1579,75566940623001156505100451),(1591,9076770979996205891679),(1598,8449410519962276364451),(1613,139100905775148),(1616,4169441591702319382558),(1626,61151911480016112704244389577857826862),(1628,1333127617007878169),(1632,881516070392496665598707925012),(1642,175930249977918),(1649,1711436585461456956),(1669,1139539913710731452),(1681,973128469445687188618243383332),(1683,139100906020908),(1688,175925887459375),(1693,15053110678730052517934),(1699,139104127590618),(1704,4949504701725016120719537022992516),(1708,10920940896237092446243),(1728,13134604256868827963437),(1731,56494542842844044950808013286899089424),(1733,1062977070777917636),(1741,131403854700706),(1742,175929444237329),(1753,12282388612),(1754,46732600016925),(1756,16912957501),(1765,72846488485888830138253452),(1770,175925887426591),(1775,169331569164343),(1790,1657386792661884976),(1803,103367511432038939215175750),(1807,12987016786332369887264),(1809,1441220604396437549),(1814,812122821726039217393512292360),(1818,1157556508693053598),(1823,14020088509751939129404),(1824,7707625169460474244519336627019806),(1828,1333127618887024678),(1832,881506399539432153216383942692),(1833,9445872513899808121045),(1838,1490995),(1840,3911137633424881598480),(1843,21475328017),(1844,96717976684279712333619248),(1846,968391031162069145),(1847,1711436585662898236),(1857,2029317504987400634372),(1885,139104396091610),(1908,1585317652275470353),(1912,2892085),(1916,14160674900),(1917,391859900852355101),(1931,1333127619021160484),(1934,14611262491248032088094),(1941,26642522130),(1955,8449599694786998206597),(1957,1031445275377049801),(1960,1878069770264739860),(1963,454897651251863600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2486087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc61df82890719 0x23bc065875b01cd 0x8c4278799102a 0x2dd434281dd0f16) (w 0x4640f281b107b2 0xbc5168009036e 0xdc50280251432 0x148a03bca2b004e)) (q (w 0x2d47378a430a0a 0x1a1403b803113ea 0x9450c8b750166 0x6d40db81b107b2) (w 0x46401181e50012 0xbc5168037140a 0x2651580270f16 0x39bc30d80b3090d))) (q (q (w 0x16843c585230046 0x9651580b51486 0xc60ee828b1455 0x594560810f0add) (w 0xc942d5800b0a26 0x12c27287d51b66 0x1a141e58b750086 0x10b4059802506fe)) (q (w 0xc450c87970842 0x8c05a8a430b1e 0x28b401b8a050232 0x5bc5158027005e) (w 0x39406e800a804b 0x27d41df819501d6 0x28ac01b8a05004a 0x8c03f40098012)))) (q (q (q (w 0x960ee8a2b0f16 0x221c4fe8421019d 0x2754063805110fe 0x28ac01380250012) (w 0x2601b8a050046 0x21c4ea80c70bd9 0x960178a2d0012 0x27b4290898d037d)) (q (w 0xfc2108f4b0096 0x14a423389fd0466 0xdb451280171972 0x16e43ca811902b6) (w 0x2ec01b8a05004a 0x8c56580bf0196 0x23b453082f5042e 0x21c22088f11156))) (q (q (w 0x7740178a2d0012 0x8c0d58a18804f 0x4744fa4031804e 0x289450c884509fa) (w 0x23bc52080270062 0x1e540ee80250882 0x240438037140a 0x6ea004c02f145a)) (q (w 0x8c2cf837d1de2 0x390473440258f22 0x375409d8ce31c7e 0x1e2c520813c804f) (w 0xfe04e87848063 0x27446488dd0631 0x12e00782668087 0x7f44dd88f70835))))) (q (q (q (q (w 0x1ac43a740518b4e 0x2cb429183490aea 0x2741e587bf01fe 0x231c46f8a610626) (w 0x8c1f98a45136a 0x1b2c09740778f16 0x21e0fc82a080ff 0xb52044c6550f8d)) (q (w 0x1f3403f40918c1e 0x26601183f280ff 0x2032052c60f1081 0xca409540b38f22) (w 0x2fe2468286816b 0xa3a063c7d90709 0x8c57440cb8fb6 0x37601187b2819f))) (q (q (w 0x232072c7950271 0xeec111408d8f26 0x3ae26c892e81cf 0xb2a078c2270de1) (w 0x19b413140f58cda 0x3e63c785e681ef 0xd1a07ec7a701f9 0x8c56541038636)) (q (w 0x44e0118254821f 0x21f208dc0231ead 0x8c50a41218bde 0x4a63cb86868247) (w 0x3942041c0370105 0x1a84482412b8f1e 0x4e62ab8158825f 0xaa09dc7870c0d)))) (q (q (q (w 0xc9c14a402b8776 0x5063728f1c827b 0x2b20abc78f0a5d 0x1f5c51640ad874e) (w 0x56e3d78a2c82b3 0x28b20aec7ad1459 0x1f54516415f8fa6 0x5ae32b8a2c82cb)) (q (w 0x28b20b9c82d1459 0x2064516418387ca 0x66e40d8a2c832b 0x28b20d1c60b1459) (w 0x1c2c51641a98e0a 0x6c632e8a2c8357 0x28b20dac5d91459 0xfb451641b78ba6))) (q (q (w 0x6fe1f58a2c8377 0x28b20e0c3e91459 0x1c3c51641c987ce 0x7462eb8a2c839f) (w 0x28b20ecc65b1459 0x208c51641db904e 0x7964128a2c83bb 0x28b20f3c8211459)) (q (w 0x58c4ea41e99056 0x5860b089d482c7 0x27520c0c18113a9 0x5ec4ea417f82fe) (w 0x59e0b389d482f7 0x27520f5c5bb13a9 0x1ac4ea41f78b6e 0x1b603689d480d7)))))) (q (q (q (q (q (w 0x275206cc0d913a9 0x16e44ea41fb8786 0x78e0f189d483ff 0x27520c6c18d13a9) (w 0x37c4ea41898312 0x1a603489d481bf 0x27520c3c18713a9 0x6144ea418b8316)) (q (w 0x19603289d4830b 0x27520f0c1e113a9 0x64c4ea42019936 0x65e0cb89d48327) (w 0x27520c8c19113a9 0x5bc0b4418f831e 0x1be0b7806e82d3 0x16fa102c16f0b81))) (q (q (w 0x5bc1e3421582de 0x87e0d4873e82df 0x792111c4510dd1 0x1341c842258b86) (w 0x8d63c183ff009b 0x1e0a127c4d71265 0x60c0f4404d809a 0x6f41c8425582b2)) (q (w 0x2d40b3839484af 0xe3a131c3ff050a 0x9ae0c1825505ae 0x564136c18303b9) (w 0x2b6213cc6eb0de6 0x12fc2bf4117822e 0x7240c1824c84fb 0x8745a08132849b)))) (q (q (q (w 0xa1e23b85548267 0x1e542d7854316f1 0x23432c83028513 0x161403086d10bde) (w 0x236125829080c3 0x2814507894713e9 0xa2e30a8c568497 0xa3e2f285870c31)) (q (w 0xa4e6158c290429 0xa560b2815f091d 0x772136c15b04d9 0x4aa0dfc15b037e) (w 0x1ffa095ca4512c2 0xa6e3ca81ff03f6 0xaf2150c281071d 0x18c25884a7013e))) (q (q (w 0x57c12d862c80c7 0x77204fc16b03b2 0x6a434d42a98346 0x3bc13d85e28567) (w 0x2be213dc60f044e 0xafe285842d1b66 0xe42160c06500f1 0xa82161c3ff02c2)) (q (w 0xb0a0e4c1590392 0x5020e0c1590382 0x1b40cc42a1873a 0x1f3c72942c583ee) (w 0x98e19482628593 0x23ba165c6b51cc1 0xb560118ae90e46 0x2a16bc1050291))))) (q (q (q (q (w 0x16f42598063050a 0x6640c7816702c6 0x60c2bb406380ca 0x20442f841e85b3) (w 0x74c06b8a4511de 0x66206bc3bd0602 0x74e0e081c90582 0x9b2170c15904c5)) (q (w 0x244e7426d82b2 0xbc60e781be85cb 0x122181c439101d 0x72403c4319843a) (w 0x291a0e0c3ff0382 0x4ca0e4c0fb047e 0x28644fe8251081a 0x57c0ec81dc8267))) (q (q (w 0x399c05e423f82d6 0x377c52288f1136a 0x8c51589ed017b 0xc6e50c8a050f1a) (w 0x70418280651349 0x157a161c1590586 0x104c17782ff112e 0x43c46788ef0822)) (q (w 0x34c18c81f3126a 0x289416181d70643 0x27d4191818305ca 0x27f410e859d01fe) (w 0x84635580230422 0x4471182c70531 0xac4dd88ef1182 0x84417a86b905f6)))) (q (q (q (w 0x874011878d0b3a 0xc6c5028a191456 0x27b401180bc8423 0xbd435c834c817b) (w 0xb0e0f181c08533 0x4ec4fa83230642 0x16741728023043a 0x28ac50281c70532)) (q (w 0x4ee18d82111432 0x17fc300816b0f05 0x2f63c380bc8423 0xe441628167091d) (w 0x5641ff82c305b2 0xa6623b83230306 0x22fc52289b70f49 0xe5c13889cb117a))) (q (q (w 0x1c640d18255037a 0x39c35c82510cc6 0x60c0ac815b1432 0x7c02e40e78646) (w 0x2abc0d38c4302ea 0x399c070853f05de 0x29145a2889711e2 0x39bc3e187e1119e)) (q (w 0x1a940eb85a50f0e 0x8c10e81110d6e 0x69c0d78578803f 0x1d6c3b088431232) (w 0x14fc53c808105de 0x23dc4648e6701c2 0x1adc00f89af1376 0x8c3c381110d4a))))))) (q (q (q (q (q (q (w 0x1e200fc5a5043a 0x131c24784cb03a2 0xe5c15582810e7a 0x9540de839108fe) (w 0x198c38c86d30346 0xa6400f865f04a2 0x60c1918a2501ce 0x2864355815b02b2)) (q (w 0x399c698846a803f 0x237c47889b5033a 0x231c52285a10b26 0xc543df811d01fe) (w 0x8c10e801f13ea 0x286405e82e51432 0x5b40c8401f8276 0x138c1bc405d8a42))) (q (q (w 0x2eac1fe40818efa 0x7c51540bd84d2 0xb0c06481c0803f 0x39e0b383908193) (w 0x31a088c2c303a5 0x17c421940c783b2 0x1c046fe8727008a 0x2154691898509b2)) (q (w 0x228c2028865108e 0x23c4137869f1cce 0xf544258a57128a 0x46c4668a4507a6) (w 0x1e344f683131bbe 0xc04336821d0046 0x46c09189ec8237 0xe208dc21d0f1a)))) (q (q (q (w 0x8043fe87ff03aa 0x4ee0b98a248073 0x7740f381c305b9 0x20c5de816b0346) (w 0x20040ea81eb091e 0xe44f68a250db2 0x8c5de811b0276 0x296408e411b8402)) (q (w 0x7340ef88e91a46 0x33c2028721059e 0x15c4478898b1b3a 0x8c34e86cd0256) (w 0x5b6180866d043a 0x4341844b0089 0x76430282430c32 0x6119815b0676))) (q (q (w 0x1f2400086010ec5 0x77c42a8d2309b2 0x101420181411a62 0x23c4134826f1b3a) (w 0x2914464884b14ae 0x27d418a811d119a 0x7540f5848f05b2 0x1e345de816d1006)) (q (w 0x80410e8023013a 0x2864336871d0676 0x43447040018602 0xf241b481e50212) (w 0x23c413480cf0466 0x4744668a451096 0x7ac24782d913ea 0x8745de880103aa))))) (q (q (q (q (w 0xc04336815b0402 0x58c06f800a82eb 0xb840c183910222 0x4b45cf81928323) (w 0x8cc1e481c706d2 0x9a405e80cf080a 0x2334522884b11e2 0x8c0c889f5023a)) (q (w 0xc04336815b043a 0x39e0c180e6817b 0x34c44328a571a45 0x29144788d9d0806) (w 0x39c4fa811d119a 0x5d43f680bd0ae2 0xc04000876d02da 0x8740118bbd0cda))) (q (q (w 0x619d82011432 0x197c4fe840d1689 0x237c39d84cb06ea 0x231c182822300f2) (w 0x4741e481bb04e2 0x27d40ee869b062a 0x123c16c81a905e2 0x1b6440081d503d6)) (q (w 0x4ec01c8769144a 0x80410e8023177a 0x44e7403982b6 0x7c50c811b0072) (w 0x110c14987fa8003 0x20c36c864302ba 0x2ef44f68a25141e 0xe609d802309e2)))) (q (q (q (w 0x20c05ec1a303e9 0x1da44f68a25141e 0x123a01cc0230072 0x1bec32188990dae) (w 0x1bac436411b8346 0x6ec1fd86e905fe 0xc0c322412d8792 0x79437581ab036a)) (q (w 0x4b60ad812d03ba 0x8542bd857d0a91 0x18a4203812d098e 0x55408d86010cc6) (w 0x1b6408689f50ff6 0x2ef45128a0f0c46 0x27f40eb878d09e2 0x1ba208dc15b0276))) (q (q (w 0xc14375873b08d2 0x198c21c81b50c8a 0x1bd45dc85490c02 0x289450786d9021a) (w 0xe40ad811b0ed6 0x27f44e7813b066a 0xabc5d987450b2e 0x225c5398a5711e2)) (q (w 0x233c4668a4514ca 0x75c18c80d3118e 0x274011821d0002 0x27f2000c01f1432) (w 0x14744c58ac51842 0x19b418084770256 0x273c579802309ca 0x1e5450c848f0276)))))) (q (q (q (q (q (w 0x200c34e84a303fe 0x8040ff80ab0ffe 0x210a01ccbbd0f2a 0x114c70f82cd0b92) (w 0x268452388c3115e 0x55c72486ad062e 0x255c1ee8a790d3e 0x257c455812b128a)) (q (w 0x23d406180d11482 0x297c47788f111e6 0x19b41808597021e 0x874011878f03ae) (w 0x43e36c8a248157 0x79c0e1804707dd 0xf7c0b58605047e 0x11e0d489f513da))) (q (q (w 0x26c08685670291 0x1ba403c85db012e 0xbc40f381dd0376 0x185c09a804702b6) (w 0x16d4512848f0352 0x298408782c90ff6 0x4ec07280f9118e 0x1e545de8a190156)) (q (w 0xc01c801f140a 0x7c0008a05177a 0x88418f88a88003 0x73425e82cf0a8a) (w 0x101407b80f5053e 0x23c44c588bd15ae 0xbd433686af0256 0x11a001c0230432)))) (q (q (q (w 0x72c0fd88c714c2 0x3aec24789ed0ffa 0x75409d8bbd144a 0x3aec512403983d6) (w 0x15a4329871e808f 0x51c0a4834f0a76 0x21ac32f8221006a 0x6ec4708079021a)) (q (w 0xbc40d481dd03ce 0x123c0ad8bbd1432 0x474466884b144a 0x7ec0c3818d13ea) (w 0x7ac01c80470ffa 0x273c17a8bbd03aa 0x286400080030276 0xf2456b4039803e))) (q (q (w 0x28940d1804783ba 0x1fd4522816b11e2 0x1a740fd89f5023a 0x2ef401c87fb0ffe) (w 0x286400080030276 0x23c40234039803e 0x2a040418a450346 0x1e3c5de8e5d13da)) (q (w 0x219a023c7650046 0x183450785c30872 0x190c384823103ce 0x1fd409988c70346) (w 0x39c4fa8315023a 0x2ef434e87f71d76 0x8c50c878f013a 0x20e3b2876d0ed2))))) (q (q (q (q (w 0x8845a2840d0ee5 0x212c45f865f06ea 0x233403d886b11be 0xc5408e8079118e) (w 0x9c44fa83c90376 0x6a434d826d03ba 0x8c10c82f505e2 0x3ac20b8628812f)) (q (w 0x27f42ae840d1982 0x39650c878f04a2 0x3ae0d186430dad 0x9c410481f10015) (w 0x1ac0c4817f052e 0x101c1198dcb00a6 0x1804331862904d2 0x86424880e501d6))) (q (q (w 0x14e4008a190f1e 0x864128813101c9 0xc2439d406b9432 0x68c32181bf10d6) (w 0x1f41b8829681cb 0x136c02283fb0ec6 0x1a9c523885303be 0x4fc1108d810262)) (q (w 0x198c2ee820d023e 0x1ac22580e50c02 0x23c4029848f0ae2 0x29cc42588bf14ae) (w 0x233c4668a451192 0x27d418a811d118e 0x25c28c880103f6 0x1dac51280470106)))) (q (q (q (w 0xe43b4876d0eca 0x86417a8bbd140a 0x8c3c7809d045a 0x4001813b139e) (w 0x94201cc01f1432 0x3aec1448117158a 0x4744668a57144a 0x11dc14d87fb13ea)) (q (w 0xe4278879503fe 0x2ef400189cf0276 0x28640008219003e 0xe606985ec8007) (w 0x19a023c16b0551 0x23a44ae87610462 0x11c3a085dd0e26 0x272c17b83c9058e))) (q (q (w 0x283c47888bd07f6 0x9442a885670256 0x86417a8bbd0f6e 0x1e3c04e83b303ae) (w 0x14e75d869d1432 0x101c1088bb7045d 0x11c412e8b0f0176 0x1394029856b0682)) (q (w 0x2ef434e8ebb0ff2 0x1e5450c878f0432 0x11a029c36f04ca 0x23c45c383fb0792) (w 0x72c4668a451096 0x294c0d4826d13da 0x9940b780530ff6 0x1e544e7813b144a)))))))) (q (q (q (q (q (q (q (w 0x2ef401c8a050156 0x75c50c821905ea 0x400f80030766 0x11c48181e68003) (w 0x2400040038346 0x16941db87e28003 0x11e25180c6803f 0x14e0f181e100f1)) (q (w 0x19e0cf85cd102d 0xc8c0c1825704d5 0x1ae0ad8bbd1a4e 0x7740ed815d0bb5) (w 0x65c0348b0e80fb 0x2a041c1670222 0x1b0a04bc0df01b2 0x444041876d0d9a))) (q (q (w 0xb840238519012e 0x31bc50740838402 0x1c42fc85511df2 0x111c4fe84bf1782) (w 0x1c40ae8a0e8157 0x87a038c9fd0156 0x1fec2da8a53099e 0x6a403e40ab977a)) (q (w 0x2ac52980731492 0x1f65de87fb0592 0x31e348896b086d 0x37e34782030d81) (w 0x5ac30281d90c31 0x5940db81e481cb 0xbc00040eb82ba 0x1be03a806e8003)))) (q (q (q (w 0x2d203ac0fb0d75 0x59c247800b0fb2 0x64c036806902c6 0x2d613180970332) (w 0x186207ac61b0001 0x68c25782b504c2 0x180c3cb85ef0ca2 0x5f207bc00102d6)) (q (w 0x3e6000879709ca 0x21d42b58b6b024d 0x42f787970842 0x43e3cb800081f7) (w 0x2088c4210001 0x1b44000411b8f26 0x47e3288000823b 0x2095c60f0001))) (q (q (w 0x18d4000412d8c22 0x4ce31c80008263 0x209fc6330001 0x10b400041478c62) (w 0x55e213800082ab 0x20b2c6dd0001 0x1094000416d88da 0x5f633d800082eb)) (q (w 0x20bfc62f0001 0x1b2c00041878c6e 0x63624f80008313 0x20c8c6c50001) (w 0x266c00041978cfa 0x6764d480008333 0x121a0cfc5d10001 0x307c00041a781ea))))) (q (q (q (q (w 0x6be44280008357 0x20dfcd0b0001 0x351c00041c39876 0x7466c580008397) (w 0x20e9c61d0001 0x3d443141d59aa2 0x78e7a5800083bf 0x20f3cb750001)) (q (w 0x5e400041f186a2 0x7d623e800082f3 0x2101c4ff0001 0x222c00041438286) (w 0x84614e80008413 0x210cc0f508b1 0x1a6400041b38366 0x87e2a68000843b))) (q (q (w 0x2110c7290001 0x3cc00042238db6 0x8b663e800081e7 0x2117c5ef0001) (w 0x198400042438d9e 0x95630f800084a3 0x212bc6fd0001 0x193c00042658cee)) (q (w 0xa0634b800084db 0x2074c0e90001 0x20fc00042898c06 0xa5e16980008527) (w 0x2052c0a50001 0x19d400041218242 0xa7646880008537 0x214fc8770001)))) (q (q (q (w 0x21d400042a98f42 0xb1629680008557 0x2163c9210001 0x1fac00042c9922e) (w 0xb3e1fc8000859b 0x20f7c1ef0001 0x49c00042d38d8e 0x89e1138000824f)) (q (w 0xe92078c0f10001 0x3bc00042d981ea 0x33607a80cc81df 0x207ac4230001) (w 0xcf400042dd8bc6 0xbee1dc800085ef 0x2114c2290001 0x1ec400040bf817e))) (q (q (w 0x4a6094800085ff 0x2181c4af0001 0x29c0004017802e 0xc5e2158000814f) (w 0x218ccf470001 0x23c000407f80fe 0x15e02b8000811f 0x216fc2df0001)) (q (w 0xad400040918122 0x9ee13d8000856b 0x218dc8090001 0xafc000406180c2) (w 0x176039805c8003 0x123a15fc7db058d 0x3920c6c199031a 0x57c072c1d904b6)))))) (q (q (q (q (q (w 0x43c0d9814703ce 0x5cc03041998512 0x2de402782c48367 0xaac13281cb09ca) (w 0x4f40f3425b8222 0x486090848e827b 0xaac0a3813d0889 0x4f6320810f0512)) (q (w 0x92411383f1091d 0xb1e272814503a6 0x88611180050441 0x8c0a2821f059d) (w 0x1e6c10582270452 0x4442b5826d04ca 0x92418b421f85ca 0x160c14f848f0456))) (q (q (w 0x138c2a481f11b66 0x1904172810f021a 0x88e1178289056a 0xa2411782b50241) (w 0x36c1674121821e 0x89c11484e50016 0x15ac13682650332 0x366c306419985ca)) (q (w 0x3da14fc2890c26 0x7c400540f78486 0x43c27280cb057e 0x3bc18e800a8197) (w 0x35c5d382e10d3a 0x5c25f83b10602 0xa240ac819913fa 0x27b41c4816b021e)))) (q (q (q (w 0x28ac01780f7144a 0x290406f8a548333 0x86c47688ef14c2 0xb441e580770baa) (w 0x28940cc89f5074e 0xb9408c84f101ee 0x27b45158389005e 0x37e0ab820480ef)) (q (w 0x9342b5849b03d1 0x48427282bf0196 0x68c117860d0c32 0x5ac172810f0512) (w 0x5c3bb40f782b2 0x1dc51589ed0626 0xb6016822a80ef 0x244077816d091d))) (q (q (w 0x3e40ac8783058e 0x5ac08782890646 0x9ec09e800a8123 0x1a2c306829501de) (w 0x8bc15a811f0606 0x5ac08782890346 0x14842c780fe8233 0x74c09981350416)) (q (w 0xb1c3c1829502ae 0x2f2434e80ef1b66 0xc043df89fd097e 0x28944fa821f002e) (w 0x5ac08782891456 0xb940488db90712 0x24601780770232 0x176c02f81090e05))))) (q (q (q (q (w 0x1d7c419823f03ca 0x3e40c1815901ee 0xb9408782890646 0x24403b802f02d6) (w 0xb942b3822280bf 0x99401680fa81ef 0x1a2c30680f7088a 0xb9414481a3045e)) (q (w 0x85c00d402d82d6 0x17c5158a2513ea 0xbc03b8091005a 0x17e4228060805b) (w 0xbc0238a5305a5 0x8040f74047805a 0x185c247406183fe 0x5340db813503a6))) (q (q (w 0x20422285670a92 0x8cc07686eb0c5a 0x12fc06e8751177e 0xf2c00b830103ae) (w 0x27b451289fd13ea 0xbc0b581b3008e 0xaac2c282e506d6 0x18414480f501de)) (q (w 0xb1c1624047805a 0x3bc02386411b66 0x11e016828901ea 0xa4c052825d091d) (w 0xb94088856b04da 0xa2c14f4077805a 0x42c0b440918c26 0xa1c54288eb0a92)))) (q (q (q (w 0x43c2d781b70196 0xc62052c4e30ace 0xa2404840cb81c6 0x6fc0b2848e8123) (w 0x27a06ec5851006 0x2a04fc2890312 0x1ee416283270196 0xb9408784e50b5e)) (q (w 0x37207bc6410b0a 0x79c28d40f9821e 0x2041b081d9026e 0x190417282490e06) (w 0x1d7c0f88db28103 0x43c144856709c6 0x23431640fb85ca 0x1302046c1d90d36))) (q (q (w 0xa2c466862d128a 0x2de405d8135065e 0x43c144869d02fe 0xb41d6858505ca) (w 0x40a084c4e5008e 0x298448689450b16 0x101c47688f111e6 0x11dc1e58b7915ae)) (q (w 0xbe4084880302de 0x27d40488017042e 0x11140658557161e 0x16bc05282c5141e) (w 0xb94087828909ca 0x2744f680470b0a 0xb402f8a25097e 0xbc0b5807713fa))))))) (q (q (q (q (q (q (w 0x6b405d8554814b 0xb94087833f0bda 0x27b400b83ad13fa 0x1dc02f8a2505f2) (w 0x14a2084c047005a 0x298445580fd092a 0x23b447880c308ce 0xc4c29f85ed03ae)) (q (w 0x2a424a410b85f2 0x40c07e834904de 0x298446f88ab165a 0x10f447688f10e8e) (w 0x7ec4fa83cb15ae 0x27c52988030216 0xbe40848a0f088a 0x2940e58017042e))) (q (q (w 0x17c1898a25005e 0x1dc4fe809d075a 0x11c0168585021e 0x1a8c122407793da) (w 0x10461088af0bf6 0x22ac4a289570b46 0x23cc47a85c708ce 0x85c2cb81d711e2)) (q (w 0x10625f855705f2 0x20431681bb1c69 0xb9423b82890492 0xbc02081fb0ff6) (w 0xeb42228221144a 0x283c00b825b13fa 0x1614401804701f6 0xb1408780f70396)))) (q (q (q (w 0x20603b8641005a 0x43c269809b00b9 0x12d4046848e80bb 0x554047802900ba) (w 0x139c040800b0412 0xb9423b8289058a 0x2894017804103f6 0x27f41d684450442)) (q (w 0x283c00b864104b6 0x1614401804701f6 0x43c03b80f70396 0x32c6d94029805a) (w 0x240403b82e50052 0x5c50787dd0082 0x289427883ad13fa 0x111407b81cb0442))) (q (q (w 0x190412d858501f6 0x43c03b8047005a 0x110c1af82808053 0xb632a828904da) (w 0x11e0cf80a30579 0x17611788450385 0x1de0b5829503d1 0x1d9c040c16d0439)) (q (w 0x1de0b581e900ee 0x2360c781c50581 0x1862001c0bd0005 0x5ac14481a3045e) (w 0x1d9c1818434811f 0x9441138263048e 0xa2413682570e12 0x1de0de80768137))))) (q (q (q (q (w 0x23c16d824d071a 0x26c17083ff0346 0xf241128e16813f 0x20cc39182d51276) (w 0x10e42a9809f144a 0xb8404d829f141e 0x28ac4f68029140a 0x564136809d02d6)) (q (w 0x2f4507409b805e 0xa2406b8171144a 0x27e0148a050f12 0xf2c173843f1375) (w 0x281404f809b13ea 0x28ac01789ed0052 0x385c1e480ae8137 0x183411984390d1e))) (q (q (w 0x5ac14481a3011e 0x84c37b409f813a 0xbb46ea81151b3a 0xa52051c59d0b96) (w 0x289404f87670356 0xec414485530146 0x24ec46a88ef04da 0x2960148a050056)) (q (w 0x77c119803f00b5 0x26c01588ef014a 0xec401787890896 0xa450280371456) (w 0x1b4130409b93da 0xb6c3a980470572 0x68c117811f011e 0x11e17083ff0052)))) (q (q (q (w 0xd743508d3b115d 0xc042e38ba71312 0x19c425f82390e46 0x157404e87890b3a) (w 0x40c5b682e680db 0x23c023823313ea 0x274017806d144a 0x27f42ae85cb01a6)) (q (w 0x27b41d8859d0136 0x11e0148a051456 0x23c43c81010c19 0x289443481a3045e) (w 0x375417680a31dd2 0xac47788d512a2 0x27f42ae80c1008e 0xa2404e83130136))) (q (q (w 0xbc0b5859d13da 0xec40148a05006e 0x8ac0fa40379456 0x39428c40478862) (w 0x161408d82891006 0xa3a036c02f006e 0xf24517838d0652 0x62407a8167087a)) (q (w 0xa240fd806d0396 0xbc0b580370fba 0x27b41898029161a 0xc343a2409b84da) (w 0xb41408a0f0416 0x34c58680370236 0x27b40148a050136 0x95c274828a8147)))))) (q (q (q (q (q (w 0x3d40928a0f03be 0x281404d80a30396 0xdc2c2811b0052 0x27b4189802f02d6) (w 0x28c4512409b8896 0x298411888f1013e 0x28142a988c7148a 0x8040dc83cb0052)) (q (w 0x1b4507820b0732 0x161408d802d0502 0xa4586802f006e 0x27b404d89f504da) (w 0x110c2748090805b 0xf2c48d406d84da 0x3d41d18a4511e2 0x2c3401b89ed005a))) (q (q (w 0xb604d89f50052 0x1c2403681d9091d 0xa4c04d802d0496 0x46c014828904da) (w 0xbc0b580370b0a 0xaa428c83f4805b 0x9fa036c1fb0236 0x35641378e67007a)) (q (w 0xf5442588bf11e2 0x10f44668a4507a6 0xc040418a81042e 0xc4c1b782e50046) (w 0x354741403d8ce2 0x24a406082e30d1e 0x256c2c78a611532 0x8040f788ed11de)))) (q (q (q (w 0xf2c21e83fd0226 0xf44fa80230602 0xc4c04e8b0d005e 0xa450289fd0aba) (w 0xdc016805f144a 0x17c512802513da 0xa4502802d13fa 0x1462012c03713da)) (q (w 0x98c005402d8552 0x2d201bc77909d6 0x8a4098403d87fe 0xb74099409182ea) (w 0x24a04dc76d064e 0x24e32082890362 0x68c117868b0015 0xa0427681ca813f))) (q (q (w 0x19041938005058a 0x69412840058236 0x7ec02682eb0e12 0xa414483230306) (w 0x9b42c2811b0c82 0x5d411481868147 0x11942308148814b 0x18340a3810501b2)) (q (w 0x19040d1811f013e 0x24c0298289014a 0xdc11a409f84da 0xf240e681fd13ea) (w 0xc44778cd5080a 0x281404f8a250602 0x36cc3c18029161a 0xec4012802f0c82))))) (q (q (q (q (w 0xde144826d014a 0x283c2cb80a71449 0xdc0f9817111de 0xde0128029140a) (w 0x11bc05c835500ed 0x2440058097020a 0x23c08f81970d1a 0x1dac37a876d0346)) (q (w 0x94136809300a6 0x6f41ff839080ef 0xf240fe81e513ea 0x24ec4a88cd500ce) (w 0x2894419803111de 0xbc1d8817100ee 0x1dac37a8a0f0aa6 0x19042ce80370eda))) (q (q (w 0xa45868025140a 0xde1728a2b013a 0xccc42489b51679 0xa52033c8050a02) (w 0xdc3b38081005e 0x73412f8266806f 0x388c7338441001e 0x3fc01588ef1152)) (q (w 0xcec2ce802f05ea 0x9410b8029140a 0x3e51580370776 0x58c04380950065) (w 0x39c2de84ab00c6 0x25c2bb838f0722 0xffc161803d00ca 0x56419181c105c2)))) (q (q (q (w 0x34c0eb808a8067 0x60c01940378b3a 0xec402889f5006e 0x28142ae82e5005e) (w 0x28ac0148b0d004a 0x9f201ec00f13fa 0x22a402540778ce2 0x8cc015804b91de)) (q (w 0x2894017808f05ea 0xa4502859d00ee 0x85c00789fd1456 0x119416b400f807a) (w 0x51c30682dd08c2 0x1904144826d0502 0x5047958b5c807b 0x1de01188f71192))) (q (q (w 0x237c0c7815306e5 0x33c03c88ed00ca 0x170c0f483c90376 0x30403b895b0be6) (w 0xf44fe855d097e 0x9c4141809700a6 0xc040ec807f0c2e 0x27d4512858f0a32)) (q (w 0x804041805d03de 0xa45868a050c82 0x3c07a85850236 0x8c01282e5005e) (w 0x53c0448a0e807b 0x15c14d82270016 0x46c144826d0502 0x8c172800f01ea))))))))) (q (q (q (q (q (q (q (w 0x281401e859f01a6 0x24fc51240578052 0x15c4fe805f0aba 0x8c01e81d70b3e) (w 0xf60078029140a 0xa016c02d0599 0x161414482c902e6 0x20f413a841c8007)) (q (w 0x32d202bc0c501aa 0x272c2b882771942 0xbc007869d0396 0x100c4668945117e) (w 0x11041ae898505ea 0xe8c52288f11a62 0x8c01e8029161a 0x53c12481de80bb))) (q (q (w 0xa040a3829b10e6 0x34c402b801900ba 0x28946ce82a10806 0x291445f88f10006) (w 0x28c4fa83a3119a 0xa24225826d000a 0xa45868a050c82 0xbc10b800f0236)) (q (w 0xf401282f50046 0x11c266852a8007 0x7ac381853d00f2 0x5840bd81810a32) (w 0x1341c880dd021a 0xc8c0c181fb01ce 0x46c32080290512 0xc2c172802f0b0a)))) (q (q (q (w 0x94007800300be 0x15c6c34005807a 0x367400c82a10d46 0x22fc4a288f11842) (w 0x29141e683cf14e6 0xe8c21e88cf119a 0x19c400289f5062a 0xc4fe805f144a)) (q (w 0x3c0148b0d140a 0xf417a8023042e 0xf40148a050072 0x16095848e8007) (w 0x2fa007c2dd0319 0x4a2012c0970316 0xa62b5811102fa 0x51405d874301e5))) (q (q (w 0xa741a0825505f6 0xe62b58111021e 0x14da007c12b001d 0x46c1ac403d826a) (w 0x672023c7b50b0a 0x57452981f5009e 0x161427181e305fe 0x5e401e404d8222)) (q (w 0x72c17b811b01de 0xf6088856b04ba 0x4fa027c43b0199 0x37a02ec12d044e) (w 0x155450f851f0af6 0x74001405f82ba 0x1960b981ae803b 0x185a03cc1ed0801))))) (q (q (q (q (w 0x2c0f381a902be 0x7c408381170a3e 0x43c0ae84e30ace 0xb940148447023e) (w 0x1e452a407f8006 0x206011825880f3 0x27d411e829913d9 0x8643ab87bf0c96)) (q (w 0xb9400b83b1005e 0x83c00e40838006 0xa644f6801d8132 0x2394458808113ea) (w 0x20c4b888c911ba 0x5c1d8802f09e2 0x2061728009013a 0x76004809d0039))) (q (q (w 0x2fbc10d820f114d 0x27b414c89f5015a 0x8c446488b1003a 0x2044d789bb14c2) (w 0x1fc507843b0f82 0x5c1d8802f09e2 0x289401489fd013a 0x7617280030012)) (q (w 0x283c77c856700bd 0xb94017810f09e2 0x125c4aa84b880bf 0x7c3f087bb034e) (w 0x14fa00fc5a503ae 0x26ec47b835705de 0x10ec2e285cd003e 0x740eb805f0272)))) (q (q (q (w 0x1f74014844713fa 0xc00b83b1144a 0x3b41d4401d85ca 0x8cc11d83690022) (w 0x39b4507843b10a2 0xc4404e844713fa 0x27b40c1815b0ec2 0x1ddc18a89f50626)) (q (w 0xb94001802f002e 0x7e0c881268023 0x740088203158a 0xb943c584f1144a) (w 0x283c02f807e8023 0xa422389fd0aae 0x761728003005e 0xc223874d13f9))) (q (q (w 0xa400f82028053 0x743bb831313da 0x442a88a25002e 0xada008c2e50fba) (w 0xba40ad825300de 0xa1429f8783045a 0x27d447782950652 0x47c0e9822701d2)) (q (w 0x4d42f682731ea2 0xc6c0178a250762 0x11dc07180db0b4a 0xc08780110176) (w 0x12fc027401185ca 0x2434066401d8006 0x246473488fd11e2 0x199471f8ce31c82)))))) (q (q (q (q (q (w 0x20e200fc003097e 0x21940f68013010a 0x367419980991c5a 0x299447b88c9121a) (w 0x26bc4dd89b50462 0x2743e084f3003e 0x199412084bf0626 0x4e2ab80030876)) (q (w 0x41c00280f10015 0x111c2f4811703ee 0x159c2aa815d03e2 0x13c45078ef905fe) (w 0xc172802f021e 0x139c007848e803f 0x954167811703ee 0x43c2788111158a))) (q (q (w 0x554005400f85ca 0x291c098805d0142 0x86c107869d0d62 0x1efc0568bc90416) (w 0x27b43e0829913ea 0x12fc00985570876 0x7c00789fd0bd2 0xbc38e810f09e2)) (q (w 0x199c180812f013a 0xc3c580110762 0x56c13c400f85ca 0x1d6c46589ed13ea) (w 0x1ddc35983d70036 0x1f7438e8833042e 0xc0433383b1005e 0xe8400740138006)))) (q (q (q (w 0x3e008878b0026 0x2ec23b85a5040d 0xb9400883b1001e 0xb942b58254801f) (w 0x1f40ad80008023 0x1b8c15282a30266 0xb7c47c813b021e 0x4ac0d4869b052e)) (q (w 0x194529811d0b0a 0x3c515802f144a 0x1cc18480aa8003 0x7740ed815d0bb6) (w 0x40b78381051a 0x4ac0d482970d36 0x47416f890114a6 0x289409d88f900ca))) (q (q (w 0x1614017810f09e2 0xb62000c00f1456 0x1c437684a10b2a 0x25144ab88af1842) (w 0x165c18088f311ea 0xf40eb89fd0cca 0x28ac01784f100c2 0xb940018001001e)) (q (w 0x290403c83308027 0x27447688ef0462 0x72a00dc0090626 0x7ec401819302ce) (w 0x10141e581c713ea 0x1614011810f1462 0x7e172847705fa 0x14d401086b50391))))) (q (q (q (q (w 0x10dc31f8c210c96 0x25143a4874b09ba 0x8c45328a41121a 0x23bc47888f30036) (w 0x8c04e801f11da 0x10ec2ab801305fa 0x1994515833f141e 0x240423b801113fa)) (q (w 0xc000800f09e2 0x125c610401b85ca 0x23f44888945003a 0xe8c15088cf119a) (w 0x199421d855705fa 0x39c07c401d8006 0x7e2c281fb0646 0x761d18ac90039))) (q (q (w 0x101c3f881d10a41 0x170c0de89090326 0xf240e381dd03d2 0x161408780cf0882) (w 0x1c742f4815b0aae 0x1d244b486eb0e96 0x27b400f89f5003a 0x283c21d801b005e)) (q (w 0x199425f8a2b067e 0x240423b801113fa 0xbf404e800f09e2 0xb9400180010026) (w 0x2f9c1658c208043 0x8c448689450f46 0x8447688f111e6 0x743a4874b05e6)))) (q (q (q (w 0x27b400f89f5018e 0x10ec33284bf0036 0x4450789fd0aae 0x13c44808477067e) (w 0x2740078a2b005e 0xc000801305fa 0x16d423c401185ca 0x13401c807b0892)) (q (w 0x27f40228111158a 0x3c515802f09e2 0x8c23380350e3a 0x214c4778a4103ae) (w 0x22ac29482371072 0x30c00b859711e2 0x400985ed01a2 0x2417280030022))) (q (q (w 0x104223887a801f 0x12944f6800f0896 0x165c10b88f11156 0x40098011002e) (w 0x600182e50046 0x5f4048400f940a 0x73c0464011823e 0xa9c34d81950336)) (q (w 0xa009c12b031e 0x34c00740178bd2 0x7611e80028037 0xa00fc4470005) (w 0x52c17240218cce 0xf60a482e48073 0x3a020c4f9001d 0x544172404d89f6))))))) (q (q (q (q (q (q (w 0x1160048044809f 0x3a02fc56905c9 0x167400740618aba 0x1c608282e480df) (w 0xb92039c553001d 0x19140014079821a 0x1f611d800280f7 0x3a03fc59f001d)) (q (w 0x2af417240818812 0x2160008b0c8107 0xa043c805001d 0x361c0074089971a) (w 0x236603800e8117 0xa047c6910005 0x40ea40919e2e 0x25677d800e8127))) (q (q (w 0xa04ccc450005 0xc3c001409f8e22 0x28e1a980028143 0x3a052c745001d) (w 0x19a400140a78182 0x126024800e8153 0xa055c2af001d 0x172c00740ad8992)) (q (w 0x2d61f08002815f 0x15b205cc3d70005 0x2cc00740bd8002 0x30645080028167) (w 0xa061c2b105c9 0x53417240c58246 0x32e092800e818f 0x3a066c947001d)))) (q (q (q (w 0xc400740d19b6a 0x9e013800e8063 0xfa015c02b001d 0x24021403f8012) (w 0x10e10680028013 0x852069c1e105c9 0x7cc00740d58002 0x366135800281af)) (q (w 0x18a06dc24f001d 0x412540638002 0xe035800281bb 0xb92035c09705c9) (w 0x14c17240978586 0x32606482e480a7 0x3a033c067001d 0xcc172405180a2))) (q (q (w 0xdc00740018002 0xde02b800e8067 0xb92007c019001d 0x6c0644019804a) (w 0x127419580670176 0x21400881a70016 0xbc512806f0046 0xac477805a804b)) (q (w 0x1f8c3ac87bb004a 0x17c01f8e6f0fc2 0x27d400e806f0a4a 0x96042802300a2) (w 0x70404b830700c5 0x441ff800b0656 0x12a02bc02f00d6 0x12e015821705ea))))) (q (q (q (q (w 0x9402b8095141d 0x1444fa8a250626 0x7402580850046 0x101c04340259456) (w 0x89c00d80b30262 0x1bc0be802505c2 0x214011805113ea 0x28ac00e804b023e)) (q (w 0x69a012c02f144a 0x1d643dd80410102 0x39bc3f087e3126e 0x8c042803f0012) (w 0x18400e804b00de 0x1a406981428013 0x3b406380390452 0x2429280ad017a))) (q (q (w 0x2bc01980bb07fe 0x944fe80b500c2 0x7402889f50096 0x8c0428a2506d6) (w 0x28ac03789ed0626 0x9c03a803e8013 0x83c10d88ad1b3a 0x7411c88ef11aa)) (q (w 0x1bc0048031018a 0x27b4011809d010a 0x298404c40099456 0x2cc4fa88c70796) (w 0x1ff44f682010c46 0x46c2c28a25023a 0x9601780090276 0x202c50780eb01a9)))) (q (q (q (w 0x2d401a80cb0186 0x1b41e4865f0152 0x27d4044826904ce 0x23340608a611096) (w 0x2a0410b82f5118e 0x4ec0328025003a 0xc4c0118085144a 0x76017800913da)) (q (w 0x14c0c282830575 0x5c2398475009e 0x146400c821103ea 0x344105820103de) (w 0x3d41b58301018a 0x46c4f68313010a 0x2600e871d0012 0x27b400480850171))) (q (q (w 0xab44744009803a 0x38429f8e6705de 0xcec00d80d711de 0x24042802300a2) (w 0x68200ec02f00de 0x23bc1b384411cce 0x4025802b00fa 0x1444fa8183003a)) (q (w 0xcec01180851456 0xa000c02f0012 0x56c37180a300f2 0x240c180010236) (w 0x1e40de4003805e 0x5cc050839101b2 0x16140ad806d03f6 0x2419181830002)))))) (q (q (q (q (w 0x27c1b4401d805e 0x54c507839700f2 0x225c53980ab014a 0x6c0eb8049119e) (w 0xc8c0018217003a 0x240ad80230306 0xe01780010b0a 0xf40058185017d)) (q (w 0x5c239847502ea 0x11c16e821103ea 0x5cc08d800900f2 0x146400c812b005a) (w 0x5e017820103de 0x291400988f10075 0x1e0c5ae8071016e 0x4cc04d820b05ba))) (q (q (w 0x1dc49b80db080e 0x5c5078073014e 0x1464180812b0032 0xb40f7813b0b1e) (w 0x56c01180850402 0x27d42c2811b0012 0xbc00080f50006 0x1426387148027)) (q (w 0x16b402381b5036e 0x44041805d0016 0x3d408d800902fa 0x1bac03d4005805e) (w 0xc1425b844d0e7e 0x153c2e181b50bea 0x23402684d50eba 0x7c4fe80b50052)))) (q (q (q (w 0x165c512813b000a 0x2994539895711e2 0x1e446388cf148a 0x1fc06e80cd17de) (w 0x3d4009801b03ae 0x56c011809d010a 0x27d418a80010012 0x24a002c02f0006)) (q (w 0xacc148800703f2 0x47428c812b05e2 0x24512813b00ca 0xc00085850236) (w 0x283a000c02f000a 0x36cc06d836900f2 0x22c022800d002a 0x8cc1e48855006e))) (q (q (w 0x9bc3728d310282 0x3674067808f001e 0x8c00080210122 0x29cc17a821702b6) (w 0x233445f884b119e 0x141d18a4511e2 0xc4fa8009010a 0x15402c4001805e)) (q (w 0x75c03f81770162 0x225c47880010036 0x231c4678a450086 0xc4fa80050746) (w 0x23010a 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h32 h48 h60 h64 h90 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u28 := (R u32 (R u26 (R u20 Z1405 20) 26) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486087 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3208,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4134,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R u32 Z1630 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z339 7),Z3434,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,Z1870,(R (R Z2698 u84 84) u124 124)⟩,⟨⟨(R Z515 u3 3),Z3642,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u32 (R u20 Z1200 20) 32),Z2142,(R Z2832 u39 39)⟩,⟨⟨Z687,Z3823,Z687,Z687⟩,Z1475,(R u101 Z2311 101),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3258,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z881 26),(R (R Z4159 u60 60) u124 124),(R u26 Z881 26),(R u26 Z881 26)⟩,Z1752,Z2557⟩,⟨⟨Z387,Z3486,Z387,Z387⟩,Z1103,(R u37 Z1913 37),Z2755⟩,⟨⟨(R Z567 u28 28),Z3689,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1253 57),Z2168,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z713 7),Z3853,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u32 Z1504 32),(R u48 Z2343 48),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3324,(R u20 Z160 20),(R u20 Z160 20)⟩,Z935,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2601⟩,⟨⟨Z444,Z3534,Z444,Z444⟩,(R u7 Z1137 7),(R u48 Z2029 48),Z2777⟩,⟨⟨Z590,Z3722,Z590,Z590⟩,Z1360,Z2203,Z2910⟩,⟨⟨(R u71 Z749 71),Z3882,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1535,(R Z2379 u112 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z284,Z3380,Z284,Z284⟩,(R u20 Z982 20),Z1846,Z2648⟩,⟨⟨Z479,Z3591,Z479,Z479⟩,(R u71 Z1172 71),(R Z2086 u33 33),Z2798⟩,⟨⟨Z628,Z3778,Z628,Z628⟩,Z1389,Z2238,(R u57 Z2928 57)⟩,⟨⟨Z785,Z4015,Z785,Z785⟩,Z1590,(R u48 Z2436 48),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z4141,Z859,Z859⟩,Z1723,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z343 7),Z3443,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,(R u101 Z1891 101),(R u37 Z2710 37)⟩,⟨⟨Z525,Z3652,Z525,Z525⟩,(R (R Z1229 u84 84) u96 96),Z2147,Z2837⟩,⟨⟨Z695,Z3827,Z695,Z695⟩,Z1489,(R u101 Z2320 101),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3262,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z4164,Z909,Z909⟩,Z1756,Z2565⟩,⟨⟨(R u1 Z398 1),Z3509,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1109,(R u101 Z1934 101),Z2762⟩,⟨⟨(R Z572 u28 28),Z3701,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1279 121),Z2187,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z720 7),Z3861,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1508,Z2348,(R Z3024 u60 60)⟩⟩,⟨⟨⟨Z180,Z3333,Z180,Z180⟩,Z958,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2617⟩,⟨⟨Z453,Z3564,Z453,Z453⟩,(R u7 Z1145 7),Z2053,Z2783⟩,⟨⟨Z594,Z3746,Z594,Z594⟩,(R Z1364 u28 28),Z2219,(R u57 Z2916 57)⟩,⟨⟨(R u32 Z761 32),Z3886,(R u32 Z761 32),(R u32 Z761 32)⟩,Z1553,(R u48 Z2386 48),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z290,Z3386,Z290,Z290⟩,(R (R u20 Z992 20) u28 28),Z1850,(R u20 Z2657 20)⟩,⟨⟨(R Z490 u90 90),Z3610,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1182,(R u121 Z2102 121),Z2803⟩,⟨⟨(R Z646 u69 69),Z3784,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1393,Z2258,(R u121 Z2932 121)⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z4044,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,Z1595,(R u48 Z2442 48),Z3186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3233 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z868 20),Z4145,(R u20 Z868 20),(R u20 Z868 20)⟩,Z1729,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z362 71),Z3451,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1070 u69 69),Z1905,Z2722⟩,⟨⟨Z538,Z3658,Z538,Z538⟩,Z1235,Z2157,Z2850⟩,⟨⟨Z700,Z3831,Z700,Z700⟩,Z1496,(R u48 Z2330 48),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3315 u96 96) u112 112) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z916 u84 84) u90 90),(R Z1760 u97 97),Z2588⟩,⟨⟨(R u65 Z418 65),Z3515,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1122,(R u101 Z1939 101),Z2767⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,(R (R u26 Z1310 26) u28 28),Z2192,Z2893⟩,⟨⟨(R u71 Z733 71),Z3874,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u32 (R u26 Z1513 26) 32),Z2362,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3351,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R (R Z967 u67 67) u84 84),Z1831,Z2639⟩,⟨⟨(R u26 Z457 26),Z3570,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1151,(R (R Z2061 u103 103) u112 112),Z2790⟩,⟨⟨Z598,Z3759,Z598,Z598⟩,Z1369,Z2223,(R u57 Z2920 57)⟩,⟨⟨(R u48 Z771 48),Z3958,(R u48 Z771 48),(R u48 Z771 48)⟩,(R u32 Z1557 32),(R Z2408 u39 39),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3412,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1023,Z1854,(R u20 Z2666 20)⟩,⟨⟨Z496,Z3616,Z496,Z496⟩,(R u20 Z1189 20),Z2117,Z2810⟩,⟨⟨Z653,Z3792,Z653,Z653⟩,Z1462,Z2276,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z821 1),Z4059,(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1603 u96 96),(R u48 Z2453 48),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3245,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z877 20),(R (R Z4155 u60 60) u124 124),(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z1737 u33 33),(R Z2537 u97 97)⟩,⟨⟨(R u71 Z368 71),Z3458,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1098,(R u37 Z1909 37),(R u101 Z2745 101)⟩,⟨⟨Z546,Z3665,Z546,Z546⟩,(R u57 (R u26 Z1245 26) 57),Z2164,(R Z2857 u103 103)⟩,⟨⟨Z704,Z3837,Z704,Z704⟩,Z1500,Z2339,(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3319,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u20 Z922 20),Z1765,Z2592⟩,⟨⟨Z436,Z3525,Z436,Z436⟩,Z1126,(R u48 Z2022 48),Z2771⟩,⟨⟨Z585,Z3716,Z585,Z585⟩,(R (R u26 Z1314 26) u28 28),Z2196,Z2906⟩,⟨⟨(R u71 Z742 71),Z3878,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u26 Z1517 26),Z2374,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z264,Z3372,Z264,Z264⟩,(R u20 Z974 20),Z1842,Z2644⟩,⟨⟨Z467,Z3577,Z467,Z467⟩,(R u71 Z1165 71),(R u57 Z2070 57),Z2794⟩,⟨⟨Z609,Z3763,Z609,Z609⟩,Z1375,(R u48 Z2230 48),(R u57 Z2924 57)⟩,⟨⟨(R u32 Z775 32),Z4000,(R u32 Z775 32),(R u32 Z775 32)⟩,(R u32 Z1562 32),Z2427,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3427,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1038,Z1866,Z2679⟩,⟨⟨Z503,Z3620,Z503,Z503⟩,(R u20 Z1195 20),Z2138,Z2817⟩,⟨⟨Z680,Z3816,Z680,Z680⟩,Z1471,Z2299,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z843 65),Z4108,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u32 Z1614 32),(R (R u48 Z2459 48) u64 64),Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3209,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u65 Z853 65),Z4136,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z340 7),Z3436,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,(R u37 Z1876 37),(R (R Z2699 u84 84) u124 124)⟩,⟨⟨(R Z519 u3 3),Z3644,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u32 Z1202 32),Z2143,Z2833⟩,⟨⟨Z692,Z3824,Z692,Z692⟩,Z1479,(R u101 Z2313 101),(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3259,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z882 26),Z4161,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1753,Z2562⟩,⟨⟨(R u1 Z389 1),Z3501,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1104,(R u37 Z1915 37),Z2757⟩,⟨⟨(R Z569 u28 28),Z3690,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1274 121),Z2169,Z2882⟩,⟨⟨(R u7 Z714 7),Z3854,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u26 Z1505 26),(R u48 Z2344 48),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3325,(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z943 u3 3),Z1799,Z2612⟩,⟨⟨(R u26 Z446 26),Z3536,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1139 7),(R u48 Z2031 48),Z2778⟩,⟨⟨Z591,Z3724,Z591,Z591⟩,Z1361,Z2205,Z2911⟩,⟨⟨(R u71 Z751 71),Z3883,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1536,Z2382,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z285,Z3382,Z285,Z285⟩,(R u20 Z986 20),Z1847,(R u20 Z2651 20)⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z2799⟩,⟨⟨Z631,Z3780,Z631,Z631⟩,Z1390,(R u48 Z2241 48),(R u57 Z2929 57)⟩,⟨⟨Z795,Z4034,Z795,Z795⟩,Z1591,(R u48 Z2437 48),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3229,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z864,Z4142,Z864,Z864⟩,Z1724,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z344 7),Z3445,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,(R u101 Z1892 101),(R u37 Z2712 37)⟩,⟨⟨Z526,Z3653,Z526,Z526⟩,(R (R Z1230 u84 84) u96 96),Z2148,Z2841⟩,⟨⟨Z696,Z3828,Z696,Z696⟩,Z1490,(R u101 Z2322 101),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4165 u60 60) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1757,Z2566⟩,⟨⟨(R u1 Z401 1),Z3510,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1111,(R u101 Z1936 101),Z2764⟩,⟨⟨Z574,Z3703,Z574,Z574⟩,(R u121 Z1280 121),Z2188,Z2887⟩,⟨⟨(R u7 Z722 7),Z3866,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1510,Z2349,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z182,Z3335,Z182,Z182⟩,Z961,Z1818,Z2618⟩,⟨⟨(R u26 Z454 26),Z3566,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1146 7),Z2056,Z2784⟩,⟨⟨Z595,Z3756,Z595,Z595⟩,(R Z1365 u28 28),Z2220,(R u57 Z2917 57)⟩,⟨⟨(R u32 Z764 32),Z3954,(R u32 Z764 32),(R u32 Z764 32)⟩,(R u32 Z1554 32),(R u48 Z2388 48),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z291,Z3388,Z291,Z291⟩,(R (R u20 Z994 20) u28 28),Z1851,Z2659⟩,⟨⟨(R Z491 u90 90),Z3613,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u20 Z1183 20),(R u121 Z2106 121),Z2806⟩,⟨⟨(R Z647 u69 69),Z3787,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z2264,(R u121 Z2933 121)⟩,⟨⟨Z811,Z4046,Z811,Z811⟩,Z1597,(R u48 Z2444 48),Z3187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3234 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z869 26),Z4146,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1732,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z365 71),Z3452,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u101 Z2729 101)⟩,⟨⟨(R Z540 u67 67),Z3660,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 (R u26 Z1239 26) 57),Z2158,(R Z2853 u103 103)⟩,⟨⟨Z701,Z3832,Z701,Z701⟩,Z1497,(R u48 Z2332 48),(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z87,(R (R (R Z3316 u96 96) u112 112) u124 124),Z87,Z87⟩,Z917,(R Z1761 u97 97),Z2589⟩,⟨⟨(R u65 Z421 65),Z3519,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1123,(R u101 Z1940 101),Z2768⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,(R (R u26 Z1311 26) u28 28),Z2193,Z2894⟩,⟨⟨(R u71 Z736 71),Z3875,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u32 Z1514 32),Z2365,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z247,Z3352,Z247,Z247⟩,(R (R Z968 u67 67) u84 84),Z1833,Z2641⟩,⟨⟨(R u26 Z459 26),Z3572,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1158 71),(R (R Z2062 u103 103) u112 112),Z2791⟩,⟨⟨Z599,Z3760,Z599,Z599⟩,Z1370,(R u48 Z2224 48),(R u57 Z2921 57)⟩,⟨⟨(R u32 Z772 32),Z3964,(R u32 Z772 32),(R u32 Z772 32)⟩,(R u32 Z1558 32),Z2420,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3422,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,Z1858,(R Z2668 u60 60)⟩,⟨⟨Z497,Z3617,Z497,Z497⟩,(R u32 Z1191 32),Z2126,Z2811⟩,⟨⟨Z675,Z3795,Z675,Z675⟩,Z1468,(R u37 Z2278 37),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z830 1),Z4061,(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1604 u96 96),(R (R u48 Z2456 48) u64 64),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3246,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4156,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,Z1749,Z2541⟩,⟨⟨(R u71 Z369 71),Z3477,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1100,(R u37 Z1910 37),Z2748⟩,⟨⟨Z548,Z3666,Z548,Z548⟩,(R u57 Z1248 57),Z2165,(R Z2858 u103 103)⟩,⟨⟨Z705,Z3841,Z705,Z705⟩,(R u32 (R u26 Z1501 26) 32),(R u48 Z2340 48),Z2999⟩⟩,⟨⟨⟨Z156,Z3321,Z156,Z156⟩,(R u20 Z924 20),Z1773,Z2593⟩,⟨⟨Z440,Z3528,Z440,Z440⟩,Z1127,Z2023,Z2772⟩,⟨⟨Z586,Z3718,Z586,Z586⟩,Z1341,Z2197,Z2907⟩,⟨⟨(R u71 Z745 71),Z3879,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u26 Z1518 26),Z2375,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3373,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u20 Z976 20),Z1843,Z2645⟩,⟨⟨Z470,Z3578,Z470,Z470⟩,(R u71 Z1167 71),(R u57 Z2074 57),Z2795⟩,⟨⟨(R Z620 u5 5),Z3764,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1378,Z2232,(R u57 Z2925 57)⟩,⟨⟨(R u48 Z776 48),Z4011,(R u48 Z776 48),(R u48 Z776 48)⟩,(R u32 Z1563 32),(R (R Z2430 u103 103) u112 112),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z334,Z3430,Z334,Z334⟩,(R Z1046 u5 5),Z1867,Z2685⟩,⟨⟨Z509,Z3632,Z509,Z509⟩,(R u32 Z1196 32),Z2139,Z2821⟩,⟨⟨Z682,Z3818,Z682,Z682⟩,Z1472,(R u101 Z2304 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z845 65),Z4110,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u32 (R Z1627 u28 28) 32),(R (R u48 Z2460 48) u64 64),Z3205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3210,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4137 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z341 7),Z3437,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u37 Z1885 37),Z2700⟩,⟨⟨Z522,Z3645,Z522,Z522⟩,Z1212,Z2144,Z2834⟩,⟨⟨Z693,Z3825,Z693,Z693⟩,Z1485,(R u101 Z2316 101),Z2946⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3260,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z884 26),(R (R Z4162 u60 60) u124 124),(R u26 Z884 26),(R u26 Z884 26)⟩,Z1754,Z2563⟩,⟨⟨(R u1 Z392 1),Z3503,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1107,(R u101 Z1932 101),Z2758⟩,⟨⟨(R Z570 u28 28),Z3691,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1276 121),Z2170,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z716 7),Z3855,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u26 Z1506 26),(R u48 Z2345 48),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3327,(R Z163 u3 3),(R Z163 u3 3)⟩,Z954,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2615⟩,⟨⟨(R u26 Z450 26),Z3540,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u7 Z1141 7),(R Z2034 u39 39),Z2780⟩,⟨⟨Z592,Z3733,Z592,Z592⟩,(R Z1362 u28 28),Z2217,(R u57 Z2914 57)⟩,⟨⟨Z754,Z3884,Z754,Z754⟩,Z1546,(R u48 Z2383 48),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z287,Z3384,Z287,Z287⟩,(R u20 Z989 20),Z1848,Z2653⟩,⟨⟨Z484,Z3596,Z484,Z484⟩,(R u71 Z1175 71),(R u121 Z2096 121),Z2800⟩,⟨⟨Z632,Z3782,Z632,Z632⟩,Z1391,Z2251,(R u121 Z2930 121)⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z4038,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z1592,(R u48 Z2439 48),Z3183⟩⟩⟩,⟨⟨⟨⟨Z35,Z3230,Z35,Z35⟩,⟨(R u20 Z865 20),Z4143,(R u20 Z865 20),(R u20 Z865 20)⟩,Z1726,(R u121 Z2516 121)⟩,⟨⟨Z360,Z3446,Z360,Z360⟩,Z1064,(R u101 Z1901 101),(R u37 Z2716 37)⟩,⟨⟨Z529,Z3654,Z529,Z529⟩,(R (R Z1233 u84 84) u96 96),Z2152,Z2843⟩,⟨⟨Z697,Z3829,Z697,Z697⟩,Z1494,Z2325,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4166 u60 60) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1758,Z2567⟩,⟨⟨(R u1 Z405 1),Z3512,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1115,(R u101 Z1937 101),Z2765⟩,⟨⟨Z575,Z3707,Z575,Z575⟩,(R u26 Z1305 26),Z2189,Z2888⟩,⟨⟨(R u7 Z723 7),Z3868,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u32 (R u26 Z1511 26) 32),Z2354,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z185,Z3337,Z185,Z185⟩,(R (R Z964 u67 67) u84 84),Z1819,Z2619⟩,⟨⟨Z455,Z3568,Z455,Z455⟩,(R u7 Z1148 7),(R (R Z2058 u103 103) u112 112),Z2786⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,(R Z1366 u28 28),Z2221,(R u57 Z2918 57)⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z3956,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,(R u32 Z1555 32),(R u48 Z2389 48),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z293,Z3390,Z293,Z293⟩,(R (R u20 Z995 20) u28 28),Z1852,(R u20 Z2660 20)⟩,⟨⟨Z493,Z3614,Z493,Z493⟩,(R u32 Z1184 32),(R u121 Z2109 121),Z2807⟩,⟨⟨(R Z651 u69 69),Z3789,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z2270 u112 112) u124 124),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z814 1),(R (R Z4047 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1598,(R u48 Z2448 48),Z3196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3235 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z873 26),Z4153,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1734 u33 33),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z366 71),Z3454,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u37 Z1907 37),(R u101 Z2736 101)⟩,⟨⟨(R Z541 u67 67),Z3661,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 (R u26 Z1242 26) 57),Z2160,(R Z2855 u103 103)⟩,⟨⟨Z702,Z3833,Z702,Z702⟩,Z1498,(R u48 Z2333 48),(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z141,Z3317,Z141,Z141⟩,(R u20 Z919 20),(R Z1762 u97 97),Z2590⟩,⟨⟨(R u65 Z424 65),Z3521,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,Z1957,Z2769⟩,⟨⟨Z581,Z3713,Z581,Z581⟩,(R (R u26 Z1312 26) u28 28),Z2194,Z2896⟩,⟨⟨(R u71 Z739 71),Z3876,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u32 Z1515 32),Z2372,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z261,Z3353,Z261,Z261⟩,(R u20 Z971 20),Z1837,Z2642⟩,⟨⟨(R u26 Z460 26),Z3574,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1161 71),Z2064,Z2792⟩,⟨⟨Z602,Z3761,Z602,Z602⟩,Z1372,Z2227,(R u57 Z2922 57)⟩,⟨⟨(R u48 Z773 48),(R (R Z3977 u60 60) u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,(R u32 Z1559 32),Z2421,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3424,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,Z1860,Z2674⟩,⟨⟨Z499,Z3618,Z499,Z499⟩,(R u32 (R u20 Z1193 20) 32),Z2132,Z2813⟩,⟨⟨Z676,Z3805,Z676,Z676⟩,Z1469,(R u37 Z2285 37),(R u121 Z2938 121)⟩,⟨⟨Z833,(R (R Z4062 u60 60) u124 124),Z833,Z833⟩,(R u32 Z1608 32),(R u48 Z2457 48),Z3201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3247,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4157,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1750,Z2553⟩,⟨⟨(R u71 Z370 71),Z3479,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1101,(R u37 Z1911 37),Z2753⟩,⟨⟨Z551,Z3668,Z551,Z551⟩,(R u57 Z1250 57),Z2166,Z2859⟩,⟨⟨(R u7 Z707 7),Z3850,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u32 Z1502 32),(R u48 Z2341 48),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3322,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u20 Z926 20),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2594⟩,⟨⟨Z441,Z3530,Z441,Z441⟩,Z1128,(R u48 Z2025 48),Z2773⟩,⟨⟨Z588,Z3719,Z588,Z588⟩,Z1358,Z2198,Z2908⟩,⟨⟨(R u71 Z746 71),Z3880,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u26 Z1519 26),(R Z2376 u112 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3375,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z977 20),Z1844,Z2646⟩,⟨⟨Z473,Z3579,Z473,Z473⟩,(R u71 Z1169 71),(R u57 Z2076 57),Z2796⟩,⟨⟨(R Z621 u5 5),Z3775,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1381,(R u48 Z2234 48),(R u57 Z2926 57)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4013,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,Z1569,(R (R Z2432 u103 103) u112 112),Z3158⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3432,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1047 u5 5),Z1868,(R (R Z2695 u84 84) u124 124)⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,(R u32 Z1197 32),Z2140,Z2824⟩,⟨⟨Z685,Z3820,Z685,Z685⟩,Z1473,(R u101 Z2307 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z847 65),(R (R Z4111 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u48 Z2461 48) u64 64),Z3206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4138,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1712,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z342 7),Z3439,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2703 37)⟩,⟨⟨Z523,Z3651,Z523,Z523⟩,Z1224,Z2145,Z2836⟩,⟨⟨Z694,Z3826,Z694,Z694⟩,Z1487,(R u101 Z2317 101),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3261,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z4163,Z897,Z897⟩,Z1755,Z2564⟩,⟨⟨(R u1 Z395 1),Z3508,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1108,(R u101 Z1933 101),Z2760⟩,⟨⟨(R Z571 u28 28),Z3692,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1277 121),Z2183,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z719 7),Z3857,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u26 Z1507 26),Z2346,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z178,Z3328,Z178,Z178⟩,Z956,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2616⟩,⟨⟨(R u26 Z452 26),Z3563,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1143 7),Z2049,Z2781⟩,⟨⟨Z593,Z3735,Z593,Z593⟩,(R Z1363 u28 28),Z2218,(R u57 Z2915 57)⟩,⟨⟨Z758,Z3885,Z758,Z758⟩,(R (R Z1547 u90 90) u96 96),(R u48 Z2385 48),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z288,Z3385,Z288,Z288⟩,(R (R u20 Z991 20) u28 28),Z1849,(R u20 Z2654 20)⟩,⟨⟨(R Z487 u90 90),Z3609,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1177,(R u121 Z2100 121),Z2802⟩,⟨⟨Z635,Z3783,Z635,Z635⟩,Z1392,Z2253,(R u121 Z2931 121)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4042,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1594,(R u48 Z2440 48),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3232 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 (R u20 Z866 20) 26),(R (R Z4144 u60 60) u124 124),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,Z1728,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z361 71),Z3449,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2719 37)⟩,⟨⟨Z535,Z3656,Z535,Z535⟩,(R (R Z1234 u84 84) u96 96),Z2155,Z2847⟩,⟨⟨Z699,Z3830,Z699,Z699⟩,Z1495,Z2329,(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3313 u96 96) u112 112) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4167,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z1759 u97 97),Z2579⟩,⟨⟨(R u65 Z415 65),Z3514,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,(R u101 Z1938 101),Z2766⟩,⟨⟨Z576,Z3708,Z576,Z576⟩,(R (R u26 Z1309 26) u28 28),Z2191,Z2890⟩,⟨⟨(R u7 Z725 7),Z3873,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u32 (R u26 Z1512 26) 32),Z2361,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3339,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R (R Z966 u67 67) u84 84),Z1822,Z2636⟩,⟨⟨(R u26 Z456 26),Z3569,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1149 7),(R (R Z2059 u103 103) u112 112),Z2788⟩,⟨⟨Z597,Z3758,Z597,Z597⟩,Z1368,Z2222,(R u57 Z2919 57)⟩,⟨⟨(R u32 Z770 32),(R (R Z3957 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,(R u32 Z1556 32),(R u48 Z2392 48),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3395,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u20 Z996 20) u28 28),Z1853,(R u20 Z2663 20)⟩,⟨⟨Z494,Z3615,Z494,Z494⟩,(R u32 (R u20 Z1187 20) 32),(R Z2112 u97 97),Z2808⟩,⟨⟨Z652,Z3791,Z652,Z652⟩,Z1447,(R (R Z2274 u112 112) u124 124),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z817 1),Z4048,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1600 u96 96),(R u48 Z2450 48),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3236 u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4154,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R Z1735 u33 33),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z367 71),Z3456,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1097,(R u37 Z1908 37),(R u101 Z2742 101)⟩,⟨⟨(R Z545 u67 67),Z3663,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 (R u26 Z1244 26) 57),Z2163,(R Z2856 u103 103)⟩,⟨⟨Z703,Z3835,Z703,Z703⟩,Z1499,Z2335,(R u121 Z2980 121)⟩⟩,⟨⟨⟨Z152,Z3318,Z152,Z152⟩,(R u20 Z921 20),(R Z1763 u97 97),Z2591⟩,⟨⟨(R u65 Z431 65),Z3524,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1125,Z2011,Z2770⟩,⟨⟨Z582,Z3715,Z582,Z582⟩,(R u26 Z1313 26),Z2195,Z2899⟩,⟨⟨(R u71 Z740 71),Z3877,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u32 Z1516 32),Z2373,Z3105⟩⟩,⟨⟨⟨Z262,Z3359,Z262,Z262⟩,(R u20 Z973 20),Z1839,Z2643⟩,⟨⟨Z462,Z3575,Z462,Z462⟩,(R u71 Z1163 71),(R u57 Z2067 57),Z2793⟩,⟨⟨Z605,Z3762,Z605,Z605⟩,Z1373,(R u48 Z2228 48),(R u57 Z2923 57)⟩,⟨⟨(R u48 (R u32 Z774 32) 48),Z3978,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,(R u32 Z1560 32),Z2424,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3425,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,Z1865,Z2676⟩,⟨⟨Z500,Z3619,Z500,Z500⟩,(R u20 Z1194 20),Z2135,Z2815⟩,⟨⟨Z678,Z3810,Z678,Z678⟩,Z1470,(R u37 Z2291 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z840 65),Z4063,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u32 Z1609 32),(R (R u48 Z2458 48) u64 64),Z3202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3257,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z880 20),Z4158,(R u20 Z880 20),(R u20 Z880 20)⟩,Z1751,Z2554⟩,⟨⟨Z386,Z3483,Z386,Z386⟩,Z1102,(R u37 Z1912 37),Z2754⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,(R u57 Z1251 57),Z2167,Z2862⟩,⟨⟨(R u7 Z710 7),Z3852,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u32 Z1503 32),(R u48 Z2342 48),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3323,(R u20 Z158 20),(R u20 Z158 20)⟩,Z932,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2600⟩,⟨⟨(R u26 Z443 26),Z3531,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1132 7),(R u48 Z2028 48),Z2776⟩,⟨⟨Z589,Z3721,Z589,Z589⟩,Z1359,Z2201,Z2909⟩,⟨⟨(R u71 Z748 71),Z3881,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1534,(R Z2377 u112 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3378,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u20 Z980 20),Z1845,Z2647⟩,⟨⟨Z477,Z3589,Z477,Z477⟩,(R u71 Z1171 71),(R u57 Z2080 57),Z2797⟩,⟨⟨(R Z625 u5 5),Z3776,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1388,(R u48 Z2236 48),(R u57 Z2927 57)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z4014 u60 60) u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,Z1579,(R (R Z2433 u103 103) u112 112),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3433,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1049 u5 5),Z1869,(R (R Z2697 u84 84) u124 124)⟩,⟨⟨(R Z514 u3 3),Z3641,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u32 (R u20 Z1199 20) 32),Z2141,(R Z2829 u39 39)⟩,⟨⟨Z686,Z3821,Z686,Z686⟩,Z1474,(R u101 Z2310 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z849 65),Z4112,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2488,Z3207⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
