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
private def s2486087 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 33539064438813) (lf 7986798679) (lf 141839281831940)) (node (lf 47830433718291) (lf 6241755205) (lf 3375413) (lf 47830433718291)) (node (lf 88521156264080) (lf 999920078253867162) (lf 125358553464916) (lf 88521156264080)) (node (lf 4228243499) (lf 16040960235) (lf 4228243499) (lf 4228243499))) (node (node (lf 4899151881) (lf 11732412989545260630046) (lf 16376365244) (lf 4899151881)) (node (lf 32437673631771) (lf 5839167571) (lf 3195205) (lf 32437673631771)) (node (lf 6778298373) (lf 122610177982622) (lf 6778298373) (lf 6778298373)) (node (lf 3288702993) (lf 15906676941) (lf 3288702993) (lf 3288702993))) (node (node (lf 1433745) (lf 11953940561512800755716) (lf 3482023) (lf 1433745)) (node (lf 103914386137229) (lf 8117540287063797563540) (lf 3440993) (lf 103914386137229)) (node (lf 56628540203047) (lf 1053968771944571042) (lf 56628540203047) (lf 56628540203047)) (node (lf 1387141673934684180) (lf 130857723101360) (lf 1387141673934684180) (lf 1387141673934684180))) (node (node (lf 1946361877) (lf 57729259986953) (lf 3408153) (lf 1946361877)) (node (lf 12819095707) (lf 48934106603545) (lf 3539315) (lf 12819095707)) (node (lf 129204227498147) (lf 108202919607636519910162470) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531963) (lf 811059) (lf 1531963) (lf 1531963)))) (node (node (node (lf 872488965) (lf 4094009373) (lf 2023655) (lf 872488965)) (node (lf 10256777044239291965458) (lf 14832771277) (lf 3506485) (lf 10256777044239291965458)) (node (lf 11476983971) (lf 14832853205) (lf 1884262) (lf 11476983971)) (node (lf 91277957943850287122169894) (lf 59930565189677) (lf 91277957943850287122169894) (lf 91277957943850287122169894))) (node (node (lf 24740957921293) (lf 12819325103) (lf 16510730462) (lf 24740957921293)) (node (lf 10404368998033204142098) (lf 14698586323) (lf 3227975) (lf 10404368998033204142098)) (node (lf 125905692565667) (lf 1859683) (lf 125905692565667) (lf 125905692565667)) (node (lf 97318457409680) (lf 201218077835310) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 3288473609) (lf 125908377247941) (lf 3211529) (lf 3288473609)) (node (lf 8117288054694580748428) (lf 9003002018649834291348) (lf 3391845) (lf 8117288054694580748428)) (node (lf 3288653833) (lf 107598678058756990325784612) (lf 3288653833) (lf 3288653833)) (node (lf 1387172460931350548) (lf 1007733) (lf 1387172460931350548) (lf 1387172460931350548))) (node (node (lf 5704458261) (lf 128107668906183) (lf 3391773) (lf 5704458261)) (node (lf 18144022470681) (lf 5973385241) (lf 3187075) (lf 18144022470681)) (node (lf 1417261) (lf 9076843046387410583718) (lf 1417261) (lf 1417261)) (node (lf 105016045559987) (lf 2007267) (lf 105016045559987) (lf 105016045559987)))) (node (node (node (lf 11074183301) (lf 12684992669) (lf 16577781943) (lf 11074183301)) (node (lf 819742003801809042) (lf 14832738445) (lf 3473719) (lf 819742003801809042)) (node (lf 1351717) (lf 14832803997) (lf 1351717) (lf 1351717)) (node (lf 12819226791) (lf 1941739) (lf 12819226791) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 860289795624386718) (lf 135255903944894) (lf 9887797121270329483268)) (node (lf 120409073885339) (lf 102762974726248130400632900) (lf 3293515) (lf 120409073885339)) (node (lf 125355869642884) (lf 7181492323) (lf 125355869642884) (lf 125355869642884)) (node (lf 417811) (lf 1958119) (lf 417811) (lf 417811))) (node (node (lf 14027202705) (lf 1630279) (lf 3162383) (lf 14027202705)) (node (lf 8117414157133615890572) (lf 122610110882003) (lf 3539301) (lf 8117414157133615890572)) (node (lf 1333122666856742920) (lf 9003074085041039229092) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 11437512784544503578646) (lf 1007735) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 117108257235091) (lf 8560262142083443769540) (lf 3359011) (lf 117108257235091)) (node (lf 2214830105) (lf 119311441764505) (lf 1245208) (lf 2214830105)) (node (lf 103915728511147) (lf 7047274569) (lf 103915728511147) (lf 103915728511147)) (node (lf 855787295844221098) (lf 1108019663920054450) (lf 855787295844221098) (lf 855787295844221098)))) (node (node (node (lf 1677795333) (lf 4228341807) (lf 16443613373) (lf 1677795333)) (node (lf 10330573015638421438472) (lf 14027432081) (lf 3375425) (lf 10330573015638421438472)) (node (lf 368677) (lf 6376054815) (lf 368677) (lf 368677)) (node (lf 3288719405) (lf 1941733) (lf 3288719405) (lf 3288719405))) (node (node (lf 95118293049477) (lf 1613893) (lf 3252619) (lf 95118293049477)) (node (lf 85837127663781805736280084) (lf 102762974726246480931749908) (lf 3539285) (lf 85837127663781805736280084)) (node (lf 3691372583) (lf 15369789603) (lf 3691372583) (lf 3691372583)) (node (lf 12282388643) (lf 16040960233) (lf 12282388643) (lf 12282388643))) (node (node (lf 10403111059) (lf 14362935495) (lf 3326223) (lf 10403111059)) (node (lf 6375858207) (lf 9076770979996205891734) (lf 3162479) (lf 6375858207)) (node (lf 32438613270563) (lf 1892455) (lf 32438613270563) (lf 32438613270563)) (node (lf 9076653869361651925142) (lf 1007715) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 117108257235077) (lf 1925325) (lf 3457321) (lf 117108257235077)) (node (lf 270353) (lf 1794139) (lf 102266795671606) (lf 270353)) (node (lf 8707709974640019669132) (lf 15638257865) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1548349) (lf 2007269) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1335429) (lf 499757) (lf 7986798647) (lf 1335429)) (node (lf 30238650343447) (lf 7315497029) (lf 3391797) (lf 30238650343447)) (node (lf 87650737709102135901454371) (lf 1810525) (lf 1736788) (lf 87650737709102135901454371)) (node (lf 4228243495) (lf 15906726059) (lf 4228243495) (lf 4228243495))) (node (node (lf 9740205143287027277828) (lf 105015911309487) (lf 15839494332) (lf 9740205143287027277828)) (node (lf 32437539397651) (lf 6107603027) (lf 3227973) (lf 32437539397651)) (node (lf 6778363941) (lf 761889) (lf 6778363941) (lf 6778363941)) (node (lf 401425) (lf 15906676909) (lf 401425) (lf 401425))) (node (node (lf 11678236816) (lf 125908377215173) (lf 3514795) (lf 11678236816)) (node (lf 121508719730837) (lf 9003002018649834406036) (lf 3490145) (lf 121508719730837)) (node (lf 10847144912193109418018) (lf 1876069) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1387172460931465252) (lf 130857454665904) (lf 1387172460931465252) (lf 1387172460931465252))) (node (node (lf 46731190542357) (lf 114912455614661) (lf 3424537) (lf 46731190542357)) (node (lf 12819095703) (lf 5973401673) (lf 3252619) (lf 12819095703)) (node (lf 129205167038635) (lf 108203214782563297027211302) (lf 129205167038635) (lf 129205167038635)) (node (lf 67624193450027) (lf 679987) (lf 67624193450027) (lf 67624193450027)))) (node (node (node (lf 2483101701) (lf 103916399599773) (lf 2023639) (lf 2483101701)) (node (lf 100615582834835) (lf 14832738501) (lf 3522869) (lf 100615582834835)) (node (lf 12013854883) (lf 121510733455517) (lf 12013854883) (lf 12013854883)) (node (lf 12819243183) (lf 59930162339885) (lf 12819243183) (lf 12819243183))) (node (node (lf 24740957888517) (lf 12819325087) (lf 16510730430) (lf 24740957888517)) (node (lf 102815008792731) (lf 14698602707) (lf 3342663) (lf 102815008792731)) (node (lf 125905692565637) (lf 6913040483) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466419) (lf 16040943847) (lf 1466419) (lf 1466419))) (node (node (lf 11879456909) (lf 125908377182341) (lf 3227913) (lf 11879456909)) (node (lf 8117414157133615939732) (lf 1761367) (lf 3424613) (lf 8117414157133615939732)) (node (lf 7046832137) (lf 107598678076771388835266596) (lf 7046832137) (lf 7046832137)) (node (lf 1499191) (lf 958563) (lf 1499191) (lf 1499191))) (node (node (lf 5704491029) (lf 128106595147913) (lf 3440925) (lf 5704491029)) (node (lf 2214846489) (lf 48933972287513) (lf 3219847) (lf 2214846489)) (node (lf 90671650296583557193433100) (lf 9076870068535266164902) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 105016045559979) (lf 2007251) (lf 105016045559979) (lf 105016045559979)))) (node (node (node (lf 13221666949) (lf 103916332482716) (lf 16577650871) (lf 13221666949)) (node (lf 963857191877664914) (lf 8707854109071898083468) (lf 3359035) (lf 963857191877664914)) (node (lf 3020202019) (lf 14832738461) (lf 3020202019) (lf 3020202019)) (node (lf 16040452263) (lf 15906726061) (lf 16040452263) (lf 16040452263))) (node (node (lf 86321394720901) (lf 516157) (lf 3162371) (lf 86321394720901)) (node (lf 120407194820755) (lf 102762089264516544363790356) (lf 3391829) (lf 120407194820755)) (node (lf 1368103) (lf 6913024035) (lf 1368103) (lf 1368103)) (node (lf 3959873587) (lf 1958063) (lf 3959873587) (lf 3959873587))) (node (node (lf 7674638256168252833928) (lf 179226167279687) (lf 3211535) (lf 7674638256168252833928)) (node (lf 4228128799) (lf 122610110881991) (lf 3359079) (lf 4228128799)) (node (lf 1333122667527831560) (lf 8707908163813707907236) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 11437512780695877238806) (lf 974947) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 117108525670547) (lf 7969930299079227113608) (lf 3260711) (lf 117108525670547)) (node (lf 270365) (lf 119311441666201) (lf 94568469331996) (lf 270365)) (node (lf 103915460059301) (lf 7047258185) (lf 103915460059301) (lf 103915460059301)) (node (lf 855787295844221082) (lf 7852564565) (lf 855787295844221082) (lf 855787295844221082)))) (node (node (node (lf 40133852209157) (lf 4228341791) (lf 15906611389) (lf 40133852209157)) (node (lf 6789122479188201341064) (lf 14027399313) (lf 3408193) (lf 6789122479188201341064)) (node (lf 6778363941) (lf 52232909938719) (lf 6778363941) (lf 6778363941)) (node (lf 401455) (lf 1941709) (lf 401455) (lf 401455))) (node (node (lf 112710479093893) (lf 55531042054213) (lf 3326211) (lf 112710479093893)) (node (lf 85837127663781805736230924) (lf 102762974726248130400518164) (lf 3359063) (lf 85837127663781805736230924)) (node (lf 6912598055) (lf 15772475619) (lf 6912598055) (lf 6912598055)) (node (lf 12282388627) (lf 16040960209) (lf 12282388627) (lf 12282388627))) (node (node (lf 7748434236364146507923) (lf 15436677319) (lf 3211543) (lf 7748434236364146507923)) (node (lf 86441664369572614550798358) (lf 9076798001593970114710) (lf 3285391) (lf 86441664369572614550798358)) (node (lf 102816082665643) (lf 57731273252903) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076653869361651826838) (lf 1007699) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 117108525670533) (lf 1925339) (lf 3440941) (lf 117108525670533)) (node (lf 88521357631641) (lf 14967087323) (lf 1490998) (lf 88521357631641)) (node (lf 8707709976289488437388) (lf 15638241481) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 499771) (lf 2007253) (lf 499771) (lf 499771))))) (node (node (node (node (lf 1335443) (lf 499741) (lf 7986667575) (lf 1335443)) (node (lf 47830836387863) (lf 5167947789) (lf 3424565) (lf 47830836387863)) (node (lf 11208532131) (lf 6241869909) (lf 1753174) (lf 11208532131)) (node (lf 7449468967) (lf 1071986469458690218) (lf 7449468967) (lf 7449468967))) (node (node (lf 110511187435657) (lf 105015911309471) (lf 134156258083004) (lf 110511187435657)) (node (lf 50031738724379) (lf 5704933395) (lf 3342661) (lf 50031738724379)) (node (lf 55528357404677) (lf 729121) (lf 55528357404677) (lf 55528357404677)) (node (lf 11879702701) (lf 15906480301) (lf 11879702701) (lf 11879702701))) (node (node (lf 1187857) (lf 117111478853765) (lf 3547567) (lf 1187857)) (node (lf 121508719730829) (lf 9002984002601856041108) (lf 3514795) (lf 121508719730829)) (node (lf 100067236438178) (lf 107598678076773038304280612) (lf 100067236438178) (lf 100067236438178)) (node (lf 1387172460931465236) (lf 129757943038128) (lf 1387172460931465236) (lf 1387172460931465236))) (node (node (lf 1677893637) (lf 119311039013063) (lf 3490073) (lf 1677893637)) (node (lf 14966579351) (lf 5973401625) (lf 3277175) (lf 14966579351)) (node (lf 129205167055019) (lf 9076870068535266394310) (lf 129205167055019) (lf 129205167055019)) (node (lf 94905178124558541550665770) (lf 111830139851395718072385586) (lf 94905178124558541550665770) (lf 94905178124558541550665770)))) (node (node (node (lf 4630585349) (lf 12685107373) (lf 2023607) (lf 4630585349)) (node (lf 118209782161559) (lf 15906480325) (lf 3359031) (lf 118209782161559)) (node (lf 12013887651) (lf 14832853149) (lf 12013887651) (lf 12013887651)) (node (lf 11745452199) (lf 1639370194860736556) (lf 11745452199) (lf 11745452199))) (node (node (lf 42334217805837) (lf 12819292335) (lf 16510599358) (lf 42334217805837)) (node (lf 120407194837147) (lf 14430134419) (lf 3195211) (lf 120407194837147)) (node (lf 125355869642914) (lf 7181475939) (lf 125355869642914) (lf 125355869642914)) (node (lf 450611) (lf 1958123) (lf 450611) (lf 450611))) (node (node (lf 14026940553) (lf 954875284611965060) (lf 3195149) (lf 14026940553)) (node (lf 8117414157133615939724) (lf 103367511432038939215151174) (lf 3457381) (lf 8117414157133615939724)) (node (lf 1333091880531165192) (lf 107598678076773038304034852) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 34638307581975) (lf 958547) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 5704425477) (lf 128107132035269) (lf 3490077) (lf 5704425477)) (node (lf 270367) (lf 5973286937) (lf 3416479) (lf 270367)) (node (lf 90673421238059478307651620) (lf 1908841) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 105016045559963) (lf 2007219) (lf 105016045559963) (lf 105016045559963)))) (node (node (node (lf 13221798021) (lf 1564735) (lf 8255266875) (lf 13221798021)) (node (lf 1253401) (lf 1712209) (lf 3277119) (lf 1253401)) (node (lf 303139) (lf 995415378645057692) (lf 303139) (lf 303139)) (node (lf 1450033) (lf 15906726117) (lf 1450033) (lf 1450033))) (node (node (lf 112709673787525) (lf 516145) (lf 3195139) (lf 112709673787525)) (node (lf 837756402579759250) (lf 102762974726248130400632852) (lf 3424597) (lf 837756402579759250)) (node (lf 3691307043) (lf 15504023779) (lf 3691307043) (lf 3691307043)) (node (lf 3959840803) (lf 16040943847) (lf 3959840803) (lf 3959840803))) (node (node (lf 1812127763) (lf 179227241021511) (lf 3244303) (lf 1812127763)) (node (lf 4228112411) (lf 9076798002144061571270) (lf 3457383) (lf 4228112411)) (node (lf 1400875) (lf 9003074083391570215076) (lf 1400875) (lf 1400875)) (node (lf 105015777091763) (lf 974931) (lf 105015777091763) (lf 105015777091763))) (node (node (lf 86321931657349) (lf 8560262142083443753096) (lf 3375401) (lf 86321931657349)) (node (lf 2214797329) (lf 119311307448473) (lf 1277980) (lf 2214797329)) (node (lf 6936768500368374268044) (lf 15638257893) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 846779546229620890) (lf 958565) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1677860873) (lf 4228309039) (lf 16376496348) (lf 1677860873)) (node (lf 7969714099905612644488) (lf 114912656949392) (lf 3440961) (lf 7969714099905612644488)) (node (lf 303109) (lf 14967070935) (lf 303109) (lf 303109)) (node (lf 401453) (lf 1941677) (lf 401453) (lf 401453))) (node (node (lf 148437157003280) (lf 55531042021381) (lf 3350935) (lf 148437157003280)) (node (lf 103914386186381) (lf 121510330785989) (lf 3318163) (lf 103914386186381)) (node (lf 6912663591) (lf 15504007331) (lf 6912663591) (lf 6912663591)) (node (lf 12550824099) (lf 130857723298000) (lf 12550824099) (lf 12550824099))) (node (node (lf 1220629) (lf 1646665) (lf 3277079) (lf 1220629)) (node (lf 12819112095) (lf 1777753) (lf 3482023) (lf 12819112095)) (node (lf 129204361732267) (lf 108203214782563847118798918) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076653868811560468630) (lf 1007667) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1237015) (lf 15705260236) (lf 3457325) (lf 1237015)) (node (lf 88521223381137) (lf 14832853203) (lf 1523770) (lf 88521223381137)) (node (lf 4228259887) (lf 128108541542600) (lf 4228259887) (lf 4228259887)) (node (lf 4094124077) (lf 16443547861) (lf 4094124077) (lf 4094124077))))) (node (node (node (node (lf 10872832132) (lf 4094009373) (lf 1684411688424226870) (lf 10872832132)) (node (lf 47832447000599) (lf 7315496973) (lf 3473717) (lf 47832447000599)) (node (lf 11476967587) (lf 6241820701) (lf 1867876) (lf 11476967587)) (node (lf 7449600047) (lf 1941613) (lf 7449600047) (lf 7449600047))) (node (node (lf 1155085) (lf 12819325111) (lf 16040845503) (lf 1155085)) (node (lf 32437673615379) (lf 14430150867) (lf 3162439) (lf 32437673615379)) (node (lf 6778298373) (lf 12986931216839938277408) (lf 6778298373) (lf 6778298373)) (node (lf 11879686289) (lf 1957999) (lf 11879686289) (lf 11879686289))) (node (node (lf 1140957193) (lf 125907571875973) (lf 3178761) (lf 1140957193)) (node (lf 6936696433977169445004) (lf 9003002017000365523092) (lf 3375461) (lf 6936696433977169445004)) (node (lf 126455515504802) (lf 107598382910851810972958756) (lf 126455515504802) (lf 126455515504802)) (node (lf 1387172460260261908) (lf 974965) (lf 1387172460260261908) (lf 1387172460260261908))) (node (node (lf 46730922074117) (lf 128107132035271) (lf 3277083) (lf 46730922074117)) (node (lf 14966841503) (lf 5973385289) (lf 3449251) (lf 14966841503)) (node (lf 837765199746654370) (lf 9076870068535266394278) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 94905178124558541550665754) (lf 2023669) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 4630814725) (lf 12685107357) (lf 16577781975) (lf 4630814725)) (node (lf 118209782145171) (lf 15906611405) (lf 3408183) (lf 118209782145171)) (node (lf 8338730055520019054755) (lf 14832804045) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 15906726117) (lf 12819226795) (lf 12819226795))) (node (node (lf 9887797112474236461060) (lf 12819292319) (lf 15973728446) (lf 9887797112474236461060)) (node (lf 102814874558611) (lf 1744981) (lf 3244363) (lf 102814874558611)) (node (lf 125355399856260) (lf 6778806307) (lf 125355399856260) (lf 125355399856260)) (node (lf 483379) (lf 16040943791) (lf 483379) (lf 483379))) (node (node (lf 14027071633) (lf 1026932878649892996) (lf 3293453) (lf 14027071633)) (node (lf 8117414155484147122316) (lf 103367511432038939215151126) (lf 3506533) (lf 8117414155484147122316)) (node (lf 1333122667527847972) (lf 9003074085041039229124) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 11437512784544503578662) (lf 958515) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 86321931657363) (lf 128107668971721) (lf 3440927) (lf 86321931657363)) (node (lf 2214830105) (lf 119311441764553) (lf 3383707) (lf 2214830105)) (node (lf 90673421238059478307602444) (lf 7047274597) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 105015911276699) (lf 2023603) (lf 105015911276699) (lf 105015911276699)))) (node (node (node (lf 1122313) (lf 4228341815) (lf 8255135803) (lf 1122313)) (node (lf 10330573015638421454868) (lf 14027432137) (lf 3350935) (lf 10330573015638421454868)) (node (lf 6778298403) (lf 1826911) (lf 6778298403) (lf 6778298403)) (node (lf 3288719405) (lf 15906726061) (lf 3288719405) (lf 3288719405))) (node (node (lf 95118293082253) (lf 1441185969645944864) (lf 3227907) (lf 95118293082253)) (node (lf 1286173) (lf 102762974708232082422267924) (lf 3490133) (lf 1286173)) (node (lf 6912532515) (lf 15772459235) (lf 6912532515) (lf 6912532515)) (node (lf 12550856883) (lf 16040943791) (lf 12550856883) (lf 12550856883))) (node (node (lf 10134659219) (lf 127008023060679) (lf 3260687) (lf 10134659219)) (node (lf 4228112407) (lf 9076798002144061571222) (lf 3309933) (lf 4228112407)) (node (lf 32438747504683) (lf 9003074085041038983332) (lf 32438747504683) (lf 32438747504683)) (node (lf 7010591510958326464662) (lf 974899) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 117108525703317) (lf 181426532859980) (lf 3408169) (lf 117108525703317)) (node (lf 270361) (lf 119311240331416) (lf 1409068) (lf 270361)) (node (lf 8707709976289488486540) (lf 128108608659657) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 855786745484361882) (lf 958549) (lf 855786745484361882) (lf 855786745484361882)))) (node (node (node (lf 40133852274697) (lf 4228309023) (lf 16376496316) (lf 40133852274697)) (node (lf 1269787) (lf 1728595) (lf 3178821) (lf 1269787)) (node (lf 827429) (lf 14967038111) (lf 827429) (lf 827429)) (node (lf 3288702993) (lf 15906480301) (lf 3288702993) (lf 3288702993))) (node (node (lf 1302673) (lf 11953868503918762827780) (lf 3449251) (lf 1302673)) (node (lf 121508719763613) (lf 9003002018649834406084) (lf 3408225) (lf 121508719763613)) (node (lf 56628540137507) (lf 15772442787) (lf 56628540137507) (lf 56628540137507)) (node (lf 12550824083) (lf 130857723297968) (lf 12550824083) (lf 12550824083))) (node (node (lf 5704425491) (lf 44535120453701) (lf 3375385) (lf 5704425491)) (node (lf 10671579287) (lf 5973401685) (lf 3359091) (lf 10671579287)) (node (lf 102815948431523) (lf 108203214782563847118798886) (lf 102815948431523) (lf 102815948431523)) (node (lf 1515672) (lf 811091) (lf 1515672) (lf 1515672))) (node (node (lf 30238247673875) (lf 1679437) (lf 3359023) (lf 30238247673875)) (node (lf 88521290514584) (lf 14967070875) (lf 1638472) (lf 88521290514584)) (node (lf 7449485359) (lf 7315742763) (lf 7449485359) (lf 7449485359)) (node (lf 4094124061) (lf 2023543) (lf 4094124061) (lf 4094124061))))))
set_option maxRecDepth 65536 in
private def p2486087 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f2285c243057d 0x143e186850d8626 0xace15983cd0575 0x120a15dc4270781) (w 0x10fc242451189da 0x10dc27184ae887f 0x8c2242c00104ee 0x12ca289c03f0082)) (q (w 0x89c10944b389da 0xc24187827c8a2b 0x14660d681c48a2f 0x121c266c4dd0999) (w 0x421c84368a37 0x10d42758452886f 0x28421cc001007a 0x2ec05c802b0146))) (q (q (w 0x147e277848c8a3b 0x4f411b81cf0932 0x134a290c403033a 0x110c25b44d389de) (w 0x148e08f81c2896f 0x70a292c03700a5 0x10f422c45278232 0x1166255843d807a)) (q (w 0xf920bdc03702f5 0x12dc24444df89be 0x120c27684608a53 0x1116222848a8907) (w 0xb62245c3110849 0x1314261452b854e 0x14b618884208987 0x9dc22984eb0959)))) (q (q (q (w 0x13bc22f452f807a 0x14c604b848d891a 0x11d2299c33f07e1 0x136c23944758a3e) (w 0x14d6179850488e7 0x140a265c4e70995 0x81411b453785ea 0x704288849a8a73)) (q (w 0x107a29cc2050a72 0xb5a29dc3f90746 0xaa4161453d8816 0x132627684c88a7f) (w 0x121a23ec4dd08f9 0xfbc0ed45418882 0x150e28d834883b7 0xfdc2804545838e))) (q (q (w 0xec4215450187ea 0xa34145841c8a8f 0x11a62768468851b 0x140a276c18f0085) (w 0x6f4003454987ee 0x14a415b454b837e 0x153e11381d88a9b 0x13b22a8c20f0841)) (q (w 0x3760f981f501ba 0xc441fd82a70585 0x154e0af81f489db 0x1556114822b0085) (w 0x7c2221c44308d9 0x12b413b42238446 0x12b6121834e88db 0x7ca111c15b0445))))) (q (q (q (q (w 0x10c112c0ab044a 0x139c25a45578446 0x156608f8506896b 0xd242adc51b0385) (w 0xf661ec83dd0abb 0xbac0e283e3056d 0xfc08043dd80d2 0x38405a40ff81fe)) (q (w 0x6bc0fd81c2816b 0x23412b82d88203 0x158614d80428abf 0xe3e1c78337069d) (w 0xef22b1c2a9057d 0x9f22b2c3ad0722 0xaa416342498492 0x4ac0948006858f))) (q (q (w 0x115c26d84948acf 0x4c2110c03d0442 0x12ea096c12d0006 0x1a40e4413189de) (w 0xc24163449587ee 0xdbc09e814e858f 0x100c09e81ce8977 0x95c1bb83688ad3)) (q (w 0x149a2b5c335081e 0x58c0bc456d835e 0x7f42b64179841a 0x119626284648adb) (w 0x262262c069056d 0xaca2b7c0f10042 0xada2b8c2e70476 0x15c22b9c34907be)))) (q (q (q (w 0x25a2bac06b060e 0x53a2bbc2e901ee 0x23416c45798266 0x11de26484768af7) (w 0x15ba257c4af04ed 0xdd41a844c980c6 0x110622084788afb 0xf22bfc4830131)) (q (w 0x139c231445388a6 0x139e176856e88c7 0xad223cc54108f1 0x6b40e3454187c6) (w 0x10e22c0c11f0adf 0xad203fc08300fe 0xfac164408387b6 0x6b40e942c18582))) (q (q (w 0xf6e1fb84c48593 0x13160d781fb0389 0x160e04c84830389 0xdbc25d84770689) (w 0x1a42c144778656 0x1842c1458585d2 0x71429482b48b0f 0x16161fb85848b13)) (q (w 0x162e20483b106c9 0x128a225c4e30895 0x10cc00044a389c6 0x3f4068443389d2) (w 0xcd42c5458d806e 0xf5c1ea85888b1f 0xd5c1f483528b23 0x8b4117804286a7)))))) (q (q (q (q (q (w 0xa2c144827086af 0xbf417d82d484e3 0x165615082b48b27 0xf0e1bc83b10785) (w 0x31a2cbc39f0781 0xa6c2924599806e 0x166e01c854a8a4b 0x115a2cec1ad0ad1)) (q (w 0xfbc0f8445789b6 0x42e08583f089b7 0xe041c184db0855 0xa2414783c08707) (w 0x167e1d6842a89b7 0x6dc2d0c16303e1 0x168610585a08b47 0x14922a0c5410389))) (q (q (w 0x6940214525804a 0x13bc26f41a5834e 0x16961f0834489bf 0x10c2249c4ef0925) (w 0x10d40004431862e 0x115e22b803c886b 0x169e207825706c9 0x88a163c3fb058d)) (q (w 0xe5c0bc4223836e 0xf661e483d882f3 0x1642264c2e70991 0x6dc2ab4591878e) (w 0xf761fb83dc8aaf 0x14722b9c3f30ae5 0x10ec00042018402 0x10ee22a803c8003)))) (q (q (q (w 0x36a01ec4510079 0x11c408140db88de 0x62623f81888207 0xf9213bc4b104ed) (w 0x139420343e589c2 0x40e2778102880f 0x13520c4c4ef0311 0x13a4253445189ba)) (q (w 0x11be27484d888ab 0x113201ec4e90079 0x13ac250444d89d6 0x10d6275843488e3) (w 0x12a2236c4eb08d9 0x12f4227447f89c6 0x9de25e8276889f 0x155a000c4970001))) (q (q (w 0xe4c13e44978416 0x73a253c1770943 0x6b40e844a9835a 0x12f61fe83548963) (w 0x13560db822703e1 0xfc226cc3fd0a15 0x123a26ec3fd066e 0x12c40e284e18a22)) (q (w 0xcec1c244e3835a 0x82c0bd44e5876a 0xfdc03481c482f7 0x13ae1cd827c89d3) (w 0x67e0cf802902dd 0xcce0ac83330205 0x141a277c39d0845 0x8ec2b9450b87f2))))) (q (q (q (q (w 0x11fc12a451d86e6 0x8ec1a442558876 0x18c18382b488ff 0x4c422f455785d2) (w 0xba42bb82cf08bf 0x46c1a245738542 0x118425985708b53 0x132603183070992)) (q (w 0x15c6195836f0689 0xf6a2d5c47902a5 0x111425b81c707c6 0x133e1a484d1099e) (w 0x134615183050569 0x10922d6c0690989 0xada2d7c3a307f2 0x9f2140c2b50502))) (q (q (w 0xe6420e45b18742 0x50c0a745b387f2 0x6409081528287 0x16de1bd824c8b6b) (w 0xd422dcc2ab07e1 0x15a22ddc33506ee 0xcbc21b45bd8366 0xeb42144437895e)) (q (w 0x6140bf814e8b7f 0x46008800682ff 0xada0c2c32d0b51 0x3a405c42b7854a) (w 0xb842ca40e98142 0x170e0c981448b83 0x165a2e2c3b70855 0x10e22cbc1a70532)))) (q (q (q (w 0x10ea21cc0850102 0x1a18dc4af0636 0x14aa257c1b90376 0x6122e3c413011a) (w 0x4c12741858712 0x4ec22c82528027 0x133a127c35f06ba 0x114a22cc3f3023e)) (q (w 0x2ec06a8031089a 0x15340e344cf8172 0x11641f083df0a9b 0xf721f0c3f3023e) (w 0x7ca1eec5110966 0x153222cc1bf015e 0x71a005c00b001a 0xf6a006c3f5024e))) (q (q (w 0x144425981c7001e 0x194005809908c2 0x3e14b82928017 0x1960c881930855) (w 0x16c2093c0f70b09 0x127411b4193872a 0xf6e1cc841e8527 0x25a2a6c0f1012d)) (q (w 0xf8222fc2cf08be 0x1a427143e180d2 0x148e0d685228b0b 0x612080010949) (w 0x139a120c11f0ae1 0xf7c1a544a580c2 0x15c618482c289cf 0xb322d8c33b07e1))))))) (q (q (q (q (q (q (w 0x15c04842cd8542 0x15e16c82d501ca 0x70a048c5310961 0x8ec1f042d5888a) (w 0x12c62d281c287c3 0x184077857f0391 0xcf40c881448a63 0xec42a3858b06d6)) (q (w 0x10a4073842a8323 0x12b21b5c3b10812 0xdd42c744ad87fa 0x16961fc84208b1f) (w 0x15861e1836b0ac1 0x169a1edc3f907b5 0x172619a856b0b86 0x172e1d5833b0b4d))) (q (q (w 0xd3a2e6c11f0699 0xdd41a7c33507f2 0x151e20485468b9f 0x10ce219849f047d) (w 0x23420982f10a55 0xcb619684368a57 0x16e221bc3f70b11 0xe4413e45898816)) (q (w 0x75a2e8c39b0b73 0xdcc1f041d783b6 0x37c04941db85d6 0x2a420a81e681bf) (w 0x2a622b84670a5e 0x31a02cc05901bd 0xb4c21440338066 0x31e2c583b104b2)))) (q (q (q (w 0xb5a054c1990151 0x1a06fc2db04d2 0xf3c0e4407b80f6 0x171c28141c18382) (w 0xb8c17384f10a0a 0x14120e4c2dd05da 0x15320f3c503054e 0x107a134c08705ca)) (q (w 0x85c27142d3872e 0x58c0fa42e383f6 0xbae23c81c285cb 0x173a1f0c109028d) (w 0xde42e544678732 0x138e19a857c88f3 0xcca2a6c4130af5 0xfdc2d64333836a))) (q (q (w 0x15f61bb85c88af7 0x157a291c3f50a45 0x814298455f85e6 0x64620481908a63) (w 0x1612005c3f70015 0x1024063458587ee 0x16061fa8580818f 0x9022afc4130abd)) (q (w 0xc2420e424187ea 0xb7c21b458b87f6 0x16b6183806b0542 0x7422e3c2150859) (w 0x117404445c9891a 0xe4420f445788ae 0x172e05881f288bb 0xd541a8828b0b6d))))) (q (q (q (q (w 0x173e1c884228b6f 0xad2066c0b10199 0x152c2a942b580d2 0x10822a9c20b0162) (w 0x129a2e9c41f051e 0x15521cfc177073e 0x6941cf44a7806e 0x38425380030aa6)) (q (w 0x57c10581f103ea 0xfd423b40e1837a 0x7d61fd852c82bf 0x5d41c381110689) (w 0x6b427d417582ee 0x12ec23a859c873f 0x11de241809688eb 0x9f2241c1ad0385))) (q (q (w 0x156c12044a7861a 0x146c0804553823e 0x5b22eac11f0482 0x5422ebc19d0232) (w 0x112c21d4151823e 0x702225c0230877 0x3c42c345d98232 0x42608481448b0f)) (q (w 0x1612081c32f0205 0x7d427a4145810e 0x13d2197c1f9040a 0x176e28185858622) (w 0x141427f856b0a0d 0xbac0a9456b8a12 0x13da175c3d7078e 0x17760fc82030b5e)))) (q (q (q (w 0x15122efc2ef09b1 0xafc161805d0472 0x15161e983d7078e 0xafc161828d0025) (w 0x18427684f48027 0x83c0fa42bf80ba 0xb0e034857683eb 0xbaa276c2110a59)) (q (w 0x7ca175c119033a 0xf1c2c3405980b2 0xecc021452d87ae 0xd5c216842b063e) (w 0xaa418484d88b0f 0xddc19a84ad0326 0x10fc0ca829286ef 0x85411681c30ac2))) (q (q (w 0xa4e2ac8547065e 0x3dc1eb83c706ee 0xa4c121846689b3 0x1004202850909f6) (w 0xf5c1e3850501ee 0x6e40dd80108527 0xcdc26e84fb097a 0x142413e81930806)) (q (w 0xddc162830f0612 0xbbc1fd82430bbe 0x642008c3ff054e 0x95c26c819186f2) (w 0x69428a419385de 0x9f41d6842b0782 0xc2420f803f0536 0xe1c2c3830f0622)))))) (q (q (q (q (q (w 0xdbc12084fb0a8a 0x13340c985090806 0x141c2ac81c7090e 0xf5c1e382bf0022) (w 0xa4c15382ef07f6 0xa5c1de419387fe 0x176c2ee41b98736 0x176c2d94293840a)) (q (w 0x8415782930a5a 0x13da149c4ff05da 0x13d419784ed05d6 0x141c2ac83730a62) (w 0x13fc01082ed0526 0x64e0c983fb078e 0x1422122c2450581 0x135427284fb0806))) (q (q (w 0xc341d1827d02c6 0x13d427b84fd0626 0x81410181fb0bba 0xc0c2d9429383f2) (w 0x1a4149c2930b22 0x95c0c842bf85d2 0x100c20285090a0a 0xfb42a7419189f6)) (q (w 0x7e40fd842109fa 0x8542a342c187fe 0xcbe07b819d046e 0x6540a5815502e9) (w 0xd5c11b81e5006e 0x153c0ec84fd042a 0xf1c108842107da 0xf4c1e883d707fe)))) (q (q (q (w 0xdbc2bc81d68297 0xcbc11b8509042a 0xb040a584f7033a 0x1f427a83030322) (w 0xb0c04c8557056a 0x12dc22084cd093a 0x121c21f849308ca 0x71c27f84810912)) (q (w 0xafc283855903b6 0x140c17480f700d2 0x77c1ea83d7078e 0x13f20a5c193012a) (w 0xde41de4175841e 0x6dc2a741918762 0x174c184827c8327 0xfc20e3c3fb0842))) (q (q (w 0x83c0f941d7855a 0xafe11c82c6856b 0xb0611381b703b9 0x1422197c51b0695) (w 0x1ea1bbc5050802 0x1d4097407380e6 0x58c28785dd0b1a 0x69c01b817b02ee)) (q (w 0x13f4070839d092e 0x80c0fd84f509ee 0x11fa03dc1f9040a 0x1dc27a412f86e6) (w 0xf4c1e3812e82f7 0x8ec17382b0825f 0x10a200c3d5078e 0xf1c2ae447f804a))))) (q (q (q (q (w 0x8ec24bc3d307ae 0x135626e8248897b 0x64226cc21109ed 0xe64233825904c6) (w 0xafa12cc3770b1e 0xe7428a834b00ee 0xf1c2c581c7070e 0x10da03bc27b07a6)) (q (w 0x8dc064832300ba 0x3f42b081950096 0x16b409784f509fe 0x127403b850305be) (w 0x10fc17d82ff099a 0xd5c0e18321090e 0xdac2148215045a 0xf1c1d8854700f6))) (q (q (w 0x13c41ea83d707fe 0x141c28283770296 0xefa025c2590ab2 0x3261de807780a2) (w 0xec41ba83990b0e 0xdb40a1425987fe 0xef40ce815702b2 0x9f42cb829909ee)) (q (w 0x17440f2815509ca 0x854113831d09fa 0x161c24984410852 0x120424383b10a8e) (w 0xf1c12c85590386 0x11cc1e883d707fe 0xb2c0e58359080e 0x12c0a584f100f6)))) (q (q (q (w 0x88c0a382c080f7 0x13d427b84fd01c2 0x7e4102820303f6 0x14ac008825a8287) (w 0x13d403582b88023 0x159413a850f0472 0xbcc1bd829b004a 0x52c27883d5078e)) (q (w 0x41c0b341478606 0xcdc1d68355070a 0x13d4108850f041e 0xa4c158806b0472) (w 0x1040a384ff05ce 0xe642c38303083e 0x70c24484b70b66 0xf541eb83ff078e))) (q (q (w 0x28c000404187f2 0x2ec05c82b9050a 0x12241738443096e 0x3cc03581c50b22) (w 0x107427e84f50606 0xe8c29d820d0422 0x46408e811509ee 0xfe400885030082)) (q (w 0xf541eb83c70686 0x9f2000c14b09e2 0xc3c25780070a66 0xb142a2807900e2) (w 0x79c17883fb0b16 0x52c27883ff0a06 0x3f429240118596 0x3b411b4041834e)))))))) (q (q (q (q (q (q (q (w 0x111c0ee803d042a 0x53c01181330276 0x10427b819d05d6 0x3f404e8075095e) (w 0x1274243844107fe 0xf1c1eb81c3087e 0x13c427f8025008a 0x79427e40418296)) (q (w 0x4ec1bf82c1099e 0x135c1b0838d0266 0xc41e0844f074e 0xf5c1ff8169034e) (w 0x1141c383d307a2 0x35421d40318176 0x53c29c80230276 0xc427b819d05d6))) (q (q (w 0x3cc183806b0172 0x9cc128804109ea 0x13fc179829b004a 0x114008812f047a) (w 0x110c22084cd0b0e 0x1224243849309a6 0x8e41c382830902 0xdbc24b85530386)) (q (w 0xf1c00085070ab2 0x13c404683d707fe 0xffc0a185090296 0x1ec0a584f1011a) (w 0x48c28340018096 0x1d403780068023 0xc6106841e804b 0x10a020c16309c9)))) (q (q (q (w 0x104287404b81fa 0x13dc27e839d0846 0x81410181fb09ea 0x13ec201850903f2) (w 0x39c118407b8002 0x104215842902ba 0x4561da839709ca 0xa7208ec50f09e9)) (q (w 0xef41df828d00a2 0xcd41ba84670b4e 0x4340f58166825f 0x139408a83f1031e) (w 0x107415385170676 0x136c13e410d883e 0xdac1d88115034a 0xde4138827c822b))) (q (q (w 0x100427f825708f2 0x48c0e18489096e 0x434281811509ee 0x1074181812f0a0e) (w 0x151c214831d0ba2 0xf5c1ff83c70762 0x101428284030a12 0x43603d800109f6)) (q (w 0xde427f85590979 0x13ec201850906da 0x10a0a1c5070002 0xef41df806500a2) (w 0xc742e8814306ce 0x140c1d8836b0852 0x4341f483f907f6 0x1414201850907fe))))) (q (q (q (q (w 0x1ec00084fb080a 0x19618e842880a3 0x142419a8375018d 0x141402882f30806) (w 0x13c400084fb080a 0x48c16a407b8296 0x7e420084f70972 0x107420f8303022a)) (q (w 0x19403d85070ba2 0xf5c1ff83c70762 0xbc428184030a12 0x141402882f309fe) (w 0x13c400084fb080a 0x45427b410d8296 0x17440fc82030846 0xec406380650286))) (q (q (w 0x140c08683e900f6 0x141402882f105e6 0x13ec20184050a12 0x52c1ff800109e2) (w 0x14614d83c28003 0x4ba03dc1bb03ad 0x702063c3f90732 0x54271410d840a)) (q (w 0x562338399049a 0x456189803b01a1 0x165200ac28b0029 0x32a097c30700d6) (w 0x16640214143861a 0x80c2eb4147815e 0x56601c80068297 0x13d20aec18d07c1)))) (q (q (q (w 0x12cc2a041a7840a 0x12a0e2c3f70a22 0x71424d404b81f6 0x75e06b82ce81f7) (w 0x1a111c3f50201 0x48c0e0424d80f2 0x98e29a84fe84b3 0x170a13dc23d0691)) (q (w 0x4161b48365020a 0x13fa0a1c0b10285 0x48413d429386e2 0x9ee15284368243) (w 0xe4095817904f9 0x83c2d7830d0626 0x2bc172827c8073 0xc342dc40af837e))) (q (q (w 0xa9e21085d3083e 0x92215cc21109dd 0xfd42e642498612 0xd1c1e5834c857f) (w 0x50e10781428583 0xade1fb805f056d 0x9ea006c06d0019 0x14a4159405f80be)) (q (w 0x36036823d001a 0x132c25a84e70561 0xfec154857084f7 0xb562a18482859f) (w 0x109202fc1b100bd 0x3320d8c313074a 0x11142b740cd861a 0x5423342e58972)))))) (q (q (q (q (q (w 0x6404c40158b66 0x60e0c1835e8033 0xb4e21082d30a1d 0xb5a041c3c90105) (w 0x62047c2ad011e 0x3d4229401980ce 0xcac1b785a880cf 0xab60d684e881eb)) (q (w 0xc2033c0eb00cd 0x56406840eb873a 0x3bc031809681a3 0xbae208850882b3) (w 0x64a084c18d0211 0x102c032418d881a 0x23e209808e80cb 0x2ba0c9c0010951))) (q (q (w 0x6dc11240af8416 0x33610780cc844b 0xb8a0d8c2110361 0x47c0af42e38002) (w 0x516202814482bf 0x482097c3f7025d 0x844169412187e6 0x246000809085a7)) (q (w 0x161a17fc3f50aa5 0x82c0a34347881a 0x9ee1f9827a828f 0xb52009c3fb0025) (w 0xb7c09742d587ea 0xd2e1fa85d4825f 0x836107820d09e5 0xd3603582050a31)))) (q (q (q (w 0x9ca012c02501a1 0x17240ac40d188fe 0xd861ce84f684e7 0x6540ce8377878a) (w 0x1e603c824486ff 0x702038c0710499 0x88a0e0c0610afe 0xdcc2d58223823e)) (q (w 0x6d421a4245823e 0x2240ab845b03ca 0x894049408988ae 0x50409f807e8127) (w 0x13ca03fc1cf03a2 0x108c1ce84eb0b96 0x4320a0c20d0b9e 0xdc06e410d80d6))) (q (q (w 0x15da065c0cf0196 0x21c23b40dd88c2 0x6d603482ad05c2 0x34e06980d708bd) (w 0xd8c1af826104a5 0x34e06c80d283a3 0x2e206cc1df0319 0x4dc19940b9860e)) (q (w 0xe0413e41138226 0x1072106c5d3083e 0x742112c39b0626 0x77c0ec41d18956) (w 0x9360d2805283b3 0x14bc21e833103a1 0x1424021827f008a 0xeb41d883b304fa))))) (q (q (q (q (w 0x10ac18e831f074e 0x25c26881cd0b8e 0x12242698465096e 0x6b415685830902) (w 0x1a4000821d043e 0x73610a840b07ee 0xd410980ff0499 0x6dc257820d044a)) (q (w 0x1f400b81d907da 0xc7c04a80970132 0x10ac1d6827d0532 0xd1c205842d063a) (w 0x5042d98010806b 0xc0c18381ab09fa 0x71424a84e90af6 0x13ec01a84610a22))) (q (q (w 0x460348215039a 0x10ac15c83ad0a1d 0x118428885808283 0x8cc0084097812e) (w 0x4617480f70a0a 0xd1206cc09501b1 0x40c0b5835b071a 0x9dc08b804709ae)) (q (w 0x105c0f184850a5e 0x141c19584df082a 0x8542a385b30a12 0xb3414081af0002) (w 0x12dc23e84cd0606 0x160c00584370262 0x6bc2408489090e 0x36427e82190af6)))) (q (q (q (w 0xc5c22f807d0102 0x13ec2068235085a 0xa8406983f7042a 0x6d403482e10002) (w 0x13ac20e40d38022 0x6ac1f684370606 0x40e17082a100d2 0x1a427d8087012d)) (q (w 0x24c06c409785c2 0x1c01c8507012e 0x13dc27e845901c2 0x7ec165809509ea) (w 0x34c0fc82050406 0x4607b8011042a 0xe614683a1069d 0x1fa049c1af086d))) (q (q (w 0x160c28f801f0036 0x1a415681ad0902 0x13ec27f85090002 0x7e0a284fa8037) (w 0x62204bc2ad09f5 0x7c28240d382ae 0x6b40d784f8803f 0x10b4056823081b3)) (q (w 0xaac18e83010766 0x8941c8827d00ca 0x7c2058551083a 0x1f417140ad8022) (w 0x9bc27e82d909f6 0xf041df829d04ce 0xc7c28982310316 0x9f41d685bf0856))))))) (q (q (q (q (q (q (w 0x10dc14f801f0816 0xa9c107841b01b2 0x8940568303061a 0x1a400884f505d2) (w 0x67411b40ad87ee 0x84400884f701ee 0x15ec21f849d0842 0x2a208bc55109fa)) (q (w 0x12404080850502 0xb0c26882a1046e 0x13dc28280f7024e 0x124c0d783f70022) (w 0x1a4232843f093a 0x12041748489096e 0xa5402940818af6 0xc5c00b8195064e))) (q (q (w 0x3142df8099046e 0x143c1a380f7017e 0x216181840d054e 0xb4c153808102e9) (w 0x126c23084bf010a 0xba408b8303038a 0x13d40088069015a 0x126c2888096810b)) (q (w 0xb6c03e82728153 0x2b6008829f07c6 0x2c240851f00fd 0x155404b8045035a) (w 0x7a005c4fb0806 0x37c12d40c58022 0x14042e0411785b6 0x2d40598230828b)))) (q (q (q (w 0xecc180842d03da 0x174403282ab063a 0x2ce2058421083a 0x2640bac1c508c1) (w 0x6540c4c053002e 0x18c0778011046e 0x2dc04a80ff05d2 0xecc02180a9060e)) (q (w 0x14820d5c40b0856 0x8c427b800b07c6 0x109c1e0818b034a 0xc5414482910356) (w 0xabc18e831f0ba2 0x13ec17480ef0022 0x21405b80c50166 0x14c135801a8357))) (q (q (w 0x2c2aa83cd015a 0x100c20580ef0022 0x24a005c4fb0a12 0x8c40718117053e) (w 0x6541e2800b09fa 0x25407f82e900c6 0xecc2168307016e 0x8da005c40b0852)) (q (w 0xa24148800b0152 0x2cc07780110736 0x6ac04280b7018a 0x67427b400b8a12) (w 0xdfa018c0310037 0xc4029c3bb0772 0x102c28481ab0852 0x9ec2354031818a))))) (q (q (q (q (w 0x4fc092823d0402 0x100c03181cf00fe 0x4fc1b140a98366 0x124423484510402) (w 0x68419580a9091e 0xe6427b85070332 0x9941e28387073a 0x45c16b825104b6)) (q (w 0x13f411880e305b6 0x3bc00881950062 0x100c18382e900c6 0xecc1d3842d09f6) (w 0x2c13e82ab0852 0x102c28481ab0b7e 0x155a005c085018a 0x11c03f83cf07c6))) (q (q (w 0x118c05d80990012 0x127428f84690966 0x2c11b84990936 0x3bc00885090806) (w 0x21418382e900c6 0x132427f400b89f6 0x174418a82890322 0xec406380650a0e)) (q (w 0x2dc15780b30016 0x1622005c085018a 0x2d400281bb0682 0xc74180842d03da) (w 0x16cc1c885d10556 0x162068421083a 0xc614482910311 0x3bc157831d062a)))) (q (q (q (w 0x25407f82e900c6 0x2c1a38307016e 0xc2032c195010a 0x654183806301de) (w 0xbdc13283c48063 0x1fe29e82db022e 0x1fc03e817502b1 0xabc018827d0556)) (q (w 0x25407f82e900c6 0x2dc0028347060e 0x103404285bf032a 0x19421480530016) (w 0x2dc0058005081a 0x3ec11b4005810a 0x3bc00880050063 0x21418382e900c6))) (q (q (w 0x10741ce801a800b 0x9e408181d88037 0xc8418a822f01ca 0x1034157809505f6) (w 0x24c27e40538a0a 0x18c029842d044e 0x21418380b705d2 0x6c150800b081a)) (q (w 0x4401880050a0a 0xc1c174806301de 0x13242834005810a 0xabc2b084ff002a) (w 0x22423381448037 0x56400c80550472 0x2e407480830566 0x124c23484b308c6)))))) (q (q (q (q (q (w 0x13dc24c849b093a 0x6c0ca81a5046e 0x89c1ab84fd008a 0x142a3836b045a) (w 0x18c0778011055e 0x72c042830705d2 0x52411b40058016 0x49c28f849d0326)) (q (w 0x25c0d68481087e 0x2e07b801109f6 0x8ec03e83dd01b9 0xbdc12d84ff05b2) (w 0xfac1f382af012a 0x174415d401980d2 0x37c1bf401b863a 0x8dc03e81950036))) (q (q (w 0x119424e82c3006a 0x156424a8489087e 0xfac1f380190536 0xd1c1fc850701ee) (w 0x4403482e90016 0x76c27f4019800a 0x127411b819500a2 0x89c27e857b087e)) (q (w 0x2c1a380190a8e 0x441fc80f70a0e 0x1f40ec400b800a 0x25421683170ae6) (w 0x13d415c80808033 0x6bc04985ad0606 0x141417082a100d2 0x89c00c40318016)))) (q (q (q (w 0xfb4282803109fa 0x7c034800107ce 0x1600880050016 0x4407b80870121) (w 0xa9a005c2e100d2 0x6a008c00503f2 0x15542df81a50536 0xae40a0850f0456)) (q (w 0x7ec27e820309ee 0x76c27f83e7000a 0x16200cc0110a16 0x2c27d818d044e) (w 0x441f680190a0a 0x2540fd81df09fa 0x140d3800503f2 0xfd40918482800b))) (q (q (w 0xfec22e81c68017 0x6608f81528023 0x70a00dc2170b79 0x7e0d7812303fa) (w 0xe12018c06104d1 0x841224035831e 0x86c05380da80a3 0xf403384390636)) (q (w 0x11bc1d4835d04a6 0x127c23884a308aa 0x4ec09b8433047e 0x16d40a78283003a) (w 0xbfc1a48019030a 0x6bc000832b06de 0x134c21f81fd0246 0x121c26684410902))))) (q (q (q (q (w 0x14400283f5003e 0xa14160401d833a 0x96200fc38b02de 0x3640e1403d8406) (w 0x33c2cd80ca80a3 0x8e416040538162 0x102c2154055870e 0x18e1bd84ac80b3)) (q (w 0x702032c3fb0915 0x192010c2ed0042 0xdd428440678422 0x1f61ac825a80d3) (w 0x142203fc3350a11 0xec428440818676 0x2161b285088107 0x1422044c3690a11))) (q (q (w 0xde4284409186ce 0x25e1ac837c8127 0x142204cc40f0a11 0xcf428440a78812) (w 0x2b61d585088153 0x1422059c2570a11 0xdac28440b58b76 0x31e2338508818b)) (q (w 0x1422065c4790a11 0x169c28440cf8afa 0x36e2af850881b3 0x142206ec35902b9) (w 0x16c428440418082 0x38e082850881bf 0x142200ac0150a11 0x8242ec40398072)))) (q (q (q (w 0x3a614784a681cb 0x5440be80490895 0x74c2ce80d70976 0x12609e81ad0002) (w 0x1b615b806d0659 0x8c017844d0891 0x12611e8048805f 0x15540c583570461)) (q (w 0x10a41df80c901ce 0x7fc0e140d78856 0x20c21440ef835e 0x29c041842a81f7) (w 0xa2c144827481ff 0xdc411d82d48207 0xb52082c32b023e 0xcac082836f0092))) (q (q (w 0x1104240851f023e 0x1282024c523090e 0x102033c0670362 0xe542564041872e) (w 0x1e617a8078820b 0xb32005c2030015 0x29c07d411785be 0x48e0d283c081f7)) (q (w 0x49604c80b30b25 0x28e05180a50909 0x29607d80c50641 0x31600d84e10201) (w 0x51a07dc0010591 0x1554114822b01fa 0x1be105806f08b2 0x84a02ac0550839))))))))) (q (q (q (q (q (q (q (w 0xbec190410182d2 0x4fe1848562824f 0x4e18482a90025 0x3ea0a0c0e7024d) (w 0x39c19040fb827a 0x1d42a541458856 0x1dc14e41438286 0xeb40a285be80ef)) (q (w 0x51e0c38182828b 0x114a0a4c3050561 0x11b20a8c0ed01f2 0x7c20a9c3890716) (w 0x58c11841598452 0xfa41cb8385031e 0x5be18c81d682bb 0x5d60d781ff0b59))) (q (q (w 0x5b40048287005d 0x8242d6400982d6 0x4a609484f6805f 0xfe42d982490029) (w 0xc3c20e4015818e 0x24c06c40c787f6 0x4fe1fd813e82fb 0x34a0adc15b09ed)) (q (w 0x5fc0cb813b028e 0x5cc27b40d389a6 0x4ae09584f68277 0x4b20b9c39309ed) (w 0xe9427b412d82d2 0x5de0bb84f682ff 0x6a20b3c16902cd 0x58427b416982d2)))) (q (q (q (w 0x58e0b184f682c3 0x13da0b8c17109ed 0x5e427b4037806e 0x60e2d184f682f3) (w 0x13da0c3c1a509ed 0x38427b41898ace 0x2be05784f681c3 0x13da012c02509ed)) (q (w 0x168427b405380a6 0x19e03384f68317 0x13da020c04109ed 0x1bc27b40eb81d6) (w 0x48e09184f680df 0xe120aec15d09ed 0xdda0b0c33f02c2 0x31c13e418d830e))) (q (q (w 0x824010418f8b16 0x3ea010c11901e2 0xc60438031091a 0x21e27e811f01dd) (w 0x3f41f785550b89 0x3a420f404b8096 0x12c10783ed0aa2 0x7a40f780328097)) (q (w 0xe0c20f40338aaa 0x45413e803307da 0x12c0a18075041e 0xce0df81bd000e) (w 0xb3201ac3af0069 0x103427d404b84aa 0x3a618584f480eb 0x16a077c30d09e9))))) (q (q (q (q (w 0xdcc283405b8116 0x4241c2408b89fe 0x3ee18485b281e3 0x98a03bc0770779) (w 0x392084c12f0aea 0x89c0c1406180c2 0x4560ad815881cb 0x13d401985550569)) (q (w 0x4540214143840a 0x80c0fc81430156 0x13f410284f50066 0x7e401240ab83f6) (w 0x13f403780fd01c2 0x7ec10284f50156 0xdc066850d0406 0x13d405584fd01fa))) (q (q (w 0x9610181fb040a 0x39427d84750a0d 0x62410a81950082 0x62c05781770222) (w 0x9e40b1817302f2 0x13f401980cd004a 0x7e4055803701fa 0x81427a81fb0406)) (q (w 0x140c00284f0804b 0x14a01bc0650067 0xcc27e80e100e6 0x5cc0bf827d061a) (w 0x7ec10181f9006e 0x96012820509ea 0x3aa019c3fb00cd 0xd1c02b403787f6)))) (q (q (q (w 0x9b4133829b058a 0x16fc06b80e70246 0x79c20582ef00b2 0x1061d682af0a0a) (w 0x2940a2803100e9 0xa5419340318596 0x39c23181230982 0x16fc25282ed062e)) (q (w 0x104205805909fe 0x13c41d680310a0a 0x5cc079841d0606 0xc601984f507f6) (w 0xc413e817f018d 0xc41b0858a8063 0x1428180950063 0x66c10c82368067))) (q (q (w 0xdbc1fa83488083 0x90c07f85070656 0x167c0c740538472 0x90425d838700ea) (w 0x1428180ff0a0e 0x1334220819d0232 0x8540198061090e 0xdec1c7851680af)) (q (w 0x14c02b83fb0b66 0x127411b821509fe 0x184243843f099a 0x140c01284f50042) (w 0xcc0ce8119000a 0x74283402181ee 0x76019821501fe 0x126c28882230a0d)))))) (q (q (q (q (q (w 0x674012801d046e 0x7d427e80f70066 0x16cc01080050a06 0x1428180210622) (w 0x8619b8104803b 0xe2019c3f70699 0xa8c0a4403987f2 0x15e1fa808680a7)) (q (w 0x12c2002c0050091 0x2f427a404987ea 0x18605884f480b3 0x13d2032c31309e9) (w 0x83c27a403b8076 0x1be06184f480cf 0x13d2039c0c109e9 0x136427a4075817e))) (q (q (w 0x25605b8314810f 0xf02052c0b70201 0x5cc09140ab875a 0x28e09b80a2815f) (w 0x14fa058c2270855 0x156c15f40b781d2 0x15416340bd823e 0x1da02ac3fb0612)) (q (w 0xe640348039015a 0x5d427e4015802a 0x42a01cc5030a0a 0x9c404a40778152) (w 0x103405840a98b26 0x1034116842a8163 0x10fc2658048817f 0x161403384208093)))) (q (q (q (w 0xeb41c240c187f6 0x92c25784d48187 0x7427840c7857a 0x35e1db80be819b) (w 0x432068c25101a1 0x8ec05e40e1823e 0x2f628384ff0116 0x3a605380ad0855)) (q (w 0xca419580a707e1 0x18603081f281ef 0x107c21080ef0ba1 0x572080c08701fb) (w 0x20c215842901ce 0x19413e8005014e 0x13ec1b0842301de 0x41604380250202))) (q (q (w 0xf62030c22700c1 0x7941b684ff0476 0x10c24983bf0536 0x5542408187015e) (w 0x6bc1118215045e 0x35c27e842b070a 0x19413e80e5075a 0xfa41b0842301de)) (q (w 0x21c08f80250202 0x2be2838105081a 0x102c05980a90839 0x141400283610126) (w 0x2a601282af09f6 0x14072c08302f9 0x2a41f484fb0a0a 0x6e413e40a9804a))))) (q (q (q (q (w 0x20c0658093024a 0x68c1d3824e8197 0x85411782370246 0xc7c068835c8203) (w 0x10ac21683a70766 0xb5a068c40d0202 0xa5c04a82fb05fa 0xdbc1a4823901a2)) (q (w 0x107405080cb0656 0x3ac1b0808d09fa 0x3cc1f982af0a0a 0x48a050c40d09fe) (w 0x61c1d383bf04ce 0xdbc128831f06ba 0x36c2a682d70656 0xfac2828361011a))) (q (q (w 0x424054840d0142 0x15d409784ff09e2 0x12dc266849d0172 0x121c21f84d30886) (w 0x38403584810912 0x9408f80af01e6 0x1082050c5070002 0x2a61fd80870b0a)) (q (w 0x10a407380350461 0x6c053808101d2 0x6e1d684fd09f6 0x13c04682f10139) (w 0x48c0218321009a 0x35c214842b045e 0x584038801b081a 0x1074187827d075a)))) (q (q (q (w 0x120428f83610b16 0xfec283803700ae 0x140c01880a90a06 0x147c00d40318142) (w 0x107c00580670902 0x3bc2e8827d09f6 0x25c06f401b80ca 0x2740ea82d105e6)) (q (w 0xdb400c80170136 0x49c021808d0192 0xeb42158429045e 0x9f4206850701ae) (w 0x13f411184870882 0x107c033807500de 0x3bc032801b0ba2 0x141c01884f1033a))) (q (q (w 0x3e4076804a8037 0xc7411b8505064a 0x10ac2148215062e 0x2f42e8808304ba) (w 0x11f424e816d02ae 0x121c21f80a70262 0x6bc111834b0902 0x10841c3806709fa)) (q (w 0x46c0ce801b083a 0xc401283f50002 0x10d200dc5030a0e 0x544191805f001a) (w 0x8dc19281350272 0x127421582150326 0x120421f80830a3e 0xe7c27d8527000a))))))) (q (q (q (q (q (q (w 0xf9c01283f5033a 0xc5c1288116801b 0x4c421480850a0a 0x1204041809301b2) (w 0x6bc111834b017a 0x10642e8806109fa 0x141c1fa8001070e 0xf9c1f683e9004a)) (q (w 0xf6411d8008806b 0x11f41b681e50032 0x11406484930882 0x88c0218481090e) (w 0x13f410a822f035e 0xe14058842b02aa 0x46c0ce80d7075a 0x1b41a44009804a))) (q (q (w 0xb9c11d851d00a6 0x141c1fa808b09fe 0x20c04981b8806f 0x43c02d80068087) (w 0x1cc02c816b02aa 0x4cc00780270076 0xdbc1a4814f0472 0x9fc01b80430656)) (q (w 0x108c28383f50236 0x22c00f8036801f 0xefa013c5070236 0x24c05f80c902d2) (w 0x78c0b540378106 0x8c11b83e5008e 0x12142248151054a 0x640c2801f02a6)))) (q (q (q (w 0x3d408980d30242 0x97401b832b06de 0x3c13e82f9004e 0x110423e84cd093a) (w 0x121c21f8445096e 0x6bc11184810912 0x474211806709fa 0xfac00680350012)) (q (w 0x6c1f483ed07ce 0x4b408d819d0a06 0x13c401283f50002 0x22a004c5070062) (w 0x174402a80b70a6e 0x13f41118487099a 0x16140bd80c1083a 0x13c400482af07f6))) (q (q (w 0x2628380310236 0x53c0c280a30441 0xcac1b78005028e 0x4103811b033a) (w 0x110424084d307ea 0x3540708487099a 0xa4016821501fe 0x2e405d82370056)) (q (w 0x122421f8443093a 0x674070806b060e 0x5ba002c20701e6 0x88426383e30262) (w 0x3fc0af80f505fe 0x52c0cf82150302 0x141424e847b046e 0x22c16e82f10092))))) (q (q (q (q (w 0x3cc08d819d0026 0x141c1fa8001040e 0xf2006c5d1070e 0x17411c80f7065e) (w 0x1e4167813f0a96 0x106c154800d05ea 0xfd408d83870ba2 0x78400883fb0a0e)) (q (w 0x8dc10a80fe801b 0x10fc220849d0976 0x2c427d800b090e 0x3420e8517075a) (w 0xfec2788011014a 0x46c0ce80050a06 0x2410380f30a0e 0x50421440058062))) (q (q (w 0x12004c08301fe 0x102c1904005803a 0x2aa005c42b085e 0x10741878517053a) (w 0x144c1d6800a801b 0x162c0068517007e 0x2b4048400b883a 0x10b2007c0a70102)) (q (w 0x12009c40b063a 0xff400240198686 0x7612180048037 0x1200fc3f90009) (w 0xcdc00240238732 0xae19c8004804f 0x12016c3530009 0xd44002403186aa)))) (q (q (q (w 0xde1238004806b 0x1201dc37b0009 0xf6c002403d8b66 0x11e2db8004808b) (w 0x1200cc0190ad5 0x33c002404980d2 0x13605a80048097 0x12027c07f0009)) (q (w 0x84002405380c6 0x1562d280048043 0x1202bc1290009 0x3ec00240598256) (w 0x5600a800480b7 0x3a002c0c70009 0x212007c0ad01e2 0x17602780890b86))) (q (q (w 0x10c010813f04f9 0x33400e82f50126 0x22403b805c803b 0x7400a4021809e) (w 0x2cc071804c803b 0x17604c804f0126 0x242004c0e50011 0x29c02780830092)) (q (w 0xb3410a84308093 0x21409982510326 0x29c02780830092 0x3c08e40498002) (w 0x3e00f804f084a 0x3c2e880ef00a9 0x4ba02ac09300ce 0x134282811105ca)))))) (q (q (q (q (q (w 0x1ac2a4801f00ba 0x13ec00e850300aa 0x12c155807680bf 0xd8401785050032) (w 0x140c02a805f0ba2 0x6b4053801f003a 0x12200cc25d09f6 0xb7c240851f0262)) (q (w 0x7e4028801d0a06 0x13400785050222 0x742a4801f00ba 0x3e27d80190126) (w 0x24c05982ab0041 0x3e011800e8043 0x36401080ad04f9 0x10c00c800f0072))) (q (q (w 0x7c00e804f0126 0x7c07e400f814e 0x3c00a401980ce 0xdc02c802c801f) (w 0x860438044803b 0xbac02780090079 0x9f2004c015001e 0x7c03d400f804e)) (q (w 0x15c01a40158826 0x72427f402b8056 0x12016c00900fa 0x5c4018800b081a) (w 0x4400d80eb0276 0xeb41c2805300b6 0xf428b8023004e 0xfc0b4800c800b)))) (q (q (q (w 0x10ac217840b0642 0x1405281eb02ca 0x9c1d68053070a 0x8c02d85db0a2e) (w 0x6c1578011007a 0x72005c503000b 0x2a006c3610076 0x4f4004401180d6)) (q (w 0x7603e80088037 0x332018c2b30015 0xd740044035811a 0xfe183800a806f) (w 0x1522021c5350199 0x15a40044045800a 0x12e21b800a8093 0x22023c005008d))) (q (q (w 0x374004404d8b3a 0x146097800a809f 0x2a029c3710011 0x2e40054055821a) (w 0x166149800880af 0x22019c0330015 0x98c066405b818a 0xbe017800a80bb)) (q (w 0x22005c1750015 0x1404a40098226 0x16002803880bf 0x120410b851f0099) (w 0x21c075803309fa 0x7c011841f09f6 0x1414009805e8067 0x5c017805d0206))))) (q (q (q (q (w 0x8541b6805300b2 0x1240a7814d0032 0x16c28f844109fa 0x4640ce8481090e) (w 0xf4019801b0a4e 0x13ec0d68025008a 0x5e00f80ea8027 0x7dc01a804f03b9)) (q (w 0x15c028809f0a0a 0x1542448443096e 0x46400c801101e6 0x9411381b7002e) (w 0x63200bc013081a 0xc7c18e800f052e 0xac003808f002a 0x4c01d800d0086))) (q (q (w 0xda003c361003e 0xa5412f83c1074e 0xc5c18f8327030e 0xc414f83df05b6) (w 0x13fc02c802d0096 0x12dc2618007003a 0xd4240848909a6 0xfc002800b098a)) (q (w 0xd84010801101e6 0x10340128001008a 0x5c27e81af0026 0xc08380468003) (w 0x9c06b80c302ce 0x4c01e8023023a 0xe0008017003e 0x2ec02080290401)))) (w 0xc00880f3007e 0x10fc0048443093a 0x42b684810912 0x94022801709fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2486087 : (runProg 5 (evenMask 217) (s2486087,get4 s2486087 0) p2486087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h26 h32 h48 h60 h64 h90 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u48 (R u32 Z3274 32) 48) 64)
  have u62 := (R u64 (R u48 (R u32 Z3280 32) 48) 64)
  have u56 := (R u64 (R u48 (R u32 Z3284 32) 48) 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u126 := (R (R (R Z4165 u60 60) u62 62) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have good : Claims4 f s2486087 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1508,(R u57 Z3013 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z497,(R u37 Z1910 37),Z3563,Z497⟩,⟨(R (R Z810 u96 96) u112 112),(R Z2325 u125 125),Z4134,(R (R Z810 u96 96) u112 112)⟩,⟨(R u7 Z1143 7),(R u101 Z2729 101),(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩,⟨⟨(R u20 Z161 20),(R Z1579 u63 63),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R u20 Z161 20)⟩,⟨Z602,(R u57 Z2067 57),Z3633,Z602⟩,⟨(R u20 Z880 20),(R (R Z2430 u103 103) u112 112),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u32 Z1196 32),(R u126 Z2796 126),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1735 u33 33),Z3335,(R u71 Z321 71)⟩,⟨Z695,Z2165,Z3760,Z695⟩,⟨Z935,(R Z2537 u97 97),Z935,Z935⟩,⟨(R (R u26 Z1309 26) u28 28),(R (R u120 Z2909 120) u128 128),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩⟩,⟨⟨(R u26 Z452 26),Z1828,Z3433,(R u26 Z452 26)⟩,⟨(R u71 Z745 71),Z2227,Z3841,(R u71 Z745 71)⟩,⟨Z1056,Z2617,Z1056,Z1056⟩,⟨Z1447,(R u57 Z2927 57),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u26 Z1517 26),(R u127 (R u121 Z3036 121) 127),(R u1 Z36 1)⟩,⟨(R Z519 u3 3),(R u101 Z1933 101),Z3569,(R Z519 u3 3)⟩,⟨(R u65 Z849 65),(R u126 Z2361 126),(R (R Z4159 u60 60) u124 124),(R u65 Z849 65)⟩,⟨Z1151,Z2760,Z1151,Z1151⟩⟩,⟨⟨Z261,(R u127 Z1594 127),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z261⟩,⟨(R Z621 u5 5),(R u121 Z2096 121),Z3645,(R Z621 u5 5)⟩,⟨Z897,Z2488,Z897,Z897⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z2830 u39 39) u56 56) u63 63),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u7 Z340 7),Z1755,Z3352,(R u7 Z340 7)⟩,⟨Z700,Z2169,Z3776,Z700⟩,⟨(R u20 Z976 20),Z2565,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R u26 Z1314 26) u28 28),(R u57 Z2915 57),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩⟩,⟨⟨(R u26 Z456 26),Z1852,Z3452,(R u26 Z456 26)⟩,⟨Z759,(R u48 Z2236 48),Z3866,Z759⟩,⟨Z1076,Z2644,Z1076,Z1076⟩,⟨Z1474,(R u121 Z2932 121),Z1474,Z1474⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z1546 126),(R u121 Z3040 121),(R u65 Z69 65)⟩,⟨(R Z540 u67 67),(R u101 Z1940 101),Z3577,(R Z540 u67 67)⟩,⟨Z864,(R u126 Z2374 126),Z864,Z864⟩,⟨(R u71 Z1172 71),(R u126 (R u120 Z2781 120) 126),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1600 u96 96),(R u127 (R Z3263 u125 125) 127),(R Z270 u5 5)⟩,⟨Z635,Z2138,Z3668,Z635⟩,⟨(R (R Z916 u84 84) u90 90),(R u57 Z2499 57),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u127 (R u120 Z2837 120) 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u71 Z370 71),Z1765,Z3382,(R u71 Z370 71)⟩,⟨Z704,Z2197,Z3783,Z704⟩,⟨(R (R u20 Z994 20) u28 28),Z2589,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1364 u28 28),(R u57 Z2919 57),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨Z470,Z1865,Z3477,Z470⟩,⟨(R u48 Z771 48),Z2253,(R (R Z3957 u60 60) u124 124),(R u48 Z771 48)⟩,⟨Z1104,(R u20 Z2657 20),Z1104,Z1104⟩,⟨(R Z1495 u125 125),(R (R u121 Z2945 121) u125 125),(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R u32 Z1555 32),(R u126 Z3202 126),(R u20 Z155 20)⟩,⟨(R Z572 u28 28),(R u120 Z2053 120),Z3614,(R Z572 u28 28)⟩,⟨(R u26 (R u20 Z875 20) 26),(R u48 Z2389 48),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u32 Z1184 32),(R u126 (R u120 Z2790 120) 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z290,Z1712,Z3322,Z290⟩,⟨Z675,Z2142,Z3715,Z675⟩,⟨(R u20 Z922 20),(R u121 Z2523 121),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u121 Z1276 121),(R u120 Z2886 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3390,(R u65 Z424 65)⟩,⟨(R u7 Z725 7),Z2220,Z3818,(R u7 Z725 7)⟩,⟨Z1028,Z2594,Z1028,Z1028⟩,⟨Z1390,(R u57 Z2923 57),Z1390,Z1390⟩⟩,⟨⟨Z481,(R u101 Z1892 101),Z3512,Z481⟩,⟨(R u48 (R u32 Z778 32) 48),Z2276,Z4034,(R u48 (R u32 Z778 32) 48)⟩,⟨Z1127,(R u120 Z2679 120),Z1127,Z1127⟩,⟨Z1500,(R u126 (R u121 Z2977 121) 126),Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 (R u26 Z1511 26) 32),(R u57 Z3014 57),(R u65 Z22 65)⟩,⟨Z499,(R u37 Z1911 37),Z3564,Z499⟩,⟨Z833,Z2329,(R (R Z4137 u60 60) u124 124),Z833⟩,⟨(R u7 Z1146 7),(R u101 Z2736 101),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R Z163 u3 3),Z1590,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z163 u3 3)⟩,⟨Z605,(R u57 Z2070 57),Z3635,Z605⟩,⟨(R u26 Z882 26),(R u64 (R u48 Z2451 48) 64),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u126 Z2797 126),(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1752,Z3337,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z697,Z2166,Z3762,Z697⟩,⟨(R Z943 u3 3),Z2541,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R u26 Z1310 26) u28 28),(R (R u120 Z2910 120) u128 128),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩⟩,⟨⟨Z453,Z1845,Z3434,Z453⟩,⟨(R u71 Z748 71),(R u48 Z2228 48),Z3854,(R u71 Z748 71)⟩,⟨Z1058,Z2620,Z1058,Z1058⟩,⟨Z1462,(R u57 Z2928 57),Z1462,Z1462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1534,(R u127 (R u121 Z3037 121) 127),(R u1 Z38 1)⟩,⟨Z522,(R u101 Z1936 101),Z3570,Z522⟩,⟨(R u65 Z851 65),Z2362,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z1163 71),Z2772,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z264,(R u127 Z1595 127),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z264⟩,⟨Z628,(R u121 Z2102 121),Z3651,Z628⟩,⟨Z909,(R u57 Z2490 57),Z909,Z909⟩,⟨Z1235,(R u120 Z2833 120),Z1235,Z1235⟩⟩,⟨⟨(R u71 Z363 71),Z1758,Z3353,(R u71 Z363 71)⟩,⟨Z701,Z2170,Z3778,Z701⟩,⟨(R u20 Z989 20),Z2566,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1341,(R u57 Z2916 57),Z1341,Z1341⟩⟩,⟨⟨(R u26 Z459 26),Z1854,Z3454,(R u26 Z459 26)⟩,⟨(R u32 Z764 32),Z2238,Z3868,(R u32 Z764 32)⟩,⟨Z1097,Z2645,Z1097,Z1097⟩,⟨Z1475,(R u121 Z2933 121),Z1475,Z1475⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1547 u90 90) u96 96),(R u121 Z3041 121),(R u65 Z70 65)⟩,⟨(R Z541 u67 67),Z1957,Z3589,(R Z541 u67 67)⟩,⟨(R u20 Z865 20),(R u126 Z2375 126),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨(R u71 Z1174 71),(R u120 Z2783 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z284,(R u64 (R u32 Z1610 32) 64),Z3317,Z284⟩,⟨Z638,Z2139,Z3708,Z638⟩,⟨Z917,(R u57 Z2503 57),Z917,Z917⟩,⟨(R u57 Z1248 57),(R u127 (R u120 Z2841 120) 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z386,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3384,Z386⟩,⟨(R u7 Z713 7),Z2201,Z3784,(R u7 Z713 7)⟩,⟨(R (R u20 Z996 20) u28 28),Z2590,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1365 u28 28),(R u57 Z2920 57),(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨Z473,Z1866,Z3503,Z473⟩,⟨(R u48 (R u32 Z774 32) 48),Z2258,Z3961,(R u48 (R u32 Z774 32) 48)⟩,⟨Z1107,(R u20 Z2663 20),Z1107,Z1107⟩,⟨(R Z1496 u125 125),(R u57 Z2954 57),(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩⟩,⟨⟨⟨Z156,(R u32 Z1556 32),(R u126 Z3204 126),Z156⟩,⟨Z593,(R u120 Z2056 120),Z3615,Z593⟩,⟨(R u20 Z877 20),Z2395,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R u126 (R u120 Z2793 120) 126),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨Z291,Z1726,Z3327,Z291⟩,⟨Z678,Z2143,Z3716,Z678⟩,⟨(R u20 Z924 20),(R u121 Z2525 121),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u121 Z1277 121),(R u120 Z2888 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z436,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3424,Z436⟩,⟨Z728,Z2222,Z3823,Z728⟩,⟨Z1051,Z2604,Z1051,Z1051⟩,⟨Z1392,(R u57 Z2924 57),Z1392,Z1392⟩⟩,⟨⟨Z484,(R u101 Z1901 101),Z3530,Z484⟩,⟨Z785,(R u101 Z2304 101),(R (R Z4047 u60 60) u124 124),Z785⟩,⟨Z1128,(R u120 Z2685 120),Z1128,Z1128⟩,⟨(R u32 (R u26 Z1501 26) 32),(R u126 (R u121 Z2978 121) 126),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 (R u26 Z1512 26) 32),(R u57 Z3015 57),(R u65 Z31 65)⟩,⟨Z500,(R u37 Z1912 37),Z3566,Z500⟩,⟨(R u65 Z840 65),(R u48 Z2330 48),(R (R Z4144 u60 60) u124 124),(R u65 Z840 65)⟩,⟨(R u7 Z1148 7),(R Z2748 u125 125),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z185,Z1591,(R u126 (R Z3209 u125 125) 126),Z185⟩,⟨Z609,(R u57 Z2074 57),Z3641,Z609⟩,⟨Z883,(R u64 (R u48 Z2454 48) 64),Z883,Z883⟩,⟨(R u120 Z1212 120),(R u126 Z2799 126),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z334,Z1753,Z3339,Z334⟩,⟨Z698,Z2167,Z3763,Z698⟩,⟨(R (R Z964 u67 67) u84 84),Z2563,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R u26 Z1311 26) u28 28),(R (R u120 Z2911 120) u128 128),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩⟩,⟨⟨(R u26 Z454 26),Z1849,Z3437,(R u26 Z454 26)⟩,⟨(R u71 Z749 71),(R u48 Z2230 48),Z3855,(R u71 Z749 71)⟩,⟨Z1064,Z2641,Z1064,Z1064⟩,⟨Z1469,(R u57 Z2929 57),Z1469,Z1469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z1535 126),(R u127 (R u121 Z3038 121) 127),(R u1 Z39 1)⟩,⟨Z529,(R u101 Z1937 101),Z3572,Z529⟩,⟨(R u65 Z854 65),(R u126 Z2365 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z1167 71),(R (R Z2777 u56 56) u62 62),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z267,(R u127 Z1597 127),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z267⟩,⟨Z629,(R u121 Z2106 121),Z3663,Z629⟩,⟨(R (R Z912 u84 84) u90 90),(R u57 Z2493 57),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u127 (R u120 Z2834 120) 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1760 u97 97),Z3373,(R u71 Z367 71)⟩,⟨Z702,Z2191,Z3780,Z702⟩,⟨(R (R u20 Z991 20) u28 28),Z2567,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1358,(R u57 Z2917 57),Z1358,Z1358⟩⟩,⟨⟨(R u26 Z460 26),Z1856,Z3456,(R u26 Z460 26)⟩,⟨(R u48 (R u32 Z768 32) 48),(R u48 Z2241 48),Z3875,(R u48 (R u32 Z768 32) 48)⟩,⟨Z1098,Z2647,Z1098,Z1098⟩,⟨Z1476,(R u121 Z2934 121),Z1476,Z1476⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1553,(R u57 Z3123 57),(R u65 Z71 65)⟩,⟨Z546,Z2011,Z3610,Z546⟩,⟨(R u26 (R u20 Z866 20) 26),(R Z2377 u112 112),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1182,(R u126 Z2784 126),Z1182,Z1182⟩⟩,⟨⟨Z286,(R u64 (R u32 Z1615 32) 64),Z3319,Z286⟩,⟨(R Z646 u69 69),Z2140,Z3710,(R Z646 u69 69)⟩,⟨(R u20 Z919 20),(R u121 Z2516 121),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u57 Z1253 57),(R u127 Z2843 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3385,(R u1 Z398 1)⟩,⟨(R u7 Z719 7),Z2217,Z3789,(R u7 Z719 7)⟩,⟨Z1023,Z2592,Z1023,Z1023⟩,⟨Z1368,(R u57 Z2921 57),Z1368,Z1368⟩⟩,⟨⟨Z477,Z1870,Z3508,Z477⟩,⟨(R u32 Z775 32),Z2264,(R (R Z3977 u60 60) u124 124),(R u32 Z775 32)⟩,⟨Z1123,(R u120 Z2674 120),Z1123,Z1123⟩,⟨(R Z1498 u125 125),(R u57 (R u26 Z2955 26) 57),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R u32 Z1558 32),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R u20 Z158 20)⟩,⟨Z594,(R (R Z2059 u103 103) u112 112),Z3616,Z594⟩,⟨(R u26 (R u20 Z878 20) 26),(R u127 Z2420 127),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R u126 (R u120 Z2794 120) 126),(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1732,Z3328,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z686,Z2148,Z3756,Z686⟩,⟨(R u20 Z926 20),(R u121 Z2529 121),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u121 Z1279 121),(R (R u120 Z2906 120) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨Z440,Z1818,Z3427,Z440⟩,⟨(R u71 Z739 71),Z2223,Z3830,(R u71 Z739 71)⟩,⟨Z1053,Z2615,Z1053,Z1053⟩,⟨Z1393,(R u57 Z2925 57),Z1393,Z1393⟩⟩,⟨⟨Z493,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3531,Z493⟩,⟨Z795,(R u101 Z2307 101),(R (R Z4062 u60 60) u124 124),Z795⟩,⟨(R u7 Z1137 7),(R (R Z2697 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u26 Z1505 26),(R u121 Z2980 121),(R u26 Z1505 26),(R u26 Z1505 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u32 Z1514 32),(R (R Z3024 u60 60) u63 63),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z503,(R u37 Z1915 37),Z3568,Z503⟩,⟨(R u65 Z843 65),(R u48 Z2342 48),(R (R Z4155 u60 60) u124 124),(R u65 Z843 65)⟩,⟨(R u7 Z1149 7),Z2753,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z247,(R u127 Z1592 127),(R u127 Z3257 127),Z247⟩,⟨Z611,(R u121 Z2093 121),Z3642,Z611⟩,⟨(R u26 Z884 26),(R u48 Z2457 48),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u120 Z1224 120),Z2806,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z335 7),Z1754,Z3351,(R u7 Z335 7)⟩,⟨Z699,Z2168,Z3775,Z699⟩,⟨(R (R Z966 u67 67) u84 84),Z2564,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R u26 Z1312 26) u28 28),(R u57 Z2914 57),(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩⟩,⟨⟨Z455,Z1850,Z3446,Z455⟩,⟨(R u71 Z751 71),(R u48 Z2234 48),Z3861,(R u71 Z751 71)⟩,⟨(R Z1070 u69 69),Z2642,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1470,(R u121 Z2930 121),Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z1536 126),(R u121 Z3039 121),(R u1 Z45 1)⟩,⟨Z535,(R u101 Z1939 101),Z3574,Z535⟩,⟨Z859,(R u126 Z2372 126),Z859,Z859⟩,⟨(R u71 Z1169 71),(R u120 Z2780 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R Z269 u5 5),(R u127 Z1598 127),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z269 u5 5)⟩,⟨Z631,Z2117,Z3665,Z631⟩,⟨(R (R Z914 u84 84) u90 90),(R u57 Z2497 57),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u120 Z2836 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1761 u97 97),Z3378,(R u71 Z369 71)⟩,⟨Z703,Z2193,Z3782,Z703⟩,⟨(R (R u20 Z992 20) u28 28),Z2588,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1363 u28 28),(R u57 Z2918 57),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨Z467,Z1861,Z3463,Z467⟩,⟨(R u32 Z770 32),Z2251,Z3881,(R u32 Z770 32)⟩,⟨Z1102,(R u20 Z2651 20),Z1102,Z1102⟩,⟨Z1485,(R u121 Z2938 121),Z1485,Z1485⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z1554 32),(R u57 Z3124 57),Z141⟩,⟨(R Z569 u28 28),(R u120 Z2049 120),Z3613,(R Z569 u28 28)⟩,⟨(R u26 Z873 26),Z2382,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u20 Z1183 20),(R u126 Z2788 126),(R u20 Z1183 20),(R u20 Z1183 20)⟩⟩,⟨⟨Z287,(R u32 (R Z1627 u28 28) 32),Z3321,Z287⟩,⟨Z652,Z2141,Z3713,Z652⟩,⟨(R u20 Z921 20),(R u121 Z2519 121),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u121 Z1274 121),(R u127 Z2847 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z415 65),Z1799,Z3386,(R u65 Z415 65)⟩,⟨(R u7 Z722 7),Z2219,Z3816,(R u7 Z722 7)⟩,⟨Z1025,Z2593,Z1025,Z1025⟩,⟨Z1388,(R u57 Z2922 57),Z1388,Z1388⟩⟩,⟨⟨Z479,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3509,Z479⟩,⟨(R u48 (R u32 Z777 32) 48),(R (R Z2275 u112 112) u124 124),(R (R Z4014 u60 60) u124 124),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1126,Z2676,Z1126,Z1126⟩,⟨(R Z1499 u125 125),(R u57 (R u26 Z2956 26) 57),(R Z1499 u125 125),(R Z1499 u125 125)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1559 32),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z159⟩,⟨Z599,Z2064,Z3632,Z599⟩,⟨(R u26 (R u20 Z879 20) 26),(R u127 Z2427 127),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u20 Z1194 20),(R u120 Z2795 120),(R u20 Z1194 20),(R u20 Z1194 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1734 u33 33),Z3333,(R u71 Z320 71)⟩,⟨Z694,Z2164,Z3759,Z694⟩,⟨Z932,(R u121 Z2532 121),Z932,Z932⟩,⟨(R u121 Z1280 121),(R (R u120 Z2907 120) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u26 Z450 26),Z1819,Z3432,(R u26 Z450 26)⟩,⟨(R u71 Z742 71),(R u48 Z2224 48),Z3833,(R u71 Z742 71)⟩,⟨Z1054,Z2616,Z1054,Z1054⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R u57 Z2926 57),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩⟩,⟨⟨Z496,Z1905,Z3536,Z496⟩,⟨(R (R Z807 u96 96) u112 112),(R u101 Z2317 101),(R (R Z4111 u60 60) u124 124),(R (R Z807 u96 96) u112 112)⟩,⟨(R u7 Z1139 7),(R u37 Z2710 37),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u26 Z1506 26),Z2999,(R u26 Z1506 26),(R u26 Z1506 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2486087 ok2486087)
