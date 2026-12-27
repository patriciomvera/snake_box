import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2451551 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 68723570745373) (lf 7449960491) (lf 1736788)) (node (lf 2080579607) (lf 125908377247941) (lf 7852564565) (lf 2080579607)) (node (lf 123705863954589) (lf 14765695172) (lf 3522835) (lf 123705863954589)) (node (lf 90673421184014633310388236) (lf 8265136760400524181660) (lf 3408215) (lf 90673421184014633310388236))) (node (node (lf 110511187435657) (lf 1564735) (lf 68726792233005) (lf 110511187435657)) (node (lf 32437673631771) (lf 181426532859980) (lf 114852675792886373586534460) (lf 32437673631771)) (node (lf 3422855203) (lf 53332287332377) (lf 3375401) (lf 3422855203)) (node (lf 3288719405) (lf 106390194929469984315408416) (lf 3375461) (lf 3288719405))) (node (node (lf 1302673) (lf 35738356260921) (lf 9298226494919463764140) (lf 1302673)) (node (lf 85837127663781805736280076) (lf 13758931085) (lf 8657969249) (lf 85837127663781805736280076)) (node (lf 125905692565637) (lf 1810525) (lf 3326269) (lf 125905692565637)) (node (lf 3959840787) (lf 107598678076773038304280612) (lf 3482023) (lf 3959840787))) (node (node (lf 7674638256168252833928) (lf 9445602264933595545776) (lf 9445818464107209818288) (lf 7674638256168252833928)) (node (lf 14966841503) (lf 5704933395) (lf 3293443) (lf 14966841503)) (node (lf 10920940896786848186376) (lf 123709890978005) (lf 3539273) (lf 10920940896786848186376)) (node (lf 94905178124558541550665754) (lf 1612349146718060582) (lf 3359103) (lf 94905178124558541550665754)))) (node (node (node (lf 1409392645) (lf 12685107357) (lf 1941613) (lf 1966192)) (node (lf 10671562903) (lf 598087) (lf 8389615675) (lf 10671562903)) (node (lf 88521223381137) (lf 6375923735) (lf 3375385) (lf 88521223381137)) (node (lf 8707709976289488486564) (lf 6510338139) (lf 3539287) (lf 8707709976289488486564))) (node (node (lf 1155085) (lf 4362592287) (lf 132507057873069) (lf 1155085)) (node (lf 102815008792731) (lf 15705260236) (lf 139104060407996) (lf 102815008792731)) (node (lf 87650737709102135901454371) (lf 123709622493337) (lf 3506473) (lf 87650737709102135901454371)) (node (lf 7583703085) (lf 123709622460577) (lf 3506533) (lf 7583703085))) (node (node (lf 1187857) (lf 35738356228129) (lf 7584210991) (lf 1187857)) (node (lf 990895282853224588) (lf 44535388905489) (lf 70926084087873) (lf 990895282853224588)) (node (lf 385063) (lf 68725718605909) (lf 3440961) (lf 385063)) (node (lf 1507492) (lf 107598678076773038304034852) (lf 3424627) (lf 1507492))) (node (node (lf 82814444134824463330082835) (lf 1613893) (lf 958563) (lf 82814444134824463330082835)) (node (lf 53328528793629) (lf 46734814781461) (lf 3482023) (lf 53328528793629)) (node (lf 32438613270563) (lf 121510733455517) (lf 3260747) (lf 32438613270563)) (node (lf 104466222637210) (lf 7047258185) (lf 3473791) (lf 104466222637210)))) (node (node (node (lf 13221601413) (lf 139100906021021) (lf 68726792478765) (lf 13221601413)) (node (lf 84628054252196339615170568) (lf 99135754527527676485877828) (lf 8255135803) (lf 84628054252196339615170568)) (node (lf 106113677861009) (lf 1540282755513368598) (lf 3522841) (lf 106113677861009)) (node (lf 7449600047) (lf 778271) (lf 3318163) (lf 7449600047))) (node (node (lf 42334217805837) (lf 106115691405487) (lf 132507057823949) (lf 42334217805837)) (node (lf 120409073868947) (lf 7315529805) (lf 1720445434587889726) (lf 120409073868947)) (node (lf 6778298403) (lf 123159866572952) (lf 3440941) (lf 6778298403)) (node (lf 62126769446929) (lf 9445746397716005126304) (lf 3457383) (lf 62126769446929))) (node (node (lf 5435957257) (lf 96716463925156082222497824) (lf 132507192090799) (lf 5435957257)) (node (lf 4228112407) (lf 62127843385361) (lf 141303419248833) (lf 4228112407)) (node (lf 7046832167) (lf 68725987057749) (lf 3547567) (lf 7046832167)) (node (lf 1515577) (lf 129757943210180) (lf 3219847) (lf 1515577))) (node (node (lf 46731190509587) (lf 46734143692805) (lf 1007699) (lf 46731190509587)) (node (lf 35736342732825) (lf 102762089264516544363790356) (lf 3195149) (lf 35736342732825)) (node (lf 129205167038635) (lf 123709890928797) (lf 3211601) (lf 129205167038635)) (node (lf 35738222026781) (lf 860233) (lf 1245208) (lf 35738222026781)))) (node (node (node (lf 4899020805) (lf 12684992669) (lf 68727060930605) (lf 4899020805)) (node (lf 972878685320454294) (lf 1044953874766045380) (lf 114852675792889672658419772) (lf 972878685320454294)) (node (lf 8265006124671624741008) (lf 5973385241) (lf 3391773) (lf 8265006124671624741008)) (node (lf 16040468655) (lf 106390194929471084095537232) (lf 3473761) (lf 16040468655))) (node (node (lf 95118293049477) (lf 12819325103) (lf 132507057627309) (lf 95118293049477)) (node (lf 51129237069845) (lf 5167947789) (lf 2105473) (lf 51129237069845)) (node (lf 125905692565667) (lf 14967087323) (lf 3195187) (lf 125905692565667)) (node (lf 132503030833297) (lf 7181475939) (lf 3285391) (lf 132503030833297))) (node (node (lf 10805715085) (lf 96718788228421268019740704) (lf 111225898279995991730552880) (lf 10805715085)) (node (lf 12819112095) (lf 132506252353737) (lf 3195139) (lf 12819112095)) (node (lf 10920940896786848202788) (lf 68725718556749) (lf 3408201) (lf 10920940896786848202788)) (node (lf 12953526425) (lf 1062977070777794724) (lf 3441021) (lf 12953526425))) (node (node (lf 46731190509573) (lf 55531042021381) (lf 679987) (lf 46731190509573)) (node (lf 35736342700049) (lf 102762974726248130400518164) (lf 3244303) (lf 35736342700049)) (node (lf 1417261) (lf 139103053717709) (lf 3424597) (lf 1417261)) (node (lf 68723570860061) (lf 132506789388489) (lf 1523770) (lf 68723570860061))))) (node (node (node (node (lf 1204357) (lf 11658900734477227884572) (lf 109412288176133265261609002) (lf 1835104)) (node (lf 1252017190694215698) (lf 117111747289221) (lf 1024123) (lf 1252017190694215698)) (node (lf 106113677910169) (lf 120960776315076) (lf 3211543) (lf 106113677910169)) (node (lf 90673421238059478307651596) (lf 9298154428528259072156) (lf 3424599) (lf 90673421238059478307651596))) (node (node (lf 83572548509828) (lf 35738356244511) (lf 110016382146554406048989228) (lf 83572548509828)) (node (lf 32437539397651) (lf 1794253) (lf 140754468831452) (lf 32437539397651)) (node (lf 2886000675) (lf 48933972287513) (lf 3408169) (lf 2886000675)) (node (lf 4362477615) (lf 141302345474265) (lf 3391845) (lf 4362477615))) (node (node (lf 1433745) (lf 35738356260913) (lf 1957999) (lf 1433745)) (node (lf 85837127663781805736230924) (lf 15906611405) (lf 8657969217) (lf 85837127663781805736230924)) (node (lf 15369281669) (lf 53332555817045) (lf 3350935) (lf 15369281669)) (node (lf 1378133375235407890) (lf 107598382910851810972958756) (lf 3539313) (lf 1378133375235407890))) (node (node (lf 1204243) (lf 9445602264933595545760) (lf 9445818464106941382832) (lf 1204243)) (node (lf 8191210140627843104918) (lf 745555) (lf 3326211) (lf 8191210140627843104918)) (node (lf 1400875) (lf 139103322218715) (lf 3162443) (lf 1400875)) (node (lf 94905178124558541550600218) (lf 1612349146315407398) (lf 3383707) (lf 94905178124558541550600218)))) (node (node (node (lf 4630618117) (lf 16980091067) (lf 68727060930667) (lf 138554572243056)) (node (lf 10671546515) (lf 1646665) (lf 1007723) (lf 10671546515)) (node (lf 123705863938201) (lf 1540282755513466950) (lf 3408153) (lf 123705863938201)) (node (lf 7449485359) (lf 794719) (lf 3359067) (lf 7449485359))) (node (node (lf 24740957921293) (lf 4228341807) (lf 139104127639781) (lf 24740957921293)) (node (lf 102814874558611) (lf 1679437) (lf 1153060608667254972) (lf 102814874558611)) (node (lf 11208532131) (lf 119311307448473) (lf 3522857) (lf 11208532131)) (node (lf 62126769446957) (lf 9445746397716005191888) (lf 3539301) (lf 62126769446957))) (node (node (lf 5435957261) (lf 70922862583865) (lf 909419) (lf 5435957261)) (node (lf 6375612447) (lf 62128917192781) (lf 141304224686305) (lf 6375612447)) (node (lf 11678310562) (lf 51133398294557) (lf 3473729) (lf 11678310562)) (node (lf 1540260) (lf 130307766132901) (lf 3252619) (lf 1540260))) (node (node (lf 10335994003) (lf 46734412161093) (lf 958547) (lf 10335994003)) (node (lf 35736342749209) (lf 51133264076869) (lf 3514795) (lf 35736342749209)) (node (lf 58827831877675) (lf 139103053766813) (lf 3293515) (lf 58827831877675)) (node (lf 103366643761306) (lf 860261) (lf 3506559) (lf 103366643761306)))) (node (node (node (lf 13221798021) (lf 12953559213) (lf 68727060930661) (lf 13221798021)) (node (lf 84628054252200188107210760) (lf 99135754527523827993837576) (lf 2072701) (lf 84628054252200188107210760)) (node (lf 123705863905425) (lf 1777753) (lf 3195163) (lf 123705863905425)) (node (lf 91277957943850287122169894) (lf 15034212510) (lf 3375457) (lf 91277957943850287122169894))) (node (node (lf 9887797112474236461060) (lf 106115691405471) (lf 132507057823917) (lf 9887797112474236461060)) (node (lf 981886983952629915) (lf 5436448781) (lf 1720445434587758654) (lf 981886983952629915)) (node (lf 6778363941) (lf 1794139) (lf 3457325) (lf 6778363941)) (node (lf 132503030849709) (lf 9445746397715736690848) (lf 3506535) (lf 132503030849709))) (node (node (lf 5436088337) (lf 96718788228421268288241712) (lf 16040935598) (lf 5436088337)) (node (lf 6375596055) (lf 62128917192721) (lf 141304157438144) (lf 6375596055)) (node (lf 3825524745) (lf 53332555767837) (lf 3178821) (lf 3825524745)) (node (lf 4362543129) (lf 129757943210148) (lf 3375485) (lf 4362543129))) (node (node (lf 15944596496389) (lf 55530236715013) (lf 1007667) (lf 15944596496389)) (node (lf 53328528777241) (lf 102762974726248130400632852) (lf 3326221) (lf 53328528777241)) (node (lf 129205167055019) (lf 139103322218701) (lf 3342673) (lf 129205167055019)) (node (lf 68723839311931) (lf 7584161893) (lf 138548666662936) (lf 68723839311931)))) (node (node (node (lf 1677860873) (lf 16980091053) (lf 68726792429645) (lf 1677860873)) (node (lf 972878684850667656) (lf 972891882211803272) (lf 114852675792889672658288700) (lf 972878684850667656)) (node (lf 1335331) (lf 6510288969) (lf 3522845) (lf 1335331)) (node (lf 12819226795) (lf 106390194929471084095537184) (lf 3490145) (lf 12819226795))) (node (node (lf 112711552966797) (lf 12819325087) (lf 139104127590605) (lf 112711552966797)) (node (lf 51129237020685) (lf 7315628109) (lf 8658067569) (lf 51129237020685)) (node (lf 15369281699) (lf 14832853147) (lf 3359035) (lf 15369281699)) (node (lf 132504104607889) (lf 6778806307) (lf 3375473) (lf 132504104607889))) (node (node (lf 10805715081) (lf 96718788228420168508112928) (lf 111225898279994892218925104) (lf 10805715081)) (node (lf 12819095707) (lf 132506252353681) (lf 3227907) (lf 12819095707)) (node (lf 10920940892388130586632) (lf 68725718556701) (lf 3424585) (lf 10920940892388130586632)) (node (lf 12953526425) (lf 1612349146718289990) (lf 3473789) (lf 12953526425))) (node (node (lf 1237015) (lf 11953868503918762827780) (lf 13651140117477859147826) (lf 1237015)) (node (lf 53330676293657) (lf 120960776315076) (lf 3260687) (lf 53330676293657)) (node (lf 59926403964965) (lf 121510330736797) (lf 3473749) (lf 59926403964965)) (node (lf 35738221912093) (lf 15638233288) (lf 138550948364346) (lf 35738221912093))))) (node (node (node (node (lf 1335443) (lf 12953559227) (lf 15906726059) (lf 131956697071716)) (node (lf 87421443301523) (lf 125908377182341) (lf 8389615723) (lf 87421443301523)) (node (lf 123705863954585) (lf 6376071239) (lf 3227927) (lf 123705863954585)) (node (lf 90673421238059478307602444) (lf 1826911) (lf 3473751) (lf 90673421238059478307602444))) (node (node (lf 109960827576452) (lf 4362592315) (lf 132507057873125) (lf 109960827576452)) (node (lf 50031738724379) (lf 1925325) (lf 140754468831420) (lf 50031738724379)) (node (lf 3422871587) (lf 53332287234073) (lf 3424553) (lf 3422871587)) (node (lf 4362477613) (lf 123709890961569) (lf 3424613) (lf 4362477613))) (node (node (lf 1433759) (lf 35738356260897) (lf 7584211051) (lf 1433759)) (node (lf 990895282853224602) (lf 1712209) (lf 8657838145) (lf 990895282853224602)) (node (lf 1368103) (lf 68725987057755) (lf 3375425) (lf 1368103)) (node (lf 12617973924) (lf 107598678058756990325784612) (lf 3359091) (lf 12617973924))) (node (node (lf 1543675923) (lf 9445602264933327044768) (lf 9445818463007429755056) (lf 1543675923)) (node (lf 1318945) (lf 679955) (lf 3350935) (lf 1318945)) (node (lf 25841543503907) (lf 123709890977949) (lf 3195211) (lf 25841543503907)) (node (lf 94905178124557991190806554) (lf 1908841) (lf 3408255) (lf 94905178124557991190806554)))) (node (node (node (lf 2483200005) (lf 103916399599773) (lf 68726792478821) (lf 2064508)) (node (lf 1253401) (lf 44535120453701) (lf 1007707) (lf 1253401)) (node (lf 123705863938193) (lf 1540282755513466902) (lf 3424537) (lf 123705863938193)) (node (lf 7449468971) (lf 6510338079) (lf 3391835) (lf 7449468971))) (node (node (lf 42333143965709) (lf 4228341791) (lf 139104127639725) (lf 42333143965709)) (node (lf 120407060603027) (lf 5436448837) (lf 7449862207) (lf 120407060603027)) (node (lf 1351717) (lf 123709622395033) (lf 3309867) (lf 1351717)) (node (lf 4362477585) (lf 8302034753247350751392) (lf 3359079) (lf 4362477585))) (node (node (lf 2214731785) (lf 70922862567481) (lf 7449960495) (lf 2214731785)) (node (lf 4228112411) (lf 62128917192777) (lf 141304224686273) (lf 4228112411)) (node (lf 3825524773) (lf 68725718605853) (lf 3506497) (lf 3825524773)) (node (lf 12819308695) (lf 128108474179749) (lf 3449251) (lf 12819308695))) (node (node (lf 15944596496403) (lf 55530505183301) (lf 958515) (lf 15944596496403)) (node (lf 53330676293663) (lf 51132995510293) (lf 3547567) (lf 53330676293663)) (node (lf 10994736874783114616866) (lf 123709890928845) (lf 3342667) (lf 10994736874783114616866)) (node (lf 1548349) (lf 7584161865) (lf 3539327) (lf 1548349)))) (node (node (node (lf 1122313) (lf 12953559197) (lf 62129722662957) (lf 1122313)) (node (lf 84628054252200188107194376) (lf 99135754527527676485877768) (lf 68726792364093) (lf 84628054252200188107194376)) (node (lf 123708011454617) (lf 6510288981) (lf 3244315) (lf 123708011454617)) (node (lf 11879702699) (lf 14967062686) (lf 3408225) (lf 11879702699))) (node (node (lf 9887797121270329483268) (lf 12953575599) (lf 139104396091597) (lf 9887797121270329483268)) (node (lf 1286173) (lf 6241755205) (lf 1720445433782452286) (lf 1286173)) (node (lf 6778298373) (lf 6376104027) (lf 3522861) (lf 6778298373)) (node (lf 132504104607919) (lf 9445746396616225063072) (lf 3391851) (lf 132504104607919))) (node (node (lf 5436219409) (lf 96718788228421268288241696) (lf 1974385) (lf 5436219409)) (node (lf 10805829787) (lf 12396716465226405969936) (lf 141303352131776) (lf 10805829787)) (node (lf 3825606693) (lf 68725987057741) (lf 3227973) (lf 3825606693)) (node (lf 1581241) (lf 127558718357668) (lf 3391869) (lf 1581241))) (node (node (lf 46731190542357) (lf 55531042086981) (lf 811091) (lf 46731190542357)) (node (lf 35736342732817) (lf 102762974708232082422267924) (lf 3162383) (lf 35736342732817)) (node (lf 129205167022243) (lf 123709890863261) (lf 3375445) (lf 129205167022243)) (node (lf 33539064438813) (lf 7047258185) (lf 1277980) (lf 33539064438813)))) (node (node (node (lf 4899086345) (lf 16980091037) (lf 68726792429613) (lf 4899086345)) (node (lf 972878685320454280) (lf 1044953874296242312) (lf 114852675792889672121417788) (lf 972878685320454280)) (node (lf 2617548835) (lf 6510288921) (lf 3178785) (lf 2617548835)) (node (lf 16040452263) (lf 106390194929471084095471648) (lf 3514795) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 864796144299262110) (lf 139104127590573) (lf 918828892453707908)) (node (lf 85837127537679366701088780) (lf 14832771277) (lf 8658067553) (lf 85837127537679366701088780)) (node (lf 11611185285) (lf 14967070875) (lf 3391803) (lf 11611185285)) (node (lf 864788446912544912) (lf 811043) (lf 3408241) (lf 864788446912544912))) (node (node (lf 11879456905) (lf 106115691421873) (lf 9445818464107210014928) (lf 11879456905)) (node (lf 12819095703) (lf 696403) (lf 3252619) (lf 12819095703)) (node (lf 10920940896786177097736) (lf 68725718491165) (lf 3457353) (lf 10920940896786177097736)) (node (lf 1531963) (lf 1612349146718289958) (lf 3506557) (lf 1531963))) (node (node (lf 17044108140563) (lf 11953940561512800755716) (lf 8389566565) (lf 17044108140563)) (node (lf 53330676293649) (lf 14765719765) (lf 3326223) (lf 53330676293649)) (node (lf 90671650296583557193433100) (lf 139103053717661) (lf 3490133) (lf 90671650296583557193433100)) (node (lf 68723839311917) (lf 1925227) (lf 1572928) (lf 68723839311917))))) (node (node (node (node (lf 10872832132) (lf 12685107373) (lf 130857723322538) (lf 1867876)) (node (lf 10268893331) (lf 1026932878649892996) (lf 8389615707) (lf 10268893331)) (node (lf 123708011454623) (lf 6376022039) (lf 3277079) (lf 123708011454623)) (node (lf 130303739125925) (lf 6510338139) (lf 3490135) (lf 130303739125925))) (node (node (lf 109961364447364) (lf 4362592303) (lf 139104396091627) (lf 109961364447364)) (node (lf 10404368998033204142098) (lf 1925339) (lf 140754468700348) (lf 10404368998033204142098)) (node (lf 3422904355) (lf 123709622493385) (lf 3457321) (lf 3422904355)) (node (lf 3288702993) (lf 123709890896033) (lf 3457381) (lf 3288702993))) (node (node (lf 11678236816) (lf 35738356228145) (lf 925807) (lf 11678236816)) (node (lf 990895282651873420) (lf 53331750395977) (lf 70926889394241) (lf 990895282651873420)) (node (lf 319523) (lf 53332555816989) (lf 3408193) (lf 319523)) (node (lf 1540280) (lf 107598678076771388835266596) (lf 3391859) (lf 1540280))) (node (node (lf 1812111379) (lf 9445602263833815416992) (lf 1007733) (lf 1812111379)) (node (lf 35736342749213) (lf 1744981) (lf 3449251) (lf 35736342749213)) (node (lf 32438747504683) (lf 139103053766869) (lf 3244363) (lf 32438747504683)) (node (lf 104466222637226) (lf 7584161893) (lf 3441023) (lf 104466222637226)))) (node (node (node (lf 11074084997) (lf 139100906021037) (lf 59930565189677) (lf 11074084997)) (node (lf 84628054252200188107210772) (lf 44535120437257) (lf 1007675) (lf 84628054252200188107210772)) (node (lf 123708011454621) (lf 1540279456575832086) (lf 3473689) (lf 123708011454621)) (node (lf 7449468967) (lf 778331) (lf 3277149) (lf 7449468967))) (node (node (lf 24740957888517) (lf 12953575611) (lf 139104396091621) (lf 24740957888517)) (node (lf 120409073885339) (lf 6241787981) (lf 1720445434587889758) (lf 120409073885339)) (node (lf 3020202019) (lf 119311240331416) (lf 3391789) (lf 3020202019)) (node (lf 7583834161) (lf 9445746397716005191840) (lf 3424615) (lf 7583834161))) (node (node (lf 3288473609) (lf 70922862534705) (lf 909359) (lf 3288473609)) (node (lf 6375596059) (lf 53331750363153) (lf 141304224555201) (lf 6375596059)) (node (lf 2617548809) (lf 53332555767885) (lf 3522881) (lf 2617548809)) (node (lf 104465954029718) (lf 130307497435301) (lf 3187075) (lf 104465954029718))) (node (node (lf 46730922074131) (lf 55531042054213) (lf 1007715) (lf 46730922074131)) (node (lf 18143888220177) (lf 102762974726248130400632900) (lf 3178765) (lf 18143888220177)) (node (lf 102816082665643) (lf 139103322218709) (lf 3178833) (lf 102816082665643)) (node (lf 35738222026797) (lf 925801) (lf 102264782405656) (lf 35738222026797)))) (node (node (node (lf 1677795333) (lf 16980123837) (lf 68727060930637) (lf 1677795333)) (node (lf 828750302635278472) (lf 99135754527527676485861384) (lf 114852675792889672658419804) (lf 828750302635278472)) (node (lf 123708011454609) (lf 5973385289) (lf 3326235) (lf 123708011454609)) (node (lf 11879702695) (lf 1843297) (lf 3440993) (lf 11879702695))) (node (node (lf 95118293082253) (lf 12953575583) (lf 139104396091565) (lf 95118293082253)) (node (lf 18143888236557) (lf 7315497029) (lf 1720442135247568958) (lf 18143888236557)) (node (lf 11611185315) (lf 104576584825608357357961242) (lf 3359023) (lf 11611185315)) (node (lf 132504104607917) (lf 827491) (lf 3309933) (lf 132504104607917))) (node (node (lf 82209907429036952849055752) (lf 96718788228421268288176160) (lf 111225898279995991999184944) (lf 82209907429036952849055752)) (node (lf 10805829783) (lf 12396716473473078755344) (lf 3187075) (lf 10805829783)) (node (lf 10920724719606016802824) (lf 68725987057693) (lf 3375433) (lf 10920724719606016802824)) (node (lf 1515673) (lf 129757741613220) (lf 3416479) (lf 1515673))) (node (node (lf 46730922074117) (lf 46734412128261) (lf 811059) (lf 46730922074117)) (node (lf 53330676293661) (lf 102762974726246480931749908) (lf 3211535) (lf 53330676293661)) (node (lf 1053937981860438178) (lf 139103322218653) (lf 3391829) (lf 1053937981860438178)) (node (lf 68723570860077) (lf 7584161865) (lf 1409068) (lf 68723570860077)))) (node (node (node (lf 4899151881) (lf 139100905906333) (lf 59930162339885) (lf 4899151881)) (node (lf 1269787) (lf 1044953874766045320) (lf 114852565098911132447113276) (lf 1269787)) (node (lf 2885984291) (lf 5973286937) (lf 3359011) (lf 2885984291)) (node (lf 1450033) (lf 106390194929471083827036192) (lf 3539297) (lf 1450033))) (node (node (lf 148437157003280) (lf 1581121) (lf 139104127393965) (lf 148437157003280)) (node (lf 85837127663781805736280084) (lf 14832738501) (lf 8658067521) (lf 85837127663781805736280084)) (node (lf 15369347237) (lf 122060556427418) (lf 3440955) (lf 15369347237)) (node (lf 3959840803) (lf 107598678076773038304280644) (lf 3457393) (lf 3959840803))) (node (node (lf 14026940553) (lf 106115691421857) (lf 8892402629997261095088) (lf 14026940553)) (node (lf 14966579351) (lf 6107603027) (lf 3285391) (lf 14966579351)) (node (lf 10920940896786848202760) (lf 105180088500219139439820828) (lf 3490121) (lf 10920940896786848202760)) (node (lf 94905178124558541550665770) (lf 1612345847780524070) (lf 3539325) (lf 94905178124558541550665770))) (node (node (lf 1677910035) (lf 125908377215173) (lf 8389566549) (lf 1677910035)) (node (lf 87046200935750735069642768) (lf 14497259716) (lf 3440913) (lf 87046200935750735069642768)) (node (lf 90673421238059478307651620) (lf 139103053652125) (lf 3359063) (lf 90673421238059478307651620)) (node (lf 68723839311901) (lf 7449976939) (lf 1638472) (lf 68723839311901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a17dc27f05f5 0xaa21a3c347070e 0xbe2307c36b06fe 0x11a178c2f108d6) (w 0x1292080c10d0202 0xdbc251410d842e 0x136c2e5856685f3 0x9d4308c0010542)) (q (w 0x18561b982a88c27 0xaa230bc5d70aed 0x153a1b3c36706f2 0x153e128837989da) (w 0x136a30cc5c10b4d 0x137600084db89ba 0xfc26c85d109ed 0x28c050861b8002))) (q (q (w 0x187606180bf005e 0x16b230fc5cd0a91 0x175c2ea46218bc6 0x126c312c5470c47) (w 0x175c2a3462784aa 0x18ae31282548c53 0x15f2313c0fb0c4d 0x4fc1e944eb89d6)) (q (w 0xd5c1cd457d8866 0xfc27284fc8c5b 0x13f62e2847a89cb 0x126a317c113008d) (w 0x178c2e9463186b6 0x171623d849b0b8a 0x160a319c5e30a89 0x1a31ac5e70b9a)))) (q (q (q (w 0x96a31bc13b0286 0xe2c1cd463981e2 0x16bc2e685e68c77 0x18fe0e982588c7b) (w 0xe6a320c5e30bc1 0x16ba321c35301ee 0x18cc2f045af8b9a 0x18ce32085ba8bc3)) (q (w 0x1652322c6230b79 0x17562ea86478bae 0x16742cd46498736 0x96a325c54d0b37) (w 0xdf4253464d8c4a 0x19461b882fc8c9f 0x1592329c26905fd 0xfc15084f70ba2))) (q (q (w 0x195e2f185ba8cab 0x95a32cc6410b25 0x17342d2465b8bc2 0x6141e385310b4b) (w 0x197e19586008cbb 0x15da314c6290a31 0x85c0e345778c8e 0x14be2eb852e8c8f)) (q (w 0xbd2289c5d10a25 0x139c2cb466185ba 0x168e2eb85a289cf 0x170429946638b7a) (w 0x13b428d45338bb6 0x8ce11980468a37 0x1262332c5c10bb5 0x126a299c1850a66))))) (q (q (q (q (w 0x107424c466788e2 0x175c28c46698906 0x86c09b81ca8a33 0x16b632b85ac8cd7) (w 0xed232bc6410ba5 0x12ca336c2d9065a 0x8c4119466f8716 0x8ce11c81e68463)) (q (w 0x1aa2b2c5650541 0x9fc1e846718156 0x14c629881808ce7 0x7a20b7c16f0465) (w 0x11c054c0a90476 0x17342bc416f82de 0x12ca2bcc5d90467 0x123c0ef447388e6))) (q (q (w 0xa4c02882908ceb 0x19de16e830c8523 0x136027804d04b1 0xa82027c4830931) (w 0x11a26bc4d70ac6 0xf422b1c1bb036a 0xa041544679884a 0x19ee10b84a68503)) (q (w 0x12622bfc5e30afd 0x19f626380fb0c9a 0x18ba334c47d0cd1 0x187c286462f820a) (w 0xa8426f85688cff 0x7bc12944df8b1e 0xc8c00f80948ad3 0xf1423a82f48b1f)))) (q (q (q (w 0x1a0e1db83be8d03 0xa82342c0f104a9 0x7c434245678ace 0x1a1e1a082f08d0b) (w 0x58412c861f0a49 0x1a2632583a08c3f 0x1492345c13f0395 0x13a429345258b9a)) (q (w 0x149e1db83da89d3 0x13dc01f468d8512 0x13b6276851089ef 0x1262286c5cd0a19) (w 0x169a288c47d0826 0xa241ef45a78cca 0x1264322845a8ccb 0x15e62bc82f288b7))) (q (q (w 0x1a0a347c47f093e 0x11c4179468384de 0x11fc1a882f28d23 0x1a5616782948d27) (w 0x96a34bc3270605 0x72a34cc0930cfe 0x15b4150469b840e 0x1a761ab849a8adb)) (q (w 0x139c2c1469f8912 0x15522c1c39b09cf 0x42406445558b96 0x12f42594109806e) (w 0x176424b46a18906 0xb8c1c3830a8d47 0x1a961fc83d0870f 0x11a353c2dd061d)))))) (q (q (q (q (q (w 0xa62354c237046a 0x25a15ec2bf057a 0xb7417942bf810e 0x11d417483c48d57) (w 0xe0e05a838285d3 0x13ea356c4830965 0x120c24d44fb8b72 0x13d42e7851c8b73)) (q (w 0xe64146830a8a3b 0x147628e803e851b 0x1abe1c8838f0ca9 0x79a1ecc43307b1) (w 0x1ace10686b182e2 0xeb22bcc5790935 0x14521d6c32d05b2 0x136e053800109b6))) (q (q (w 0x6ce0dc81b3008d 0x2620dcc5e309f9 0x178c29d44fd865a 0x136626c80008a2b) (w 0xf7227dc4fb007d 0xba229dc447076e 0x120434042e988d6 0xa3618d828c8d03)) (q (w 0x230ec1f50c39 0x138400044e389c6 0x138627c803e8003 0x15a01fc4f5007d) (w 0x1404034405789fe 0x4a628f812880d3 0x70a0c9c5370325 0x15ac15041c38a72)))) (q (q (q (w 0x13d62c683368543 0x100a19bc58b066d 0x171c23d44038b6a 0x11ee2e4847a89f3) (w 0x64a094c5e30251 0x178c19b41938bc6 0x13fe2e0855c866f 0x16fa280c5c10b61)) (q (w 0x16742af451f8b82 0x14e62ce85868a6f 0x13d229ec5d70a79 0x175c20144f58bae) (w 0x13e62eb84f88807 0x11ea2adc5cd0ab5 0x154429a447b8b9a 0x14ae2a8852a8a6b))) (q (q (w 0xfa034c55100d1 0x1744278403f8b9e 0x13662e884d889e3 0x70a2a8c5d10ac9) (w 0x172c28241c38ba2 0x62c880008a0b 0x13ca150c5910541 0x150c28b44f38a86)) (q (w 0x15062a185408a2f 0x5ba271c54309c5 0x2c4003416f841a 0x15761dd81b88a87) (w 0x7a22a1c54303d1 0x4cc0b0455f8156 0x15ae0b3861a8acb 0x72a2b4c1a50ad1))))) (q (q (q (q (w 0x14b40b64587825a 0x86c0e340018002 0x163617082f28b17 0x69e0d3802b0309) (w 0x16460b483bd0251 0xe415480ad000d 0x10b433580c9018a 0xfdc0b04039887e)) (q (w 0xe3432a40ad803e 0x10dc255443f8712 0xfd413786808b3b 0x16d622384b08b63) (w 0x8942dfc2530bc2 0x18d418545c1891e 0xa4a2e4c4af0b8f 0x123c2da415382a6))) (q (q (w 0x173633184568b97 0x19ba2e7c1330781 0x13822e8c48f044a 0x12d22ebc2270452) (w 0x16c22f1c5450c82 0x87425345b18646 0x198e11286848c6b 0x15a2335c21b0d15)) (q (w 0x1ade0e986b5844a 0x1ae62b6808109c9 0x74c0d781ef0b81 0x1af621584a88d77) (w 0x17e433586bb0bed 0xe4254466b8be2 0x18cc22b40398436 0x27c1c2833e8c67)))) (q (q (q (w 0xc841a980bf0736 0x7c42e046bb80ea 0x74c2fc80390bea 0xf0201cc1af0be2) (w 0x4cc2a385a3076e 0xe42fb86b7082a 0x19ac303848107e6 0xe62f885f90c02)) (q (w 0x86c335c4370951 0x151432085d08d7f 0x180c35f85f70d6e 0x17c401c86090996) (w 0x7540e340398bf2 0x17f435fc2170d6f 0x170201cc0390d83 0x6bc25381ed03a6))) (q (q (w 0x17c425382170bfa 0x23a361c0390bf2 0xc4c27184e500fa 0x5ac16c83b50ada) (w 0xc4017816902ce 0x6140bf81a70c06 0xaa409983330d76 0x10bc21384350c0e)) (q (w 0x129c0f684a30812 0x1f603a858f0bfe 0x1f21d8c3b10c05 0x1464297850d0b36) (w 0x96c2a385490a9a 0x17d40e981a501e2 0x86c10e85fd0bee 0x182425381ed042e))))))) (q (q (q (q (q (q (w 0x17c430080390d86 0x111c25740398bf2 0x1aee11b856280fb 0x172a01cc0390c19) (w 0x14041ed46c3844a 0x112425845e98bd2 0x6e2362c48f0456 0x6fc09883bb05d2)) (q (w 0xb7c19a82f285d3 0x3ac069808e8d8f 0x1b2621e84a881a7 0x88e075822304a9) (w 0x2941a586c7066d 0xad417a46cb85be 0x157413e42b585e6 0x135c2718553037e))) (q (q (w 0xab417844d78ada 0xd0c1cd4553855e 0x7c407b82548abb 0x6c07c80948d9b) (w 0x1b4609883c08d9f 0x252369c43b0551 0x128a077c01b01de 0x3ec12a46d5885e)) (q (w 0x1b660e084dc8daf 0x4760b0811d02bd 0x57e00b813502c1 0x1aee13386bb04c5) (w 0xeec36846db83aa 0xd6420b84968da3 0xd7e26f835e8dbb 0x137e0d680f904b5)))) (q (q (q (w 0x16da36fc44d0961 0x77a211c4230542 0x4d434045b78db2 0x1a062d1861704f2) (w 0x1b660d1822704a5 0x1b862b383bb09b9 0x562371c47507bd 0x13e20c5c18f0316)) (q (w 0x13e20c7c1c105c2 0x118227cc1bf0776 0xdc06446e588a2 0x1b9e1dc85ce806f) (w 0xbba33ec1a50cf9 0x189a374c5d90466 0x1a4a313c47f06a2 0xc6435546938642))) (q (q (w 0x18e60d786388d57 0x1982375c2190395 0x6a422d46618632 0x1ba424d445b8832) (w 0x1bb623f82df0692 0x74c03a80f10b1d 0xefc23a82ee8ddf 0xf6609f83d88de3)) (q (w 0x99a379c41d0b9d 0x12ba37ac1b70426 0x176c24c46f78716 0x176e379841d0c32) (w 0x115a30cc1ed038d 0x1be602786458c8a 0x186a1eac27f07a9 0x184230dc08100fe))))) (q (q (q (q (w 0x1b9a37dc2e305ca 0x1cc04a46e7881e 0x13c427b46fd802e 0x2fc06180cd006a) (w 0x13c626286d6819b 0x1a369c42b0da5 0x2b209cc1390282 0x1662056c1d3035e)) (q (w 0x1524128414189fe 0xc2c30b85808b33 0x1bda36bc2dd05e6 0x14e42f3830b08e2) (w 0x16ce1ed85b30b5e 0xf14149814f07bd 0x16142d184ff0a02 0x16b41ed45018b02))) (q (q (w 0x161607d863e8b03 0x96231fc41508ad 0xa241ed464b8c96 0xfa41db85008dff) (w 0x11740cc84528a03 0x11d41e3419988ca 0x122c2468654878f 0x15de2bb82ee8e03)) (q (w 0x1c0e01f84ef0065 0x1c162da846f07b5 0x94a166c2cd073d 0x4f4003470783fa) (w 0x1c2e1a0849a8e13 0x722346c4470d19 0xf9c29d470d827e 0xf9c22385268a77)))) (q (q (q (w 0x139e273830a8a4f 0xf82032c0650105 0x89c0a485b50c7a 0x4b4056470f888e) (w 0x17562ea849a8e23 0x1c4e12a867f0125 0x1a8238ac40d0ca9 0x192424d46a18c82)) (q (w 0x112422286548c93 0x89c1148654888b 0x139e27383988893 0x1c5e0d680fd04b5) (w 0x18ca38cc4870935 0x1362319c5b5088e 0xe6a38dc06f00ee 0x17b232cc4b30cb2))) (q (q (w 0x3ec337809309da 0x1c7e2f084f08e3b 0x1a4a390c44b0ca9 0x185c1a884c70cce) (w 0xf9c31946678c46 0x3ec263825a8c67 0x121420884988d27 0x195e32b84b08e47)) (q (w 0x25a392c6e30615 0x10d42544085810a 0xd3438c472786fe 0xee61dc86e08e33) (w 0x1216242840d0931 0x71a370c1f503c1 0xc9404a472983b6 0x109c154472b803e)))))) (q (q (q (q (q (w 0x130c2e04435886a 0x11bc23a85c88b83 0xa2418d838b0b66 0x1726241869c8b67) (w 0x1aaa34ec3570c91 0x74c39546ab86b6 0x8942fe472b81f6 0x1cb610582170bf2)) (q (w 0x712397c4c50cdd 0xf9c1e047318432 0x8bc1304733876e 0x5de0cd8176845f) (w 0x15e20cdc2150d6d 0x7f4334457988fe 0x1cde10581e88e6b 0x1d439cc35b0af1))) (q (q (w 0x1cf610481c68e77 0x1cfe23e84130df1 0x18ce24184130c65 0x1d06113844f0961) (w 0x12722d6c5ad08ad 0xc3a24ec4a108ce 0x120434144a18dc6 0x8cc2d286f08d07)) (q (w 0x1a3a371c49f0bb2 0x1a3e16e835b00ea 0x9ce13682730c21 0x19961f483b70cc9) (w 0x1bc610680ab018d 0x164c235857f0615 0x13042d947438c92 0x7aa1f6c3ed088e)))) (q (q (q (w 0xc153854302ee 0x18e2001c0b1000a 0x19fc047417783a6 0x150e2d3849e8983) (w 0x7aa31cc42d0949 0x16c012474582e2 0x26a3a3c09900b7 0xc3c149807b002a)) (q (w 0x16842d4857f0a6e 0xedc1f4826f078a 0xc5c14482dd0902 0x12240b481e48e93) (w 0x1b0e26186c283cb 0x1a0a2e8c4c50ba1 0x11f4242468387d2 0x16460df8590890b))) (q (q (w 0x137a367c1d30d9d 0x11fc36e44df83a6 0x121e24386ec8dbb 0x1a32376c47d0de5) (w 0x7e434f468d87ce 0x18ce25d863283f3 0x199a0f2c1bf03c9 0x12ec39f466788fe)) (q (w 0x124624886ca8d3f 0x176a365c4bb0df1 0x131c31345db88fa 0x1b8e23f86e28c4f) (w 0xb52174c48105d1 0xab401f856f088e 0x3441cd839900a6 0xa3433781910cee))))) (q (q (q (q (w 0x8cc17785dd0b36 0x15fc16e838b0bb2 0x174c32086f7062a 0x11fc25e84830936) (w 0x130c387405386a2 0x646057833e81a3 0xa3621c84290551 0x12042d585870789)) (q (w 0x10a61fa8564867f 0x166221cc1370e11 0x147407f45658a4a 0x13c4350854481ff) (w 0x101620281e68a3b 0xf4a2ccc0af03d1 0x4cc29943d3884a 0x1baa299c47d083a))) (q (q (w 0x111c2e64677827e 0x1636037858c8b9b 0x1a52340c0770d01 0xb0c2534695803a) (w 0xfbc30246a1894a 0x120c337460587d6 0x17362e687328de7 0x19a237bc1370d35)) (q (w 0x18960fe87070c4a 0x1a6a37cc1ad04ad 0x82c0e3470f827e 0x1cfe0eb81c68e67) (w 0x176a3a5c1d70391 0x1ec188474d83fa 0x1d4615786548e9f 0xc2a3a9c2190e7d)))) (q (q (q (w 0x106436547558512 0x87439f47578356 0x1d6e13582ee8eb3 0x18342fb866b0c11) (w 0xe6c157839e8cd7 0x17d41be860c855f 0xc8c2ff437d8c02 0x193e108864e8ebb)) (q (w 0x96a141c2830605 0xc0e0d580fb0992 0x13260a28221039d 0xdec141475f80f6) (w 0x35c02c81188507 0xf5a02cc0c5018e 0x8402340c78856 0x4661b682a881af))) (q (q (w 0x109621884250551 0x11a146c28d0bed 0x1742215c1110206 0x1b3636685e18bc2) (w 0x8f400780410049 0x1cfa3b0c73d0392 0x3c012476383da 0x10406c80970ecb)) (q (w 0x69432d85d08ecf 0x86c10585f70bf2 0x196e0f684c50e5a 0x13523b4c0ed0735) (w 0x1dae25384a9086e 0xe6c15783430aa1 0x1b2610786c88687 0x1db607380f509c1)))))))) (q (q (q (q (q (q (q (w 0x1cfa3b7c1ad0bad 0x7fc34e47718416 0xdac062477381ee 0x129c21784d48eeb) (w 0x6b407f47778952 0x14023bcc25304aa 0x1204303450184de 0x3dc32d81c68ef7)) (q (w 0x1df60eb87590bea 0x1dfe306876300a5 0xd542dc47818efa 0xc2c076865508d6) (w 0x14e412b8695070e 0x17ac1bc86230a6e 0x17440d285ed0bca 0x8642fc85f7044a))) (q (q (w 0x7b41c584c50412 0xd5c3a1862c81db 0x7b407685f501ee 0xa2439f844b089e) (w 0x120c2ff83f10b66 0x1df41c5860d0cbe 0x180c26283130f02 0xd56240850081db)) (q (w 0x10fa076c0ed0bf9 0x131425887410896 0x12cc26483de8a03 0x1884185847108ea) (w 0x1cb430644c98afe 0x132632084c88cbf 0x157234ac3b70c0d 0xfe4339455d8712)))) (q (q (q (w 0x17d407b865a8e87 0x1e0e0ff85f48f03 0x1df63be877f0c01 0x182420487430bfd) (w 0x181c03e849d0512 0x15fc32086230616 0x164c2ca846b08fa 0x120c1c5862d0c92)) (q (w 0xfe414c477f86ae 0xfac376478584fe 0x1e263038787876e 0xe7430482c50f0a) (w 0x19042d2859b00fa 0x120c2e985d90bba 0x10643a18608873b 0x1cd424e86070812))) (q (q (w 0x1dfc18d85ff073a 0x17d42fb80f706ae 0x71c39e81ed040e 0x3b41c587710c1a) (w 0xe763be84c503ae 0x1a3bec7590f01 0x4ec04c877f810e 0x181c07287818286)) (q (w 0x1e2e0d2873504ae 0x17d4303847d03f1 0x1e2c2fb8219027e 0x7240f6877d0c1a) (w 0x17941bc8623038e 0x131407685d10bda 0x75c1ce85f9044a 0xabc1a3865481db))))) (q (q (q (q (w 0x3b607685fc83f3 0x1db412a876f04b5 0x3b4301439d8db2 0x1dbe0d785c081db) (w 0x13262bf874f0991 0x183a18ac3150c85 0x84425384a5080a 0x190e043809a880b)) (q (w 0x6943a7c68b0bed 0x1dee3bd86008efb 0xf123c5c6370395 0x2bc3ba478d84f2) (w 0x1c1e0d287068eeb 0x1c1a3c7c3f10bfd 0x1254177479186f2 0x460088286892b))) (q (q (w 0x11fc0ff862b0b71 0x6b407a8258850f 0x6bc32582cc8c57 0x1e3609a878c8c97) (w 0x1c223c9c48f0bf1 0x17e42fb869b0dee 0x1352384c1f303fa 0xe2c18a4795886a)) (q (w 0xe8402580bc862b 0x2ac3a282a88f2f 0x111c2f182588e8b 0x11c42bb45e3835e) (w 0x12c22bbc6590736 0x17ea3ccc4450e02 0x1b322fdc7070d6a 0x11a41e446cd898a)))) (q (q (q (w 0xa2439243c38786 0xf12392c31b07e2 0x7ec12a479b8b46 0x8443ba40f781ee) (w 0x96402a83a08eeb 0xe343b4405581fa 0x8cc1e382ee81fb 0xf1e2ec82ef8b4a)) (q (w 0x111c31086410e09 0x846108876a8e0b 0x11123b4c59f0741 0xb2c1d0479d871a) (w 0x5c40c442cb869e 0x5c04a4171885a 0x1984157827c802f 0xa1a0c4c3210716))) (q (q (w 0x1e74259427d86b6 0x10ec25442878962 0x10ee07685f0885b 0x2c15c81a50199) (w 0x96c12a86d909be 0x185c2a480c305e2 0x74c285850d0a32 0xc8431d40cd80ea)) (q (w 0x17da330c4c501f6 0x19841a0879d8ed6 0x13140e98259034a 0xcfa3cfc43b01f6) (w 0x11bc3bb860707ea 0xe6c259834105da 0x1314190872b0716 0x122c36f47a181f6)))))) (q (q (q (q (q (w 0x15c42b78551007e 0xac417746df85aa 0x198421d42ad855a 0x122c1a185708cc3) (w 0xe2c1cf84b305aa 0x5821a1c455098a 0xd0c0d6801b07d6 0xd041a787770c0e)) (q (w 0x143429287a10cc2 0x15142a483790c82 0x3ec0e983210f3e 0x15042b6401b8876) (w 0x123c245848d0406 0x12a41fe860e8407 0x124c1018659087e 0x17dc21b84c5016a))) (q (q (w 0x181c09c80c68407 0x9d4307836b0e8a 0x15dc25485f904d2 0xaac2598467091e) (w 0x3ec19082030716 0x17dc21b84c50876 0x31c1a0876a818f 0x6940d181ad0bee)) (q (w 0x19041bc84f104b2 0x74c00d85930b3e 0x6e21d80fb098a 0x31e25386390c1d) (w 0x138c01981650301 0x15b4204807709e6 0x122c2c684a505e6 0x1e64143846708e2)))) (q (q (q (w 0x6ac07e83a105a6 0x185c29785450c82 0x166c165855d0a8e 0x131419080fb0a9a) (w 0xcc1a086348067 0x2d407d84c504b2 0x31c2fb81d30356 0x10ec00d84d50c12)) (q (w 0xce14786de8037 0x31e2fa84c50629 0xf6209cc4670d21 0x17fc13a860707f2) (w 0x4e432c801f0a02 0x254178804d04d2 0x167c2ca84ed0c2e 0x3ec19084c5018e))) (q (q (w 0x17d41a9843b00ea 0xca026c5f70036 0x3f41d080510aa6 0x166c17880950aba) (w 0x15242a686170a1a 0xc84262804d0a8e 0xd4c21d807501f6 0xce22a801b0bea)) (q (w 0xb542b781a3007d 0xe8402a8553051e 0x96404a82f101fa 0xde427686170b36) (w 0xcc2f685e50bd6 0x3ec19084c508aa 0x17d41a9843b00ea 0x6bc12c40338036))))) (q (q (q (q (w 0x15607d84c5009b 0xb2c25880510889 0x2542ae80fd0742 0x185c286859b0272) (w 0x1542a385490a9a 0x1d407d8321098a 0x6c2fa83530876 0x132028c0330c12)) (q (w 0x182402885ed06f2 0x10ec07d84c50066 0xa3c14386de8067 0x3f41d082b90056) (w 0xbc409c80950aba 0x185c286859b0186 0x15242a686410a32 0x7ec07b85450a8e))) (q (q (w 0xc842628033009b 0xd4c21d807501f6 0x10ec0e9801b0bea 0x13a43c781608037) (w 0x1d400f872b0a1e 0xd405e40338516 0xd6276851b0dfa 0x1cac01982430199)) (q (w 0x1d407d8321098a 0xb5401a87688067 0x139401f857309de 0x14642cb8796806b) (w 0xd4077850b0a1a 0x1d426a84550066 0xe042fa82ab0d42 0x1dac04f833b0c1e)))) (q (q (q (w 0x17e42fb86b10e6e 0x8a411282210642 0x131407d801b044e 0x8442fa40338876) (w 0xd041a985f90bee 0xce00d82250066 0xe6c16f84f50b29 0xd621f86550e02)) (q (w 0xab415982b10a61 0xe84177859680a3 0x1460288275083e 0x1dec30383fd006a) (w 0x1c39381430552 0x10142af80af09aa 0x1c6c0e585f50236 0x1cdc04f832100ea))) (q (q (w 0x15627b81e702c6 0x7ec12d8629017d 0x1dec0288606817b 0xd400381cb0286) (w 0x1c9c15483fd02ea 0x10142af80af09aa 0x131402a80bd0bea 0x1cdc04f80fb0642)) (q (w 0xaa201ac1e702c6 0x1354023872702e6 0x79c20280a9015e 0x17d403a80bc80a3) (w 0x69401a804900a2 0x8842fc8737013e 0x6c1138229044a 0xcc21d84c501f6))))))) (q (q (q (q (q (q (w 0x12a405787948067 0x17e42fa8737080a 0x884019834106a6 0x10ec0e9801b044a) (w 0xb4c34482588037 0x131402640338362 0xd4c03a80fb0642 0x86c2fb872d006b)) (q (w 0x10ec0e9821d0bea 0x96200dc6030036 0xdfc216404d8982 0xe2436e828680a3) (w 0x196401986410c46 0x120c1a885450a8e 0xc840d7860d0b0a 0x1832019c4c501f6))) (q (q (w 0x2be39780558906 0x1df415887150c0d 0x11fc24b80fd0742 0x157402a860d06a2) (w 0x17942f586230b36 0x7b407d8321015e 0x16140d181ad09e2 0x51c2714055898a)) (q (w 0x67c1f2815f02b2 0x118422e856d0846 0xffc20482c50562 0x125c2c683a10886) (w 0x120c1a8847f0962 0x166c2ae860d0c12 0x190430b86230a4a 0x15142a385490a9a)))) (q (q (q (w 0x131407d832100aa 0x7f431340338066 0x17c4019860d0906 0xce076801b09a6) (w 0x11fc20d82ad0d45 0x9bc1e3849680ab 0x15432a82d5081a 0xd44241855d0742)) (q (w 0x156272857308fe 0x824110855f0e11 0x2be11285f90bea 0x1a4c38b81af00a9) (w 0x177c2ee83790b36 0x1a2c30380af0b72 0x17d42fb85f90412 0x894306835108fe))) (q (q (w 0x3ec19082270452 0x1540c440af898a 0x5dc37e86ef0aaa 0x1654119839d0e2e) (w 0x199c2ec85470a16 0x183423f81ff0b92 0x89c11480af00ea 0x15626280fb0642)) (q (w 0x11fc0fe864d0b71 0x13140d2860d06a2 0xcc2f8805501f6 0x10ea00dc0ed0036) (w 0x74c2f8403383a6 0x6e019801a80ab 0x6a00bc077002d 0x10ea00dc23f05ce))))) (q (q (q (q (w 0x7b40e54033847e 0x2be00d812d00a6 0x4b4306820b0395 0x8942fc801b015e) (w 0x6e2c3801a8187 0x8742fb80350be9 0x154306801b0436 0x30c057823f01da)) (q (w 0xce301801b8066 0xd6055805900d5 0x15202cc0f909ed 0x81c2fb40af8e7e) (w 0x2be05782250bf2 0x173a061c1d10391 0x31e20e83b707d6 0x104435783370ca9))) (q (q (w 0xef40dc812702fe 0xc401585d709ba 0x27c05f80c100f2 0x18dc031808700d6) (w 0x169416e80c70c0e 0x177c2ec851b0a6a 0x17d41ad849b0ba6 0x89c11285f90412)) (q (w 0x90412382490452 0x336096848308fe 0x3be16c832d0531 0x15405780cd0185) (w 0x1732057c0550e7e 0x1204061c133082a 0x17bc39985f2819b 0x3f432f873e81fb)))) (q (q (q (w 0x2be057822503a2 0x3f620c84470d95 0x4e622383e70d3d 0xb7435783170eb5) (w 0x59624a868282c3 0x5ce16e83170ea9 0x5d62fb87530be9 0x60623f81ff0c61)) (q (w 0x17642d286830c0d 0x19920c4c47f0932 0xedc13783c5029a 0x176431085a50c0e) (w 0xafa0a6c47f0ba6 0x4dc0848007004a 0x42c3988219027a 0x1c2a084c5f50bee))) (q (q (w 0x60439a81090ec6 0x744019828b029a 0x536303848308fe 0x55412b80f50d5d) (w 0xedc1df83c104ea 0x6c607a86f882ab 0x5540d8841b0d5d 0x1dfa0aac47f03fe)) (q (w 0x1cc404c813d026e 0x5542fa81378216 0x31c2ff85f7065a 0x1ab425887410896) (w 0x176432083790b4a 0x74401985d30bbe 0x4da063c48308fe 0x17fc2fb85f5065a)))))) (q (q (q (q (q (w 0x31c0c08735026f 0x120c0e88033029a 0x31e30383eb0c0e 0x7fc1ad81b102c1) (w 0x124012413d88fe 0x72404b80ff0286 0x7f40d2810b04ae 0x1ec09e81750bea)) (q (w 0xc5c1448391061e 0x12c43a0844b05ba 0x19041bc82330d5a 0x174c2ef85d90afe) (w 0x120c0e88033072e 0xa2c0578055018e 0x1d840a581ce81ff 0x21c04b80250086))) (q (q (w 0x72431b813b0286 0x6040a6c5f50216 0xcc11f828b01fe 0x154063848303a2) (w 0x1e040e440ff815e 0xde412b80e502ab 0x7f4019832d0bbe 0x17fc38685f7034a)) (q (w 0x17d4085815482c3 0x17fc19681610302 0x74407f84830066 0x31e0578055018e) (w 0xc4c14481530cc9 0x16a431085370e92 0x9bc09983c50b42 0xb9c3bd8607076e)))) (q (q (q (w 0x7442c585f707e2 0x54e399879281ff 0x74148855b00ad 0x1db401682c904d6) (w 0x141c282855109f6 0xe44041844b0a06 0xc3c2588741071e 0xb742bf86410992)) (q (w 0x73a00ec289062e 0x10c0208145047a 0x25c00a802502b6 0x14842a2825701ca) (w 0x123c00e402d847e 0x50c0318087005a 0x7242fc812d0c6e 0x6941f8828b0e66))) (q (q (w 0x17d42c585f703f6 0x183407f802d8eb2 0x31c02a80af03a2 0x73c0a2815a8083) (w 0xa6c04480e1002a 0xf141b18269072a 0x168c12b80e50cda 0x17b42f283790a56)) (q (w 0x132c19683850966 0x654203401585b2 0xaa421a845108c2 0xecc1b983630c5e) (w 0x10d202bc4cb0756 0x18e25384a506c6 0x123c2fc80838416 0x15c00a81758996))))) (q (q (q (q (w 0x4cc061860905b2 0x1dec30383b707d6 0x1d642fa81fb065a 0x7442c585f7034a) (w 0x182416c8056802b 0x190405985b5067a 0x41412b854500d6 0x18dc043809901ca)) (q (w 0x17fc19681c90e66 0x6943ac85f503f6 0x540a9858b0bee 0x5630685ff03a2) (w 0x117401084510379 0x6642be829f08ca 0x132c21782d907f2 0x10400a4021865a))) (q (q (w 0x2bc01982e7018e 0x1ba40c0401580aa 0x35a020c47f06b6 0x18bc04c809d0112) (w 0x6ac31f4055865a 0x1a0c0bd83c48187 0xbc0188610818f 0x6fc0e081850896)) (q (w 0x19040dc8535096e 0x10242e785a10b56 0xe5419983630946 0xe1402a804505ba) (w 0x17fc19682d900ae 0x3fc1db83eb0266 0x5d417386070ef6 0x162c2fb87590bea)))) (q (q (q (w 0x18c10585f903a2 0x11841d480968063 0x10c0cb819d004a 0xcec05940978296) (w 0x73c3b3806b0daa 0x35e04381c90eb2 0x25c02180250c85 0x4ec21780d70296)) (q (w 0x10e04381c90286 0x860e486370042 0x18c10581d10062 0xcc11f86090be2) (w 0x92c126824f0972 0x5426184bf0c1a 0x168c06381de802b 0xc613783b70a7a))) (q (q (w 0x25e25f84c30c15 0x16fa00ac1d30029 0x7f43ab40c7835e 0x3361f780cc81af) (w 0x9f207fc3b70e99 0x186409c415381e2 0x5ee10381c68273 0x1b6412a80cb0ef1)) (q (w 0xd941ba87448197 0xbac1768094832b 0x53e1df8497029e 0x65605581950189) (w 0x19041bc80cb0d59 0x1d420cbc5d30bbe 0x1b6414b85b9090a 0x155c2e984df0446))))))))) (q (q (q (q (q (q (q (q (w 0x66600f84bf0a8a 0x156430b85a302c9 0x11fc16e82890526 0x4940ae416584de) (w 0x1b6427b81c30242 0x4861bc852b09be 0x17b414983090d59 0xd2c17b41258ac2)) (q (w 0x1bbc33f8662833b 0x3e42b882d68363 0x944174871b083e 0x15242d883c9052e) (w 0x149430b85a30a6e 0x10a429085230a52 0xcc1cb81a50266 0xfd400f8323002a))) (q (q (w 0x3e6112848f04de 0x6f62da863d0d19 0x4e202cc0eb00b1 0x17c40eb8607035e) (w 0x6bc34f40eb8c12 0x3ac3064139888e 0x4e609c860681d7 0x168c311814f0a75)) (q (w 0x170c2de862109da 0x115c2e682450b76 0x11fc00a81af0c66 0x104c1db84470906) (w 0x4e630281390c0e 0x11fc1ac841b092d 0x183409c8608829f 0x1dba04bc09701d6)))) (q (q (q (w 0x1c3c2fc40eb83e6 0x35c07581398bee 0x111c23f801507de 0x25e04b860d0c12) (w 0x35e0fe81f30271 0x1952075c6770bed 0x23a069c0d30d8e 0x1cfa047c0f100ea)) (q (w 0x25c2f881c38e5a 0x17dc0eb858a83a3 0x17c43b8809683bf 0x8463ac85f48407) (w 0x1bca008c2c10021 0x8343a2423d897a 0x90e0eb86428483 0x1e320b8c20f02e1))) (q (q (w 0x894366420f8902 0x18e2658062848b 0x3420cac20d0329 0x12fc31240d187de) (w 0x92606e8766848f 0x54a125c4c70ee5 0xfa40b24153897e 0x93618e871c82cb)) (q (w 0x9f2018c3e90061 0xc5c0b2424f897e 0x936262824c82cb 0x31a018c4810061) (w 0x123c0f881d10986 0x5422a82030bf2 0x1154108809683a3 0x3020e8c1d10be2))))) (q (q (q (q (w 0x12a40f58341013e 0x69c0be840902c6 0x3d401581cb025a 0x115404b402b8416) (w 0x2c430a84a8812f 0x1ac434d8439030e 0x1cdc30380cd0bee 0x130c058c20b03ce)) (q (w 0x25c1108033035e 0x14435e82a88183 0x5da028c3770b32 0x17dc2e181fb06f2) (w 0x6bc204843d08ae 0xaa435885f682c7 0xd041b98363017a 0x3c40b180750952))) (q (q (w 0x111c1f780510bea 0x7440e981af0986 0xcc0608051812e 0x25c1058737013e) (w 0x2f611285f90442 0x1cdc04f80510161 0x82c01981af0986 0xc243824051812e)) (q (w 0x96402685e30a8a 0x6bc26180f100ea 0x74418c83ef03a6 0x17d401b85f6809b) (w 0x181c3ba86d2806f 0x4042548037019a 0x11c02685f506ee 0x130c028823b0472)))) (q (q (q (w 0x82c05e8033035e 0x39401c4037812e 0xde42fa825906ee 0x1b0c2e085ed03e2) (w 0x130c17380370bf2 0x6bc04b8493011a 0x2f401981d103a6 0x17fc1f280ee806f)) (q (w 0xef40a3828907ba 0x19413484dd0d4e 0x1ce4020807100f2 0x15fc0ff82dd0be2) (w 0x14140c085d30c42 0xfe434a83da8073 0x51c1f1404187ca 0x1c403c84dd077a))) (q (q (w 0x10414c826905ee 0xc1418b85ff05b2 0x8a425680390626 0x11fc01b86090066) (w 0x174c310835b05ba 0x120c0c085d90466 0x1ce4032830c8073 0x81c39f404185ba)) (q (w 0xe41ce404d8bee 0x6042ef837903fe 0xc4c0aa40398906 0x96c303804101ca) (w 0x6943c380390a0a 0x1340eb8229073a 0xde42e9857f03fe 0x6042ec85a50bbe)))))) (q (q (q (q (q (w 0x17c40e1860d0906 0x17d201cc2250bf2 0x75c01c80418e7a 0x2bc11285f90be2) (w 0x70c25f860c8073 0x177a01cc0390be2 0x13402081810f22 0xe4241801503ae)) (q (w 0x82c03140418be2 0x182401980410c1a 0x106c1df4041806e 0x181c1db83eb04ea) (w 0x112c09e86af02c2 0x169425884b30e82 0x176432083790466 0x60407a85d30bbe))) (q (q (w 0x17c40eb8015049e 0x168c3c4404d88fe 0xeb42a3814d0212 0xe5c11f83850196) (w 0x17c42fa810b03ae 0x17ec0b9813680a3 0x17b42f583790a72 0x126c1a080510966)) (q (w 0xcc1cb8015032e 0x17c40eb80370c12 0x183402681f308fe 0x10401c85f9091e) (w 0x740e08030809b 0x75c01683f10c0e 0x15140d2848f0be2 0x7600a85690a8e)))) (q (q (q (w 0x17fc16c832d00ad 0x19042598385003a 0xcc00a85690a8a 0x123c2f880370c12) (w 0x13410881df0ec6 0x17c401c80410bf2 0xb60ca8438803b 0x195413b841f0cb9)) (q (w 0x29405b84f709b2 0x59c0b4816b0146 0x1952018c67503c2 0x107c20784eb033a) (w 0xbc107865d0b52 0x138426e807904f2 0x113c0c9402f8266 0x10a020c1670292))) (q (q (w 0x72431b808709fa 0xba021c0630416 0xc423c81bf0382 0x181c1db83eb0266) (w 0x39407380f50086 0x8742fa81ed02ea 0x17dc0d280410a2a 0x18c10585f90436)) (q (w 0x184a017c0370c12 0xfac09983c5041e 0x21c0354031876e 0xc430381c90c6e) (w 0x5ac04f80a3014a 0x5d433a81e102d2 0x17e410e85f503da 0x18c10d85f70416))))) (q (q (q (q (w 0x18c10580208087 0x16ac017854e8043 0x17dc0d281ed0b42 0xdc30480630436) (w 0xb840a38030805f 0x149423d815905be 0xedc0ba80430a7e 0x181c1f586e70266)) (q (w 0x18c10d85f70042 0xe5419980308087 0x15c02281bf0382 0xb6419680550086) (w 0xf14373826f0bfe 0x82c2fc8015005e 0x4cc1f583b7034a 0x17dc11f80210c0e))) (q (q (w 0xdc30480630436 0x8fc010877b0066 0xdc304803305ce 0x17c425f860d0972) (w 0xe400e85f103ae 0x860a181c8803b 0x9fc04387470485 0xfac07f402f8c6e)) (q (w 0xf142d3849a8063 0xe623e83eb076e 0xd0401c802f0c0d 0xbfc17e82690026) (w 0xca430c81c9025a 0x8fc2f880ed0c02 0xbe24184bf003a 0xca401cc36f05f9)))) (q (q (q (w 0x1804306823f01da 0x7600e802f0be2 0x902017c1a5048d 0x10e01a837b06d2) (w 0x7600e81d70be1 0x102c20b82d10d5d 0x179c22b845900fa 0x120c31085af0b76)) (q (w 0x12b41ed404d888e 0x4e009800680a3 0x46202ac4cb0da9 0x107433e405786c2) (w 0x1960e9847d03fa 0x1c6241838b0495 0x6bc068804d0a4d 0xa241f58483097e))) (q (q (w 0xe7c0a08294809b 0xe1c1a2858280f3 0x1954040824c812f 0xb1c16780970892) (w 0x16cc225844f00f2 0x120c25f83eb0512 0xc741c580fb03a6 0x194c14940af803e)) (q (w 0x2c6192801f0ab6 0x1c82028c0510615 0x1e42d982c7059e 0xe2c14483f1012e) (w 0x2de21883d0812f 0x155c2b081210371 0x1a9c149808100fe 0xedc144816506aa))))))) (q (q (q (q (q (q (w 0x74c23e8483097e 0x9bc18f801f07ea 0x1bc421c40bd85ba 0xaa434d83750076) (w 0x72060c20d0b32 0x2f60ee860d017a 0xfe01f856f05ad 0xf1420d81350df5)) (q (w 0xa4c2ac85a3077e 0xc2c17182e504e6 0xf6c0a384ad0896 0x11f42bf86210cca) (w 0x32e14483b707ea 0x12426f816f0f05 0xa4c14a826d007e 0x89c06585450aae))) (q (q (w 0xc7c00f83f50452 0x17dc144804d003a 0x12624184bf0062 0x3c42fa802d0dd5) (w 0x492065c5f701ca 0x1c4c1bc807f04e6 0xfd40e984bf04aa 0xc02066c31f003e)) (q (w 0x1c2437880118022 0x3340ff85f506e2 0x2f4300801d0196 0x51c24180310bee) (w 0x18841ed844b0cca 0xe3c1db828907ea 0x12425f86410d5a 0x17fc3068607072e)))) (q (q (q (w 0x68c0d6803e817b 0x74c04982590102 0xa4c14a826d0196 0x2f428485450aae) (w 0x13401882890092 0xe5c3068483097e 0x7418f801f07ea 0x30201fc5ff0c0e)) (q (w 0x7fc2fb85f50d62 0x72a024c1ed03fa 0x3042fa404d8412 0x40401640818bee) (w 0x17d4016c2390396 0x17dc10381ff0092 0x20435985f68127 0x1bc400340818bea))) (q (q (w 0x1acc2cc82a8817b 0xde409240c1841a 0x154402c82550e26 0x6243a0841b081a) (w 0x7c1fa81d30906 0xc8c25f826f090e 0x9bc24381990c82 0x7cc23e84bf0646)) (q (w 0x740e985ff07ea 0x17e411286070c1a 0x13e406640d1807e 0x12142dc8335060e) (w 0x151c32086230d5a 0x12fc12a87130a8a 0x7cc112847d0906 0x33618f801f03a6))))) (q (q (q (q (w 0x8641b880110191 0x4607280f10bea 0x180400880cd0039 0xbc2fb85ff01a2) (w 0x181c306801d03a6 0x4601f85f9044a 0xdec01d82830179 0x2bc2ff403b8dee)) (q (w 0x183430380110c06 0xec0604011803a 0x72c2af86368077 0x2be2fa803f8412) (w 0x4bc0ab812302f9 0x108405d856d09c6 0x13c2dc87230e32 0x1e3c1448050817b))) (q (q (w 0x2f4234846b0bfe 0x143429280950dfa 0x15fc310852f0c46 0x1fc2a285470a92) (w 0x12fc078869904b6 0xc7c00f81d30c1a 0x17d40d285ff003a 0x17dc3068049007e)) (q (w 0x14600882210e1e 0x3ec19280970bfd 0x183425f80510c06 0x8a42ff801d003e) (w 0x1e3c08e4051844e 0x1084208856c812f 0x15b42008182817b 0x2f424e835d0176)))) (q (q (q (w 0x1a6404a807f09c6 0x6940e980f10dfa 0x73433886368177 0x82401f81c70396) (w 0xe3c04b80bb0bea 0x143429286ad0962 0x1524320852f0c46 0x69438385450a8e)) (q (w 0x443068483097e 0x7418f801f03a6 0x77400881390bfe 0x3040fe81388183) (w 0x144008860d03ba 0x5c03784e280a3 0x162060c3230b1e 0x25c2a880c10e82))) (q (q (w 0x1c8c1c782bb017a 0x1494356804f0b72 0x152432086230a1a 0x69435a85450a8e) (w 0x11fc2ff801f097e 0x17e411281d303e6 0x74306848300a2 0x6c42fa801101d6)) (q (w 0x17fc30684bf0c02 0x1442fc801d03a6 0x1c8c15d835e8183 0x612066c04f0b72) (w 0x145c0068009017a 0x25403f80a709b6 0x19c04840098e26 0x16428980a700fe)))))) (q (q (q (q (q (w 0x78433a81670012 0x25c05d80cd08da 0x1ab42588391071e 0x188c28685250ba2) (w 0x152428a86410a5e 0x69435a85450a8e 0x8940e98483097e 0x49c271400983e6)) (q (w 0x2e42b681e303c2 0x13c2dc82bb07fe 0xf941ec400d8906 0x2b40ae82850c12) (w 0x46c08f8123000e 0x634200806b0002 0x11b40f08675013e 0x1bf404a838f001a))) (q (q (w 0x143429286ad0962 0x1fc28a86410c46 0x15142a3854900f6 0x12fc07886850e26) (w 0x89400f81d30906 0x17dc00e831f03e6 0x433b85f48003 0x4418f80090bee)) (q (w 0x17e42ff801d003e 0x304173860d00a2 0x6942b284288003 0x2610d859c800f) (w 0x1a006c71f0ba1 0x130c0de401183de 0x17e407c85f680a3 0x18c04181ed0436)))) (q (q (q (w 0xdc01986090996 0x400e86010ef6 0x16b202cc6070bfe 0x10240d7868d088e) (w 0x129c25486090972 0x17fc1fa820b00c6 0x402c836f0c0e 0x17fc028860880cf)) (q (w 0x17e424782250c0e 0x3c4003405180ce 0x2410e85f70bea 0x18c0f6801f03a6) (w 0x17e411280510996 0x74303836f00ce 0x1e00080590bfe 0x1cb40e5852b0e21))) (q (q (w 0x4166864b0b3e 0x7407d81d30bfe 0xdf417e4009898a 0x112c2cb82cf03f2) (w 0xa242d980b100f2 0x17fc00f831f0926 0x3ec1c584c505ce 0x8a41138001003a)) (q (w 0x694099861e80a3 0x1ac411d81b280cf 0x1e422182c508be 0xc7c1fd82890b66) (w 0x181c2ff83f5003e 0x19ac21b83670716 0x124c02880670bee 0x181c1fa801f03a6))))) (q (q (q (q (w 0x1824262808d0662 0xc7c02c838b0012 0x7407d865b0bfe 0x2600386030002) (w 0x914008837d0f39 0x196c00485f9044a 0x74c3038493047e 0x16417385ff003e)) (q (w 0x1c30180fb0002 0x74c00e4007803a 0x1b4c001878a8013 0x18041b786c90952) (w 0x82c0318609006e 0x2001c001000e 0x69412d40118416 0x88435885f703f6))) (q (q (w 0x13141cd859f06f2 0x14600e80fb0716 0x67c2fb813f02e1 0xde4028825901ee) (w 0xd9c1be839b0b3e 0x180400887770682 0x6c07d84c50716 0x8fc00480030c06)) (q (w 0x7418f80010926 0x1822001c0070bfe 0x18041b785cb00aa 0x400385ff0dde) (w 0x151432085490a1a 0x74078800904aa 0x7b400185f9044a 0x46000821d0bea)))) (q (q (q (w 0x143437782f90c01 0x10bc0d282510a92 0x4425c84c30c12 0x8742fb85f501e2) (w 0x17fc00e81ed0436 0x17e41128001000e 0x72a008c0090006 0x94c2a485250e22)) (q (w 0x17fc00e81ef0356 0x2400185f9044a 0x4403186090986 0x1c008874f0002) (w 0xdf410e87768023 0x180c00d82450bea 0x4249823f0022 0x2400185f9000e))) (q (q (w 0xe112800c8003 0x2841c684730dc1 0xdf43bb4007891e 0x16da006c2e70926) (w 0x9ec1e2813102da 0x6e24185108023 0xf5202cc4470185 0xa6402f8023001e)) (q (w 0x202011c27f053a 0x17d42fb8219005a 0x12141c784d6805b 0x63c19f86ad029e) (w 0xde432086230d02 0x11fc24185450a8e 0xedc1f582dd0632 0x17140df871a80bf)))))))) (q (q (q (q (q (q (q (w 0x195a033c47f0af2 0xd642b684850896 0x139427b80670692 0x17c26f86d90446) (w 0x12fc000828b076e 0x86416e83190906 0x54c2fa802f0bee 0x17e40f98015003a)) (q (w 0x740a9802f005a 0x1cec0164015802a 0x8942fc80490062 0x120c25f80150442) (w 0x183416e801d0632 0x180401986010c0e 0x6942be85f6802b 0x6042ef837904b6))) (q (q (w 0x74c01f85f501e2 0x17e4018c0d707f2 0x400e8221044a 0xdc3048483097e) (w 0x31405586368093 0x188c2dc83410396 0x8e408087070a8e 0x12fc018802d0412)) (q (w 0xdc304847f0906 0x54c2fa80d70002 0xb6024801d0012 0x694367804101a5) (w 0x1c8c2a4850d0c2e 0x151c31185b906b2 0x7418c847f01ae 0x1c1c2a286410d5a)))) (q (q (q (w 0x7942714031897e 0xc40378077014e 0x740a986ad0722 0x145c2a286410a2a) (w 0x16e41a4804f017a 0x35c38385470c46 0x2402484bf08fe 0x17d4075802d0bf2)) (q (w 0x12400e800902a6 0xcc30680150c02 0x82406440158c02 0x39407885f506e2) (w 0x694299825b0052 0x7411285f903fa 0xde400480150906 0x12fc0fe86690bbe))) (q (q (w 0x1834004802f0c1a 0x1ac402b82fc8053 0x88411285f9040e 0xbf2016c001064e) (w 0x151c31185b90682 0x7404980cb04aa 0x11f40008327097e 0x17dc01680090c1a)) (q (w 0x42017c0150052 0xedc1f5874102be 0xb9c24180010516 0x15143208515002a) (w 0x15542a485250b46 0x1c64150852d0ace 0x188c2dc835d090a 0x7cc00e86630a8e))))) (q (q (q (q (w 0x4630684bf08fa 0x4435681ad0d5d 0x16e4242835d0e82 0x15142a386410c46) (w 0x120c25f801d0cc6 0xbc2fc81f308fa 0x5401485f7005a 0x17d2008c60d0012)) (q (w 0xc9c00880298ca2 0x4630380150002 0x106424e834105f5 0xc616c8784805f) (w 0x151c311802f0c12 0x3c40e981a504b6 0xb401f85f70bea 0x5419384bf003a))) (q (q (w 0x183400880d70002 0xb611285f90442 0x1822018c3270061 0xb40e98031018e) (w 0x5424184bf003a 0x183400880d70002 0x120c032801c8023 0xb600886030c1a)) (q (w 0xc1a080350bf1 0x12fc046823f0c92 0xe2c00e80fb0906 0x180c30680710bea) (w 0x10c2fc40318022 0x2421c803103e6 0xb42fb82190dd6 0x17d400e808d047e)))) (q (q (q (w 0x180c306847d00e2 0xc600a83130022 0xec2fa831d00e1 0x180c11082250bf2) (w 0x183423e801d0022 0xb42fb8031002a 0x1514320823c806b 0xd4004804189e2)) (q (w 0x18340088603003a 0x7343388438806b 0x17d401d804d02f6 0xd40f981ff0bf2) (w 0x54306802d0bee 0x1822016c6070062 0x127420484190d4a 0xd5c31685950c46))) (q (q (w 0x35c00e80fb097e 0xc4c016827f0c1a 0x180c00a80010716 0x1c3c2fb80af0022) (w 0xb411082250bf2 0xc40e9851c8063 0x7400886030716 0xc6016860d01ae)) (q (w 0xd5c24e840907a1 0x18241fc803f0bea 0x1a4c2a38623005e 0x17e438785f7034a) (w 0x180c25f8221044a 0x9fc30680d70022 0x54016803103a6 0x74c020801d0002)))))) (q (q (q (q (q (w 0x35c0088603003a 0xca008c02d0c1a 0xdc304872d00c6 0x100a00ac0110c02) (w 0xee40b3840f089a 0x5c03f861b09ae 0xad4248808f0d9e 0x185c27c850d05ea)) (q (w 0x9442a285470a92 0xb74000828b034a 0x17d400e807501e2 0x86c10e85f90bee) (w 0x5d403181ed0416 0xdc30480090022 0x18043bd80150c0e 0xcc300801d0632))) (q (q (w 0xc6434340158c02 0x9442a386170946 0x1d407880090e5a 0x11940cf81ed003a) (w 0xf44134806305b2 0x18241fc842f0996 0x540008601006e 0x5e30080330022)) (q (w 0x17d4019837700a9 0x182400a8011002e 0x12a200ac601006e 0xc9c01c40178416) (w 0xb60008011002a 0x82c12b85e10bf1 0x3c426280110e5a 0x180c30481af003a)))) (q (q (q (w 0xfcc28f8058805f 0x7ec00483030a96 0x180c30484c5003a 0x129c31c83668063) (w 0x135401885f70436 0xc60088015047e 0x122c0bf8401095d 0x15c400b85510812)) (q (w 0xabc1cd82d50682 0x166c015839f068e 0x153432085190a5e 0x4cc12d85450a8e) (w 0x2412285f9034a 0x414583130716 0x131400e80f10022 0x18ea015c1fb08aa))) (q (q (w 0xd61a08033863a 0x96c2a6859b05fa 0x7ec0158009034a 0x131400e80f1002a) (w 0x1ae2015c0310c06 0xf041e2830d056e 0x123425a862b0316 0xedc1f5846708e2)) (q (w 0x19041bc852b0b46 0x165432c812d0afe 0x1440e585930b3e 0xd041b3803307fa) (w 0xe2c12285f90cd6 0x3c400a84930626 0x2422a84c5003a 0xde00885f70436))))) (q (q (q (q (w 0x19642ca84670f35 0x4b418e838b0066 0xfac17f81cb04d2 0x180c3588221076e) (w 0x7c400140398bee 0xd041b380390bf2 0x86c00480370ed6 0x8fc018802b0bee)) (q (w 0x740788011002a 0x181c0168603098a 0x5419380290057 0x87400840298002) (w 0x10d41c98190805b 0x193c054801709aa 0x17e40f78002802f 0x7411f8009002e))) (q (q (w 0x124c00a82e706fa 0xa401686030022 0x1daa001c02b0bea 0xa400185f7043e) (w 0x8fc01585f506fa 0x4400a82e70926 0x9fc1b786968007 0xbc2178742802f)) (q (w 0x5c0f6821d0bea 0x400880150006 0xc00b87768053 0x8fc0008011002a) (w 0x96c2a6859b006a 0x3400481fb034a 0x180c26280fb0052 0x4400a8003002e)))) (q (q (q (w 0x2611f801d0002 0x17dc21e813f07ad 0x4001827f0012 0x1292000c0150022) (w 0x51c2c84003885e 0x11fc3554009825e 0xa0405b400d80ea 0x561fa86ec8023)) (q (w 0x5e15182a70881 0x760b381a102fd 0x146c29a81a70c3a 0x1074244849f0bbe) (w 0x3cc1ab81f508fa 0x78406784b28053 0x80424e402b845a 0x11a42c0402d8832))) (q (q (w 0xbe22386cb08ae 0x107c0c282b90785 0xd62f484b68063 0x5401bc41d0a85) (w 0x284051856a802b 0xe624781e10cea 0xd425b84750b8d 0x9840888230806b)) (q (w 0xdc3c3403b84ce 0x8b4003403788fa 0xa60998028800f 0x8c201fc2050d6d) (w 0x98c13380418376 0xe60fa80388087 0x1282024c1db0c8d 0xd2026c57f0c42))))))) (w 0xd6247822b089e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,65),(1,1153060609002873020),(3,945881095413673642885258666013),(4,227053110927395),(6,1531292598487195673),(8,72846414752968926109016269),(9,108312969625746),(10,2535603292888619888310963109593133),(11,1135037413527871660),(13,14020102025498623516732),(14,90673421238065525755846692),(16,15369437317),(17,8560320693277451427992),(20,2535551293663022493945068123267092),(21,945881095413786233426638422047),(22,114852675792884723244965917),(23,316950433158370914133302804528),(24,7221280614359363798183568682098724),(25,12987084341976315985945),(26,3837346154079769288751),(27,4612235513113438814253),(28,6368830137944996616677352552923140),(29,77378373745328265700442265),(31,1581243),(32,1085473625887695025),(33,77380144655277889911455904),(36,16980123801),(38,15237479027628545720342),(41,68725986992188),(45,109961968427140),(52,130869245464505973024653331),(62,1720445434587914334),(66,6789122482486937542792),(126,37783212016546198849978413),(134,140754468831425),(148,124825206662251983023669283),(205,1581213),(211,90673421238057828436123665),(279,9445602263834016809136),(280,106115691405456),(292,7379557918178792431769),(313,32040260867454665727688722),(326,132507057733676),(350,1044956624082018505),(381,1031445275444158665),(411,124826092304153396034289690),(449,9298154428528259072029),(472,9445732885816805687392),(481,13134568226422339960868),(489,1085496718383685796),(502,7584096329),(530,132507057823962),(533,106114550341785),(538,139104396091610),(546,4169464109700120559632),(557,2596457951153752811169201256890413),(590,14020102025498287898684),(620,216056316706820),(622,218255339962372),(627,316941969976585270538791419974),(635,215507366297616),(639,3481929),(650,3383611),(653,3547421),(665,316950433490380758071950811148),(666,3547437),(667,3514697),(689,132504104607902),(691,217710416576588),(703,3383639),(722,3449189),(729,576521232423067721),(746,106692426510490925729022012),(749,316950433490394291414176858157),(776,3911115109376611991556),(784,3383655),(785,3416445),(790,871548477895258300936769241117),(795,15369281682),(800,3383679),(802,115154907193743536816980016),(810,3911115109377417396240),(820,14020102025497817874477),(823,1720445434587783230),(825,1062977070777934025),(828,1085496718383685828),(829,140754468700353),(839,309521886043736398336352296985),(846,21270183535851542438757254739513311261),(852,12953575568),(861,9445818439364976771232),(863,2072769),(864,2072640),(866,1720445433983492143),(869,309520072839573508968824668208),(872,13134604257418583777315),(875,35062317171089653396717588),(877,1153054008711544992),(881,20771662155537440301522509057554415676),(882,77380144848958513820860591),(883,13134604256868827963437),(890,9445818439364708245664),(895,1612349146718289993),(897,22971287808256118655918084),(914,13209409041181222445094),(916,12953551001),(927,1540249),(933,1343641),(942,109957136162841),(943,101159297933335),(946,109962236919945),(963,195721459179565),(967,1638505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2451551,get4 s2451551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2451551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x992027c1d90d75 0x8d421540518d52 0x8202ac04f04c2 0x40c2b1402183ae) (w 0x72202ac05500af 0x3540f4405983aa 0x75410981c680bf 0x196193860280c7)) (q (w 0x180a033c4cf0c05 0x132c301406f821e 0x1de194860280e3 0x180a03cc3a30c05) (w 0xdc4301408189a2 0x23e1b986028107 0x180a048c36d0c05 0xb6c301409385b2))) (q (q (w 0x25e1d48602812b 0x180a050c3a70c05 0x45430140a7865a 0x2ae1d286028153) (w 0x180a056c3610c05 0xd9430140af86c6 0x2de08386028163 0x180a05cc1050c05)) (q (w 0x44c30140bb822e 0x3061da8602817b 0x180a061c3ab0c05 0xecc30140c5875e) (w 0x6e25d801a818f 0x15202fc0d900bd 0xa8c008405583b2 0x5623e80148023)))) (q (q (q (w 0xba015c48f0055 0x2a4060402f8976 0x23c25540c9814e 0x32e0548098811f) (w 0x1aa2027c055009d 0x19c04740558176 0x23e095814a80cf 0x2fe051806d017d)) (q (w 0x262066c0ad05f5 0x25c02840cf83b6 0x85c0014051812a 0x2dc05d80468007) (w 0x28c0528610812f 0xd342568336814b 0x11143818039014a 0x12c362800b0056))) (q (q (w 0xf0c365847708ea 0x14cc37386d10062 0x6a41f9845b0bb6 0x120c25d84150266) (w 0x2e320851503ee 0x73a015c0250109 0x158a018c2370116 0x81436d822f00be)) (q (w 0x20437a403983aa 0x14604080508097 0x17e04080a904c9 0x302001c4cd0005) (w 0xcba042c0650126 0x2961d880c50126 0x11e05e80b9008d 0x18205cc0810c11))))) (q (q (q (q (w 0x11bc0f04061812a 0x36c0e740bd88ee 0x14022814b00d6 0x11604781ce800b) (w 0x1e603c80ab04c9 0x2a047c0770195 0x177c2ec85350b4a 0x7dc23e801b0ba6)) (q (w 0x98405b85628017 0x33200dc08104c6 0x16c04d40ab80ca 0x6dc2fb405b8132) (w 0xe6423585d48133 0x11c063409b89ce 0x3160d480fc808f 0x3cc1c5831d0d39))) (q (q (w 0x322065c483097a 0x24c02340c98126 0x33621985f6808f 0x34604983f908c9) (w 0x2a40ed804b0bed 0x1a42c4830e8097 0x704051806d05ca 0x1b610985f680d3)) (q (w 0x5a01ec1790079 0x18c2fb401782f2 0x28e1f886fe80c7 0x15e13180570075) (w 0x81402b80410075 0x10610080ca8077 0x10e11880bb0085 0x1cfa02bc0810191)))) (q (q (q (w 0xcac17f40bb840a 0x10c00d40c984fe 0x1bc2fa40438102 0x20e04185f480df) (w 0x132065c56300bd 0x42fe404d8512 0xaa410b806681a7 0x2843724067886a)) (q (w 0x109c08640a1812e 0x19e069807100ce 0x19c057867b01a5 0x814021406780e2) (w 0x1c60ed81c88087 0x2be30483f70bfd 0x3562ff83f50c0d 0x1ca206bc1f70bf1))) (q (q (w 0x66c2fa40d983da 0x1b603681c681b7 0x20436d80550035 0x1afc306405583aa) (w 0xee0ed803a81cb 0xaa073c06301a5 0x5fa015c5630376 0x6fc368812902a2)) (q (w 0x3ae09983bb02d2 0xfe433c80110551 0x11a008c0ab04fe 0xc643474047814e) (w 0x1604580048157 0x312034c07f00d1 0x8542fa407f87de 0x2c605885f48117)))))) (q (q (q (q (q (w 0xf2059c0b50165 0x2b417e403d816a 0xa2418f8292816b 0x35e06b860c818b) (w 0x18342f884830155 0x11c12481c481db 0x22c02a404781c2 0x254229846281df)) (q (w 0x3c6354823504ba 0x158a07ac3390729 0x6c13381b5008e 0x32a00dc0a90116) (w 0x162023c0a901c6 0x20402780f10796 0x32c0448046809f 0xa9c19d8017009e))) (q (q (w 0x19c025801b0706 0x33a00bc0810586 0x11e05480c701be 0x152025c75d0be1) (w 0x120c13786e303da 0x19c30686070bfe 0x35402584090682 0x2c410080aa8097)) (q (w 0x183421285f10906 0x1024033804b019a 0xedc10080148097 0x109430385ff051a) (w 0x20c00ac60d0906 0x19c0258601015a 0x19c00a404b8682 0x76c040801b0682)))) (q (q (q (w 0x2b400b40158096 0x12c0ed80150672 0x31c02380f4802b 0x24c04080a9014e) (w 0x11e07a80c6802f 0x12e0548081018d 0x1d92023c0470181 0x19c304404f80ba)) (q (w 0x254023405d8c1a 0x76c04581c6808f 0x22600085fd00cf 0xda045c0010d81) (w 0x1834241820106ae 0x22630380890116 0x22e00080e50bf9 0x25600080db0bf9))) (q (q (w 0x1cc26c801d09ed 0x3ac00380bf0052 0x14541ab80f308fa 0x169428d85d30c82) (w 0x107409981a70bb2 0x80433485df0a6a 0x71a003c607097a 0x75400385f9040a)) (q (w 0x42fe808b012a 0x174003c0890be2 0x120c1ad8036803b 0x181c249803b01ae) (w 0x76c040801b003a 0x5c02b401b800e 0x9406e8046802f 0x724027800f00be))))) (q (q (q (q (w 0x1dc067809d002e 0x2a40ed801b0c02 0x1c06980810be2 0x1c07780d2801f) (w 0x5c10080ec802f 0x74303841d0926 0x21200dc00f011a 0x96040806f0106)) (q (w 0x30c05b80b50729 0x181c01b8341010a 0x19404980810906 0x6c30080250402) (w 0x6e00e800701a6 0x28c034844b04e5 0x2418f8289018a 0xe431085370bf2))) (q (q (w 0xdc2d085a9069a 0xedc1f4801f0f0e 0x20400784830c0e 0x6c2ff800701a6) (w 0x182400e80170402 0x2c01f85f8800f 0x17f400386070116 0x21c04740018002)) (q (w 0x34c0008062800f 0x2e00c82928003 0x2007c0cd0001 0xf3c0004017879a) (w 0x6e1fc80008033 0x200ec13b0001 0x19cc00040258286 0xde31b80008053)))) (q (q (q (w 0x201cc3d30001 0xbec00040238046 0x860108000807f 0x2001c0030001) (w 0x324000404781a2 0x60088000809f 0x24c04c800f08c9 0x9c4005400f8102)) (q (w 0x3e00d800e8017 0xa2008c03700b1 0x127430484090036 0x1654320862300fa) (w 0x120c019838b0b26 0x18c10080f306ae 0xa606d84bd0be2 0x11fc0ea804100d9))) (q (q (w 0x36c01485f10c02 0x14c30040298c1a 0x1834014804f01b2 0x10625d86088053) (w 0xb601681a90c89 0xfe0148065007d 0x111c03184190059 0x10401f83410c12)) (q (w 0x8c1f2800101b6 0x112000c02900ca 0x29406f80e103aa 0xa9415380390706) (w 0x6d42b1809708a6 0x3b4204804708ba 0x3c049801b0402 0xa406d86090172))))))) (q (q (q (q (q (w 0x1fa007c0010c02 0x3c03180238402 0x406d860108fe 0x12c19c83828003) (w 0x15c049801b057a 0x182401480a701b6 0x3c23f8022801f 0x13c06d80e70c02)) (q (w 0x635f860d0002 0x1c94188875f0cdd 0xe2c2bf86210c82 0x124306400f8512) (w 0xcc00785928037 0x75424184bd06ae 0x3cc00085ff064a 0x1822011c0db0be2))) (q (q (w 0x8c306800307da 0x2ca001c0010bfe 0x21c002806b0666 0x1d2c07480370caa) (w 0x164c16382cf0c5a 0x3c04d80350896 0x17e41c582890b66 0x120c2ff80bb0636)) (q (w 0xd5c0368201097a 0xc000878f00ce 0x6c001400f83aa 0x42ff4003801e) (w 0x1064144802e801f 0x1824057801b8352 0x404080db0402 0x3c00181d500da)))) (q (q (q (w 0x97412f80608047 0xa600180550d52 0x2f404f806b0021 0x1ec23a830b095a) (w 0x188402683df07c2 0x17e41f885150afe 0xa2400181d50086 0x1e401e80288023)) (q (w 0x56c0cf83010122 0x1b402c82ff025a 0x314134800303aa 0xfc400885210aae) (w 0x401385f1003e 0x5c00c84648023 0x75417e830100a2 0x99200bc0590006))) (q (q (w 0xf415480290142 0x5c00a8091015a 0x16401b80310ac6 0xc0ea806d0002) (w 0x40138011028a 0x4401280588023 0x13fc00584dc8023 0x15ec1c785670012)) (q (w 0x1b5c21084110aea 0x3b403a835b001a 0x1a4008860108fe 0xc02185f90512) (w 0x36c10080230926 0xfc42f881d500da 0x6c3044009801e 0x2e1f881d500da))))) (q (q (w 0x17c4005831f0011 0x1b400780db0402 0x74009400983aa 0x1c403b800705fe) (w 0xec2003c00303aa 0x144059833d0676 0xac002805b00d6 0x43a58037010e)) (q (w 0x2a4033802103aa 0x2400180810076 0xe23f86008003 0x804000807f0c11) (w 0xc0ea806d00ce 0x34c0728009000e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h74 h84 h90 h91 h122 h123 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s2451551 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1520,(R u37 Z2716 37),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u43 Z500 43),Z1755,(R u57 Z2954 57),(R u43 Z500 43)⟩,⟨Z788,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3410,Z788⟩,⟨Z1099,Z2377,Z3718,Z1099⟩⟩,⟨⟨Z185,Z1553,Z2773,Z185⟩,⟨Z602,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3184,Z602⟩,⟨(R u1 Z819 1),Z2236,Z3508,(R u1 Z819 1)⟩,⟨(R u20 Z1183 20),Z2461,Z3775,(R u20 Z1183 20)⟩⟩,⟨⟨(R u71 Z320 71),Z1607,Z2804,(R u71 Z320 71)⟩,⟨Z676,(R u101 Z1938 101),(R u63 Z3272 63),Z676⟩,⟨Z909,Z2329,Z3604,Z909⟩,⟨(R u57 Z1254 57),Z2563,Z3830,(R u57 Z1254 57)⟩⟩,⟨⟨Z386,Z1654,Z2909,Z386⟩,⟨(R u71 Z751 71),(R u57 Z2074 57),Z3325,(R u71 Z751 71)⟩,⟨(R u20 Z996 20),Z2356,Z3660,(R u20 Z996 20)⟩,⟨Z1470,(R (R u51 Z2619 51) u59 59),Z3880,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u90 Z1532 90),Z2753,(R (R Z4162 u60 60) u124 124)⟩,⟨(R u91 Z525 91),(R u51 (R u43 Z1773 43) 51),(R u57 Z3112 57),(R u91 Z525 91)⟩,⟨Z795,(R u43 Z2188 43),Z3432,Z795⟩,⟨Z1124,(R u63 Z2385 63),Z3724,Z1124⟩⟩,⟨⟨Z247,(R u63 Z1563 63),Z2783,Z247⟩,⟨Z628,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3209 u122 122) u125 125),Z628⟩,⟨Z833,Z2262,Z3514,Z833⟩,⟨(R u20 Z1195 20),Z2479,Z3782,(R u20 Z1195 20)⟩⟩,⟨⟨Z334,Z1612,(R u63 Z2815 63),Z334⟩,⟨(R Z704 u74 74),Z2024,Z3284,(R Z704 u74 74)⟩,⟨(R u51 (R u20 Z924 20) 51),Z2335,Z3616,(R u51 (R u20 Z924 20) 51)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),Z2567,Z3837,(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122)⟩⟩,⟨⟨Z410,Z1712,(R u57 Z2916 57),Z410⟩,⟨Z762,Z2126,Z3335,Z762⟩,⟨Z1028,Z2362,Z3666,Z1028⟩,⟨(R (R Z1496 u89 89) u125 125),(R u51 Z2650 51),Z3884,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1536,Z2762,(R u65 Z68 65)⟩,⟨Z570,Z1839,(R u57 Z3124 57),Z570⟩,⟨Z801,(R (R u43 Z2195 43) u59 59),Z3439,Z801⟩,⟨(R u7 Z1149 7),(R u63 (R u43 Z2401 43) 63),Z3756,(R u7 Z1149 7)⟩⟩,⟨⟨Z267,Z1581,Z2791,Z267⟩,⟨Z644,(R u37 Z1908 37),(R u63 (R Z3233 u59 59) 63),Z644⟩,⟨(R u20 Z868 20),(R (R Z2274 u107 107) u124 124),Z3530,(R u20 Z868 20)⟩,⟨Z1202,Z2485,Z3789,Z1202⟩⟩,⟨⟨(R u7 Z341 7),Z1627,Z2836,(R u7 Z341 7)⟩,⟨(R u7 Z722 7),Z2030,Z3310,(R u7 Z722 7)⟩,⟨(R u20 Z977 20),Z2341,Z3620,(R u20 Z977 20)⟩,⟨Z1394,(R (R Z2588 u113 113) u122 122),Z3868,Z1394⟩⟩,⟨⟨Z447,Z1727,(R u57 Z2924 57),Z447⟩,⟨Z770,Z2139,Z3373,Z770⟩,⟨Z1058,Z2368,Z3690,Z1058⟩,⟨Z1503,(R u51 (R u20 Z2657 20) 51),(R (R Z3957 u60 60) u124 124),Z1503⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R u90 Z1543 90),Z2768,(R u20 Z157 20)⟩,⟨(R Z595 u74 74),(R Z1865 u99 99),Z3180,(R Z595 u74 74)⟩,⟨Z809,(R u43 Z2227 43),Z3452,Z809⟩,⟨(R u71 Z1165 71),Z2456,Z3761,(R u71 Z1165 71)⟩⟩,⟨⟨Z290,(R u91 Z1590 91),Z2795,Z290⟩,⟨Z659,(R u37 Z1912 37),Z3264,Z659⟩,⟨Z897,(R u101 Z2304 101),Z3555,Z897⟩,⟨Z1224,(R u57 Z2493 57),Z3823,Z1224⟩⟩,⟨⟨(R u71 Z362 71),Z1631,Z2884,(R u71 Z362 71)⟩,⟨(R u71 Z739 71),Z2054,Z3319,(R u71 Z739 71)⟩,⟨(R u20 Z992 20),Z2346,Z3653,(R u20 Z992 20)⟩,⟨(R u91 Z1426 91),(R Z2593 u122 122),Z3876,(R u91 Z1426 91)⟩⟩,⟨⟨Z458,Z1732,(R u57 Z2928 57),Z458⟩,⟨Z775,Z2143,Z3385,Z775⟩,⟨Z1076,Z2372,Z3710,Z1076⟩,⟨Z1510,Z2685,(R (R Z4062 u60 60) u124 124),Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1525 u26 26),Z2722,(R (R Z4150 u60 60) u124 124)⟩,⟨(R (R Z514 u3 3) u27 27),Z1756,(R u63 (R u57 Z3106 57) 63),(R (R Z514 u3 3) u27 27)⟩,⟨Z790,(R (R Z2169 u74 74) u122 122),Z3424,Z790⟩,⟨Z1100,Z2380,Z3719,Z1100⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1556,Z2776,(R (R Z188 u67 67) u84 84)⟩,⟨Z605,(R u101 Z1891 101),(R (R Z3205 u122 122) u125 125),Z605⟩,⟨(R u1 Z823 1),Z2238,Z3509,(R u1 Z823 1)⟩,⟨(R u20 Z1187 20),Z2473,Z3776,(R u20 Z1187 20)⟩⟩,⟨⟨(R u71 Z321 71),Z1608,Z2806,(R u71 Z321 71)⟩,⟨Z678,(R u101 Z1939 101),(R u63 Z3273 63),Z678⟩,⟨(R u90 Z910 90),Z2330,Z3613,(R u90 Z910 90)⟩,⟨(R (R Z1256 u26 26) u27 27),Z2564,Z3832,(R (R Z1256 u26 26) u27 27)⟩⟩,⟨⟨Z387,Z1655,Z2910,Z387⟩,⟨Z754,(R u57 (R u43 Z2076 43) 57),Z3327,Z754⟩,⟨Z1023,Z2358,Z3661,Z1023⟩,⟨Z1471,(R (R u51 Z2620 51) u59 59),Z3881,Z1471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u90 Z1533 90),Z2755,Z4163⟩,⟨(R u91 Z531 91),Z1818,(R u63 (R u57 Z3116 57) 63),(R u91 Z531 91)⟩,⟨Z797,(R (R u43 Z2191 43) u59 59),Z3433,Z797⟩,⟨(R u7 Z1139 7),(R u63 (R u43 Z2388 43) 63),Z3733,(R u7 Z1139 7)⟩⟩,⟨⟨Z261,(R u63 Z1568 63),Z2784,Z261⟩,⟨Z631,Z1905,(R Z3210 u122 122),Z631⟩,⟨(R u65 Z840 65),Z2264,Z3515,(R u65 Z840 65)⟩,⟨Z1197,Z2482,Z3783,Z1197⟩⟩,⟨⟨(R u7 Z338 7),Z1613,(R u63 (R u51 Z2817 51) 63),(R u7 Z338 7)⟩,⟨(R u7 Z714 7),Z2025,Z3304,(R u7 Z714 7)⟩,⟨(R (R (R Z966 u67 67) u84 84) u115 115),Z2336,Z3617,(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),Z2580,Z3854,(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122)⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1723,(R u57 Z2917 57),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z764,Z2128,Z3337,Z764⟩,⟨Z1032,Z2365,Z3668,Z1032⟩,⟨(R (R Z1498 u89 89) u125 125),(R u51 (R u20 Z2651 20) 51),Z3885,(R (R Z1498 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u90 Z1537 90),Z2764,(R u65 Z71 65)⟩,⟨Z571,Z1842,Z3158,Z571⟩,⟨Z802,Z2223,Z3443,Z802⟩,⟨Z1151,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3758,Z1151⟩⟩,⟨⟨(R Z269 u5 5),Z1582,Z2792,(R Z269 u5 5)⟩,⟨(R Z649 u69 69),(R u37 Z1909 37),(R u63 (R Z3234 u59 59) 63),(R Z649 u69 69)⟩,⟨(R u20 Z877 20),Z2276,Z3531,(R u20 Z877 20)⟩,⟨Z1212,Z2486,Z3791,Z1212⟩⟩,⟨⟨(R u7 Z343 7),Z1628,(R (R (R Z2858 u103 103) u115 115) u127 127),(R u7 Z343 7)⟩,⟨(R u7 Z723 7),Z2031,(R (R Z3313 u124 124) u127 127),(R u7 Z723 7)⟩,⟨(R u20 Z978 20),Z2342,Z3632,(R u20 Z978 20)⟩,⟨(R u20 Z1411 20),(R (R Z2589 u113 113) u122 122),Z3873,(R u20 Z1411 20)⟩⟩,⟨⟨Z451,Z1728,(R u57 Z2925 57),Z451⟩,⟨Z771,Z2140,Z3380,Z771⟩,⟨Z1064,Z2369,Z3696,Z1064⟩,⟨Z1504,(R u20 Z2660 20),Z3958,Z1504⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R u90 Z1544 90),Z2770,(R u20 Z158 20)⟩,⟨(R Z596 u74 74),(R Z1866 u99 99),Z3181,(R Z596 u74 74)⟩,⟨Z811,(R u43 Z2228 43),Z3458,Z811⟩,⟨(R u71 Z1169 71),Z2458,Z3762,(R u71 Z1169 71)⟩⟩,⟨⟨Z293,(R u91 Z1591 91),Z2796,Z293⟩,⟨Z670,(R u37 Z1913 37),(R u63 Z3266 63),Z670⟩,⟨(R u90 Z899 90),(R u101 Z2311 101),Z3589,(R u90 Z899 90)⟩,⟨Z1228,(R u57 Z2497 57),Z3826,Z1228⟩⟩,⟨⟨(R u71 Z365 71),Z1632,Z2885,(R u71 Z365 71)⟩,⟨(R u71 Z745 71),Z2057,Z3321,(R u71 Z745 71)⟩,⟨(R u20 Z993 20),Z2348,Z3654,(R u20 Z993 20)⟩,⟨(R u90 Z1432 90),(R (R u51 Z2615 51) u59 59),Z3877,(R u90 Z1432 90)⟩⟩,⟨⟨Z493,(R Z1734 u33 33),(R (R u57 Z2929 57) u59 59),Z493⟩,⟨Z777,(R (R Z2164 u105 105) u122 122),Z3386,Z777⟩,⟨Z1083,Z2373,Z3712,Z1083⟩,⟨Z1514,(R (R (R Z2697 u84 84) u115 115) u124 124),Z4063,Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u90 Z1527 90),(R u101 Z2736 101),Z4154⟩,⟨Z520,Z1758,(R u57 Z3110 57),Z520⟩,⟨Z791,(R u43 Z2175 43),Z3425,Z791⟩,⟨Z1102,Z2382,Z3721,Z1102⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u63 Z1557 63),Z2780,(R (R Z190 u67 67) u84 84)⟩,⟨Z609,(R u101 Z1892 101),(R (R Z3206 u122 122) u125 125),Z609⟩,⟨(R u1 Z825 1),Z2241,Z3510,(R u1 Z825 1)⟩,⟨(R u20 Z1193 20),Z2474,Z3778,(R u20 Z1193 20)⟩⟩,⟨⟨(R u71 Z330 71),Z1609,(R u63 Z2808 63),(R u71 Z330 71)⟩,⟨(R Z701 u74 74),Z2011,(R u63 Z3274 63),(R Z701 u74 74)⟩,⟨Z917,Z2332,Z3614,Z917⟩,⟨(R u90 (R (R Z1335 u74 74) u89 89) 90),Z2565,Z3833,(R u90 (R (R Z1335 u74 74) u89 89) 90)⟩⟩,⟨⟨(R u1 Z389 1),Z1657,Z2911,(R u1 Z389 1)⟩,⟨Z758,(R u57 (R u43 Z2080 43) 57),Z3328,Z758⟩,⟨Z1024,Z2359,Z3663,Z1024⟩,⟨Z1473,Z2647,Z3882,Z1473⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1534,Z2758,(R (R Z4165 u60 60) u124 124)⟩,⟨Z546,Z1819,(R u63 (R u57 Z3117 57) 63),Z546⟩,⟨Z799,(R (R u43 Z2193 43) u59 59),Z3434,Z799⟩,⟨(R u7 Z1145 7),(R u63 Z2392 63),Z3735,(R u7 Z1145 7)⟩⟩,⟨⟨Z262,(R u63 Z1569 63),Z2788,Z262⟩,⟨Z632,(R u37 Z1906 37),(R u63 Z3231 63),Z632⟩,⟨Z864,Z2267,Z3524,Z864⟩,⟨(R u20 Z1199 20),Z2483,Z3784,(R u20 Z1199 20)⟩⟩,⟨⟨(R u7 Z339 7),Z1619,(R u63 Z2821 63),(R u7 Z339 7)⟩,⟨(R u7 Z719 7),Z2028,Z3305,(R u7 Z719 7)⟩,⟨(R u20 Z972 20),Z2339,Z3618,(R u20 Z972 20)⟩,⟨(R u91 Z1373 91),Z2583,Z3861,(R u91 Z1373 91)⟩⟩,⟨⟨Z441,Z1724,(R u57 Z2918 57),Z441⟩,⟨Z768,Z2135,Z3339,Z768⟩,⟨(R Z1046 u5 5),Z2366,Z3670,(R Z1046 u5 5)⟩,⟨Z1500,(R u51 Z2653 51),Z3886,Z1500⟩⟩⟩,⟨⟨⟨Z141,(R u90 Z1538 90),Z2766,Z141⟩,⟨Z572,Z1843,Z3178,Z572⟩,⟨Z803,(R u43 Z2224 43),Z3445,Z803⟩,⟨(R u71 Z1158 71),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3759,(R u71 Z1158 71)⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1584 91),Z2793,(R Z270 u5 5)⟩,⟨Z652,(R u37 Z1910 37),(R u63 (R Z3236 u59 59) 63),Z652⟩,⟨(R u20 Z880 20),(R u37 Z2278 37),Z3534,(R u20 Z880 20)⟩,⟨Z1217,Z2487,Z3803,Z1217⟩⟩,⟨⟨(R u7 Z344 7),Z1629,Z2859,(R u7 Z344 7)⟩,⟨(R u71 Z733 71),(R Z2034 u39 39),(R (R Z3315 u124 124) u127 127),(R u71 Z733 71)⟩,⟨(R u20 Z981 20),Z2343,Z3635,(R u20 Z981 20)⟩,⟨(R u91 (R u90 Z1421 90) 91),(R (R Z2591 u113 113) u122 122),Z3874,(R u91 (R u90 Z1421 90) 91)⟩⟩,⟨⟨Z453,Z1729,(R u57 Z2926 57),Z453⟩,⟨Z772,Z2141,Z3382,Z772⟩,⟨Z1067,Z2370,Z3707,Z1067⟩,⟨Z1508,(R u20 Z2663 20),(R (R Z3977 u60 60) u124 124),Z1508⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R u90 Z1545 90),Z2771,(R u20 Z160 20)⟩,⟨(R Z598 u74 74),(R Z1868 u99 99),Z3182,(R Z598 u74 74)⟩,⟨(R u1 Z814 1),(R u43 Z2230 43),Z3469,(R u1 Z814 1)⟩,⟨(R u71 Z1174 71),Z2459,Z3763,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1603 u127 127),Z2797,(R Z298 u69 69)⟩,⟨Z674,(R u101 Z1933 101),(R u63 Z3267 63),Z674⟩,⟨(R u90 Z907 90),(R u101 Z2317 101),Z3591,(R u90 Z907 90)⟩,⟨(R Z1229 u84 84),(R u57 (R u51 Z2503 51) 57),Z3827,(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1634,Z2906,(R u71 Z366 71)⟩,⟨(R u71 Z748 71),(R u57 (R u43 Z2067 43) 57),Z3322,(R u71 Z748 71)⟩,⟨(R u20 Z994 20),Z2349,Z3656,(R u20 Z994 20)⟩,⟨Z1447,(R (R u51 Z2616 51) u59 59),Z3878,Z1447⟩⟩,⟨⟨Z494,(R Z1735 u33 33),(R u57 Z2951 57),Z494⟩,⟨Z778,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3390,Z778⟩,⟨Z1097,Z2374,Z3713,Z1097⟩,⟨Z1515,Z2700,(R (R Z4076 u60 60) u124 124),Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u90 Z1531 90),(R (R Z2748 u113 113) u125 125),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u91 Z522 91),(R Z1761 u97 97),(R u57 Z3111 57),(R u91 Z522 91)⟩,⟨Z794,(R u43 Z2183 43),Z3427,Z794⟩,⟨Z1109,(R u43 Z2383 43),Z3722,Z1109⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),(R u63 Z1562 63),Z2781,(R (R Z191 u67 67) u84 84)⟩,⟨(R Z621 u5 5),(R u101 Z1901 101),(R (R Z3207 u122 122) u125 125),(R Z621 u5 5)⟩,⟨(R u1 Z828 1),Z2260,Z3512,(R u1 Z828 1)⟩,⟨(R u20 Z1194 20),Z2476,Z3780,(R u20 Z1194 20)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1611,(R u63 (R u51 Z2811 51) 63),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z703 u74 74),Z2022,Z3280,(R Z703 u74 74)⟩,⟨(R u51 (R u20 Z921 20) 51),Z2333,Z3615,(R u51 (R u20 Z921 20) 51)⟩,⟨(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),Z2566,Z3835,(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z1658,(R u57 Z2915 57),(R u1 Z392 1)⟩,⟨Z761,Z2117,Z3333,Z761⟩,⟨Z1025,Z2361,Z3665,Z1025⟩,⟨(R (R Z1495 u89 89) u125 125),(R u51 Z2648 51),Z3883,(R (R Z1495 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1535,Z2760,(R u65 Z64 65)⟩,⟨Z569,Z1831,(R u63 (R u57 Z3118 57) 63),Z569⟩,⟨Z800,(R (R u43 Z2194 43) u59 59),Z3436,Z800⟩,⟨(R u7 Z1148 7),(R u63 (R u43 Z2394 43) 63),Z3746,(R u7 Z1148 7)⟩⟩,⟨⟨Z264,(R u91 Z1580 91),Z2790,Z264⟩,⟨Z635,(R u37 Z1907 37),(R u63 (R Z3232 u59 59) 63),Z635⟩,⟨(R u20 Z865 20),(R (R Z2273 u107 107) u124 124),Z3528,(R u20 Z865 20)⟩,⟨(R u20 Z1200 20),Z2484,Z3787,(R u20 Z1200 20)⟩⟩,⟨⟨(R u7 Z340 7),Z1624,(R u63 (R u51 Z2824 51) 63),(R u7 Z340 7)⟩,⟨(R u7 Z720 7),Z2029,Z3306,(R u7 Z720 7)⟩,⟨(R u20 Z973 20),Z2340,Z3619,(R u20 Z973 20)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2586,Z3866,(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z444,Z1726,(R u57 Z2923 57),Z444⟩,⟨Z769,Z2138,Z3372,Z769⟩,⟨Z1051,Z2367,Z3689,Z1051⟩,⟨Z1502,(R u51 (R u20 Z2654 20) 51),Z3944,Z1502⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R u90 Z1539 90),Z2767,(R u20 Z155 20)⟩,⟨(R Z593 u74 74),Z1844,Z3179,(R Z593 u74 74)⟩,⟨Z804,(R u43 Z2225 43),Z3449,Z804⟩,⟨(R u71 Z1161 71),Z2435,Z3760,(R u71 Z1161 71)⟩⟩,⟨⟨Z287,(R u91 Z1585 91),Z2794,Z287⟩,⟨Z654,(R u37 Z1911 37),(R u63 (R Z3237 u59 59) 63),Z654⟩,⟨(R u90 Z895 90),Z2299,Z3536,(R u90 Z895 90)⟩,⟨Z1223,(R u57 (R u51 Z2490 51) 57),Z3816,Z1223⟩⟩,⟨⟨Z360,Z1630,Z2881,Z360⟩,⟨(R u71 Z736 71),(R Z2035 u39 39),Z3318,(R u71 Z736 71)⟩,⟨(R u20 Z991 20),Z2345,Z3652,(R u20 Z991 20)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z2592 u113 113) u122 122),Z3875,(R u91 (R u90 Z1423 90) 91)⟩⟩,⟨⟨Z455,Z1730,(R u57 Z2927 57),Z455⟩,⟨Z774,Z2142,Z3384,Z774⟩,⟨(R Z1072 u69 69),Z2371,Z3708,(R Z1072 u69 69)⟩,⟨Z1509,(R u20 Z2666 20),(R (R Z4014 u60 60) u124 124),Z1509⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z1546,Z2772,(R u20 Z161 20)⟩,⟨Z599,(R Z1869 u99 99),Z3183,Z599⟩,⟨(R u1 Z817 1),(R u43 Z2232 43),Z3477,(R u1 Z817 1)⟩,⟨Z1182,Z2460,Z3764,Z1182⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1606,Z2799,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z675,(R u101 Z1936 101),(R u63 Z3268 63),Z675⟩,⟨(R u90 Z908 90),(R (R Z2325 u105 105) u125 125),Z3593,(R u90 Z908 90)⟩,⟨(R u57 Z1253 57),Z2562,Z3829,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z367 71),Z1635,Z2908,(R u71 Z367 71)⟩,⟨(R u71 Z749 71),(R u57 Z2070 57),Z3324,(R u71 Z749 71)⟩,⟨(R u20 Z995 20),Z2351,Z3658,(R u20 Z995 20)⟩,⟨Z1469,(R (R u51 Z2618 51) u59 59),Z3879,Z1469⟩⟩,⟨⟨(R u43 Z497 43),Z1752,(R u57 Z2952 57),(R u43 Z497 43)⟩,⟨Z780,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3394,Z780⟩,⟨Z1098,Z2375,Z3716,Z1098⟩,⟨Z1516,(R u37 Z2703 37),(R (R Z4111 u60 60) u124 124),Z1516⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
