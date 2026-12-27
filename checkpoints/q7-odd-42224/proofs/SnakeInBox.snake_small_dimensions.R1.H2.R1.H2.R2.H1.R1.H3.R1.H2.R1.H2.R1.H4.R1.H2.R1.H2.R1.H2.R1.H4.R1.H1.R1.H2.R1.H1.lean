import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s311015 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 335911) (lf 119311039013001) (lf 811059)) (node (lf 14027071633) (lf 12819226795) (lf 5973385241) (lf 3178765)) (node (lf 119307280490633) (lf 1396149972701069334) (lf 106390194929469984315408416) (lf 3195211)) (node (lf 53330676293649) (lf 103915996946589) (lf 62129722712165) (lf 102264782405656))) (node (node (lf 11074117765) (lf 97318121824421) (lf 14832738501) (lf 8389615723)) (node (lf 46731190542357) (lf 62126769446953) (lf 1794139) (lf 3440925)) (node (lf 120409073885339) (lf 12953526441) (lf 107598678058756990325784612) (lf 3244383)) (node (lf 7084274890716363292816) (lf 105015844126878) (lf 132507057873069) (lf 102265856147496))) (node (node (lf 110511187370117) (lf 102816082665643) (lf 1008921229187940496) (lf 140754468831452)) (node (lf 117108525703317) (lf 8855301943827497320592) (lf 68725718491165) (lf 3522861)) (node (lf 121508719730829) (lf 35738222026797) (lf 1612345847780524070) (lf 3506535)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 7584210991) (lf 116560312827956))) (node (node (lf 918828891648401540) (lf 6936768500368374268044) (lf 119311307415701) (lf 17248821441)) (node (lf 253975) (lf 103916265447589) (lf 1826911) (lf 3277119)) (node (lf 12819095703) (lf 68723570810909) (lf 128108474212521) (lf 3449251)) (node (lf 95119098552453) (lf 125908377247941) (lf 132507192107217) (lf 138551887888456)))) (node (node (node (lf 10872832132) (lf 11678310562) (lf 1044953874766045320) (lf 8389566549)) (node (lf 10134659219) (lf 16040583343) (lf 53332287332425) (lf 3260687)) (node (lf 7969714099905612644488) (lf 3825639449) (lf 141302345375905) (lf 3391829)) (node (lf 106113677910169) (lf 9298023808194401697948) (lf 68726792478765) (lf 138548666662936))) (node (node (lf 1122313) (lf 101716168319113) (lf 15906480269) (lf 8255135803)) (node (lf 29139004465157) (lf 91882494649641645491191824) (lf 14832853147) (lf 3359011)) (node (lf 981871590655615122) (lf 67624193466427) (lf 130307497435301) (lf 3440993)) (node (lf 8265006124671490523280) (lf 96716463925156082222497824) (lf 139104396091621) (lf 1376296))) (node (node (lf 110512261177481) (lf 102816082649251) (lf 6107603027) (lf 2105473)) (node (lf 99516339626117) (lf 483379) (lf 139103053766813) (lf 3391797)) (node (lf 8117414157133615890572) (lf 33539064504349) (lf 7584161893) (lf 3342703)) (node (lf 55528894308389) (lf 55530505183301) (lf 1974385) (lf 105565599039546))) (node (node (lf 1433759) (lf 3288719399) (lf 118761551593620) (lf 3227907)) (node (lf 1253401) (lf 103366442524836) (lf 1576312652513886238) (lf 3440961)) (node (lf 18144022470681) (lf 103916399665325) (lf 15638012073) (lf 3391869)) (node (lf 125905424130181) (lf 1026937276964839556) (lf 9445818464107210014896) (lf 138552693194836)))) (node (node (node (lf 2483101701) (lf 26940786647049) (lf 15705260236) (lf 7852433461)) (node (lf 1220629) (lf 35737416622121) (lf 15101272277) (lf 3375385)) (node (lf 7969822190145161560200) (lf 35737953542185) (lf 9445746396616225063072) (lf 3539285)) (node (lf 106113677893785) (lf 4362592303) (lf 68727060930637) (lf 98966515908636))) (node (node (lf 22541666230281) (lf 8560081976655523119240) (lf 62128917192777) (lf 114852675792889672658419772)) (node (lf 83418980732527781374738436) (lf 132503030849705) (lf 68725987057755) (lf 3424553)) (node (lf 85837127663781805736280076) (lf 94905178124558541550665754) (lf 129757741613220) (lf 3391845)) (node (lf 11476967587) (lf 96718788228421268019740704) (lf 139104127590573) (lf 116559775957036))) (node (node (lf 900812294115631236) (lf 1053944579064430763) (lf 51132995510293) (lf 70926084087873)) (node (lf 6641530511650192507012) (lf 31339638464533) (lf 139103053717709) (lf 3522869)) (node (lf 6375596055) (lf 35738221977645) (lf 7584161833) (lf 3457393)) (node (lf 88255274414894044026257412) (lf 55531042086981) (lf 70926084202577) (lf 1523770))) (node (node (lf 3288473613) (lf 7449468971) (lf 6375923735) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 846777897163456660) (lf 53332690051153) (lf 3547567)) (node (lf 18143888220177) (lf 139100906021037) (lf 7315742763) (lf 3506557)) (node (lf 8412526040113757855906) (lf 99135754491495030974873608) (lf 1007733) (lf 131956697071716)))) (node (node (node (lf 9463472261) (lf 89464347790445215167578120) (lf 7315496973) (lf 1908953)) (node (lf 46731190509587) (lf 26941055115281) (lf 15101272265) (lf 3490073)) (node (lf 10404369013426501148690) (lf 12953526453) (lf 1876069) (lf 3473751)) (node (lf 106113677861009) (lf 11732417495893935505438) (lf 59930162339885) (lf 123155772080156))) (node (node (lf 9740061028098951421956) (lf 1400875) (lf 132506252353737) (lf 114852675792886373586534460)) (node (lf 99516339626131) (lf 106114751766673) (lf 53332555767837) (lf 3195179)) (node (lf 121506572230805) (lf 103366643761306) (lf 7047012391) (lf 3539301)) (node (lf 24741763391523) (lf 141300197728417) (lf 9298240007368015970476) (lf 1409068))) (node (node (lf 42334217805837) (lf 90673421238059478307602444) (lf 102762974708232082422267924) (lf 17249050817)) (node (lf 2080579607) (lf 93091568025198314593337364) (lf 9298167940976811344076) (lf 3506487)) (node (lf 12819112095) (lf 68723839311917) (lf 16175145189) (lf 3359091)) (node (lf 99517413499043) (lf 112713432342661) (lf 111225898279995991999184944) (lf 125357211287616))) (node (node (lf 10805715081) (lf 11879702695) (lf 1540282755513368598) (lf 3383707)) (node (lf 119307280507017) (lf 1396149973103820838) (lf 106390194929471084095537232) (lf 3424585)) (node (lf 53330676293661) (lf 139101174472885) (lf 15906726059) (lf 85772107743256)) (node (lf 8412526040113757855876) (lf 128107132035269) (lf 1007715) (lf 2064508))))) (node (node (node (node (lf 1204357) (lf 319523) (lf 1044953874766045380) (lf 679987)) (node (lf 14027202705) (lf 16040452267) (lf 6510288969) (lf 3162383)) (node (lf 101715631349897) (lf 1515577) (lf 141302345474257) (lf 3244363)) (node (lf 88521357631641) (lf 139100905971885) (lf 68727060930667) (lf 105563317338136))) (node (node (lf 11074183301) (lf 101716168335497) (lf 15906480325) (lf 8389615707)) (node (lf 29138736029701) (lf 62125695639569) (lf 6376104027) (lf 3473693)) (node (lf 102815008776339) (lf 12953526425) (lf 107598678076771388835266596) (lf 3342687)) (node (lf 8264866511433774596240) (lf 1581121) (lf 139104127639781) (lf 105564391079976))) (node (node (lf 110512261111941) (lf 102815948431523) (lf 1080978823225868432) (lf 140754468831420)) (node (lf 99516071190661) (lf 434227) (lf 123709890978005) (lf 3178801)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 1612349146718060582) (lf 3539303)) (node (lf 24741763391493) (lf 9445602263833815416992) (lf 1648379043718709294) (lf 125356405981236))) (node (node (lf 148437157003280) (lf 8707709976289488486564) (lf 121510330671253) (lf 1157563658807279808)) (node (lf 87421443301523) (lf 103916265447573) (lf 6510338139) (lf 3350935)) (node (lf 14966579351) (lf 68723570745373) (lf 16175145161) (lf 3187075)) (node (lf 125905692598437) (lf 125908377182341) (lf 141303419347121) (lf 1638472)))) (node (node (node (lf 1089541) (lf 1384489) (lf 181426532859980) (lf 8389566517)) (node (lf 10403094675) (lf 1450033) (lf 53332287332377) (lf 3326223)) (node (lf 7969822190145161576596) (lf 4362543145) (lf 9445746397716005191888) (lf 3424597)) (node (lf 123705863954585) (lf 9298023808193998979228) (lf 68727060930661) (lf 1245208))) (node (node (lf 22541666164741) (lf 128104984289417) (lf 1712209) (lf 2072701)) (node (lf 46731190509573) (lf 97318524526761) (lf 122060556427418) (lf 3178789)) (node (lf 1286173) (lf 34638576115739) (lf 129757943210180) (lf 3490145)) (node (lf 1335331) (lf 96718788228421268288241712) (lf 132507057823917) (lf 98967589650476))) (node (node (lf 110512261243017) (lf 129205167055019) (lf 745555) (lf 70926889525345)) (node (lf 117108525670533) (lf 417827) (lf 123709890928845) (lf 3424565)) (node (lf 1302559) (lf 68723570860085) (lf 7047258185) (lf 3375473)) (node (lf 55528088969221) (lf 55531042054213) (lf 70926084202605) (lf 109963645616186))) (node (node (lf 11678236816) (lf 4228259887) (lf 120960574849172) (lf 3252619)) (node (lf 18143619751945) (lf 103366442524820) (lf 123710025195679) (lf 3473729)) (node (lf 35736342749209) (lf 103916399665309) (lf 1925227) (lf 3416479)) (node (lf 125906229502117) (lf 598087) (lf 8892402629997261095088) (lf 1736788)))) (node (node (node (lf 4630585349) (lf 57727112224777) (lf 1679437) (lf 2105577)) (node (lf 15944596496403) (lf 62125695688745) (lf 14564368585) (lf 3408153)) (node (lf 1269787) (lf 35737953542169) (lf 827491) (lf 3359063)) (node (lf 123705863938201) (lf 4362592287) (lf 68727060930605) (lf 102265050841116))) (node (node (lf 40133852274697) (lf 8560118005452542083208) (lf 53331750363153) (lf 114852675792889672658288700)) (node (lf 86321931657363) (lf 106114751766697) (lf 68725718605853) (lf 3457321)) (node (lf 85837127663781805736230924) (lf 104466222637226) (lf 1062977070777794724) (lf 3424613)) (node (lf 11476983971) (lf 96718788228420168508112928) (lf 130307497500845) (lf 123156845821996))) (node (node (lf 900812294652559497) (lf 59926672416781) (lf 102762974726248130400632900) (lf 1729453182927241280)) (node (lf 7822122132367603810436) (lf 33538661720085) (lf 121510330736797) (lf 3359031)) (node (lf 6375858207) (lf 35738221977629) (lf 7047028777) (lf 3482023)) (node (lf 95119098552483) (lf 11953868503918762827780) (lf 70926084202545) (lf 109964048269376))) (node (node (lf 2214731785) (lf 7449468967) (lf 1540282755513466950) (lf 3482023)) (node (lf 84628054252196339615170568) (lf 4228325415) (lf 70925010329693) (lf 3178821)) (node (lf 35736342732825) (lf 139100906021021) (lf 7449960547) (lf 3539325)) (node (lf 8412490009117514285188) (lf 99135754527523827993837576) (lf 958563) (lf 1867876)))) (node (node (node (lf 10000343173) (lf 89464347826474012186542088) (lf 14027432133) (lf 1908921)) (node (lf 46732801122323) (lf 62125695672361) (lf 123709622395033) (lf 3522841)) (node (lf 87421711769747) (lf 101716973658265) (lf 59930162274341) (lf 3490135)) (node (lf 123705863905425) (lf 106115691405487) (lf 68726792233005) (lf 138548935098396))) (node (node (lf 9740205143287027277828) (lf 32438613270563) (lf 123709085524113) (lf 141304224653501)) (node (lf 117108525670547) (lf 106114751733905) (lf 68725987057741) (lf 3244331)) (node (lf 103914654638229) (lf 104466155389082) (lf 7449665575) (lf 3359079)) (node (lf 29139809902627) (lf 7121298999747529801888) (lf 9298240007367613317292) (lf 102266661453876))) (node (node (lf 9887797112474236461060) (lf 103915728511147) (lf 102762974726246480931749908) (lf 141304224686305)) (node (lf 204823) (lf 93091568007182266614972436) (lf 8265136760400524181660) (lf 3522871)) (node (lf 14966595743) (lf 68723839311901) (lf 132506789388457) (lf 3391859)) (node (lf 125905692565667) (lf 125908377215173) (lf 111225344864161882050265136) (lf 131954281152576))) (node (node (lf 11879456905) (lf 12819243183) (lf 1777753) (lf 3178761)) (node (lf 88520954912905) (lf 1396149973103820822) (lf 106389051217826615441096736) (lf 3457353)) (node (lf 35736342700049) (lf 106115557073053) (lf 16040943787) (lf 92369177608216)) (node (lf 1368103) (lf 114912455598217) (lf 1007699) (lf 1368103))))) (node (node (node (node (lf 1335429) (lf 385063) (lf 972891882211803272) (lf 13651140117477859147826)) (node (lf 1204243) (lf 12819226791) (lf 6510288921) (lf 3211535)) (node (lf 119307817394313) (lf 4362543157) (lf 141302345474209) (lf 3342667)) (node (lf 106113677910173) (lf 139100905971869) (lf 68726792478821) (lf 116558433779736))) (node (node (lf 13221666949) (lf 101716705222821) (lf 13758931085) (lf 8389615675)) (node (lf 46730922074117) (lf 62126769446929) (lf 8255152219) (lf 3490077)) (node (lf 120409073901723) (lf 12416524441) (lf 130307766132933) (lf 3375457)) (node (lf 8265006124671624773784) (lf 35738356260913) (lf 130307900350637) (lf 116559507521576))) (node (node (lf 92919001391241) (lf 129204227498147) (lf 1080987069898653840) (lf 140754468700348)) (node (lf 117108257235077) (lf 3959857203) (lf 139103053766869) (lf 3326257)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 1612349146315407398) (lf 3211631)) (node (lf 55528357437477) (lf 1613893) (lf 16108085422) (lf 131953475846196))) (node (node (lf 1302673) (lf 8707655931444491223180) (lf 120960776315076) (lf 3162371)) (node (lf 10604445847) (lf 103915996881045) (lf 6510338079) (lf 3375425)) (node (lf 14966841503) (lf 106115557187765) (lf 16175145129) (lf 3219847)) (node (lf 99517145063557) (lf 954875284611965060) (lf 141303419117745) (lf 123159530176596)))) (node (node (node (lf 872488965) (lf 22542605918217) (lf 1925325) (lf 7852564565)) (node (lf 10403111059) (lf 26941189365801) (lf 48933972287513) (lf 3178773)) (node (lf 7969822186296669536392) (lf 4362543129) (lf 9445746397716005191840) (lf 3473749)) (node (lf 123708011454623) (lf 1564735) (lf 62129722662989) (lf 92369446043676))) (node (node (lf 40133852209157) (lf 6789194545579406164104) (lf 62127843418185) (lf 68727731888189)) (node (lf 46732801187861) (lf 106114751783085) (lf 1810525) (lf 3375401)) (node (lf 51129505521677) (lf 94902964506261946789871642) (lf 129757943210148) (lf 3514795)) (node (lf 87650737709102135901454371) (lf 96718788228421268288241696) (lf 139104396091565) (lf 102266124582956))) (node (node (lf 756688309946753156) (lf 129205167022243) (lf 679955) (lf 70926889525313)) (node (lf 117110136348821) (lf 417811) (lf 139103322218709) (lf 3473717)) (node (lf 4228128799) (lf 33539064438813) (lf 7047258153) (lf 3408241)) (node (lf 55528894341157) (lf 46734143692805) (lf 62129856946257) (lf 116560715481146))) (node (node (lf 1187857) (lf 7449485359) (lf 990910679573102740) (lf 3326211)) (node (lf 84626873552489231146975240) (lf 101167217803412) (lf 14967062686) (lf 3506497)) (node (lf 53328528793625) (lf 139100906021045) (lf 7449976939) (lf 3441021)) (node (lf 125906229436549) (lf 1646665) (lf 9445818464106941382832) (lf 138553498501216)))) (node (node (node (lf 2483200005) (lf 89462576903014139050622984) (lf 6241755205) (lf 2105561)) (node (lf 29138736029715) (lf 62126769446959) (lf 119311307448473) (lf 3424537)) (node (lf 32437673631771) (lf 106115288703145) (lf 876643) (lf 3408215)) (node (lf 106113677893777) (lf 4228341807) (lf 68726792429645) (lf 105563585773596))) (node (node (lf 40134926016521) (lf 8560118009301034123400) (lf 62127843385361) (lf 114852675792889672121417788)) (node (lf 99516071190675) (lf 97318390276241) (lf 53332555767885) (lf 3506473)) (node (lf 121506840682651) (lf 104466222637210) (lf 7449944163) (lf 3457381)) (node (lf 93469629776035) (lf 106115557105825) (lf 139104127393965) (lf 131952938975276))) (node (node (lf 24740957921293) (lf 90671650296583557193433100) (lf 102762089264516544363790356) (lf 17249050865)) (node (lf 1237015) (lf 93089501971846011145191444) (lf 139103053717661) (lf 3408183)) (node (lf 10805829787) (lf 68723839311925) (lf 62129454227497) (lf 3506545)) (node (lf 99517145063587) (lf 117111747322053) (lf 62129856716849) (lf 116561118134336))) (node (node (lf 3288473609) (lf 7449600047) (lf 1540282755513466902) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 3825524759) (lf 53332690051105) (lf 3375433)) (node (lf 53328528777241) (lf 106115557138605) (lf 8255299691) (lf 3383707)) (node (lf 8412526037914533249156) (lf 99135754527527676485877768) (lf 958547) (lf 138554572243056)))) (node (node (node (lf 11074084997) (lf 89464347826477860678582280) (lf 14832771277) (lf 1777849)) (node (lf 15944596496389) (lf 62126769446957) (lf 15101272217) (lf 3277083)) (node (lf 102815008792731) (lf 12416622761) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 123708011454617) (lf 106115691405471) (lf 132507057873125) (lf 1277980))) (node (node (lf 9740205152083120300036) (lf 10994736881380318601250) (lf 132505178546321) (lf 141304224522429)) (node (lf 117110136283283) (lf 132504104607913) (lf 68725987057693) (lf 3375405)) (node (lf 121506840682645) (lf 1548349) (lf 1612349146718289990) (lf 3408231)) (node (lf 55528088969251) (lf 9445602264933595545776) (lf 1957999) (lf 105565196386356))) (node (node (lf 95118293082253) (lf 130304007577771) (lf 102762974726248130400518164) (lf 17248952545)) (node (lf 2080563219) (lf 93091568025196665124454420) (lf 9298167940976811278492) (lf 3359035)) (node (lf 10671579287) (lf 33538661785629) (lf 15638241481) (lf 3539315)) (node (lf 125906229436579) (lf 117111478853765) (lf 111225898279995991730552880) (lf 138551351017536))) (node (node (lf 14026940553) (lf 16040468655) (lf 6510288981) (lf 3211529)) (node (lf 101715631349909) (lf 1396146674166186006) (lf 106390194929471084095537184) (lf 3490121)) (node (lf 53328528744465) (lf 139101174472877) (lf 130857723322538) (lf 94568200896536)) (node (lf 2751782947) (lf 119310502109321) (lf 1007667) (lf 2751782947))))) (node (node (node (node (lf 1335443) (lf 96218610196643) (lf 1044953874296242312) (lf 8389566565)) (node (lf 1543675923) (lf 16040452263) (lf 5973286937) (lf 3244303)) (node (lf 6789122479188201341064) (lf 3825639465) (lf 123709622460577) (lf 3375445)) (node (lf 123705863954589) (lf 139100905906333) (lf 59930565189677) (lf 123155503644696))) (node (node (lf 13221798021) (lf 97318121808009) (lf 15906611405) (lf 8255266875)) (node (lf 46732801155093) (lf 91882494582086001678942224) (lf 14967087323) (lf 3522845)) (node (lf 120409073868947) (lf 864792845361676440) (lf 128108474179749) (lf 3408225)) (node (lf 8265006124671624773776) (lf 70922862583857) (lf 139104127639725) (lf 138549740404776))) (node (node (lf 110511187435657) (lf 129205167038635) (lf 696403) (lf 139104060407996)) (node (lf 117110136316053) (lf 3557187603) (lf 121510733455517) (lf 3375413)) (node (lf 8117414155484147122316) (lf 33539064504365) (lf 1908841) (lf 3285391)) (node (lf 29139809902597) (lf 46734412161093) (lf 16040935598) (lf 1474612))) (node (node (lf 1433745) (lf 8707709976289488437388) (lf 120960776315028) (lf 3195139)) (node (lf 10604437650) (lf 846777897163456660) (lf 6376087583) (lf 3408193)) (node (lf 1318945) (lf 106115557187757) (lf 132506789159081) (lf 3375485)) (node (lf 125906229469349) (lf 1026932878649892996) (lf 9445818464107210014928) (lf 125358553464916)))) (node (node (node (lf 1409359877) (lf 26940786663433) (lf 1925339) (lf 7852564533)) (node (lf 84672462880915) (lf 35737416622125) (lf 53332287234073) (lf 3326229)) (node (lf 7969822190145161576584) (lf 3825541145) (lf 9445746397715736690848) (lf 3490133)) (node (lf 88521223381137) (lf 4362592315) (lf 62129722662957) (lf 94568469331996))) (node (node (lf 40134925950981) (lf 8560118009301034123428) (lf 62128917192781) (lf 114852675792889672658419804)) (node (lf 46732801122309) (lf 106114751783081) (lf 53332555817045) (lf 3408169)) (node (lf 85837127663781805736280084) (lf 94905178124558541550665770) (lf 127558718357668) (lf 3375461)) (node (lf 11208532131) (lf 96718788228421268288176160) (lf 139104127590605) (lf 105564659515436))) (node (node (lf 900803498022609028) (lf 1053937981860438178) (lf 1744981) (lf 70926889394241)) (node (lf 117110136283269) (lf 1482805) (lf 123709890928797) (lf 3506485)) (node (lf 4228112407) (lf 68723570860061) (lf 7584161865) (lf 3441009)) (node (lf 55528894275589) (lf 55530236715013) (lf 62129856946225) (lf 138550948364346))) (node (node (lf 1140957193) (lf 4228243499) (lf 5973270551) (lf 3350935)) (node (lf 84628054144109948558278664) (lf 103366241058964) (lf 1843297) (lf 3522881)) (node (lf 53330676293663) (lf 103916399599773) (lf 8255283307) (lf 3473789)) (node (lf 6641602578041397330052) (lf 99135754527527676485877828) (lf 9445818463007429755056) (lf 1835104)))) (node (node (node (lf 4630814725) (lf 89464347826477860678582308) (lf 7315497029) (lf 2105529)) (node (lf 29139004465171) (lf 35737416605737) (lf 14564368537) (lf 3473689)) (node (lf 32437539397651) (lf 106115288703129) (lf 811043) (lf 3424599)) (node (lf 123705863938193) (lf 4228341791) (lf 68726792429613) (lf 116558702215196))) (node (node (lf 40134926082057) (lf 8560118009301034107016) (lf 62128917192721) (lf 114852565098911132447113276)) (node (lf 117108257235091) (lf 132503030833321) (lf 68725987057749) (lf 3522857)) (node (lf 103914386186389) (lf 855787295844155546) (lf 7047241799) (lf 3506533)) (node (lf 1351717) (lf 141300197728433) (lf 8855504637150434525356) (lf 138550008840236))) (node (node (lf 24740957888517) (lf 90673421238059478307651620) (lf 102762974726248130400632852) (lf 17249050849)) (node (lf 1677910035) (lf 93091568025198314593337380) (lf 139103053652125) (lf 3473719)) (node (lf 10805829783) (lf 35738221912093) (lf 62129453998121) (lf 3539313)) (node (lf 125905424130211) (lf 125907840344261) (lf 70926084186161) (lf 123158187999296))) (node (node (lf 5435957257) (lf 11879702699) (lf 1540279456575832086) (lf 3547567)) (node (lf 84628054252200188107194376) (lf 4228177943) (lf 70925010329681) (lf 3408201)) (node (lf 53328528777233) (lf 106115557138589) (lf 16040960235) (lf 3342721)) (node (lf 8412526040113556504708) (lf 99135754527527676485861384) (lf 958515) (lf 1966192)))) (node (node (node (lf 13221568645) (lf 89464347826477860678565896) (lf 15906513101) (lf 140753059381432)) (node (lf 29139004497941) (lf 35737416572945) (lf 14564270233) (lf 3391773)) (node (lf 102814874558611) (lf 12416622745) (lf 107598678076773038304280612) (lf 3211615)) (node (lf 123708011454609) (lf 105565935485086) (lf 139104396091627) (lf 98967321215016))) (node (node (lf 92919001325701) (lf 96218878664867) (lf 132506252353681) (lf 139104127525053)) (node (lf 99516339658901) (lf 132503030800529) (lf 68725718556701) (lf 3457325)) (node (lf 121508719763613) (lf 35738222026805) (lf 1612349146718289958) (lf 3457383)) (node (lf 55528894275619) (lf 9445602264933595545760) (lf 7584211051) (lf 109963242962996))) (node (node (lf 918820095555379332) (lf 130304812916909) (lf 121510599237829) (lf 17248952513)) (node (lf 188435) (lf 93091568025198314593222676) (lf 9298167940976408625308) (lf 3522875)) (node (lf 12819095707) (lf 68723570810925) (lf 15638241449) (lf 3252619)) (node (lf 99517413531813) (lf 125907571875973) (lf 111225898279994892218925104) (lf 1572928))) (node (node (lf 11879587985) (lf 11745452199) (lf 5973385289) (lf 3227913)) (node (lf 101715094446217) (lf 1396149973103722518) (lf 106390194929471083827036192) (lf 3539273)) (node (lf 53330676293657) (lf 139101174472861) (lf 1941613) (lf 98966247473176)) (node (lf 3154452519) (lf 128106595131529) (lf 811091) (lf 3154452519))))))
set_option maxRecDepth 524288 in
private def p311015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150446a83f30a420bd407082f7002206a2398c5470ab215943f987a90392144c1e58201126e1cc24a6c609096e115a1d4c30d071e0b241d4894b903624ba4a4c563128f126430f49458bf6115a4a1c2c30951250606c80d70cd520a61a28828927f072416182da927b12dc3f748f5876605cc3ce4891879623d2359c8910d6524ee30486371273234422b49378a821dac39e493583b2242a499c1c90fe524ae2b2855f12561fda498c631109f213c2ef492f81b60bea496c52b1257162c3f948a18abe14ba15cc55307d61502156c2b9055a01aa39ac8a10e69242e1ba82e8891f123c485492991261a62493c5ab0ab214b234dc7610d29099e13387b88cef19dc34d46858d0a018a404c8070ded19e633c80db101124962ae8563121e1fcc3fb86eb0542248e47986738ce61aca338c6710d6223ca490c2c910e509de13b8250923f1d84358491d83ce0c54174487185920e3c10088f910e2087208bc1170d61246e218850092230d0c48847038e06102a488c17307591cc630687090e62244248cc6b30ea61a5a420c8410e11245e44686ae89e30fbc22984f108e513d627a80f0922b122c0bf80f0921b12e448649138f7207342a385130a41244629085ff08b12436244890c921f158c2b487f70f52194415083b2921b0f2c22a490b82ea00dc07b490982ce05cc0bc878b0fde127428849078c92195c1d981790fdd2416053845892070d041d549018a5a1fca47fc72d0d3123f608b86948d971b2c36686710ce61db439a86370bf2147a0cdc18b033523ee2ab843107e923e610082f891ef0a742c9864d105123d6289851c905318941c7863110520eaa479c54d0402085a478c2010aa6086a477c64f02fe215c31848ed898a11aa236c4cd092211b20fcc7750e2507c60f8800503f112a6305835f05ad04a604584a9025123ae1b282e88dc31a243a386e091d3157c0f482328d1b000405886650ec61a32473c3790c8923960f483e30a5d238e0db82d691c320643b348df856201aa46ec07f04fa01aa46dc2c5067e0b5a46cc5130a3d06a617d82f901be0814101866a834b069403281a88ae715b42b9851c91af111c23a48d587e601dc1f748178a42205c16b48d3850e09f411a48d18eda1c2e3b0870a9147055c45148cb8566232a467c353060a21ea466c5fd0c6521f61ed852a8e03077c17780b90012090c19c46a58e02102a33ac6750d4921ee43d83b30bee21f2465c1d3045923261c68334912f0e6c44b48c782aa22e619a833902b222e209bc333026e0cea2b8c3250ad222ea12ac25504b215c411e48c5863a0bac17480b91009227e18e8849019a227a461c351067e1eb20d7c235035e08da437c86f0e7522fe24b88be918320f422c48bf8182043245ec2b703c608da45dc49f0c3d1f9e3f387c10c1a1f0a45cc28100d522de1c181d905dd22d60f588b38b6214b234fc76b0d3d21ee1d9887b05bd22c62d4852c8a1708e42be41a18a1614440ad81a0915f108c2108640915b0e0c17448ab893a21da454c40708120f5c22247e78c1e18443f3489f913e0bb2453c6250c6520864108520913b22741f448a58c3e179420448a38a12069a450c7530edd227e40282e5011d10961ed852e80bf109402f489d8812101c1ea84449137067424e810e9133205c290442984c2098c214805e912f0e7403548958e6a1d4c38648938e5a1dc213dc27b02b201aa448c6730d99223e24f87328d4f19dc35346bf8ea61afa446c76b0e61222e0ea82e8911316b432143e98812101c20d83e8910f19c4394488586c212f40994883888e1162351c6bf0ea61a8a440c0b505d521fe2d8864290fb0b5443dc8070dcd125624a80b702191ae63b286b890f313ac25548778cae187a399c6590c3d15863b087328937126c0ce810e8637158418d81e7046521162d1884490eb0c742af861e90e70e3c40e487190321ab2437c7750e9521b6078886b8da61dd434848698b8216fc433c06308161a143b2870090cb1bbc1d94863878a11a2430c49110bf133c23348598922216242ec4d50c89216e08980d5011d2166266846690af20a41d948558e5a1caa429c52708d113f627e88518ed21dac393484f904e1d32426c0bd05d5212e31d82e88db719dc36d484985d20bac05e8804908f05cc1d948458b5e1042368c6770da1210e07986c98d9221063b58692907f0b5c229883d905a1b3a3acc4bf0c65066e0cd806a8cf71d64302403d80c600f434187630cf520ee06682ee8d170b2417e466f80c619bc345483983820b5a41bc35f039a0b5a0d9c1b30411067e0c6819f00d520d61e28458906716ac0f5852c9063072416b482f901a1db2416c6750e1d20ae0cd849d0a1d20a637388278ed61da2412c379062a0ef2411c513038a080428f853f10431cbc40fc7750e752076185829704020ea417c881b8dca20663ba86d2822f1d843744115826604bc02b8117022a19ae00080630cce1d943424669800219ac33448178d9a20563a987348ddf19dc37748138ed61c22408c001081619a43af8702901f1334320480d8ce21b2a405c43f057e17b2404c6d305f5201e3b586c8832f065c0c3806a900b07540f28008900706c4004445d81b6121423b445588aa17d422e44d78992135c2084801840a170429f47ff81c213941c984750c060bea3fec3db08c91fee182830d0efd) (ReplayFast.packedGroup 6 0xfac056861107ea202416c46ed900a1f1c16184bd0dda1a8423387eb015a111c16c84df907a115a1d7c10301f60414020815502ae059c26f86990ff20ebc376c60b083b20143e343af8052059c02084ad0e5613bc20e83ae89bf00a4256872b0c3e13bc1d184df0dd91cae3f185470aca1fdc21886510a021ca43b086f90aab0fac1fa441d820604141d181550c3e107426fc6630c7a155220ec103020a12b401f818301f60e8c020815502ae01a403c86990e56107421384df08d20f9c40285ab07160e3c482472b820a040c34c87f90c3e03ec02087e302aa055c11385e3056e1ee440286a10a5a1f1c3f9854b058607342cb86cb106d0ebe2568103030603ec08284ef008205540ab806900f2059c37685650d32200c453861f0ff20a2c11382b70c920ebc3dc86e70ed61da431c87058b2e2402376c7e30fee10c432885010e561cb43768704914f159434c8803083b231c206841d114d231e26e8441081e229e2e385ea9007159430f86490d321fe4256857f0c721da43b586e70e0b0eb4350c805060a1f1a34cc5650caa187a34ac3cb0fe515561c788c90fa1102e31284bd0c650ff618a82e6876b0cf4020807901f6060c081879d05ce0d5c00e87b903be0142195c79d06a61f7a172c3550fbd099e1a4833f0f3a06143ef413b8e0a102a020c13b0ff201a402087df033e1fbc0c2879d097a06243c5815502b2055c0b3802904ce0c0c184830f0f8e1ea40218569100a024424280db01de1a64396877105ca0ba41da83b90412187c003849301a5099e09d87f900d201043ef819f0fde06143ce84bd03121e2c0aa815902ae01e40b38029090a036c07a86910d321a543ba872d0ec21b4c3b886a104ce01342b4832105e21f1c402809105ca0ba41da833d06ca07ec09787d105fe0cac17e42e583ce089c17281df0fe60ef419a87b90c921f443038363114d0ed611783b505d10bc630582c3013e0d8446142678036007402187a904020bf416187c706320bb2020c13b0ff201a401483fd0f52080418585550036007400f801900821e2c06d82f10fde193c133833d06aa0bbc3e342f182ce12640cb84690f3a1fac3048481088e028425f82f101e9099e3c580db0746059c2778485034a03d434886990eea1cb436986ed0ee20bfc17e890f07660e3c2fb85fd058614bc14587d10c621f1c3f9836b04cd15563d4830b07461fe40aa815902ae01a403c8167009a03ec0c1819b0206023c3ce87ef00120d6c25e864f0aaa1b9437387750ed61b4c3b488cd11f20e3c3e888c70676090c40182ed071523362fb88cc8aab0c2c1d983ad052e0e3c3dc87d104860cea1fec13b0ff2055403c81670052010c02585690aaa1e2c18680db122e11ec249849907fa100430a80f50fd61fbc34c86090c9e12dc39686ed0ee20ecc31c828b0afe24b42f787f6922f1e2c1d1815502b2055c034891705860b243e387d1063a231c19d87010c3e20141b482e503660694117865d0581245e06d830d02aa055c0b389170f8e0c7430f8649100a024407686910d321dd439686d30dda24bc17e83b3071e07ec14587d1045e0b944634805811e2014176491781b60c340aa815902ce182c49087eb0d92024404f84670f3a04fc0c383350fde1f44327838f122d1b2616c86c901d9248605384811185245e497890790360eb2459c48b014e230a380c36b1189155619e835506b60d641a287c70f3a1ee438087d089570da417742f19082115a10fc1c90aaa087a0d0c0f511fa0eca0c6c5130a9a23cc48b851e827701a403c8167005204ec02580fb0306066c08181890f521e743f787df031a1f1c17882eb0fa20cf41c189210f7106361a98311031a19543fb82a1120e1ba43b086b10342154410f41a1836e07040e487b90fe61574459418d862222ec2ae87f30392249209dc06900f2059c014878b12be04ec24c818d032e1f7c3ce81a10fd6028425587c70c220c4c1a982c3118512ae03c813b031a1f7c4af878b02ce00a406d830d01ea1a443ba86d305e21f44164896085e30db4463413b82b201e409d87c70956013400d801d05e11c263ba86d305f912ae18e84ab034a19641bc8825044e0ba209dc13b0fd6257c223878b00f2059c0148611014e0b0c18480f711861a64349833d0e5a1dac367870908ae12b432286590fbe0b14482c8c70fa1230e07b86c905b10bc6461831906f20bc2461c1a5070a0bba44fc3190e650b16162833f05b112ae1c288c482b71844482413b92be1e2c0aa815902ae056c03c81670052124c255895501b625941ed801f07aa1fcc026841112c61f7c0d2830d09aa227c07a84670f8e1a64048813b0c1e0b0c3968647066a1b3c2d388c305b1259603c846508d2135400d81a5009a258e190873292c30e3c4974955892625542b48469003601324afc78b12be12143f7495f88f61e2c0348079031a065c0d084810fd5068632b84cd03420fec23244ab898a12aa4aec94d11a218ca4adc34b114d25661d6838f0fa1099e2bf859704cd255e394850092ab007c1ff804e92a7181c2fe86010c6e1cd428f4951888e11fc1e58459112a14724a7c36b05d124b62bf892c926f127c2b4804b080d1cee2a783cd05ee150429e82030b7e204217bc5150a2e20420d4c3eb088e152c28983cb08b21c1c384870f0eea1dac39686d30e261cec37b873708ee)) (q (ReplayFast.packedGroup 6 0x1efc3e0838f05920d3414b875e806f1d1c3d287c9006e0d343e74037806e07f622a87c2806f1f24164830f08f61e6c050803709321fb425c817501b603c434886930f22206434f839503fa0bf201bc30f08f6123c41787e10fba198432f87ed0fea155c01b448f8f861fe201bc03701420c3c25c8175091e1a44349869710321a7c3398133103a01543d847c38fbe19141bc87c68f6304540ffc39503fd1e9614b834108f61e9424c87b10f261e640bf83a88f630a5c18780a102e620123d2c29706820c3c23d87690f621e4a109c7470f4a1f0c3ec87db061e120410947db8f3e1e8c3a987a68fb31edc3d587518ea61eba109c75104251f0e3c4877f0f7f1d4c3c14751867a1f241a687950ea21e6a109c2130f7d1e4616486910d26206434f82f903fe07f609981fd00aa0452109c7c904261af63fc84558cb21f7a109c2130f221e54473879a84271fe405086410c8a036c41b857f0d221af4383872f0e9603cc07882130c3e151c2b1855d08aa0de43e187e7038a236222ac7db05361f62109c0290afe186c1f48407081216a41e2842b1046115414d812d0bbe084c12c47d98fb20714306818c8f7f1f243df87cf8f221e543a9879a8f931f243e787530f751efe3df87f88fa71b6438784768f7f028441780db106e1a4407980370fa6239c3df483781b60b2440c820105f920be05086590cae19543e987d70fb612e40ba848f08621a6c4ab48238fb60c643e2481d83fa06e410d47a58e8e0d043e087a50f821d8c240877a8ec71d8c240877c8ec70a5c24087630f011f06185830d0ef50d063e0878f06821e4a3d2c7a50f1e1e4c3bc878d052e1ec6164838f12960eaa3d2c7b10eca20243d287ac901302840b98297100b0ecc374869b1007036c0784761852e0b241a087608fe314bc29687cb88460f923e0c34306ae1eb23d8c7a10ef61e961648797871e1dd64a589108ed302840b98769071e1eb43e58297006e0ecc3b5c8fd01ed1da61d686e50dd2206434d80f101ee00ac01b80310f9607fc164894103fa0be23b2c77d0f020a5c3b1c2c90ec30e3c3afc3ab0ebb1b943adc81911f11d1e3e687c10f0a1e943f487970f621d1c3ea875386f21d4632c86448e8f0d34164838f02e620720ffc2c903fe0be20aec37906320baa046c15d011a039a39fc23101fe08ba111c2950b06219a084c1fb05fa0354084822302151cee161871b05b21cc640386d48e5b109c211846a8e271c4c19a472b824a130c43c412381c6048c047433780d6047419b471b85860bea38bc2c305f11c4e09380088de322a444e46e38ac62292369c2c90da5000637180008d8b1b8c362468f8dc61a3a352c7650d49199e3b2866680c71d8c03146b78de21ada360c6f10d811be63b086f88d071dac341470f8e5a1c6a37ec72d0df91bee3a987508d531d4c39f46878ea61bea0d6c775035918163ae86048d071d6c30241ad8d5206b2031c68300c519b63438062800319b400046ed878e1cea08ac34d022911b6150846c8dd7183c48946e18c1a254236fc30b10e11b2e30386ca8dbb0d6447b46d3868221ca359c54d104511d624084748d630c8c44745678c0e20da0cfc567033d1a86305895a8d130204451431b8ab622f2141c323113509fe025831a836719744a441a984fe06ca09cc283035104a609c812888eb111c06d8474883b107403146678cce000233fc6f10dbd09ee3ba86dc80ff01fc13d467b8c02147a332c7750cf5177649c86328a77091c199453383f608d21d0c06700ca0e8226bc029021111b614982a307330e643708062883b1d1c34443fd85b61acc10b43b5888e115a1d7c5ed0bde109c2bb8410865f0f1420143138c4a0cba178c70f112618e2173c44708ed099e2cb85930fe106a62bd824e833f0afc0248234832f112c271847283171d8c332800082ab18e441782dc828f1d7c33f41038a9e0fac1f7847300a707e437a4041910e1c5a00cc0410fc6006424187ef0316121c3c540198032010409f815502ae01e43ef818900a60c8420e8159008204fc3ef81850f3a01e40c48053009e0074081801f0f1601a40cf87ef02ce00a4161809f06120bc40d488c30ff21fac30788ed0fe6157c422853282070c8419e83fd0f8e0d841ae87f90f72196415983bc8033010409f8079020600640298183076a1e741a987c6827f01e400d80fb009d006619e804102aa056403c813f0f8e099c1a8835306aa1f443dc879d0ff20cdc0c18247009e135c00c8146827f0cf40208079076a0c74027801d05cd040e020806900f2059c01481030fde065c0c5879d0f16013c029801b003a007c18887c7013e0c4c16188c305e218443fc846d0fd5040e02080790206013c029801b003a04fc3e38311863a0bb20d4c611116504fe014815902aa01043f181030f160e8c27781a500f2013c00d801f06260b0c0b383eb01b603d434887750da61c4c17d8477071e111c3e887eb066a04fc235410380821f8c03c81670052041407d818302061e741d78051003a007c17687c7062214bc23487f30fd61f9c16180ad03510c463d487e306221fdc23487eb07d602b439843118ca20c442a3843105420ecc37486eb0ec21d4c35886f90ea208741fa853b0bb90ebe0c1879d020603ec08280410fc605540ab83af005220143e382c30dda1fe434c87f70d4210c423387eb0a9e) (ReplayFast.packedGroup 6 0x1d3c1fb49418dd21db449c816e8eeb14743ba83ee922f188c0cb89170c6503760fc881f0d0e205406e49398c4618ca26bc2c30ece1dcc40c86ef0da21adc17e83b305b2087406a81670122135a496c64d0bbe213c4988757096212ec31086ef02dd0eae409845282df0eac1d9816f072206044334925888e120c1f587670eda07e440f870b08ee065c2a0845301be0f34491c3c705ed24862ac861e90cb219437f4917904e1c52489c04109f1243e27284e310cd242e354870c89130a84244467b812212b4233421f8b16072410f86af100e223433d82d691b3162c0e488d8909f213c31c42738b2618e206ec3cb0a96144c1f588910a42065c46a853d0a8216542c281cf037e09cc06e49038b06240a482c2950446219c481c6210c61240622384b712b923de22380a7129913f627e863291db157c0f1822e91bf215439b45558a9e1552020c04108e5237606381eb05d9235e39a8638918f15d433248c38ab214ba45ec3c50a39061e2f385ef030e237227fc43109fd21b6436871a8d03077c456405b80c61a0402d484b83ce212c29648b3878a14aa458c3ef0a7a207c37a48af81aa043a453c1b700520a2c11648a58bfe14f2451c0c508d2007c086489d8ab214ac20d827d8bde179c13e85c6913714ac29688af004e0f9244ac2c3014e083c3a948939062248c3664831858620c2447c1b705d9221e17e886b01e5220e223845708e6204c38a44c98992104243cc8690c851cc639882fc81ef13342488657033a0c8c28887330c82119442c841f0a4a0fe407b4873905a1b62438c89508a521a62d3841090af05cc423c457108203c2401c7110cee200a422c3db10891d5605a8008891312e421884890ca205e43aa47f58c8619142d387f4908b16a4295483783ba1092417c37912391fd626287f4904705d4078481d8b52190a40dc70f0e811d7618e81e705d9045e479811707651d5628087550bbd0ec63ae83b08c7b0c742b4861f0c7a0baa408c31d0d31202630a86408f4f17dc2fa820107d61e9a402c81f0a811fd626884108ab7156c45847ed860a0e4c0b7881b0e2d05be1c9816f07591eee1aa83450f750d661a283588fcf059c08847e18c12028425f8939069d1f3e0f3852e8f9b0c743e7476b814621ec1d980110ed5004e00880130f991f6e08f83348fb30afc46f47d3805a19aa3e7c1df06d20ba23e6c8c105b51f2615082010d221a5c40c881f0ce6200410e803112820bf417f87b507261a123e1c4cf0182119a3e0c6a90dad03de01283e6813b00ac04e80f68f7f112c226881089cf11dc23c844d0cd2139a381c24d0369139e38184e70cd90376433870309ca19a406e88d68f6f071414d858f03191ed616582cd0ccd1eb642b863880a7143428884e1085611cc02983f48f270e4c1c8868486b30cf41aa835906b61eec3d6879305d207643c4c78905d51ece41c81c10d9a19cc47847698b2e1da20fec76d0e1612dc3048447076a12d43ce809103f91ec622c884101e51ebe32e8439093214423d5c55d128d1236246844707d6036c3d3c7d305f91e962408882886f0a8442343b589020ed2217c5df0bb210dc21788688f471be43b647a190ae18ca1cbc397072a19b23acc27304da085a1a7c625069e1d623cfc5ff0a811e6e0f5890a8f3306ec333416d87021e7206cc16d01b203d2313c377077d10562fd86270c52105409d47978b7a15f23cac2a30cd91e462d486408f1f16d4208478d85360a843d74789817203240044781806205ec07b477f868605e41d6477d842e004410e465b86f20e143ca44a38fee196c3f7441588ae105422c416b8f721fcc2d8864682a305ac0a880f0889311242518456804300843d4477b8df61b323bcc5b10c811dd644686f68ed3071428f476582fe05cc3cc4763902612d23aac8550ea912d624580a10972115a257c4af096a04ea3b0c8550a01008601087f8841f036c223848b0d8e1b3c0fc88ff105a083a3a7c6f90e9d13d62898540841f11d427a845683fb0ddc175402180421f42096c73105b50086010878b03fa1fac22a86410afe191419e830f0592184405387530d8e1b3c366881911fe20b435f87df06fa1ee40e08761061e120406d812d05fa03cc1078258835b08ec28b81ac8ec30dfc3ce412d8902111c06d8457025a03c23afc29900aa09623a8c6b70dfd008601087d1067e0b0c3e0878b0ea21fac3a9c611014e0b623a8c38f0e8f19e436345578eb61b1a010c0210ff1084e00481d905d100de34386968043008410987d1006e1e2a1a0c149001100de1c387c1006e19120a4c0b905d500de32a8657071e0b24497838f10321b943f787510fed008601b8341029200843dd41498f821d4c2ab87ab00430e14064814900420bba2abc38f05921f042ab43418f820d043a387930f5a1f343c0876310111d1e1a087c10eca0e3c16487610eea1e3a01bc747006d155e4a585568e8f1f043a387538efa1d843c047478f821d1c32b86550fa20b241c7894b0aae1ecc3da875182fe0a841d847478f82123c3d587610f75155e14b8902891f0e1432242138f161f44109879c806f00dc3cf87a10f1a1e9c24787530f45123e3bd821385921f043cb403784261d1c01b87b70f561df43a8830f0f1e02843d6847b06820e3c3b4891109321ba43d9869b01b6245201bc213006e1e243c0877f0ef2))) (q (q (ReplayFast.packedGroup 6 0x13c033880b087e171c2bb85ee8a0f0af44b38507087e0f041428209000a013c0d744f38e5e15840fc876d08f218dc27986308fab192c32687d68f8b0e0c32146818e1e1cda27fc4310c961a02020c90f0f7e010427f47718b16144c3b3876d0ede207c37c85610df615041fa896b0bbe07ec453419587d610c4427840b0ece1db43b8881f0df2215429e819507ea140427c85bf00e6243a3c3c6070f05196e25e81790cb51e0e2348467078a12b428e873508151cce234846708420f9a340c175097a196e2808851081518e6117807b058118d62908091111d17c62fc85fb0a82206c23b45b78c6217ec23b44fd8a9e24c4318828b0eda08dc37c80290aa9136e40286f4881718e42f88634862b189449d42718f161ef40d1c0d30f1504f624c887680b709c402d40d383460c0c2b480d30c92187c24984990c92172418187ef01de192c3fc88e706f21a040ae882f0c860ba4011842703aa196c00440d3861a068c2e485690606034c3ef86bd0ff2115447383790e66190c213891d09261a0417485b703aa079420780090292136a069c30d03460c0c0698569027a1e0c3ef86bd0fd61fbc22384b70fca182417482eb123a06dc048839b0fe504f618185690926187c07787870d7a04f43f787f30c0e162c2a48849067a0ddc1b2879d0fa205d425e840b0c4a13f418a876e8d7b15a424c89568cb716dc0a4840f09b5100625684b90cb6191218ac4e509c61bec21742f18c12028425f82f108ad0a261e287a48347241435e8303033f15a430f84990fbe1fdc15e831503aa1f1411a819f080217b42f785770b8e01a414481a28f8b259c104843d00d20a140d1c3c1077a0ddc0d14315857a15a430f849909260c543ee82370086251235ec90506011a9e077878a8bbb18242ee4623805208da03bc077007917f63fb86550ff10e6e2c5896b0e6e1584416876d113909ce30581b70e1a1c2c40a876d12d61fcc0f187b906be09ca180c7fb0fbd034e3c580d30f7904f62b483db10fa1ff42038403084e012449c40d38f160c3409e87c503be079c0f281d501a61e2c0db83010bfa124c1cd80088bfb1f5432c87e8873707f405e863d0ff10c0618084930fd50c063f58649060607f425680ef0fe61ee400487fb0c0e165c426896b067a235a0fec467017a002209ec7c501a61e2c2b4844f06020c343c186bd073603bc3f781df03ce07940ea81fd02790e6e4ab80ee8603185406941fd81de111c32487e482b30a04127413d8c920c0c32f82eb03fa04f43dc800906c602e43ce413d896e182431c82670f71034e181878b0f8a034c077813d0c461ef209ec3770f7903be18687de81a7034c3c587c506121f1c2b483030c3e126424981b703ce077c3f783030c3e11ec3f584470f3a12dc304830d014205d425a87070e221c34385881903f219dc35388150eda1fcc3dc80db08ba144c2cb836301de147c099863700de14e42fe86250601034e3c5830d0fbe04f43e2878b0ad20c0c30f849309320a2c3fc87bd03aa07940ef882506f205740ac80d30c86022c1cd83390af2093a3dec3090f8d0566412837907420f0c0ac81a2827b1f143c5830305161fe418487bd06fe19141e1813d02ba1f1a3dec3030f7a07540f28385068125ae303858b12d3144c2a4851e925308d40d782089203189430489008f8b1f143c547fb8cbe1fda3f2c37706ca1f863ce87e10fa10c0606d830108ea09ac0a983988f7b1fec3de47c58fca15a41458303046e010c014822f0fba0c3418480db0fbe1f1c17482ed067a0de41ba837706ca02443fc87b90f3a1f4431287c50b2624a430f849309322512494c6490cc21fbc25e81750c6a24a407747c5861a1f7c3fb865f0606187c2498499080225144b383090f89259e2f785ed050e15dc2e3494585d20bb41bb80d3000e0824034828503460f023f2c569120a1e2c3c3c47b0fbe12144ab87ee8f0b144c2a4853e8f0711ec3c289570faa12043c147858f0a120424287e48f0b1e1423e87868f7b1ef418487829273255c32f8444920b0c343c548b389021e2a440c569009608da3eec569068b012411b43178c121b72166c2c9068a23e4470863280f708bc03d823282370d841a987dc816702cc04781070236063c035420d862e220206bc0d7059a083417e489d928a18ba41dc38110750b1e0e482c7012a0b6a44cc38d0e351bce259893887a7105c0c586f307a5055e0888157021909b6266826988ce119404883c511320b7a0cac26d04d214fa0c2c19503090c5615e8315045d06160c2806a8f1322cc1f7462383aa1e222c4c3e5081a2272153c64f0daa206441386e5075a088e3278391072619bc03186c3044612c425d890502760a9c31085890c61088e03186c30c6618e431086230446219c2cd82a68a6714cc17e496582fe193c1d949618586029c09687168f770074027435986b20c743dd48438902036c16180a710861d4a4afc8cd05f92576033804e920718c431c89030c4612ec43342238b22088a4adc8150d2d255e19086610c3d21ae435892e841b0834079495588360f9a4a8c2d90cf618ca4a5c87305f925262a987c181b6121c1f5894708ee180c2ff82fd0f8215024a3c71d0e321b6c35482fd0c0215023a7c7b50d090ebe24c865d0872100c204801f009a01e403d87af0a1e129c1d742e781b60fac17343f78bbe) (ReplayFast.packedGroup 6 0xeec05e87c706c212c63fc848b899a1912214c303060e21343e342298f52002424882290fbe19842148303060e187c3e380bd10a60bb2214c6610f5208041dd8091017a02dc3e3878b0586036c17e86d5100e056416c81c10c161ee421487f8877719843d48201092211a423383db09861f8c2a987c10f160c8c0ce811102160144071807d09da20aa114c7a904020024248830b04520e241dd87c703fa02f425684cd08d20bb43fc83db036e07ac29387e30f72187c2a982970c92197410b87f70d5e164c2f043bb8616080416182fd0daa1b5c40388270d520eec04882d902b2182c0e087f90f72195c214c4cd0ef10eee161830b04021244234846710b20f6c1f084ad09861fe43f184110c160fac2a983370a8215642fc87f70c9a18ca1c4c0d501b61e2c05b810b08d2043403c83db00a108a63d4830b04020214248861b04521e2c18f80b70f8e11a4233885905860f6c1f084ad09861fe43f184110c160fac2a9856b066e1b3417c8673038e00bc478433790720b5c3dc81b70b4a14b217cc6c7101a206440f876d05f2150c2a083910bf2145c31980010c9a1d242e1432785860b6436386cf103219d417e885b025d08a63d4830b074608040748327017a11a41ed89490fc50236248879d0abe255c3ef808d06060c7419287c70f160b0c1a980db013e05cc15a87e307b610941148406856b0fac24380f10d221a4c0fc880708ee17d416c408d8922157c4ab87df0f3a21dc30f87f90c92197403d835b0fee1ee40928295053a1e2c05b846908ce0f6c1f084ad098614143f1840b0822042c2a787730ede023436086fb0bb216f415a852d05da15e43e3838b0c160c1419c88290fa10ad60db85290a16095a092c55f0922187c32e87f7052a01ec3dc89570fbe0a7432488e501de09840eb81e700121f1c16181250dce23d4155c0bb10bd0986074855f11ca10943f1854f04bb1f040fd86a680f7157c0f1852f0a5a15fc21185ab0fee01ec3e3831d0f9a1e6c17482ed0fa20cf41c0825f01220094312879d11da07ec12e842511ba1f8c3c580ef0a9e1f0212ec7eb07ca111c25f8881116624ea03dc55f03c614b42d587f709de097405882e500f5097630582c30abe078c29685ab0fee15fc29783c506060c84192861d0fbe1e2c3268355024a1b5438a86f7125e0e441c9825d0fd6029c3a9883d0f49097606d855f03c614b42d587f70b4a14bc21183c5084a1f8c208854f07d6121c25088d508f219bc39184e8824b182c40388270ea60b64205867b0fd501ee2af81e30a5a16ac3fb860b01621f7c182807b03f6098203dc55f03c614b42d587f701621f7c32685a50a5e108c2bf833711da01ec41482ab04ba097c09242618abe078c29685ab0fee02c43ef83050c9a169429784230afe182c31581a904c20a2c13c82b504be20a4092c06b0fa21044092833884c31f7c182855f03c614b42d587f70b4a14bc21182cf046e00a4208826107b622043f588430f15098600f81a90fc60f942a787c109221e2c02287c308520e24261872b08ce01ac05b8207001102c62af81e30a5e14b4211829505661e6c47682370f8e07ec0d4801f00ba02c43f789570d7a12441f2405d867a0d2c1b082610fa21e7402e8897066502c6305855f046e00a41e283bb0fc610c42a780b087770f6c44087eb0fba1e2a058c64b07d6120c27e83f10bf2136a00ac64b0c160b0c2ef884f12621d2c3ab84b7097a12c425d862110321b4409d82fd05b20b5c347808701b6005405842958afe164c29681e30f710106305848307d6153c218864b0c5613bc2e483a306aa0c1414a86630fe6157c30f84970f16036c0bf87c103f6081410183370ed624b40d085830b2200cc020433785160a7447687b8852b0c141aa860b0416120c1f5854f0862192c2c585130ee224b43ba840b052a0a941e284ad1206088c23580e101221cea024c61101d209c444a83370586029c30880e904e20cf424581750f3a01243fc86590c8a0614256838d076a21cc49740498916059c19e83370c2203a4138856906960d7c3e887b905660eec1c6889700920d1411a81b703f62582245c33d066e122c053861101d209c43f287f90916029c40188f68fcb03a413886590c8a12b422380db108d0cde161848b014e184407482710ad21f7c0bf87e5067a0d541a9833f06a21fe43ce87d10f72036c107886d122a0b6c1c686910d2606dc40c881305fa0ed40fd84ad045e01ec32382ab04ba0cda3f2c61101d21f7613888948faf0d543fc47cb8a92148216fc7df0c92124423484650122031c06684ad0a061e2c3ce817306b6102c3b986770c2603bc20180db01e2121c3f142d58a26152c28f415985aa17dc16f4127824e001c001840f0e26056419c47bb8a9e0fac3aec1f9103e229423b434585760d122ffc5ff106a14ba353c07b009e08ca340c6b70431197e30781cd0b1e25a20c2c3bd077e0abc0c245ed8abe21d40f3875d0bda14bc29684610f9517b6012852e89eb152c27a45e1904e102a0c0c433030214022bbc2370bc614b2283c5130a960f2c30682e70d02148221fc6a70aca09c4181865f057a187c00e841f887e17a42f6841f0882019c2bb443f8a0e17bc2f08067050e10fa2f0c5c7081a11042bbc07d1251141e2bb85e10b8e259c033843f91a61eec117401d857a141c1178235003a)) (q (ReplayFast.packedGroup 6 0x24407687e3090e02320b1c5650cba187a046c3eb0c0e06ac248858b02aa0f141e483cf08ca12b4046856b0f7e11dc38a8719104e1aa431b84f50c4a07ec38187d082ab162c2a583eb0c0e144c28e87750e5e15840fc875d0eda11dc2e885fb0c6103b6303878b0a2612440d985690d7a068c3fb861f0fbe15242c5864905be05cc1e2851d0e721bbc33b83b301da0a2c311411b8fe603dc248811b0f16031c23484670e66216417683d5011a06cc3fc81d903621fdc303858b0f7216ec3cb86b28237153428980f709220c3c04587e303661fdc07e87f90c0e03443db87df126a1ee207ec4910cae1334322838310ee239c232836d0f720fe43ef87d112121b4a07bc4910606186c18c831d0c2e0c7c3ef87a90f1605cc04587e3075e1fdc2a882a107521f4441b87f30a2603443fc84cd06da1912068c2a102e6181c326858b086e1eb437384ad111a22f4232408b84022522003c00d000e12443ce82cf0586022c07b87e301fa1e2c06880db0f7a027c234885902361fe43058361056a0b640b986c70fbe206419082fd029f08043d440fd858612443ce80fd08d2119c42c84ad011a1fe42b5860b06c203fc08d80a9012e053c0aa87a9060e0cdc41c85590a4e14943dc82450afa06d414385c482ab1fe430582cf000e157c0eb895700f6187c29687df0f720e2c32e85050af20c143fb810b0dba039c0b083330fa1053e1f5880d0eda053c3d4855f03ae187c29686490afe102a0a7c6c71032182c1618201060e154c17e82f901aa1f7c0ce810a81ff182c2b583eb05860c0c30d832506461ea43ef82010aa60cdc36386cd101a206440f86730eda23e417e854101be17e417c8633074e1df207ec2c30356124404880ff08ca0f1408d83030c360c94191861701fa1ea43ef851106a610ac0a7815905b206dc0e0860b0a5a1ee42d887f8829f154c10083eb0d8e1b3c40c86fd11f20bf41f8814f0722037c01a802f0cd5046e1f582c30922046c30f85470ab2157c29287f70f52203c10083070ff2182c1b0816305b212cc26086c70d9a206440f867311f20bf42a18541029e037c2e085bf10ce0bdc151877c82370fac16186490c26198432e86570fbe046c3fb87f9060a153c30582d90d8e203440f876d02aa18c42fc86250a821f440fd82010f52075c03d81b5049218e20aac57f0b2614b40ed87b881ff02441f582c3092212b426684630ff2182c1b080ff02c614bc295861f036e15fc324815482c7182c16185470ab2157c3fb87a904020c1c16c86c7101a207c3b685430a8217e431b814b8b9618ca07fc2c30606186c19283230a5e1ea43ef81b703b608042a987b9052e0ff207bc49107b61ff42ae840308d2101c28180d101fe1eaa045c2c3059e003400384910f3a1fcc307808b01ee1e2c06880db0f7a027c2338859095a02343fc836107761cec16c87a9071a1b3c35e86750fbe05cc1c7812f0fa2044c126833a81ef183c161849101ee1f7c1a9830507761ea419285690ae2012c0d9848b10ee19240d784090fee02443fc828b085615242c582d90ef6177a07bc6bd01ee1ea43fc83610775022e167800d000e12443ce873301a2022c1a983610fbe03dc3fc408b8fe6001c24883bb0f520c9404583050fbe19844ab819d0aca052c26184cb02d2110c28784ed02c60594141822b078105a6032804501ce043a0a5c46512aa1442045c4910e6602443f987e30a960fac3078513058606ac16c86c70d9a207c40a84f50a7a07ec2de8039011606dc0e681b50f7208fc12182450fa2023423283c507ce15cc209841b0f7e19940cd85110c4a195c3fc408d8986132c208408b8c1e09a428f826d0986132c2bf87f9082215f42cb82450f7100e630783cf039e1482016c16701d200a4039810f01ce052c336814700720f3c0088520801b12443ce8009010a02343f98229080a10a43e382c30c1e00343f187330a96024405b878b01b61ef43e082b5090e0b64102820302e205a4367866d11fe19a401680f2801b183c1618513092215a435e87df060a0034048808b016e0b643c586c70d9a036c0b98819102a1cec36482fd071a0e3c01481fb0fa210242038335067610e41e287f70a92197c29087b9036e096c118400d8d7a1f7c182856907da183c161820b0922119c256848b064a1e2c06d8173013e1b2416c83270e761b3c10283930cea04cc006806f0079122e42c87f90a2612440d9861f0fee19242c585490f0510a63f985130012124418e81fd017a0bb4266873303be1fe42b481b30f72187c3fb858f0c9215243c3440584521fcc004849109de1ea41dd87c703fa02f425684cd08d21ccc3fc83c509161014181830b08520bb43ef837503e5122e3d481b7038a0bb43dc861b06320c7c25587df0f160ebc3e881730fee0a841d444058c0e08042a685130a421cbc39c85611032207c35b876d0a7e23cc10d8759005201d420282fd05fe23344a983a70bae165c15486530d8a1dda202c0d501b61e2c18f8494877708042a6851309220b0c18381c90c1e09b416b87f90d8e1b3440f8673102a150410d896b0a420fac01487f7078a1f8c21c840484530cf411487c706a60d843ef87f90cc2122a114c33d001212440fe884d099a0c643fc835b0fbd0236004879d011a08a419e83bb0fbe0d5c1a987b90f8e07ac05e82ee87771ea419e84290cc2) (q (ReplayFast.packedGroup 6 0x1e7400387ef011a024c3e387a9012e1f7c305830702be0804161883105b21fcc048809f08d21e2c1ed83230fc60fac2418553017a0354085810d0332014205ec2fd128e1b5c23b86a90f3d018e3ef830705861b1c366880d103219cc3b6871705fa038406d806307321e2c36186a106461924325861f0fee0aa42a385591266085a036c79d000e1fbc04680930f8e1ea404b87df097a0c1c0af8201058605dc05e86c70d9e1b3440c86750ce60bf406d878b064601b4048813300e201bc10e85470aa20c0430f406d8f3a001c3f7808d01261f1c3d480970fbe0c1c1618201017a1b1c40c82fd01b61e2c19180d500da12f40af8469021a01441ff83db11761fcc18081c90a9a162c36540bd80da1e7400387ef011a024c3e387a9012e1f7c305830702be0804161883105b21fcc048809f08d21e2c1e283db06461f8c02883eb0906154c08688d501aa1c2437a4097897a182c183815f04020b0c0bc864f0fda027405e8391012e0bf406f80c7053e0ecc3d686e70afe201c413883105b20b5c4a886f30fe602a40db81bb0ade14b4000813b0ab216443fb40c78c16107433786850d3a031c367880d0cea1db420586330de615bc08c813b083204c2063c2d905ae02a43cc40978daa206440386e505b20b5c1d980a9012e06ec14f866a817b241c38b409d8c4a0e3c16640938f3a023400387ef01da02f4181861b06320c7430e8617063e0b8c17087df0f521e2c234846702f2080406d8485011612b421087e3084a1fcc289854d018e1fe426e864f0c0e034420784a1022e1e0c3fb80f1013a15fc2cb85950b0a09f404987b9027610ac1b480010a021f44165872501ef0e3c3ad40c787060db43dc86d30fa102f6076879d011a001c3f780bd0ff20e0c1bc836d0f721f7c3e881790da61ea408a88110fee0a741d4878b018e0bb40f380f6822b1b4c3d486190c2a124c24b878b07520a2c14e841f0fed03de233863d0e6502f6076879d011a001c3f784bd01ee1ee405e82ed022a05942bf85970b261fcc3fb81e703ba15643d4800910fa08040af87e30712187c1f584830aa6192418085f10f4e05e414b87a082cb04543ce80070fde023407680f70f7202f417681b7097a046c3f981e703ba1ea4004820102be11a41c483db0a4e1f8c30f83eb0906154c3248947081611dc3b386030e11057e249849702531f8c045878a8237181c08d83c508d211ec24984970fc61e2c1f582d501b61cbc27981f90bf6117208dc6070a26148c09485610c4a1db43e8840b06ca193c3ef41158f3a001c3f7808d01da03dc3dc80bd05da06dc25e81150f16125c23483c502ca046c0af87a909060c2c3f187df07b60d943f987d10c4a04a20b2c5970b261fcc0f385270f52187c185830082bf1e7400387ef011a03b407b87b9017a0bb408a878b092e11a41e281b7097a046c3d4830b0fbe0d943e8862502521fcc1ed85270fc6187c2a9864906020ee414d8431022200a41fb41298a26181c29187350c6d046e24b8469078a06dc0f387f30e66144c30385230ae21584324876d081504560748485061e1ea40f3843f01a6099c3fb84ff0fc502f604880bd018e00243c581ab01b6121407e830f0f5210fc06987f70fc6164c27f40fd82ea12f407886910d261a6c40c869f104e1ba4099805501fa1f7c1b287d1059204541ca82fa81fb193c4b28253081503de25e837506d21f7c3e8864f02f20e3c07b82ed0122031c3c580db090a0c3448888fd01e103de1c7862503d6077c3f987a90c0e0c2c16640ed8f3a023400387ef01da1fe407b87b901fa213410940fd897a0c0c30d8319063a187418f87df0f521e2c32781790402036c242808b0fc603f43f985130c0e153408b80f101ea0244014846905de10241e281b70856148446f8500822f1a443498819104e257a07ec1eb084903de07687f90f3a023400387ef01fa0c0c30d8319063a187418f87df0f521e2c3278179052e036c242808b034203dc3f180290fe6109443e8529080d03f607687f9000e1fbc3ce884d05d60ba40048091018e06dc0ee81d50f161fcc3d480db090a05d418785130c0e165c2a680f112b6147a076c79d011a001c3f780ed0c2e115432a884d05d21fdc00481d903ba1ee407e87f281db1e7404680070fde19143218427098a10442d185a70b3e1fcc3dc87f701da03f43ef831902ba222c1748091018e1ea40db878b0536036c2428175061e03c448c88f281fb05e414e865101ee222c17487a9036e0c2c08b40f786060c741d987a90dd2071433840ed8012213405e831d03e60bba046c33d011a1f1c0068009109a02f418c861d0c2e11a423387df08420d6c1ab87f90f72190c2628868811b0cf41a9836106ba1fe43dc84550fe9003619e800d0632185c3ef835b06860d5c3fc87d10f7219141218339066622dc0af8128801b0cf417582e903b206c43dc836306ae0d343fc87df0fa21154322833906660e7409440078f3a003400387c7011a0cf407b888b01da1ea207bc33d0632185c3ef835b096103b619e82eb05d2031c0ec878b0f720c3c04583630fc603f43fc408d81ee02340ee82ed018e1e2c07687a9061e022c3f1855d106d03b6248855f024a21dc3fc408d81ee12443f9811b0f5202343fc8657099a190443b8465084615a41f3408d892203dc0b187f703aa0bb4063878b01b6) (ReplayFast.packedGroup 6 0x56416e83050f7a183c3ef878b0fe6125c2af896280ab0b0c063402d808e024c3e382c30f3a023400387ef0122017c0688071005a0c143de87df0f16125c05b800900aa258c3fc80c78c16031c16e40558a8e15a42af87e30fe60fac24184310c1e0b7436386cf0d9a207c37e881509ea0fd432f81fb0052232c3dc402d8f3a001c04680930f8e011c048805f0fde0344038820b02b21b1c36786cd103e23fc37e8855102a02a43c58497016e01543ef80c70ff2258c2a385690abe1f8c3f983eb090610c4289860f04d225a429e83f5100212b42e5802d0a01031e406876d0d9a205425e896b00de1fcc495829480ab1e7400387ef0122024c3e3808d00be056436788ff01521e2c05b8009092e20343b686e9008e0344038820b02f2194446783ad053a0a941c6838f0f721f440e980c700aa088c3fc40d186060c940ac878b0d9e23fc05440718fee159410587ef00da1f7c182817902b21b3c40688ff0cea1ba43b680a90f16125c34c861f0ff219243058885119e0eb4038822280db1fdc3fd80d080bf011c04987c7000e017c18183050fbe01b43fb830101a30af404b406d8126017c3de878b092e1f1c18287df036e011c3ce808d000e1fbc03687b9039a1fcc2af852d0a5e10944b1857f078a1f8c3fc83eb090612f403187a300dd01b6049805f0f7a1e2c05b8009092e1f1c18287df060606dc02382c30f3a023400387ef056622043f184830862153c03680d10fe6157c05889630ff103462a780070fde10c424183eb008e0acc0db879d011a144c2a0873d0e82209c37e83f500c600a41e2851b046e119430984ad00de1fe426284d106fa21e2037c64b081501b618182b311021f8c1f581fb05e608b439f81b5005203ec309823904860fd41e187d10dea0df413d83130ff1017e0db8091008e082c04987c705861e7404680070fde015416c86c70d9e1b3440f88ff0cea1bf442a881500da1fcc28981cd0f72017c054878b092e02dc1928465095a034449b87f70fc6152421883eb090620042aa83ef0a7a00b41e485bf026613ec037890e81a30c942898565056e220439f87e303f60fac2a585408153036c2428822812f159430f8493092e107a02fc79d000e1fbc04680470122024c3e382c300aa0b6403687f30a2620343b686e90d9a205436786fd0d8e207c40c83c508c6118404b80d102321fdc02f857f0b5a14743fc8539097a0bf420580db0c9202a208cc5130a9214742bf858b0ff2190432384550c920dc40bc895881a30f1428982c305b2203437486cd102a1b1c40f879d01a2152429e851d0afe172c2e7858b0ff2190422a81790765034616182d9101a1db436381f90f3a1fdc02f857f0b5a1fe425e8637081617ec324845d015315c43c5405f8fee0adc2b482c30f3a017c20485ef0052012c180878b02f2036c364405f856e0fec21e823100be06a41324097878a1fcc28987e307ce0fac241854b0846106c031853d0fee16f42b282b70bd501b6406876d0d9e1bf42af852d0a5e10942bf83c508c21f8c1f5848300c61fdc2ad87f9097a102c324864f0c3e0c843ef40638862153c1f740558c16183c3fc87f30abe156c296852f084a1fdc2d883c508c21f8c21887b912c60fac241854f0fbe0fbc0bc829d0ca22192023c0930f8e0b0c3ce808d0f52080418380630ff2011c36a86d7100e1aa4036809102b20b640db81c9038201543f987b90b6214c2036c0470dae1aa434386d5100e018c3fc80930f8e1ea4183815f04020b0c3ce808d000e1fbc23480d1078a015441c82d710621ee40db87f30b4e14b41ed85470ab21f8c3fb83eb090610c41f740558be6183c3f983db05721f8a023c0630ff2024c3e387a9060e057c10082c30f3a023400387ef0e2e0bf41c680e101be036c3c5809702f20e441c787d1018e1ee40e0829700da011c08c80910152119c06884ad0c7e01540f7852d0fe6183c44940558356199c334824d0d0a1aec19d805502260954351813082330c1c100887b02b2194436687f70ce6085c47985530fe621143f140478f3a023404987c70f520c1c0af80630ff2080438b838d05860bf406d878b012e0e3c3e880c70f7201b414b81c1000e1fbc0bc80d5066a0ccc0898047049a0344048887b02b2192436786450cea12b409740d188d2119c21084c50821011e19987c70f520c1c0af80c700121c4c0f780b7024611a42338421082215e4125852d0c8601ac3998617008e1252063c3710666090c12380090e26104405b84d108cd025e18382c304020bf406d878b0e2e0e343ef84550646187c03687b906fa0ef41df8189055901b62a3830704020b0c0e0806d0fe615642ae87f70fc60a6c1f582170d5a1abc40f88070a8217cc16b406d8a8e0c1c10085130c1e20c43db86c70fee207c2b1854107d61f8a031c0930f8e1ea4183815f04020b0c3ce808d000e1fbc30584bd012e1f7c03680c70d8e1b3440688190ce61afc3b6871705fa036c3c5832301c2018c0e080d10732189435086370c92192c2cb80ed8c3e1fdc2ac87f281a30804146826f042e23cc12b85470aa61fcc2bf887d0fc5018e04987c70f520c1c10080c70d8e206438b838d05860bf4036879d000e1fbc04680970fbe12f40af87b901a2018c0ff87d081a3036c3c5832306ce0ccc121824700121c4c05b8389082211a41ea8732818f))))) (q (q (q (ReplayFast.packedGroup 6 0xb41f6806f0f161fcc0d581d503a61f1c3dc860f068e01b41c6804080df125c060873280db1f1c3de874705ad01063e3834700321fcc30782c9005a0fac1f68007071e0e543ef832100c21ccc23d8615092e12440c2878b0fde01041bf80db0cbe163c3fc862509e501863e3860f0a960fac289809101820b743c586c70d9e1b3406d87bd090e07e447f881501e60b5401c803300bb161c2cc84e6805b00643f980070fc600b404880cd018202ec3e3878b04e20024161860f01b601740db81b103a60b6c3dc86c70d9a206440a871b0cbe0e3409b87d1071e1f7c35e804080bb001c01680c10f16036c00c87f3019a1f1c30782c3017600243f18271012215a4249851300ba133c4ab84650fbe0f1402387d100c21ee40e6835105b609a43668549102a1fdc291865d08721ebc2bf818680c3090c1b78339036a0ccc08e8207073d011e19f804680bb001c01680c10f16036c00c87f3019a1f1c30782c3017600243f1827101221fbc242805d0fbe05fc43680f1071e1a4434987d11032201c17e82db03f607340da82430f710176161856909260c844b1834500821fe42e486f10052221c07981fb0d2608bc40382b30ace1ee2016c7e3092600643f98513000e11a4233885f0842135426387ef0ff21044303806d06221f1c03085490b16192c0168783039a0d2c1aa87b90fa21f7c12382b300b9018626a87f90c0e1fbc25687e30ad21fdc02087df00c20c141aa81cd0f720adc2d0806f0c2e17a42bd826302820992037c64f0ad2220411782370f1607ec01480db090a05fc08b80f480db00643f980070fc6124c23384d50ff2181c42f87ef095a06dc01687f700821f7c03087c7118a077c19e87b900cf165c08d40618c9e1f8c2b4849305860d54030830505ae0c9402586c7117e1b8c40c80d50a650186161820b0f1610fc06d848502fe0b5c36386cf103207e447f88550e361ffc07880f50a020e44051807680830c84036402d80321fcc003849308ce13543fc860708d21084263841110be1fbc25685130b9215242c5864b12d6017c3c1872f0ac21e2c138833d10321db406d88c50c5e1f1c312835f0e361f443dc838d0a75006601680190fc6124c1ed8468803300b400c800707d601040db81e703c61f1c3dc82c300aa1fe40308303064a1874254878b08d2217c3678487078a1fbc37e806280c31f1c1af855f052a0fac033878b092e11a4233885f0c3e0f1403040678f8e0d7c305855f052a0b0c1f580db0f7a121c25481250d8e20343f781f90eda192c2db405589aa11ac2338529101101060168019000e01043dc80670ff21354233861d092e0bb402a878a80cf157c296857f00ce0c0c18e83250c3a0c843e3878b08ce217c3ef87d50c160d7c25687ef02fe0a743d640678abe14bc1e2852d0afe0fac17687c706be01543c5849708ce217c30f8061895a1fbc324840b09061e8c03140558f7a0982020c02d0abe14b43968019000e16c42d2883b0ff210443e3807b098e1fbc233861d016201043ef402d803217242af80070122033406080bb0f8e1e2c00482c301b61ef40eb842504c214b429787e30c2e0c84211846307d6121c2a787df017a07ec0da802d0b62090c3fc87d106b2182c023c38f0e7500b62bc85b90c8a0dcc13b825112ba08c200cc55f000e1fdc00c8091019a030405d87c70f1610fc00482c301b606ac0eb84250a5a156c3f185ab0ff20fac24387b90c160d7c16c873b056a1b1c367814d103207e447f82fd08ee03cc102844d00661f4a00cc00710c21fdc2af80070fde006430e86150926125c2f6806d012e1e2c3e387df05160afc15b82b10fb205fc02787b906a20ea43e8811d005a075c461823308be0f840d48061067601fc0a1402d8012023c0b0833b0272093c206859d0882179a00cc7f70abe001c234846708420f6c25684d5098e1f8c3fc841107d6120c2b5859d0a5a06dc0f381e30f8e1ee416180190c3e0c0c1928321044a12a43c587df0bde1b3c0bf864f08561d8200cc35f0c160b0c24186490602245c18284a90d8e1b3c406881903f221543b687ff0302102c2cd8941051e219a003c79d000e1fbc04680930f8e0b0c023820b005a01543fb856500de125c192846908ce187c0368699084212b432483010ff2137418281790c16103c06387e30e66120c03380450032042c06880e30012075c296857f0bc6196c3d6822f08660a9c08440d1864a042c34c87f90aca187c32487c705861f6407380d10a5a08bc2bf810911c2102a068c7c70ff2182c0db81e305ae0e2c093880d0fa21db435040198032069a033c1110aee04340ab85290d121f640d385eb00ce171a063c04b022202de2048689021901be3e382c30f1610fc06d8175013e01c415a86930fc6201c24982d908d2183c1ed87f280ab00b402380930f8e0b0c3ce808d000e1fbc037878b01b61ef40ba809f00e20ad402a86930fc606dc4038569084a0b6430787f280df172401680470f3a023400387ef092e0c942348467078a12b402f87e30e660fac241855f00c61bdc37c88270e5202dc3fc829500dd017e1928569009604443788081081101563e380d100aa1fe402f86cf0d9a23fc42a881500e21e2c24b846908ce0f1425680b70fe6144c30787ca816f157c4b1861f07b61f7c32487e302f2120c48d40718f7a02a202fc7c70586) (ReplayFast.packedGroup 6 0x1fcc003800b003e11ec30c861d0926125c24887e30f161fbc1f5854b0f82036c0fd8205040608cc0148033006e1a4407980d9012a19aa01bc81903f21c6c23c847702a60172019c43302fa0fd401b80f4803f00e43d480150fe600b43e3860f000e002c020878b01b6007c04880cb004a006c3ce8465009e20640fc871b00661f8c2b484068067036c1f5854b090e1f04102820308f211dc0a9844b089a199c38f868509d210cc0198071006e0fd2027c7c705861a44363807105b21fbc1b084cd0ff1007e00380390f5201043c580db005a1f1c00c80150fe6002c2348467078a0f7400f87e307d6152c24387c103f6081410180550c36185c19082310fbe013c3978737103207e437e871b08ee23541c9805d889a19aa027c0150fe6152c06d80390f5200b43e3860f0586144c290851d039a15fc3dc82b70fee162c0274055802a1fcc2a587c1040607ec24380db00721ea401687c70c1e0b0c00c8513000e002c119822d0c2615943fb80470dd61474159857f0b161f7c027c7f909aa2164321879d0eca0cf404f82b4808f0fac397873703f21eec37e84770b7e0fbc21687be8083000c062803f064a228c0ab80e6807300543f9802d0f8e183c28980070402153418381c902be00e43c580c508d20f141ee85210fc61cbc1f5881f09e900e601687c7060e057c10080150fe6183c161800701b6022c17e87e30daa0f744038469012224fa016c019000e033c17683110606187418f87a908d21e2c1ee80468033001c013802308d2125c3c5801903ca1ea4187815e8033001c013802308d2125c3c580db002a1fcc24987e30a9612443f78615036e1f1c3de82c302be1f043d48205040607843dc805d0072027c3ce4015800e0f8c00a81e903da008c3d487c708d20c1c0af4015800e0f8c02a852f0fc6157c30c87a908d2033c06287c70f160c1c0454007800e00643d48201008200b43f9804f0f8e0b0c183815f00aa1f8c1f5808b0aa61e2c06087c308d2119c3f7842109aa131c24187f9082202f406a80150a5a186c45f810b00f2014200ac3070afe16942ce87b90fee0d7c218829b002901562ae8424809f00b43f9804100321ea400380cd05da0c0c30d831f084a04a2023c08b0fc500b602080190f52001c016878b092e03042348467078a13543fc80470f8e0c7c17640478c0e1534289820105860c1c0e485210e5e1ce440c881f0da21adc17e87170a7e0b5c10b821b01c209d41d2834b00ea0e62016c0190f521534289820101b60c3c0af802d0f8e0b0c30781c905fa1b54403888d127e14840488862805b010400c87a9000e20ec3dc81c50059010600c87a90402001c2278041008e1fcc289854d009e1e2c06d830f0116057c02a80cd03b20e040fe885f0012052425684d5098e134c3f783190ff210443ef86070c9e02743e8811f048e0ce202ac7a9061e1fcc0db87c703ea0b0c30781ab05fa1b54403888d127e0b1c290851f01460f4a027c0190f52011c3f9854d0a2601040db8201000e04ac22780e9092e03042348467078a13543fc86070a421cbc39c88190da21adc02a87c7060e013c10d405583b20e0418f8340809f1fcc3d487c703ea0b0c49f81ab05fa021c007868c808f010400c87a90402001c0ed81eb00121f1c05d82c3060e01540af87f9055611a423387ef08420f6c25684c70fc610441f5808b0aa6120c3c580bd07120c8c17280fe808300643d48041008e1e2c187808b02be1f8c2ae83db0806101c03e804c808f01043dc80190f520804003849701821f0c234846700aa1fbc21083db095a131c3fc87e308220fac2a98483008e1f1c16183070c160d7c05e87b301fe035401488be808f125c00387c30fde030423483db0fc6120c00c87a90aa60fac10081dd063e00241c482eb06d60ddc3e887df05920c2c05e40418f7206dc00c80070fe607c4066802d0f160c7c24b87c305d6119c3f7833d070a12b403387f8805b001c06680190f520c3c045815f0fc6119c26a87f90c0e165c3db818d0fee0a5c2b187df06020c6430f4019800e00643f9802d07da01bc3c58041008e06dc02787330c2a12443f780610f721c0402e406183a60dbc004811f0fb6023c0b080e480bb152c3de87c1040608143e3860f0586121c06d8039012a028c333874500ba0b5c2b3833d00fd0176307854b07d61b1c366875d102a0b5432f85870b8500e630784870a960fac28982db0d8e1b3c36681f911fe205407882d5007205f402e404f808e06dc0208007003200b41f6806f0f16036c3f98091019a02ec3e387bd00120b0c30782db03621b1c09b88191131011e0208007003200b41f6806f0f161fcc2a5806d019a02ec3e387bd00120b0c3e081ab03f608140da82430f720734030833d06be0d443fc84d508aa1912020c007003200b41f6806f0f16036c3f9854b0fa20b24020806d0122033405d87c70f7a002430780470f8206ac3ef81fb040a0c843538613009e232c3dc81cd068e0182027c22b027e013c1d083c080db001c00c802d07da01bc3c587f30a961ccc18886190c3a1ef412e4041800e006401683ed00de1e2c3f981b70082002405d87330c3a185424887ef00ee01b446281df067a0ddc3dc87df02fe0452036c2c90f8e183c036833d069601fe42e87f880ef0e341c787df030a0dec1bb81f6808306dc16480070032)) (q (ReplayFast.packedGroup 6 0xbac14b833d042e1ab448f81f90dd211dc01fc3b301aa00ce0b3810a805b11fc1f584470c1a144c2a583cb0a421cbc39b81f90dfa20b423b83f308b2035401480910219007e00387eb0fc611fc1f5831f088e0bb404880c30fe21fcc306854b07961164383870d103e1a1c27a83f303f6080401482330f5100663c5831f000e1fac30c8615093e12743f187ef07d600641768091017e030c080879d0fe21fcc4868707103e007c0a784f4803f1f8c2f682330fe607ec27a40198f16127c3f183eb093a1fbc30a861908f6002c00387eb088e06dc00c801f0f52079c3f985130a960f2c290872f0e6e07e437e882d09e1007e0db849f0fc60fac00387eb0402154c00f87f30a260f2c41084f4803f127c3f18553040212743f786150c320c7c00387eb03ba07b40f580090f7202d4175801f0ff212dc492802d0afe164c29585890fed00b619e86370816189432787d106ca1f7a00fc7e30aa6001c3f5889b02ba0e142bf85a90fbe1e7424487f6803306dc3f183eb000e1fac2f9860d0c121fcc3fc81e703d6226c3d487b90b5208042a987f70a820a6c3a186b7042d002e3c580070fd6002c23d86190c2a127c24e87ef007e00b43e380330f520c2c3ef80190c1a18243f987f903ba07b43aa815c803300cc3d4830b0fbe1f8c2a9803f0606006400f833d0081007e18180070fd6111c175820d004602fc004879d03ba12e43f98457003e1c1a020c3eb000e1fac223837706f20d943ce87f90fa212e44a6862511061c1c38685dd127613dc00f86870afe1e243f940198fc6154c10081b707d6001c3f5809105d6057419e837706ca0dd43fc879d0fa21ee425b86250132006449287f70c6e15fc2cb87f303da1624295402d88f6186430a849f007e06dc3f183eb093a1fbc18180070fd6111c1618611060a0c1c01687df0f521fcc0f481d703c600243dc8085009e01040228101044e041407c808f07860f04089833d071a225c3e88055015a02bc3ce837f0ff212dc31283310cfe1c4438e860508a6065c49140558c220b7436386cf04f620b4198832d08b2105411d83cd0001010600387eb0c220b0c2238235055e0aec035818901c602cc083879d01220d74020404f8c2206dc1108209050a0f041de8191067a1e7405680418972137c16e403f8fc60c0c00387eb00821ea401987c7005a1fcc002c52f0a5a108c1f28005007e23a411b8279041100b630884470a26152c01640338fc6001c3f585ed0fe618341e5803280830c0c00387eb088e0c1c18587c70fbe0bb417488eb012202fc19e837906ea1f443ce87f90f72009e31284bf127615fc382400b86061e2c00387eb088e002c3d4830706161f1c3ef800d08fe009c17682e911d6024405f833d06f20dd43e8879d0ff21ee431284bf0bba24ec32485970b2603b2013c00b0f52154c00387eb08fe0fac18387c706160c0c22381b700721fcc30685130796009a01cc1b70fbe001c3f5879b03ba07b43dc8009010a083419e837706f20d943ce87f90fa200643fb83011241006631282c90c1212fc10084470b2624ec31b80ab0ece1dcc0fc881f035a1b0423b85430cce1d7c07085c10d0900363ef82010f16001c3f587e3001a1fcc3cd855d0f72187c44f8649060219843fc855105361fbc2c984b7003206dc0ee81ed0012083405a833d0772102c088877300521a02006c7e30fbe001c3f584470c1a144c2a680370ac61fdc00682e911d60de41ba87d10ff21ee4164862500721da2006c54d0a26001c3f5860d04021e2c22381b70082008c05f80b50f3a002400681ab03b21ee414d858f12d21acc39787390b8216fc36086b70ebe096412b821900ae016401d867d0d721ed4352823d0c521992020c513000e1fac306844705d605741b287f90fa225ac1648625007319943974037800e1fac30687df0c3e227c32483010cc21fe43f7858b08fa12dc00c81b712d60e6c2b080910eda0bac19e840a8033001c3f5847d05da0ba44758091067a24043e8400b8606001c00587c700321f8c2b4804b081200dc1f480c303ca0bb201bc04b0ae215a40f3827f0a5a15dc44082e904be0edc13c80830581006600587c70606001c3f580190c3e00dc01983c507961f3c3f94037800e1fac30686090fe6212c3fc40338032001c3f5847f07da0c0c223803305da024406184590e0e007c3f887f2806706dc0f387f30a26152c013c01f0e5e148200cc0070fd611fc18184470a8e157c3f9860d0a260f2c00f87070e5e18d422c400b8606001c3f584470c220c143ef80150016009c3f1847f0a9e00642af87f30a2600b61e5802c8033153c00387eb08fe0fac30884470c3e255c4b180190c921fbc3fc83c507960f341e38431096e1fcc489852f052a02c427182730f7225341af809b05ee0652013c5c90c22111c2b489370ae2012c35886bd0de20f1432487f90fde0d1425b847d04e6114a005c303060a00542e487df007e002c3f18569126e1af420483d9004e0d14222400b86060c1400a87df000e1fac308844707d611fc005854f0032157c3f98513005b007c383872f08b20b44290401f87d607e440f847705ea13d200cc95712c61fbc3fc8063096e0eac37b40158fee0c042b2861e8017001c3f583c507961fcc0f488a0800f001c01680390f52002c3de878b092e0102005c0390f5200b43e38019002a) (ReplayFast.packedGroup 6 0x1600187a90aa2080400387eb001a1f1c30882c300161e2c30f88770c9219843fc87df06aa0a8400284090052087435686af123e206440386e905fa0b641d980d5012200ca002c0030f52187c33087df054200343e388770ff20d542a88201000e1fac30882c300161e2c284800500520fec10f821d0fe61abc297880711c500161618111021e024406a873105b1000e00687c70586002c3c58007064a00fc00287e3093e15c449b804b0812000c3f786bd0cae058c21d85090ff2044408780250112039c1f4800900d201ec16081ae8007127c0258409126e0f1419287eb0c22111c277847d0006006434c86e30ff2220425b81b7107d006649b841b093e0c9422280190059000e49b849f0096102420d83250006007c2e48445005b02040b4401f8fee005434c87d68007127c0258409064a000c1f480190b920c6c00a83510f71006600189370836012c24f8325088a017c0408089021d001601f878b064a001c3f5800d0f8e1844161800b07da0fac23f80190fe600140db81e903ae002404281e30f72007c3fc88ab0fde013c30a889b0b5e16a42d187f70822128401682d7067a0d1c09387d0805b1b1c367881f0dfa00b2027c47f07d61844161861f0d3211543fb835105ae011636386cf03f2207c37e8197005b1bb4031401f80321fcc003878b007e0fb400281e30f7207a40eb8009010a06dc3f5847f07d60c9400687c70c22002c223835f12861b1c367880d105a07e440f876d08ee035400f83c50a5615fc01687ef093a058c30f87f70c921bb420584a50c6100b600387eb0c22111c25b894d0c6e02440568625011e1e7408f87d0803f001c3c5803f07da00643f98005036e00343e3800b03c61ee44a186cf105a1fac23f8611088e007c49e8452803f001c3c5803f07da00643f98005036e1fac23f83eb064a00343e386110586002c223849d00f6058c4ab861f0f721fdc3ef864906be164c2a7829d05ae1b1c36786cd03f21bf441686bf0df611dc1f788d508b2096412b85d901c210b405680af00b5001619280048033001c3f5847f007e1e2c192800d0f8e002c289854b0796006430a802d003e1fe402287ef0cc2058c3ef87f706aa162c0aa86e101aa011e04880ad0216064c3ce401f8c920f2c2a5851308fe0fac30884470d3221dc22a87f70fde018c21886ff0dee1dd445881030dde204c2c0858d0b9e138c22c82d302dd006600387eb0796152c289847f007e1e2c192800d0f8e1844161800b088e187c24e87ef008a1fe400c801f067a1ee40e68816808b0f2c23f8611088e12dc229870701ba1c3201fc78b064a001c3f5800d0f8e18442a386130c3215a42af85650fc61fcc3fb83eb08fe144c01683cb039a073c0df87b9003e1fe449588910dc21dd43978047013610d440f80e10cd22004336401f800e1fac1e5847f001a1f1c308800b088e00641be838706e21f7c3ce87d1015a230416240198796190c322857f095a21c4448400d8f16001c3f5831f0032007c3098045036e00343d488750ad200e63f9802d0fc5003602281b7003e184c00c878b063e002c00387eb00721f8c006855d0ac61fcc3fb860d0f6e0a843dc818d0afe162c3e287f88073080402281b7003e151c00c878b063e002c00387eb07d611fc01687f303ba07b42ac803900121fdc15080b5042e0bac356833d00aa00fc32687f8808b007c309854700321e2c18f800b000e1fac22382ed05d2024405f833d0f3a01043d48201008a1fcc2ae85590fc61fdc1f5847f00aa1fe4304804e80ab08041c1837906da1ee43c687df0fa21b4c16486df02ce02f401488ae809f12fc22b87070e16207c3b685410a8617e40a5893a808b001c3f5878b063e006400f861305da024402087a904020ba42a3800b0c1a01143f1800d0ac61fdc3db82a10f7222b41b487f90fa2162c3268828808b144c306844707d611fc1e5854112161162020c54710ea15a42b287f30fc61fdc28986e10b1e162c3dc88ad0ff1007e00c878b063e002c003861f0c92007c02082ed05d2024405f80c30f3a013c3f983e9006e012c02287a8809f0cf432480070fd6111c297852d078a15fc31d87f90c1212fc22d88d1081501163f587f307d218340148045038a1ee445683690ff21f4425f809c808b1534100804f04361f4435682c901ed010600f878b063e006430f800b000e06dc02287f3006e01543d48041016a008c3f9854d0402144c3f5860d036e0fa4014821b0d5e223400481d90f721edc3b485fc808300643c5831f0016001c3f5804105d501560f2804b07d1010619e85130c1a153402787d105920e3c02088f90f3a1b541c28381111a1fe43b487b8809f0db41b487f90f72165c14b818c8083080432482c9071e23e436a8819104e1b94020834f0efe0a8425187f8808b06dc00f83ed0f160c7c00c861f0c92002c00387eb03ce07740f681eb0f5200243dc8201001a02d41d1829705d60cf4022816707661b4c37487d1123e0dac10a8029016d011618f833d00822064088810b0052035410a82ff05fa1abc1c788270fa20dac1b6879d0ff212fc46640418d5a1b9410a83b300521f9a01fc81f1032080410b8541123e1804374803f05f9007e3c5831f0032187c324800b000e1fac22387e307d611fc00f81b7005a1fcc0f381dd03da07ac3d480090f7208042a980b50072))) (q (q (ReplayFast.packedGroup 6 0x51c0078005842a1abc40382d7000a00ba007c7e30c22111c014803b0812003c009843908fa1fba012c78b0002172400f80030f5200642a987e3093e00b400387eb001a1f1c30882c300160a2c0128291053e006c33782d70726155a016c7df06020c8c30f40258016000c3d4800d0f8e0b0c00387eb0c220a2c00d82d70d8e206447c826b003200042e484470e92009429a88c70b850096005800d0f8e0b0c00187a90402001c3f586110516006c16b86c710320bf407088f90d9e20b440f80190a9a1fcc00f8001088e009428a86650a8a1884016846f0ff214ac32a83c50f2212b42294025801600343e382c300061ea410080070fd61844145801b05ae1b1c40c82fd01c223e4367882d103e00642a687f30aa61f8c00f80010f16111c01286650a8a11bc016852b078a114c22c84ad095e02b43f7879d03261eba016c26b0b5216ac3fc87b90c4a0a5c14c8398804b002c00187a9001a1f1c16180070fd61844145801b05ae1b1c40c88f9101a1db4367882d03f200642a687f30aa61f8c00f80010f16111c2fc8537004a1fbc23e8197095e04ec22983c5082e14ac31b85a90ff10096145865d036610e419185ef0fbe15fc2d483a70c621fe200cc0010b92000c3d48201000e1fac00687c70c220b0c005844700320a2c00d82d70d8e1b3440c881f0ce623e417e821b04d6038406f80750cda19bc3a480250a2e145433485c3001e150c2378012804b207c332853f0aea170a00fc0010f16001c3f586190c3615642b18038803700042e4800d0f8e1e2c19e801b06aa0d443fc87b90caa222200dc33d0fbe0c0419183bd078606440cc879d112e0d243e840198002172400187a90402001c3f5800d0f8e1844161800b0f160ff410b80ad0d5a1abc3ce8819100e23e416b838d067a00143ef8301064606441df4005801a1f1c16180070fd6184400582d7067a000446d835506a21f443fc88c90f721954321859f02421e3a000c0030f52080400387eb001a1f1c30882c300161e2c3fb85510002185c19187df0542001410b86af100e006416b87f3067a0d541a887f910fe1ee2002c7f700061ea43c5800106461f7c15086170c3a186c2a88201000e1fac00687c70c22002c0db81c903821fcc3dc852d0afe16cc2d885a50ff210441aa864d09ae20a420587d1095a12dc25f87ef0f3a064c1b781210a1a0cd419c84eb05020e7a000c0030f521fdc2a88201000e1fac00687c70c220b0c005878b000a11ec24f849d0fc61fbc1f58431017a035407080df000200b400f82d705b600a419e8091015a041c3ce81670322063c0c187df00d60a84328833f06a20ec43e887b9071a0904199400188f6000c3d485510016080400687c705861e2c24f87e307d602f406f80e1093a1fbc00387eb0c2207240dd81c70fe619a40008032800b1fdc00187a9001a1f1c005878b000e1fac00287e3004a24cc00187a9001a1f1c00387eb0f16002c3f18025038e11fc2a8820105860fac05e80df037619a43908001036e038406a8611088e00cc3f7804700361b1c36781f9105a11cc22484e8806711fc1f585510402111c01986f50dee07e440f8813032e150c37685bf095e114a019c431036e154403188fb078a00d410885310cda15fc2e085db10de150a00dc0070fd61f8c23f800b00061ea4100800d0f8e0b0c1f580bd01aa18443c58447008e0b64019810b021e00a400d87f100a2184c032807d00a6143c25384ec806706740c9832a805f0d4c3ce402588fe154410082c307d602f406f80e101aa184401287ef005a011c16d402d8aa2080436386cd1032207c33988f90a82085c10d846d0a2e0a8c0178669072d009623f855104020b0c1f580bd01be03543088431003e00a40868091008a0b6a00fc8f10ea20fd2002c7f700061ea410080070fd600343e386110586002c3c580050fde00943248613003e201c409888d00661ab435a8819103e215417e80d5007e1fcc01682d705b60cf404880ad02161e740c781910fbe198c46d835102d61f4409a88b8807f11f42a882010c22144c0e4893f0a3e1e1429085410b9a114423884f88067007c44687f7004a000c3d485510402001c3f5800d0f8e184400580330fe6072446c82170ff20a8422a4033803e204c40387f7004a184c00287ef00061ea42a88201000e1fac00687c70c220b0c005878b005a086c16d8029012210244548081022100b600387eb08fa000c3d4800d0f8e184422381b7038214bc29687b9078a16c422984b70ff1007e3fb80250c26192400287ef00061ea42a88201001a1f1c161800b0f16001c3f586d50d5e1d3417e80d501c2037c00f87f3005a06dc0dd81c1038e14bc29686690f720f5c2bf85a50822128421782930f2900b63fb821704360a8401487df021e0664454401f8586080436a82fd01c21c9c357873d08fa154428981c90f0a150440082170b7e11c400f4025800e1fac00287ef08fa000c3d48551040200343e382c30016187c2ae87f30a26072400c86d50e7a1abc39382fd0f0a1504400821701c216fc23885d3003f0a8c2ea84f90cde12ba002c0030f521544100800d0f8e0b0c005878b000a184c2ae87f30392006436a86af05fa085c10d80d5054200a424d87de8033000c3d4800d0f8e07242898551000e1fac308800b100e2234418851f11b20cf42bf86430ff1) (ReplayFast.packedGroup 6 0xa441e8856d10cd005e002820b000203a4186808b0fc60ebc06d80070fd612040018201014a004c00780eb005202843ce809100161f1c41987b90da61f441b582ef05d607740f6861d0c2e00242038409103a049c08f83d7087a136445c8144801f1b6447f86d70ce6082c07480f5043605fc2a38551001d004e18682fd05fe1ed41c883930d0a004c14f817b01ea246410a400d800e1fac00080db00060c34002820100161f1c240800d05fa0bfc1c88393002e1a5c3398013043608542a385510a9a0a5c3fb87f310661ee2009c0310025005e18680f30f02004e015874e801b0004186800501161f8c00387eb0902036c36a86d9102623fc38787a5076a03c4079891508ea0f14256816700521fbc27084990a1a184c203400b85861844053812d05f90016000830d0006001c3f5848101b6111c3d480050f8e0b0c30880a705b61b1c367881903f223fc17e847505ce03c40798151040a01cc009803c800b00041868003000e1fac24080db088e0c7400281e70fe6183428985070fc615a4005879d014200340b987f901e204f434987630fdd002e18688c5070a0dac3fc87d105920e3c312892f0db61812002c31d00020c3400387eb0902036c223831105d2024400887f90c1200343ce894f07021f443dc82c9071e0c5c312892f0fee1b542b280168007000400187df01de0062001c001000e1fac24080030f8e002c3d481b7063a0ba4188809100221fe419e8005088e23ac1ba83770fa21ee4013879c8033001c3f580010902000c3e3800b0f5206dc18e82e90622024400887f90c12001406d8447001a1e744a787d105920e3c312892f0daa005e40986830a2617fc3f9401181b60e141bc836d0f3a1f7c07787d102e60b241c7886b01e1002e00280030f8e06dc00387eb0002120406d844704020c3c00587f30a5a14bc1e28011002e1e7400d87f9116a16a43dc87f7038606e42a8801f06321f7c0b9801901e217cc3e4401f836e001400587f30a5a006c3fc85a90fee005c000830f01161f8c10580030f8e03a400382e9027a18fc1bc836d0fde069401086510fbd006e00b879d002206dc002800b0fe614bc1e28001061e080400187c7000e1fac24080db088e182400684590fbe1c1c18c88eb10321a2c3e8401780220004187808b0fc6002c3f981b7000a14bc1ef83d7078a14b410080030f8e001c3f5848101b6111c00b82ef05d202e430b831900121f7c00d81ab0ff218243d88459003200ac383871103a2206433b86ab01ae062a00dc5a30992123a00cc1b903860c3c3d8845900621c1c38888190cee035c17f86670f25005e1c2836b0ff21f4430482c912961162008c1b7000a002c3f9852d0afe0004187808b0fc6082c00187c701d2001c3f5809101420bb4177879d06320cf41c2838106d61f7c3fc87b90fa2182414b83170c4a23bc007c7f7075e1fba005c0030f8e06dc00080070fd607143dc800b012202840b682ee801707143dc80070fd61834000830f00061f1c0db848101b6111c005861d05d222b41c083750ff21e7400687de801707143dc81cb037a153428980070fd61834000830f01161f8c105800500061f1c0db848101b6111c005861706321f7c00780110f3a05cc00680f10ff21f241c186430b5a1fda008c0c907020bba007c60d0a3203a41f48029009a1ec403e832e801b12fc42b400b800a000c3e381b7000e1fac0008481088e187c17488ad0c920e041b487e10ff1001600187c7036e001c3f580010902111c2a386130c32186c17682e901220cf402087a904020c3c3e087e30ac615743fb87f3038a1ee4456838106ea1fe43ce87df0b16193417840038002001c3f583090006001404581c90fc615743f940058f52002c2b4855f0d2a1f8a001c001000e1fac0538309058606dc24080db00061ea400583c5002e14bc3f981cd07961ee43f18005110e00a4203861d093201243f740058fc614bc3f985130f52000400387eb014e0c2430882c30902036c22381fb040a0034014804301e6210c34886650cf20cf400080070fd6029c308838d000a0ed425683290c5a1f443fc83330c8e169c12185b50e261042006c4070c3a08ca002c0a70612120406d87070e2207e433b847501e20014079400b814e0c2430882c30902036c22387b102b600443838711103207e433b892f05fa11d417380f1040a00160a980730079000e00080070fd6029c1848611058606dc06d820103920bf43f986d50a5e204c1444001801a1f1c00187a9000200140db81c903821fcc49387b8800b00042e480030f52080400387eb001a1f1c30882c300161e2c00f80190aa61f8c24f802d004a00bc47c80050016000c3d4800d0f8e0b0c01788f9001e00943c580010b92007c00c85530fc6127c016854d0fe6001c3f58611088e00a4039840708120f1421c87ef08fa006c16b86cf101a20b43748453076612b425b86490f221fe200dc78b0002172400f80030f5200642a987e3093e00b42a687f3001a1f1c19e801b06aa179440e87f8805f00943c580010b92007c00187a90032154c3f1849f005a080400387eb001a1f1c30882c300161b5436b88070ce60b5c10a833d00360d541a880290dc61fe43dc86171111003e012878b0002172400f80030f5200642a987e3093e00b410080070fd600343e386110586002c1c883930cda)) (q (ReplayFast.packedGroup 4 0xc00387eb0002120406d844704020c3c00587c70632004c006801705d20bac01180190f3a052400481dd03b21fcc3dc860d0f6d006600387eb0002000c10080db061e002c3e38013001a154400c8447090200143ef80170632022c3f1801b096a0ed43f784ad097e198432287f88037036c2fb860d0c120bf43f987f90db2157409e88ff01521fba00cc30f01b61c1c388881903f21adc17e82ff08ea085c164815308d9005e19e837906ea0ddc1b287f90f721e743e88593097e0c52009c0050fbe0c6400080070fd6024405082eb06ee1e72006c0070fd600143ef800101b6000c187820100161f1c3fb830101161f8c2b1800d041603a41d787ef06321204223800f129a0ed420087f8801f036c3838711103219dc17f80a901e20e343ce81670c4d003630686090fe61fe41bc881c800b000c00080db01d2001c3f5830d000a082c100808b0fc600342fb860d05fa1fcc36b86d90aba19cc47f80190fee005c1d789150fdd0036000830d000a022c3f182010006001c3f5848101b6003405280130dae19cc00c87f70ac6003a00cc5510542085a007c0050002036c00387eb0902000c186820101161f8c00680a50026003c01886d90e1e11d436b86a90ce61b54446820b01d20ebc3f784e509c6005c3f985130a9a23cc290851f0a7e) (q (ReplayFast.packedGroup 3 0x1c3f58001090203a4223800b0f7a034c21f87e30fee141c00b891d0fe5002e00287df00121ea41908003000e1fac000848101b603a4223800b040600643e3800d001e1e7419e801106ea005c3fc87b90fee0c0400a80fd0aca067c00e87ee80331204161861105b61b1c10781f90fde0b9c35e87e2801f1204223800d123a1e743f9860d0a0e1f8c35e87ef0152210425a400b800a1f7c00487a90642000c00387eb0002120406d844700161f1c006879d003224743f985070fc615a435e80370fde1854007801b096900663ef8321090203a42238365002e1f4418082c9033e12343f1400d86ee2312004c0050fbe) (ReplayFast.packedGroup 0 0xe1fac0008003014e004c3e3400380121ea400287df0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok311015 : (runProg 6 (evenMask 217) (s311015,get4 s311015 0) p311015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h63 h123 h124
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u27 := (R (R (R Z4049 u63 63) u91 91) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u43 := (R (R (R Z4146 u63 63) u107 107) u127 127)
  have u51 := (R (R (R Z4161 u63 63) u115 115) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s311015 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u51 (R u27 Z926 27) 51),Z1862,(R u57 Z2927 57)⟩,⟨(R u71 Z369 71),(R u71 Z1169 71),(R u43 Z2227 43),Z3372⟩,⟨Z587,(R (R u27 Z1367 27) u59 59),Z2461,Z3663⟩,⟨Z778,Z1543,Z2754,Z3944⟩⟩,⟨⟨(R u65 Z67 65),Z997,(R u101 Z1936 101),(R u57 Z3110 57)⟩,⟨Z453,Z1200,Z2276,Z3454⟩,⟨Z635,(R u124 Z1438 124),Z2565,Z3753⟩,⟨Z805,(R (R Z1605 u91 91) u127 127),Z2783,Z3983⟩⟩,⟨⟨Z182,Z1051,(R Z2059 u103 103),(R (R Z3205 u122 122) u125 125)⟩,⟨Z479,Z1232,Z2349,Z3534⟩,⟨Z698,Z1502,(R (R u51 Z2618 51) u59 59),Z3791⟩,⟨Z875,Z1657,(R u51 Z2813 51),Z4025⟩⟩,⟨⟨(R Z296 u69 69),Z1123,Z2158,(R u124 Z3309 124)⟩,⟨(R u43 (R u27 Z512 27) 43),Z1325,Z2382,Z3610⟩,⟨(R u71 Z748 71),Z1519,Z2689,Z3861⟩,⟨Z902,Z1755,Z2888,Z4112⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z969 u67 67) u91 91) u115 115),(R Z1869 u99 99),(R u57 Z2952 57)⟩,⟨(R u65 Z415 65),(R u71 Z1175 71),Z2234,Z3386⟩,⟨Z594,(R u27 Z1397 27),Z2481,Z3708⟩,⟨Z790,Z1549,Z2762,Z3958⟩⟩,⟨⟨Z141,Z1010,(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨Z457,Z1206,(R u101 Z2311 101),Z3477⟩,⟨(R Z647 u69 69),Z1451,Z2586,Z3760⟩,⟨Z810,Z1627,Z2790,(R (R Z3998 u63 63) u127 127)⟩⟩,⟨⟨Z186,Z1060,(R u57 Z2070 57),Z3264⟩,⟨Z483,(R u57 (R u27 Z1248 27) 57),Z2365,Z3564⟩,⟨Z704,Z1506,(R u51 Z2648 51),Z3825⟩,⟨Z879,Z1724,Z2859,Z4050⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1135 7),(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨Z546,(R (R Z1336 u89 89) u122 122),(R (R Z2406 u39 39) u63 63),Z3616⟩,⟨Z759,Z1531,(R u124 Z2693 124),Z3874⟩,⟨Z906,(R Z1763 u97 97),Z2907,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z982,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2956 57)⟩,⟨Z440,Z1187,(R u124 Z2261 124),Z3432⟩,⟨Z598,Z1405,Z2487,Z3715⟩,⟨Z796,(R u27 Z1558 27),Z2767,Z3962⟩⟩,⟨⟨Z158,Z1019,Z2028,Z3180⟩,⟨Z462,Z1215,Z2332,Z3510⟩,⟨Z676,Z1470,(R (R Z2592 u113 113) u122 122),Z3776⟩,⟨(R u65 Z843 65),Z1631,Z2797,Z4008⟩⟩,⟨⟨(R Z190 u67 67),(R Z1073 u69 69),Z2135,Z3284⟩,⟨Z487,Z1302,Z2372,Z3570⟩,⟨(R u7 Z723 7),Z1511,(R u51 Z2654 51),Z3829⟩,⟨Z889,Z1729,Z2867,(R (R Z4064 u63 63) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R u7 Z1145 7),(R u43 Z2188 43),Z3333⟩,⟨Z569,(R Z1340 u122 122),Z2437,Z3620⟩,⟨Z769,Z1535,(R u37 Z2710 37),Z3878⟩,⟨Z912,Z1841,(R u57 Z2915 57),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z993,(R u37 Z1915 37),(R u124 (R u123 Z3086 123) 124)⟩,⟨Z447,Z1194,(R u124 Z2266 124),Z3437⟩,⟨(R Z625 u5 5),(R u124 Z1433 124),Z2541,Z3721⟩,⟨Z801,(R Z1577 u63 63),Z2772,Z3973⟩⟩,⟨⟨(R Z162 u3 3),Z1023,Z2054,Z3184⟩,⟨Z472,Z1222,Z2342,Z3519⟩,⟨Z685,(R (R Z1498 u89 89) u125 125),(R u51 Z2604 51),Z3783⟩,⟨Z865,Z1648,Z2803,(R (R Z4016 u63 63) u127 127)⟩⟩,⟨⟨Z267,Z1102,Z2141,(R u124 Z3303 124)⟩,⟨(R u27 Z499 27),Z1311,Z2376,Z3578⟩,⟨(R u71 Z739 71),Z1515,(R u124 Z2684 124),Z3833⟩,⟨Z895,Z1751,Z2881,Z4073⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1161 71),(R (R u43 Z2195 43) u59 59),Z3341⟩,⟨Z581,(R (R u27 Z1363 27) u59 59),Z2456,Z3654⟩,⟨Z774,Z1539,(R u101 Z2736 101),Z3939⟩,⟨Z916,Z1856,(R u57 Z2923 57),(R (R Z4167 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u51 (R u27 Z932 27) 51),(R Z1865 u99 99),(R u57 Z2928 57)⟩,⟨(R u71 Z370 71),(R u71 Z1171 71),(R u43 Z2228 43),Z3382⟩,⟨Z589,Z1394,Z2475,Z3665⟩,⟨Z785,Z1544,Z2755,Z3945⟩⟩,⟨⟨(R u65 Z69 65),Z1004,(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨Z454,Z1201,(R u37 Z2278 37),Z3455⟩,⟨Z637,(R u124 Z1439 124),Z2566,Z3757⟩,⟨Z806,Z1606,Z2784,Z3984⟩⟩,⟨⟨Z183,Z1054,(R Z2060 u103 103),(R (R Z3206 u122 122) u125 125)⟩,⟨Z480,(R u57 (R u27 Z1239 27) 57),Z2356,Z3545⟩,⟨Z700,Z1503,(R (R u51 Z2619 51) u59 59),Z3792⟩,⟨Z876,Z1658,(R (R Z2830 u39 39) u63 63),Z4028⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1124,Z2161,(R Z3314 u127 127)⟩,⟨Z520,Z1326,(R u43 Z2383 43),Z3613⟩,⟨(R u71 Z749 71),Z1520,(R u124 Z2690 124),Z3866⟩,⟨Z903,Z1758,Z2900,(R (R Z4113 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2953 57)⟩,⟨(R u65 Z418 65),Z1182,Z2236,Z3390⟩,⟨Z595,(R u27 Z1399 27),Z2482,Z3710⟩,⟨Z791,Z1552,Z2764,(R (R Z3959 u63 63) u127 127)⟩⟩,⟨⟨Z155,Z1015,Z2011,Z3158⟩,⟨Z458,Z1209,(R (R Z2325 u105 105) u125 125),Z3488⟩,⟨Z652,Z1459,(R (R Z2588 u113 113) u122 122),Z3762⟩,⟨Z811,Z1628,Z2792,Z3999⟩⟩,⟨⟨Z187,Z1064,(R u57 (R u43 Z2076 43) 57),Z3278⟩,⟨Z484,(R u57 (R u27 Z1250 27) 57),Z2366,Z3566⟩,⟨Z705,Z1507,(R u51 Z2650 51),Z3826⟩,⟨Z880,Z1726,Z2861,Z4053⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1137 7),(R (R Z2168 u105 105) u122 122),Z3322⟩,⟨Z557,(R (R Z1337 u89 89) u122 122),Z2412,Z3617⟩,⟨Z764,Z1532,Z2700,Z3875⟩,⟨Z908,(R u51 (R u43 Z1773 43) 51),Z2908,(R (R Z4139 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z986,Z1905,(R u124 (R u123 Z3083 123) 124)⟩,⟨Z441,Z1189,(R u124 Z2263 124),Z3433⟩,⟨Z599,Z1406,(R u57 (R u51 Z2490 51) 57),Z3716⟩,⟨Z797,(R u27 Z1559 27),Z2768,Z3964⟩⟩,⟨⟨Z159,Z1020,Z2029,Z3181⟩,⟨Z467,Z1219,Z2339,Z3512⟩,⟨Z678,(R (R Z1495 u89 89) u125 125),(R Z2593 u122 122),Z3778⟩,⟨(R u65 Z849 65),Z1632,Z2798,Z4010⟩⟩,⟨⟨(R Z192 u67 67),Z1092,Z2138,(R (R Z3289 u60 60) u63 63)⟩,⟨Z488,Z1305,Z2373,Z3572⟩,⟨(R u7 Z725 7),Z1512,(R u51 Z2657 51),Z3830⟩,⟨Z891,(R Z1734 u33 33),Z2868,Z4067⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1148 7),(R (R u43 Z2191 43) u59 59),Z3335⟩,⟨Z570,(R u27 Z1346 27),Z2438,Z3632⟩,⟨Z770,Z1536,(R u37 Z2712 37),Z3879⟩,⟨Z913,Z1842,(R u57 Z2916 57),(R (R Z4157 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z994,(R u101 Z1932 101),(R u124 (R u123 Z3087 123) 124)⟩,⟨Z450,Z1195,Z2267,Z3439⟩,⟨Z626,Z1434,Z2560,Z3722⟩,⟨Z802,Z1581,Z2773,Z3978⟩⟩,⟨⟨(R Z163 u3 3),Z1028,Z2055,Z3199⟩,⟨Z473,Z1225,Z2343,Z3521⟩,⟨Z690,(R (R Z1499 u89 89) u125 125),(R u51 Z2613 51),Z3784⟩,⟨Z866,Z1653,Z2805,Z4018⟩⟩,⟨⟨(R Z269 u5 5),Z1104,Z2142,Z3304⟩,⟨(R u43 (R u27 Z503 27) 43),Z1312,Z2377,Z3579⟩,⟨(R u71 Z740 71),Z1516,Z2686,Z3835⟩,⟨Z897,Z1752,Z2882,Z4075⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1163 71),Z2223,Z3351⟩,⟨Z583,(R (R u27 Z1364 27) u59 59),Z2457,Z3656⟩,⟨Z775,Z1540,(R u101 Z2742 101),Z3940⟩,⟨Z917,Z1857,(R u57 Z2924 57),Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 (R u27 Z935 27) 51),(R Z1866 u99 99),(R (R u57 Z2929 57) u59 59)⟩,⟨Z387,(R u71 Z1172 71),(R u43 Z2230 43),Z3384⟩,⟨Z590,(R u27 Z1395 27),Z2477,Z3670⟩,⟨Z787,Z1545,Z2758,Z3951⟩⟩,⟨⟨(R u65 Z70 65),Z1007,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨Z455,Z1202,(R u37 Z2284 37),Z3456⟩,⟨Z641,(R u124 Z1440 124),Z2579,Z3758⟩,⟨Z807,Z1608,Z2786,Z3990⟩⟩,⟨⟨Z184,Z1056,(R Z2061 u103 103),(R (R Z3207 u122 122) u125 125)⟩,⟨Z481,(R u57 Z1242 57),Z2361,Z3551⟩,⟨Z701,Z1504,(R (R u51 Z2620 51) u59 59),Z3820⟩,⟨Z877,Z1712,(R (R (R Z2857 u103 103) u115 115) u127 127),Z4030⟩⟩,⟨⟨(R u71 Z320 71),Z1125,(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨(R (R (R Z544 u67 67) u91 91) u107 107),Z1331,(R u43 Z2389 43),Z3614⟩,⟨(R u71 Z751 71),Z1527,(R u124 Z2691 124),Z3868⟩,⟨Z904,(R Z1760 u97 97),Z2905,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z973,(R u101 Z1892 101),(R u57 Z2954 57)⟩,⟨(R u65 Z424 65),Z1183,Z2238,Z3412⟩,⟨Z596,(R u27 Z1400 27),Z2484,Z3712⟩,⟨Z794,Z1553,Z2765,Z3960⟩⟩,⟨⟨Z156,Z1017,Z2023,Z3168⟩,⟨Z459,Z1210,Z2329,Z3508⟩,⟨Z667,Z1468,(R (R Z2589 u113 113) u122 122),Z3763⟩,⟨Z833,Z1629,Z2794,Z4001⟩⟩,⟨⟨(R Z188 u67 67),Z1067,(R u57 (R u43 Z2080 43) 57),Z3279⟩,⟨Z485,(R u57 (R u27 Z1251 27) 57),Z2367,Z3568⟩,⟨(R u7 Z713 7),Z1508,(R u51 Z2651 51),Z3827⟩,⟨Z882,Z1727,Z2862,Z4056⟩⟩,⟨⟨Z334,(R u7 Z1139 7),(R Z2169 u122 122),Z3327⟩,⟨Z567,(R (R Z1338 u89 89) u122 122),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3618⟩,⟨Z765,Z1533,(R u37 Z2703 37),Z3876⟩,⟨Z910,Z1818,Z2910,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z991,(R u37 Z1910 37),(R u124 (R u123 Z3084 123) 124)⟩,⟨Z443,Z1191,Z2264,Z3434⟩,⟨Z602,Z1431,(R u57 (R u51 Z2499 51) 57),Z3718⟩,⟨Z798,(R u27 Z1564 27),Z2770,Z3965⟩⟩,⟨⟨Z160,Z1021,Z2030,Z3182⟩,⟨Z469,Z1220,Z2340,Z3514⟩,⟨Z682,(R (R Z1496 u89 89) u125 125),(R u51 Z2595 51),Z3780⟩,⟨(R (R Z859 u89 89) u113 113),Z1646,Z2799,Z4013⟩⟩,⟨⟨Z261,Z1097,Z2139,(R u124 Z3301 124)⟩,⟨Z493,Z1309,Z2374,Z3574⟩,⟨(R u71 Z733 71),Z1513,Z2660,Z3831⟩,⟨Z892,Z1749,Z2869,Z4070⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1149 7),(R (R u43 Z2193 43) u59 59),Z3337⟩,⟨Z571,(R u27 Z1349 27),Z2439,Z3652⟩,⟨Z771,Z1537,(R u37 Z2714 37),Z3881⟩,⟨Z914,Z1843,(R u57 Z2917 57),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z995,(R u101 Z1933 101),(R u124 (R u123 Z3088 123) 124)⟩,⟨Z451,Z1197,(R u124 Z2268 124),Z3446⟩,⟨Z628,(R u124 Z1435 124),Z2562,Z3724⟩,⟨Z803,Z1582,Z2780,(R (R Z3979 u63 63) u127 127)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1049 u5 5),Z2056,Z3200⟩,⟨Z476,Z1226,Z2345,Z3527⟩,⟨Z691,Z1500,(R (R u51 Z2615 51) u59 59),Z3786⟩,⟨Z868,Z1654,Z2806,Z4019⟩⟩,⟨⟨Z287,Z1106,Z2143,(R u124 Z3307 124)⟩,⟨(R u43 Z506 43),Z1313,Z2379,Z3589⟩,⟨(R u71 Z742 71),Z1517,(R u124 Z2687 124),Z3841⟩,⟨Z899,Z1753,Z2884,Z4077⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1165 71),(R u43 Z2224 43),Z3352⟩,⟨Z584,(R (R u27 Z1365 27) u59 59),Z2458,Z3658⟩,⟨Z776,Z1541,(R (R Z2748 u113 113) u125 125),Z3941⟩,⟨(R u27 Z919 27),Z1859,(R u57 Z2925 57),(R u27 Z919 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z944,(R Z1868 u99 99),(R u57 Z2951 57)⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),(R u43 Z2232 43),Z3385⟩,⟨Z593,(R u27 Z1396 27),Z2479,Z3707⟩,⟨Z788,Z1546,Z2760,Z3953⟩⟩,⟨⟨(R u65 Z71 65),Z1008,(R u101 Z1939 101),(R u57 Z3123 57)⟩,⟨Z456,Z1205,(R u101 Z2304 101),Z3458⟩,⟨Z644,(R Z1441 u91 91),Z2583,Z3759⟩,⟨Z808,Z1615,Z2788,Z3997⟩⟩,⟨⟨Z185,Z1058,(R u57 (R u43 Z2067 43) 57),(R (R Z3209 u122 122) u125 125)⟩,⟨Z482,(R u57 Z1245 57),Z2362,Z3563⟩,⟨Z703,Z1505,Z2647,Z3823⟩,⟨Z878,Z1723,(R (R (R Z2858 u103 103) u115 115) u127 127),(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z1128,(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z1335 u89 89),(R u43 Z2395 43),Z3615⟩,⟨Z758,Z1528,Z2692,Z3873⟩,⟨Z905,(R Z1761 u97 97),Z2906,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z976,(R u101 Z1901 101),(R u57 Z2955 57)⟩,⟨(R (R Z436 u89 89) u105 105),Z1184,Z2241,Z3420⟩,⟨Z597,(R u27 Z1402 27),Z2486,Z3713⟩,⟨Z795,(R u27 Z1554 27),Z2766,Z3961⟩⟩,⟨⟨Z157,Z1018,Z2025,Z3179⟩,⟨Z460,Z1213,Z2330,Z3509⟩,⟨Z675,Z1469,(R (R Z2591 u113 113) u122 122),Z3775⟩,⟨(R u65 Z840 65),Z1630,Z2796,Z4002⟩⟩,⟨⟨(R Z189 u67 67),(R Z1072 u69 69),Z2117,Z3280⟩,⟨Z486,Z1288,Z2368,Z3569⟩,⟨(R u7 Z722 7),Z1510,(R u51 Z2653 51),Z3828⟩,⟨Z884,Z1728,Z2863,Z4063⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1143 7),(R u43 Z2179 43),Z3328⟩,⟨Z568,(R (R Z1339 u89 89) u122 122),Z2435,Z3619⟩,⟨Z768,Z1534,(R u37 Z2708 37),Z3877⟩,⟨Z911,Z1839,Z2911,(R (R Z4152 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z992,(R u37 Z1911 37),(R u124 (R u123 Z3085 123) 124)⟩,⟨Z446,Z1193,(R u124 Z2265 124),Z3436⟩,⟨Z605,Z1432,(R u57 (R u51 Z2503 51) 57),Z3719⟩,⟨Z799,(R u27 Z1565 27),Z2771,Z3971⟩⟩,⟨⟨Z161,Z1022,Z2031,Z3183⟩,⟨Z470,Z1221,Z2341,Z3515⟩,⟨Z684,(R Z1497 u125 125),(R u51 Z2597 51),Z3782⟩,⟨Z864,Z1647,Z2802,Z4015⟩⟩,⟨⟨Z264,Z1098,Z2140,(R u124 Z3302 124)⟩,⟨(R u27 Z496 27),Z1310,Z2375,Z3577⟩,⟨(R u71 Z736 71),Z1514,Z2666,Z3832⟩,⟨Z894,Z1750,Z2874,Z4072⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1158 71),(R (R u43 Z2194 43) u59 59),Z3339⟩,⟨Z572,(R u27 Z1358 27),Z2443,Z3653⟩,⟨Z773,Z1538,(R u101 Z2729 101),Z3892⟩,⟨Z915,Z1844,(R u57 Z2918 57),(R (R Z4164 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z996,(R u101 Z1934 101),(R u124 (R Z3104 u122 122) 124)⟩,⟨Z452,Z1199,(R u124 Z2269 124),Z3452⟩,⟨Z631,(R u124 Z1436 124),Z2563,Z3752⟩,⟨Z804,(R (R Z1604 u91 91) u127 127),Z2781,Z3981⟩⟩,⟨⟨Z181,Z1050,Z2057,Z3204⟩,⟨Z478,Z1227,Z2348,Z3531⟩,⟨Z694,Z1501,(R (R u51 Z2616 51) u59 59),Z3789⟩,⟨Z873,Z1655,(R u51 Z2807 51),Z4022⟩⟩,⟨⟨(R Z295 u69 69),Z1117,Z2154,(R u124 Z3308 124)⟩,⟨(R u43 (R u27 Z509 27) 43),Z1314,Z2381,Z3596⟩,⟨(R u71 Z745 71),Z1518,(R u124 Z2688 124),Z3854⟩,⟨Z901,Z1754,Z2885,(R (R Z4078 u63 63) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1167 71),(R u43 Z2225 43),Z3353⟩,⟨Z586,(R (R u27 Z1366 27) u59 59),Z2460,Z3660⟩,⟨Z777,Z1542,Z2753,Z3942⟩,⟨(R u27 Z922 27),Z1860,(R u57 Z2926 57),(R u27 Z922 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p311015 ok311015)
