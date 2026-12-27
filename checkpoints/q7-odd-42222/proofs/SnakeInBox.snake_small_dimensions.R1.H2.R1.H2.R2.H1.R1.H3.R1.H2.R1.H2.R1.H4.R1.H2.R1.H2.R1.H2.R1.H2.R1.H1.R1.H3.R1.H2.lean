import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2292552 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449468971) (lf 68725718605909) (lf 3244363)) (node (lf 10403094675) (lf 1423171021246398492) (lf 130857454854342) (lf 3539325)) (node (lf 51129237020685) (lf 7896134315035445444742) (lf 1153052362329948336) (lf 10469998620)) (node (lf 55528357404677) (lf 15101206733) (lf 3252619) (lf 1597540))) (node (node (lf 1237127) (lf 106114751783085) (lf 69825498701911) (lf 3408215)) (node (lf 85772108734610) (lf 106115691405487) (lf 15638257865) (lf 1572871)) (node (lf 2080595991) (lf 8560226109437932765320) (lf 974935) (lf 139649252048936)) (node (lf 15503515811) (lf 12544200349672429617172) (lf 3293455) (lf 688207))) (node (node (lf 95118293082253) (lf 3959840787) (lf 106390194929471084095537184) (lf 3424613)) (node (lf 2214797333) (lf 141300197744829) (lf 68726792478765) (lf 17046683655)) (node (lf 53328528793629) (lf 1925339) (lf 14020102025499227553884) (lf 13087752250)) (node (lf 1044931881915957384) (lf 48934106603545) (lf 3277089) (lf 819284))) (node (node (lf 5435957261) (lf 34638710399027) (lf 6913040483) (lf 3252619)) (node (lf 32437539397651) (lf 1613893) (lf 17114718439) (lf 126454038577176)) (node (lf 123708011454621) (lf 14832738445) (lf 140754602934462) (lf 14362869846)) (node (lf 59926403915789) (lf 119311441666201) (lf 3391803) (lf 15436054630)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 53332555767837) (lf 3178833)) (node (lf 15944596496403) (lf 12685107373) (lf 130857387475110) (lf 3441023)) (node (lf 86322065875085) (lf 44535120453701) (lf 974947) (lf 12886278184)) (node (lf 11611185315) (lf 14027399313) (lf 3318163) (lf 1597564))) (node (node (lf 40133852209157) (lf 12953460911) (lf 105785658223678075989245982) (lf 3539287)) (node (lf 10256777031044682629126) (lf 12953575583) (lf 128108541313192) (lf 1105999)) (node (lf 10805829783) (lf 647245) (lf 1056857) (lf 13087637548)) (node (lf 2751782949) (lf 103367511405016791359471638) (lf 3162391) (lf 15033172047))) (node (node (lf 112161730035853) (lf 1351829) (lf 141302345490653) (lf 3359079)) (node (lf 119307280507029) (lf 869299194305052832) (lf 68726792233005) (lf 94568200896536)) (node (lf 10625473221738958618640) (lf 6241787981) (lf 14020102025498287898684) (lf 117660227125306)) (node (lf 32438613270563) (lf 5973401673) (lf 3309861) (lf 123159664394326))) (node (node (lf 10805715085) (lf 94905178124558541550600218) (lf 59930162520133) (lf 3449251)) (node (lf 87421711769747) (lf 55530505150469) (lf 16040960233) (lf 94568469331996)) (node (lf 123708011454609) (lf 778319) (lf 8658083965) (lf 1572988)) (node (lf 130304007577771) (lf 123159866572952) (lf 3350935) (lf 130304007577771)))) (node (node (node (lf 2483200005) (lf 16040452267) (lf 51132995575837) (lf 3342673)) (node (lf 46731190542357) (lf 12953559197) (lf 57731273498665) (lf 10201653272)) (node (lf 121508719730837) (lf 99135754527527676485877828) (lf 1007699) (lf 11274936360)) (node (lf 10846892702916925472774) (lf 5704933395) (lf 3514795) (lf 13893173320))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 123710025162911) (lf 3318163)) (node (lf 14429659287) (lf 12819325103) (lf 7449960491) (lf 14362402902)) (node (lf 12819095707) (lf 1695949) (lf 8389615707) (lf 11543412780)) (node (lf 92919941079177) (lf 999917878962077846) (lf 3473689) (lf 15435874383))) (node (node (lf 9961593105864873607174) (lf 1556646) (lf 123709890961569) (lf 3506535)) (node (lf 88520954912905) (lf 1153027620231053472) (lf 130307833036972) (lf 13087473688)) (node (lf 106113677910169) (lf 7315628109) (lf 115457138711704186634747966) (lf 12483264570)) (node (lf 102815948431523) (lf 53332287332377) (lf 3522861) (lf 139652339056726))) (node (node (lf 11879587985) (lf 104466222637210) (lf 13134550210374361710628) (lf 3187075)) (node (lf 120409073885339) (lf 13423386818) (lf 16040927409) (lf 13087506460)) (node (lf 11476967587) (lf 1827023) (lf 17249067233) (lf 1597519)) (node (lf 6936768500368374268044) (lf 104576584825608357357961242) (lf 3227975) (lf 6936768500368374268044)))) (node (node (node (lf 188423) (lf 1450033) (lf 123160135155916) (lf 3473749)) (node (lf 86321931657363) (lf 69823216705583) (lf 7047258185) (lf 11275395112)) (node (lf 8117414157133615939724) (lf 99135754527527676485861384) (lf 679987) (lf 123156577386536)) (node (lf 127005338443943) (lf 48933972254741) (lf 3227913) (lf 13422592072))) (node (node (lf 900812294115631238) (lf 12953460905) (lf 9371954918371161129118) (lf 3490145)) (node (lf 7895918115861830975622) (lf 17114325151) (lf 130857723322538) (lf 15435874311)) (node (lf 14966841503) (lf 1794255) (lf 8255135803) (lf 126455380754476)) (node (lf 97318121808009) (lf 1777753) (lf 3277083) (lf 17046683727))) (node (node (lf 1433759) (lf 12752044182) (lf 9445746397716005191840) (lf 3309935)) (node (lf 972865490711134344) (lf 680003) (lf 13503516619794991923246) (lf 10201235480)) (node (lf 106113677893785) (lf 14832738501) (lf 115457101795695841518534718) (lf 13423345736)) (node (lf 1053944579064422562) (lf 6510288921) (lf 3277113) (lf 139653010145376))) (node (node (lf 1204243) (lf 33539064438813) (lf 108203214782563847118798918) (lf 3416479)) (node (lf 981886983952621714) (lf 98530627489893313900199942) (lf 17248886961) (lf 117658213859356)) (node (lf 55528088969251) (lf 53331750363153) (lf 141304291655872) (lf 14362894422)) (node (lf 8707709974640019669132) (lf 122060556427418) (lf 3457353) (lf 8707709974640019669132))))) (node (node (node (node (lf 1204359) (lf 7449468967) (lf 51133398294557) (lf 3260747)) (node (lf 10403111059) (lf 12953559227) (lf 130857454854310) (lf 3359103)) (node (lf 85837127663781805736280084) (lf 8486430125394151096454) (lf 1153052362061512880) (lf 139648446742556)) (node (lf 10773096719422698307588) (lf 14027432081) (lf 3260675) (lf 15435874371))) (node (node (lf 1368199) (lf 11879702701) (lf 69825498701855) (lf 3424599)) (node (lf 1237015) (lf 106115691405471) (lf 15638257833) (lf 1572999)) (node (lf 6375596059) (lf 8560262138234951729288) (lf 8523800679) (lf 102266124582956)) (node (lf 15503581351) (lf 1761367) (lf 3326223) (lf 1695828))) (node (node (lf 112711552868493) (lf 12684927125) (lf 106390194929469984315408416) (lf 3457381)) (node (lf 84628054144109948558278664) (lf 141300197744817) (lf 68726792429645) (lf 17046757502)) (node (lf 53328528777241) (lf 1053962173398220994) (lf 14020102025499227553852) (lf 109963645616186)) (node (lf 1044931881915941000) (lf 53332287348809) (lf 3326241) (lf 15435874388))) (node (node (lf 5435957257) (lf 94902964506261946789871642) (lf 7181475939) (lf 3375481)) (node (lf 50031738724379) (lf 55531042054213) (lf 16040911023) (lf 10201563160)) (node (lf 106113677861009) (lf 15906480269) (lf 1153061708313116862) (lf 15033958496)) (node (lf 90673421238059478307651620) (lf 123709622395033) (lf 3309885) (lf 139653412798566)))) (node (node (node (lf 1597603) (lf 16040468655) (lf 68725987057741) (lf 3211601)) (node (lf 46730922074131) (lf 12685107357) (lf 1908841) (lf 3473791)) (node (lf 88521223348365) (lf 57729259987013) (lf 974931) (lf 11274838056)) (node (lf 11611218085) (lf 15101206673) (lf 3326211) (lf 17046683715))) (node (node (lf 40134926016521) (lf 106114751766697) (lf 140202833862875) (lf 3359067)) (node (lf 10268893331) (lf 17114341567) (lf 1925227) (lf 688135)) (node (lf 12819112095) (lf 745551) (lf 1693423836555182168) (lf 109962706092076)) (node (lf 22542605918217) (lf 103367511432038939215052822) (lf 3277079) (lf 15034081376))) (node (node (lf 647185) (lf 12617810068) (lf 123710025212065) (lf 3408231)) (node (lf 88520954929289) (lf 1153027620231151792) (lf 13429788191944845393964) (lf 102264782405656)) (node (lf 10625756950164884619280) (lf 7315529805) (lf 2089087) (lf 123157785346106)) (node (lf 58827831877675) (lf 5973401625) (lf 3211559) (lf 14362116182))) (node (node (lf 10805715081) (lf 94905178124557991190806554) (lf 59930430971973) (lf 3473785)) (node (lf 102815008792731) (lf 55531042021381) (lf 17248936173) (lf 102265050841116)) (node (lf 1335331) (lf 909391) (lf 70927023841377) (lf 17047224446)) (node (lf 130304812884139) (lf 6376104027) (lf 3547567) (lf 130304812884139)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 68725718556701) (lf 3375445)) (node (lf 46730922074117) (lf 106115557073053) (lf 7047274569) (lf 10469212167)) (node (lf 6936696433977169445004) (lf 99135754491495030974873608) (lf 1007667) (lf 13892911144)) (node (lf 11342766243) (lf 5839151123) (lf 3522821) (lf 13422461000))) (node (node (lf 110512261177481) (lf 12953460909) (lf 140202833862815) (lf 3375457)) (node (lf 10671546515) (lf 12819325087) (lf 16040960235) (lf 15033491552)) (node (lf 14966579355) (lf 1679555) (lf 8389615675) (lf 117659287601196)) (node (lf 128104447402149) (lf 122060287959190) (lf 3490073) (lf 15436734566))) (node (node (lf 1302673) (lf 1556630) (lf 123709622460577) (lf 3309933)) (node (lf 720660063086346376) (lf 1153027620096835744) (lf 1957999) (lf 109961363914776)) (node (lf 123705863954585) (lf 14027432133) (lf 115457138711704186634616894) (lf 139650460008506)) (node (lf 129204227498147) (lf 5973385289) (lf 3178801) (lf 15033204832))) (node (node (lf 14027071633) (lf 103366643761306) (lf 13134568226422339960868) (lf 3219847)) (node (lf 120409073868947) (lf 13691822274) (lf 17248936113) (lf 109961632350236)) (node (lf 11476983971) (lf 1958095) (lf 17249067201) (lf 688195)) (node (lf 8707709976289488486564) (lf 14967087323) (lf 3260743) (lf 8707709976289488486564)))) (node (node (node (lf 319495) (lf 26941055115281) (lf 121510666272924) (lf 3490133)) (node (lf 10268876947) (lf 69823216705567) (lf 7047258153) (lf 11543085063)) (node (lf 8117414157133615890572) (lf 119310502125705) (lf 13651140118577370775602) (lf 11275108392)) (node (lf 15503532199) (lf 12544200349672429731908) (lf 3162383) (lf 126457259802696))) (node (node (lf 24740957921293) (lf 11879653521) (lf 9371950412022486253726) (lf 3514795)) (node (lf 1253401) (lf 9371810785588751483038) (lf 1941613) (lf 15436144742)) (node (lf 8191210140627843104918) (lf 1925327) (lf 70926889492573) (lf 11543740460)) (node (lf 792726454291169416) (lf 53332287348821) (lf 3326235) (lf 17047347326))) (node (node (lf 1695919) (lf 335897) (lf 9445746397716005126304) (lf 3482023)) (node (lf 972865490711117960) (lf 811075) (lf 13503584176538449985582) (lf 117657945423896)) (node (lf 123705863938201) (lf 15906480325) (lf 140203773386943) (lf 1572943)) (node (lf 1417261) (lf 5973286937) (lf 3309881) (lf 15435874404))) (node (node (lf 1812127763) (lf 68723570860077) (lf 108203214782563847118798886) (lf 3441021)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 1153052362330144976) (lf 123155772080156)) (node (lf 55528357404707) (lf 12396576851988690042896) (lf 3187075) (lf 15033172035)) (node (lf 8707709976289488437388) (lf 1810525) (lf 3490121) (lf 8707709976289488437388))))) (node (node (node (node (lf 1335431) (lf 7449600047) (lf 53332555767885) (lf 3293515)) (node (lf 84672462880915) (lf 106115557187757) (lf 1071984270166769830) (lf 3383707)) (node (lf 85837127663780156267462668) (lf 8486466157489704943750) (lf 1153051262549885104) (lf 94569274638376)) (node (lf 95119098552483) (lf 15101206729) (lf 3285391) (lf 15436636262))) (node (node (lf 1630343) (lf 106114751783081) (lf 69825364451415) (lf 3473751)) (node (lf 47830433718291) (lf 140200686117051) (lf 128108608430249) (lf 13422362631)) (node (lf 4228112407) (lf 8560262142083443769480) (lf 8523800663) (lf 12886310956)) (node (lf 8486285992611741450374) (lf 103367511432038939215151174) (lf 3522835) (lf 14362001487))) (node (node (lf 112711552966797) (lf 1548453) (lf 123710025212121) (lf 3506533)) (node (lf 88520954929301) (lf 141300197744801) (lf 68726792429613) (lf 85772107743256)) (node (lf 53328528777233) (lf 1679437) (lf 14020102025499227422780) (lf 13893058618)) (node (lf 1400875) (lf 6510288983) (lf 3359011) (lf 1015892))) (node (node (lf 5436088337) (lf 94905178124558541550665770) (lf 6778806307) (lf 3408249)) (node (lf 10404368998033204142098) (lf 55530236715013) (lf 17114718383) (lf 139648178307096)) (node (lf 123705863905425) (lf 663631) (lf 140203706269886) (lf 1572964)) (node (lf 90673421238057828838834188) (lf 123159866687688) (lf 3326269) (lf 17046683772)))) (node (node (node (lf 106663500726406) (lf 11745452199) (lf 68725987057693) (lf 3244369)) (node (lf 46731190509587) (lf 103916399599773) (lf 7047274597) (lf 3506559)) (node (lf 103914386137229) (lf 44535120453641) (lf 974899) (lf 13087604776)) (node (lf 94569275629730) (lf 5839167571) (lf 3350935) (lf 17047249022))) (node (node (lf 79791760605864921497911300) (lf 97318390276241) (lf 123710025195679) (lf 3211615)) (node (lf 118207768879251) (lf 140200686117039) (lf 7449976939) (lf 1106004)) (node (lf 14966595743) (lf 876623) (lf 8523849851) (lf 11543371820)) (node (lf 89464347790445215167578120) (lf 119311441649815) (lf 3293463) (lf 819279))) (node (node (lf 647199) (lf 12819161239) (lf 123710025179345) (lf 3424615)) (node (lf 119307817394327) (lf 1153027620231151776) (lf 15906726061) (lf 12886147096)) (node (lf 106113677910173) (lf 5436448781) (lf 70927023726687) (lf 12483067962)) (node (lf 96218878664867) (lf 53332287332425) (lf 3506473) (lf 126458199326806))) (node (node (lf 11879456905) (lf 855787295844155546) (lf 13134568226422340206660) (lf 3506553)) (node (lf 102814874558611) (lf 97926681079912863791333380) (lf 17248936169) (lf 12886179868)) (node (lf 87650737709102135901454371) (lf 1712335) (lf 8658083937) (lf 13422362691)) (node (lf 97318390243469) (lf 6376087579) (lf 3178821) (lf 97318390243469)))) (node (node (node (lf 78582687194285503361908741) (lf 16040452263) (lf 123709890977949) (lf 3391829)) (node (lf 46731190509573) (lf 12684992669) (lf 7047274537) (lf 10470088732)) (node (lf 8117288054694580748428) (lf 99135754527523827993837576) (lf 811091) (lf 11274977320)) (node (lf 127004935774371) (lf 51132995625029) (lf 3547567) (lf 117661166649416))) (node (node (lf 110512261243017) (lf 11879686289) (lf 140202699612375) (lf 3408225)) (node (lf 14429642899) (lf 17114325179) (lf 15906726059) (lf 819207)) (node (lf 12819095703) (lf 1794253) (lf 8523833435) (lf 123156845821996)) (node (lf 97318121824393) (lf 118761685827734) (lf 3195163) (lf 1015887))) (node (node (lf 1433745) (lf 1360022) (lf 9445746397716005191888) (lf 3211631)) (node (lf 972865490711134356) (lf 565315) (lf 69826438324327) (lf 10201194520)) (node (lf 123708011454623) (lf 14832771277) (lf 115457138711704186097745982) (lf 1572931)) (node (lf 1053937981860438178) (lf 5973385241) (lf 3178809) (lf 126458870415456))) (node (node (lf 14027202705) (lf 104466155389082) (lf 1892455) (lf 3375485)) (node (lf 981871590655615122) (lf 1630279) (lf 16040730801) (lf 13892812828)) (node (lf 93469629776035) (lf 1712209) (lf 141304358772929) (lf 1597524)) (node (lf 8707655931444491223180) (lf 14832853147) (lf 3375433) (lf 8707655931444491223180)))) (node (node (node (lf 581639) (lf 1369121227842846736) (lf 1826911) (lf 3539285)) (node (lf 10537312403) (lf 1432179320012783646) (lf 57731139051561) (lf 11543830572)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 1040503) (lf 126455112319016)) (node (lf 11745419427) (lf 12544200349672429731860) (lf 3211535) (lf 13422788680))) (node (node (lf 24740957888517) (lf 12953460881) (lf 1843297) (lf 3375461)) (node (lf 1677910037) (lf 106115691421873) (lf 68726792478821) (lf 1015815)) (node (lf 1318945) (lf 1794243) (lf 70926889492541) (lf 139649520484396)) (node (lf 1044931881915957412) (lf 48934106603593) (lf 3522845) (lf 14362001492))) (node (node (lf 927837191354318982) (lf 20938293272) (lf 9445746397715736690848) (lf 3359091)) (node (lf 1269787) (lf 1614019) (lf 16040943847) (lf 123155503644696)) (node (lf 106113677893777) (lf 13758931085) (lf 140754603065566) (lf 1695936)) (node (lf 59926403964965) (lf 123709622509769) (lf 3326265) (lf 1015908))) (node (node (lf 82814444134824463330082835) (lf 68723570860061) (lf 108203214755541699262988326) (lf 3473789)) (node (lf 33537319477269) (lf 98531217821735768159698950) (lf 1153052362330144944) (lf 10469802012)) (node (lf 55528357437477) (lf 12396644407632502292496) (lf 3195139) (lf 15033983072)) (node (lf 1433647) (lf 53332555817045) (lf 3162443) (lf 1433647))))) (node (node (node (node (lf 1335443) (lf 11879702695) (lf 68725987057749) (lf 3342667)) (node (lf 1220629) (lf 106115557187741) (lf 127558852591782) (lf 3408255)) (node (lf 85837127663781805736230924) (lf 1646665) (lf 1007735) (lf 102265856147496)) (node (lf 11342749859) (lf 123709085524113) (lf 3293443) (lf 1015875))) (node (node (lf 1122313) (lf 11879702697) (lf 69825364418591) (lf 3490135)) (node (lf 10256524826167014998022) (lf 12953575599) (lf 15638012073) (lf 13422878792)) (node (lf 6375596055) (lf 8560262142083443753096) (lf 7986798679) (lf 11543273516)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 3277077) (lf 14362992726))) (node (node (lf 112160656195725) (lf 1548437) (lf 123710025212113) (lf 3539301)) (node (lf 84122774184073) (lf 141300197728433) (lf 59930162339885) (lf 92369177608216)) (node (lf 53328528744465) (lf 5436448837) (lf 14020088513050138345532) (lf 12482936890)) (node (lf 32438747504683) (lf 53332287348761) (lf 3178789) (lf 17046683732))) (node (node (lf 9731940489) (lf 94905178124558541550665754) (lf 6913024035) (lf 3424633)) (node (lf 10404369013426501148690) (lf 55531042086981) (lf 9372022478413690945710) (lf 92369446043676)) (node (lf 123708011454617) (lf 647239) (lf 2105473) (lf 15436611686)) (node (lf 90673421238059478307602444) (lf 119311374549144) (lf 3277119) (lf 90673421238059478307602444)))) (node (node (node (lf 4630618117) (lf 12819226795) (lf 68725718556749) (lf 3260753)) (node (lf 15944596496389) (lf 12953559213) (lf 57731273498697) (lf 10200743943)) (node (lf 121506572181645) (lf 57729796874309) (lf 1007715) (lf 109962437656616)) (node (lf 1368103) (lf 6107603027) (lf 3416479) (lf 13422420040))) (node (node (lf 92919001391241) (lf 11879686313) (lf 140202833862871) (lf 3244383)) (node (lf 10671562903) (lf 140200686117023) (lf 7449960547) (lf 14362001415)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 8389615723) (lf 13892943916)) (node (lf 97318121824421) (lf 122060287959238) (lf 3408153) (lf 1695844))) (node (node (lf 647215) (lf 12752044182) (lf 141302345474265) (lf 3457383)) (node (lf 119307280507017) (lf 9445602264933595480224) (lf 15906480301) (lf 10201096216)) (node (lf 123705863954589) (lf 6241755205) (lf 115457138711704186634747998) (lf 126456320278586)) (node (lf 102816082665643) (lf 6510288981) (lf 3522857) (lf 14362312790))) (node (node (lf 14026940553) (lf 104466222637226) (lf 13134568226422340206628) (lf 3539321)) (node (lf 120407060603027) (lf 112163609419970) (lf 16040927441) (lf 10469531676)) (node (lf 11208532131) (lf 1695943) (lf 8658067553) (lf 13423370312)) (node (lf 130304812884133) (lf 6107586587) (lf 3227973) (lf 130304812884133)))) (node (node (node (lf 73735) (lf 16040583343) (lf 123709890863261) (lf 3424597)) (node (lf 10182728842672787832836) (lf 1564735) (lf 57731273269289) (lf 11274616839)) (node (lf 8117414157133615939732) (lf 99135754527527676485877768) (lf 811059) (lf 117659019165736)) (node (lf 11745435815) (lf 46734814781461) (lf 3178761) (lf 123158724870216))) (node (node (lf 900803498022609030) (lf 106114751733905) (lf 122610245099679) (lf 3440993)) (node (lf 14429708439) (lf 17114325167) (lf 16040943787) (lf 1106020)) (node (lf 14966579351) (lf 1925325) (lf 8523833403) (lf 11543543852)) (node (lf 128104447402121) (lf 122060220711062) (lf 3244315) (lf 1695868))) (node (node (lf 1695889) (lf 12752044182) (lf 8302034753247350751392) (lf 3285391)) (node (lf 972861642219094152) (lf 581699) (lf 69826438291503) (lf 13892780056)) (node (lf 88521223381137) (lf 15906513101) (lf 115457138711701987074490430) (lf 1597632)) (node (lf 1053944579064430763) (lf 6510288969) (lf 3227961) (lf 15033401440))) (node (node (lf 7674638256168252833928) (lf 1548349) (lf 61029942616135) (lf 3391869)) (node (lf 981886983952629915) (lf 56630687899719) (lf 17248919785) (lf 10469670940)) (node (lf 1351717) (lf 53331750395977) (lf 17248821441) (lf 14362001475)) (node (lf 8707709976289488486540) (lf 14967070875) (lf 3408201) (lf 8707709976289488486540)))) (node (node (node (lf 1122439) (lf 97318524526761) (lf 69825498701915) (lf 3359063)) (node (lf 10537345173) (lf 12953575611) (lf 7047028777) (lf 12483354682)) (node (lf 6375612447) (lf 7969930299079227113608) (lf 974951) (lf 11275305000)) (node (lf 127005338427555) (lf 12544182333624451366932) (lf 3260687) (lf 139651399532616))) (node (node (lf 42334217805837) (lf 3959840803) (lf 106390194929471084095537232) (lf 3391845)) (node (lf 2214797335) (lf 106115691421857) (lf 59930565189677) (lf 1106044)) (node (lf 18144022470681) (lf 1925315) (lf 68726792364093) (lf 12886425658)) (node (lf 1044928033423917192) (lf 5973401685) (lf 3178785) (lf 15033172052))) (node (node (lf 1187857) (lf 1531963) (lf 9445746396616225063072) (lf 3391859)) (node (lf 32437673631771) (lf 1630403) (lf 17114718443) (lf 10201366552)) (node (lf 123705863938193) (lf 15906611405) (lf 140754603065534) (lf 1572948)) (node (lf 59927477723173) (lf 123709622509721) (lf 3359035) (lf 17046683748))) (node (node (lf 10134659219) (lf 68723570745373) (lf 131407277777063) (lf 3506557)) (node (lf 51131384602653) (lf 127008023060679) (lf 1071986469257216176) (lf 126454307012636)) (node (lf 55528088969221) (lf 14027432137) (lf 3227907) (lf 819267)) (node (lf 7449485359) (lf 68725987057755) (lf 3195211) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9e3de83c50f7d 0x1fa61e283d90db5 0x70219fc33f0019 0x1c3a3f5c4a30336) (w 0x123424d879b0336 0x1fbe33c86648fdb 0x14cc2a147f18cee 0x15fc33086008fe7)) (q (w 0x18523fac001065e 0x196c32147f78cf2 0x15fe2c0857e8ff3 0x19cc2ce45818002) (w 0x1fee00080510afa 0x19223fec0070319 0x1ffe31e86498d0a 0x19e433b480188f6))) (q (q (w 0x7dc0b881d89007 0x164430d480583f6 0x201e170839e8b23 0x20260aa816900b9) (w 0x1102405c04100ed 0x16342d1480d881a 0x1040fd458d80a2 0x166c33885968b47)) (q (w 0xb422cbc051005a 0x146a407c23902a2 0x104c2a248118cba 0x205634286749027) (w 0x188a40bc3cb0f29 0x206634486238cd2 0x110240dc41d0a9d 0x1924331481d8842)))) (q (q (q (w 0x20863348666903f 0x1932341c6850d05 0x19e431a464d8cd2 0x209622088238cee) (w 0x2e231cc63b0c71 0x209e1288255026a 0xcbc2ce86730bfd 0x4cc07a482980a2)) (q (w 0x16a633885a89057 0x1c62416c2390a05 0x32417c70902ce 0x19023a0c7410d3e) (w 0xe3428d46418cd2 0x1dd63ba800c9063 0x1992419c18b0e6d 0x8e439248358fee))) (q (q (w 0x62c0dd4837845e 0x19cc2da48398456 0x20ee17f84868b6b 0x20f61df838d073d) (w 0xc94191835305e5 0x16262c485ac907f 0x16b613f82790ea1 0x172420c6790c7d)) (q (w 0x1fbc31f4843844a 0x16562ca85bc8c7f 0x16f611281970381 0x1723f7c2a7049d) (w 0x211e10488458256 0x93a424c63b0cfd 0x65c3f7484b8326 0x190c32d8618909b))))) (q (q (q (q (w 0xa8e151805c909f 0x7c40f98363008d 0xb7416f8322808f 0x157a428c00d06c7) (w 0x123423848538556 0x64c0dd485588c2 0x21660c9825490af 0x216e115818b0385)) (q (w 0x151242ec65b0cf9 0x1ffc23e485f8a66 0x218e262854290c3 0xbfc1da48658a5a) (w 0x21a6332852a90cf 0x195c2f9458f8b1e 0x21ae15c82528be7 0x21b60c5822f0385))) (q (q (w 0x172437c1d103e5 0xa7c1294871832e 0xab4157805c90e7 0x21de341867490eb) (w 0x154a43cc2b504a5 0xa84151487b8842 0x21f60e882728547 0x9ba43fc48b0a55)) (q (w 0xa2413848818562 0x22162ff832e9107 0x9c2440c1cf1101 0x174443c0eb0566) (w 0x19a430b48899102 0x1d8a445c67b0c2f 0x140a0adc15902b6 0x154a446c4e5044e)))) (q (q (q (w 0x992286c50d0a26 0x141c2aa488f8a6e 0x18c18845558aae 0xe341d34063862a) (w 0x4cc1fb84388aaf 0x12b4257846c9123 0x12be334867a895b 0x11ba449c52d0a85)) (q (w 0x2c4433489588c2 0x15ec2fe832e90cf 0x1c4105805c8af7 0x8f4114805c8417) (w 0x225e0cd84868bfb 0x177a113c22700b9 0x2bc02e4815902a 0x4b4038805c9133))) (q (q (w 0x167c32b85e69137 0x58c11b82d08bcf 0x227e14f8270913b 0x150a30fc6850c3d) (w 0x952450c46f0a1e 0x143c23748a38162 0x4bc07c48a58a8e 0x11602281fa914f)) (q (w 0x180a454c18f08f9 0x9422c2c32f0b0a 0x219c3f146038326 0x129c28248678a3e) (w 0x22b606581ba9157 0x46a457c51f0fc5 0x2c412948b182b2 0xf3417183a09167)))))) (q (q (q (q (q (w 0x11c428a839e916b 0x22e620488b4916f 0xed2453c083114d 0x1a1432e48bb8162) (w 0x149c1cf88310c26 0x11b232ec461071a 0x1804197483188c2 0x22f605a82548c03)) (q (w 0x22fe051829704a5 0x2252460c8350739 0x942461c52b0c7e 0x4cc07c48c58336) (w 0x231e23084788267 0x1cf22cec59d00a1 0x21242d948c983f6 0x190e42e86428b67))) (q (q (w 0x11b242ec1430885 0x88402e48cb8c86 0xbdc23e42218462 0x209e0c98826919b) (w 0x151c467c88b0739 0x20c6171883091a3 0xe72469c18f04a9 0x101c1ce48d58a22)) (q (w 0x2366321846e91af 0x236e28985170a8e 0x232246ec2910495 0x1512464c4bb098a) (w 0x211246fc8d71116 0x211612a82530426 0xcba18bc379062d 0x10342a243798c0e)))) (q (q (q (w 0x19d2470c5330c0f 0xda471c47d0c92 0x1202068c06b01a2 0x19842cc48e589c2) (w 0x239e05183a88b33 0x17ba474c0350381 0x15bc29545ef8cc2 0x15ac2a948eb8a42)) (q (w 0xcc0e048ed8a5a 0x120a478c23b11df 0x7520ccc19909c6 0x12bc2a248f3896e) (w 0x19dc28f858e895f 0x23de1c683a891eb 0x23e62a285110735 0x19a433c867b0c2a))) (q (q (w 0x152230ac6670cca 0x140a30dc61b1092 0x1da334c37306da 0x187c3314849805e) (w 0x36247dc52b0752 0xae402e48fd8162 0x8dc42148ff856e 0x7c01283249087)) (q (w 0xf8c22e84330bfa 0x158a480c1670aea 0x1e6a481c8750866 0xc72482c70f092a) (w 0x1c72483c2dd05be 0x2416482849f0926 0x242615482a700b9 0xc7240dc4d31035))))) (q (q (q (q (w 0x22ba485c35906aa 0x134c2a848af8a3a 0x12cc1a1490d852e 0x243e281850506be) (w 0x34a488c19704a1 0x2bc43849138156 0x19da438c25304a2 0x28c2ab458f8b1e)) (q (w 0x24561c6839c8cef 0x11c248bc0b10765 0x106a1cbc515072e 0x1384281491981f6) (w 0xa94167491b8942 0xbce16e82f2859f 0x154a483c907121d 0x133c280490f8a5a))) (q (q (w 0x202e1c4880a923b 0x247e1e783bf0f91 0x24861e783d50db9 0x1422cfc6570b3d) (w 0xce420d45e78bce 0x14b42a2441b8662 0x249628a839c9247 0x249e1b8836d08b9)) (q (w 0x5242cd86710b7d 0xf3c3cb45bf80a2 0xc241d2492987a6 0x3ac1384309887e) (w 0x24ae15282870bfa 0x20a2496c3970735 0x9c2212c427084a 0x24ac167442781ea)))) (q (q (q (w 0xd7c28042cf850e 0x1fc42a0435586aa 0x24be01a80da9257 0xec2453c8a701a9) (w 0x199443f49318162 0x24ce467854490ff 0x24d612881971011 0x1b6a49bc0b704a5)) (q (w 0x12249cc3bf07aa 0x12ba024c84906c2 0x198a257c6670a5a 0x19cc32a46678d06) (w 0x17fe19784d90bfe 0x394000857f0b6d 0x16de018880a8aff 0x172405c1d104dd))) (q (q (w 0x2042111c2350446 0x124c29548118d0a 0x24f605a82529277 0x177a423c071108d) (w 0x74c0f945df8d0a 0x250622b87aa927f 0xa722bec57d0001 0x167c028429d8bce)) (q (w 0x179e17f84808b3f 0x250e155857505a1 0x11ea4a2c8d50a89 0x15cc168494788c2) (w 0xdb44a049498556 0xdc4448494186e2 0x34600f80d09123 0xc0a108c21111e5))))))) (q (q (q (q (q (q (w 0xdcc273430385be 0xc0616f830089cf 0x10ea182c2df0609 0xb74178443b86e2) (w 0xbbe16e82ee85e3 0x1f9a21cc3710871 0x8c0d247e7923e 0x2e601080b8834b)) (q (w 0xe201bc01f006d 0xdc444d4039803e 0x82e1b9820a9137 0x6622b2c2b50ac9) (w 0x6405441998946 0xdf61b2837c8153 0xbea17cc01d05f1 0x7417e42fb803a))) (q (q (w 0xb600b802c85fb 0x1362214c3690851 0xb5417644d986d6 0xdee1b2837a85db) (w 0x29a26dc36b09b5 0x6c0c840a78032 0x1fb624c87ec8323 0x23c244ac48d1129)) (q (w 0xf1447548f1894e 0x5e00b859691d7 0x219a1b1c363107d 0xdac2ff45978a3a) (w 0x20fe33489068bff 0xc22433c3851201 0x162c00043098786 0x160e2c180008787)))) (q (q (q (w 0x52000c5870001 0x166c02840158b26 0x1462d080508b0f 0x5b203ec5a500f9) (w 0x1814197416d8b8a 0xfc631583f0865f 0x5b228dc65f0a35 0x1a141f8416d8d0a)) (q (w 0x162e32d85f887e3 0x17ea2c9c65b0c9d 0x18ec313459b8c76 0x169633c85e08b43) (w 0x174228dc6790a35 0x17ac2e745c58bd6 0x562f580148b9f 0x161a03ec5eb00f9))) (q (q (w 0x19cc2be45878ce2 0x174633988848afb 0x175a2f0c6610be1 0x195c30745d78cc2) (w 0x160e32b85828bd7 0x142000c6310001 0x18c419740518c62 0x16ee2f485ba865f)) (q (w 0x17722e1c5e90b85 0x17a42f245dd8bd2 0xf0e2f483c28bcb 0x3216ec2dd0019) (w 0xb7c00643338666 0xcf619e800c85bf 0x322f4c7710019 0x1ca400645f18ede))))) (q (q (q (q (w 0x17ee386800c8bf3 0x32302c78d0019 0x1bc4006460f8f02 0x18ae3c2800c8c4f) (w 0x32318c7790019 0x1b44006463b8eae 0x195e3c4800c8c9f 0xd0a006c77d0019)) (q (w 0x2c1a140098012 0xbe616b82f88017 0xbf217dc2d705f5 0xd9c17c42fd85ae) (w 0xbee1b382fa85f3 0xc0a17ec36705f9 0xdbc180430386de 0xc161b783048603))) (q (q (w 0x17a216fc02505bd 0x1a9c2f843438d52 0x17c634e85f88bd3 0x18122fcc6990bf5) (w 0x1adc30745fb8d86 0x183e34a86268c0b 0x18c2313c6bb0c55 0x1ab43ba462b8d62)) (q (w 0x18ee351863a8c63 0x195a327c6910c9d 0x1acc00646578d7e 0x165e1f08596801b) (w 0xb3a32dc28d1111 0x2431d42cf8ae6 0x1986079833c8cbf 0x9b2338c4651021)))) (q (q (q (w 0x9c2136c0eb0566 0x6842fd46618cc2 0x1da339c51d115e 0x1b4a33cc0310712) (w 0x1b6a342c3d907ae 0x1b4a34ac3c907b6 0x1e9a34ac695102e 0xf5c3d54699878a)) (q (w 0x1a643d5469d8f22 0x1a9e05782528d33 0xa7c14282c90442 0x1f4c24d87188d53) (w 0x1ac60e387fa8d5b 0x1ace00580090c1d 0x1ade00580090e81 0x197e3ae800b0cbd))) (q (q (w 0x79a35fc3910739 0x5b210dc21b0076 0x20a20b6c1c908ce 0x11f2233c41f0846) (w 0x149443d46c388c2 0x1bc617184708da3 0x1c362a788190749 0x1b42394c0070141)) (q (w 0x84c0d247578a6e 0xe723b7c25304aa 0x1dc61e880910812 0x95409a807f0171) (w 0x5f4237477584a2 0x1df632384708ef3 0x18223c0c8410bed 0x12023c2c37b0af6)))))) (q (q (q (q (q (w 0x154a3c4c2f509a6 0xff41ce478d8536 0xaa42fe47fb871e 0xe7c175857c902f) (w 0x11941cb88109033 0x108c3c6487b82f2 0xda42a7478d8a6e 0x47c2a9488586d6)) (q (w 0x107c1f8411f823a 0xe721f8c38f07fa 0xe721f5c38f07d6 0x19c417640ff81fe) (w 0x15ec1e185ed047e 0xd1c1d045ed86f2 0xdec22143498692 0x22261fe84408ce3))) (q (q (w 0x2a479c09d0c9d 0x110a480c189008a 0x5e423749078292 0x252e12d86ca923f) (w 0x154a4a6c5210aad 0x2432b494f883a 0x94a4a8c7b70016 0xaac12849538556)) (q (w 0x255e49b85fc92ab 0x205e16988170599 0x1b8a2d1c5a31211 0x256e38f895984b6) (w 0x1eb43bf86b51051 0x201e043880692bb 0xe6a48fc465123d 0x10fa16cc2d905aa)))) (q (q (q (w 0xb224afc36506d2 0x320f6c8dd03da 0x1ba24b0c6fb013a 0x1e4a4b1c291051e) (w 0x24240f6496587b6 0xe3c1cd41ed8082 0x25a60f6811a92cf 0x22da329c32f0ca5)) (q (w 0x21043fb82eb02fe 0x101c2bb86dc92d7 0x200c299854112db 0x168c164496f8cca) (w 0x25bc25d82330b47 0x1b144b488f30312 0x9dc13d827d0d92 0x1512479c6d70d22))) (q (q (w 0x199440188f312da 0x147429548f38a66 0x15dc2b989210dca 0x96c36c86cd11e6) (w 0x68424148f392b6 0x252a4b6c4a112d3 0x11942c048f391e6 0x137c2ae45818c02)) (q (w 0x25c628a847c92df 0x204a4b9c46308d9 0x146a409c53304fa 0x252228dc2410722) (w 0x1b9436d82ab12ae 0x1a44295851d0a42 0xa4440b49578dae 0x199440188130d8a))))) (q (q (q (q (w 0x1b5c36c869112ae 0x94410382d092af 0x10c41c3805d1212 0x24e422f84590da6) (w 0x255c1dc83d31242 0x1a4436c86d70d9a 0x1a464ad88f304b6 0x252a479c4630ef1)) (q (w 0x27431346918d22 0x96c36649578dfe 0x19ec30b839a92b7 0x126c12d86de92eb) (w 0x185c1d046918d22 0x38c1f849778cf6 0x37c09f810287e3 0x24561e08914827f))) (q (q (w 0xf4420389770a81 0x10044ba854492f3 0x14541cd497b871e 0xb8c24e897d88da) (w 0x1de6262877892ff 0x2606119828f05a5 0x24420989771025 0x21ec0bf83c292ef)) (q (w 0x142c1c8839706f2 0xe6c26184bd0a32 0x127445a897f12f6 0x190430b867505c6) (w 0xf3420385450cf6 0xe943c4854e90f7 0x1e26292861f0d06 0x25ee29284210a9d)))) (q (q (q (w 0x13143fc867d0a85 0xa44375467d8ef2 0x8d41c1891c9307 0x23ce25f88f2923b) (w 0x94412981a31131 0x178430048999212 0x24d416842f985f2 0x89e11d8226926b)) (q (w 0x2616106817303a9 0x261e10982150abd 0x24420988cf1025 0x262612d8706919f) (w 0x11b4427c84f0735 0x26363fb86209317 0x263e1c6839d074a 0x26460ae823705a5))) (q (q (w 0x11c418a81ab08f9 0x1894420858b0b26 0x108421f41ab8c42 0x265617b84789327) (w 0x6ae24784610355 0xc4423c86490be9 0x26661c683a4932f 0xb2a4cdc35905e5)) (q (w 0x24ac295499d8442 0x267e284850f1257 0x237a412c8250a89 0x150246fc38d080e) (w 0x24244ce49a18a1e 0x94a4cec15d029a 0x28c12a49a38252 0x269e2c98618934b)))))))) (q (q (q (q (q (q (q (w 0x26a614b813d0591 0x192c4d5c7f70735 0x11b43c08310935b 0x22c049857c8f03) (w 0x12f40bc87f4935f 0xf4420384409363 0x16c63fc85b09367 0x26d639184c50e99)) (q (w 0x1a7c11c82ab1269 0x1d2c2b389890e8a 0x15a43a9873f0ade 0x15a44a48752926b) (w 0x1cfc49a86cb02ce 0x240a49ac56f0e96 0x24d411e85fd09e2 0x1d2c39f85690ea6))) (q (q (w 0x1a7c3a285670ade 0x2626272855e9207 0x8e438388671295 0x2bc43548678e8a) (w 0x11741d183e710d7 0x21d42b184f510ce 0x5542b38433047a 0x24d43a2869f0bfa)) (q (w 0x1cfc2b487531206 0x252a433c56f0e96 0x1174433874907be 0x554219856309ea) (w 0x8e42fe88750e0e 0x1d1434f8935047a 0x1cfc2b7874b0ace 0x82a34fc5690ea6)))) (q (q (q (w 0xaac16682cb1346 0x15dc1c2850290cf 0x24d60a6805c9207 0x120a022c22f0089) (w 0x8e40de494b89ba 0x26e626e85e6936f 0x76249ac15d1269 0x26ee0fd81f1099a)) (q (w 0xc6418983c905f9 0xc4e05780d885fb 0x95a46cc8d910c9 0x242402e8257815e) (w 0x16024dec237044a 0x1454236458188c6 0xaac16549bf873e 0x23542a049c18ae6))) (q (q (w 0x24fe266893e9387 0x1c0a4e2c27904cd 0x1aca4e3c75304fa 0x108440646b38dea) (w 0x14b430346f58286 0x272620688248c0f 0x272e0de806d037d 0x243a4e6c4131229)) (q (w 0xe406c49cf90ee 0x274e0d0825493a3 0x2e226ec4dd0911 0xcc0e149d5825e) (w 0x276601a81c293af 0xc724edc0b304a5 0xcc41b6836f05e6 0x277e25984e693bb))))) (q (q (q (q (w 0x15722d9c5b30185 0x1724f0c37306e2 0xa5412549db93b6 0x276e48489da93c7) (w 0x24d24c4c2ad1311 0xaac12882d1032e 0x279e14f82ca93cb 0x155a4f4c20f03a9)) (q (w 0x24d4164498d931a 0xd6c17949eb850e 0x155c05e891493db 0x18cc31a861f0fee) (w 0x2f61e384070882 0x30405f898d11ad 0x1bf205ec38d017a 0x24ca05fc605013a))) (q (q (w 0xe724c6c0910826 0x186e04884130c36 0x17ea05ec4210179 0x149405e49ef830e) (w 0x27c61ad8504817b 0xbfc2f3881b075d 0x174097889e8bcf 0x9440cb89eb046e)) (q (w 0x206e14f828704a6 0x9524eac08313a9 0x15ac05e49eb8336 0x25c41d440bd878e) (w 0x27ce03f825292e3 0x27d60cb82b704a1 0x103422188230a91 0x8c12a48238286)))) (q (q (q (w 0x190c2a449f78042 0x1fdc40188f893f3 0x185c320897c91f3 0x23424fdc5470cf6) (w 0x27f61c684130122 0x27fe28289df0a05 0x2806296856b0a9d 0x942501c139076d)) (q (w 0x2332502c255026a 0xeda466c48f08c2 0x1c4134a07816a 0x1b0e24786c2904f) (w 0x24d2504c0911171 0x282e16582cd044a 0x942506c2770591 0x6fa507c1970562))) (q (q (w 0x172508c9cb006e 0xc02509c909126e 0x26444844301804a 0x200c2a049919416) (w 0x108420f82f89417 0x66c252883a85f3 0x285614f82509077 0x275a50bc2e3073d)) (q (w 0xa4c2d14a19846e 0x19844f482728b47 0x3ce07980070682 0xa84139817103a9) (w 0x27a632185468cc3 0x28c013808701ad 0x16441d48315073e 0x18f4322861f0b36)))))) (q (q (q (q (q (w 0x118424782e308e2 0x286e1de82f7071a 0xb8c23e89a7073d 0x11841c682f7077a) (w 0x28761f9843a873f 0x6920e7c1cf04dd 0x7241354a1f82e6 0x941814a218a66)) (q (w 0x9601283048607 0x26e2182c7450d6d 0xefc4a646b78942 0x26262b98988929b) (w 0x5b2418c48f1061 0x14e41f8416d847e 0x116267804487e3 0x238229cc2b91345))) (q (q (w 0x1441348e184fa 0x26e611f8a20904f 0x237a422c9f71089 0xc4ed48df8776) (w 0xbe61b482f893b7 0x1c32233c36908cd 0xa54480470d8a4a 0x10961b484249203)) (q (w 0x286a4cec2931339 0xa3c0f64a1b8a4e 0x17b616a85ec83db 0xd1c2c3860906f5) (w 0x64220843f00ca 0x8142ab812506d6 0x19fc31c83090da2 0x108433d86170736)))) (q (q (q (w 0xeec30f838d0a4a 0x151433a868312f6 0xc26203856b0a5a 0xd1e1b783730909) (w 0xbe2001c00301e5 0xbc06940f385ae 0x133c266895085af 0x5d410782ba85f3)) (q (w 0x25024a8ca0504a2 0x16ac054441b8836 0x200c4e140a98b3e 0xb8c4fd45ab8fee) (w 0x8f443a4941898a 0x19624bdc2d3059a 0x8142a7405180a2 0x208429542058aa6))) (q (q (w 0x270e20383a08cb3 0x27ee17183d3137d 0xf3c4954a218932 0x71c1344a23880e) (w 0x289e3f88864944b 0xd5e281835709f9 0x1afa514c1cd03e1 0x24c4b5408b8116)) (q (w 0xa34078887c8d7f 0xae015831690fb 0xc5e00280410cb5 0x11ba32dc52d0da1) (w 0x6240fc4a2b82ee 0x80c0ff81ac83f3 0x1c5424d87c083ff 0x16ae04385aa945b))))) (q (q (q (q (w 0x1e7a2e6c5910b99 0x13340054a2f9062 0x74418b81f910fa 0x133c0fb41f9851a) (w 0xc5c0fc826d0446 0x7e6146800503a2 0x9b65028a0f00b9 0x129c27b80d11301)) (q (w 0x3464db824b1072 0x1e9c2b4827d11bd 0x1eec06286b30836 0x95404f80c91176) (w 0x1e8c12d86d71382 0x344389824b010e 0xdbc19c833b0662 0x7ac3ae87b70a66))) (q (q (w 0x75c0b8817303d2 0x16c19d874503b2 0xf4c4ee879080b7 0x1202062c7a30772) (w 0x1d72064c36f06e6 0x32427b80d193ce 0x1ecc26881e903d6 0x32602d833b0662)) (q (w 0x13dc0f581e901a1 0x288c3d1405b80b6 0x14b4291848d01a3 0x15cc2bb87bb0f56) (w 0x16c33485670eba 0x1edc25d81e90f5e 0x1a7449d405b8192 0x16c26840c98f22)))) (q (q (q (w 0xd1a02dc33b0662 0xcc426841718946 0x66c3d941d78676 0x7a6144827283b3) (w 0x62c0f481090495 0xa240f880470512 0x1e8a0f4c18b00ae 0x15dc3d581eb880e)) (q (w 0x1d1429985410eba 0x159c11784bb03d2 0x147c0ec41e99006 0x1234062852a83b3) (w 0x7643d7819b0f66 0x159c27b81e90cca 0x75c19c82f900b6 0xa3c4e040c58e26))) (q (q (w 0x7a62b4875d0f76 0x7a429583d30f45 0x129c3c8848b03b2 0x8bc1b9836d0a06) (w 0x210441887a283b3 0x128c3d981d90cca 0xdb428184a70f22 0x158a0ecc22f06e6)) (q (w 0x1d743dd81e98556 0xc5e1b883730ad2 0x14b41a3c9e10f75 0x12ec06281d88837) (w 0x1ebc19c82f90e26 0x27c02340c583ae 0x62c12581bb006e 0xec202bc05704ee))))))) (q (q (q (q (q (q (w 0x249c3d386d70196 0xee41e483db0376 0x225429580c902ee 0x150c33d86411042) (w 0x106c253879100ae 0xdc41b98503062e 0x147c117836f06da 0x15e0b887b3091a)) (q (w 0x14b418285650f75 0xdc419883730a66 0x6f20b8c3390676 0x15c27b822f0316) (w 0x16c06287af0976 0x75c19c82f90e26 0xbdc430883080af 0x59c493405b88c2))) (q (q (w 0x75e4988698818b 0x13420ecc0c50dad 0x159c17cc5030466 0xcec1b6833106e6) (w 0xcc41b982f88763 0x34217cc33b06da 0x1eac3db852d0a3a 0xbe42b985770f76)) (q (w 0x1ebc24d875d0762 0x1eaa17cc0570976 0xee40ec40d181a2 0x7a20ecc52b04b6) (w 0x3420f4c37106e6 0x58435940d182e2 0x15043d184131302 0x3440ec86651006)))) (q (q (q (w 0xc5c0f487bb0a3a 0xce419d833102e2 0xcc43db84d10916 0x13dc02b84bb0676) (w 0x14741a3405785f2 0x15e02b875c81a3 0x5640ecc29f0599 0x9fc13d86b3060a)) (q (w 0xce419d833104ee 0xee4062869c85f3 0x20843d9852b0942 0x219433e867b08c2) (w 0x1eec39787af05f2 0x3440f483170466 0x15c1b683730a02 0x5c412d86d70916))) (q (q (w 0xee40eb40c58f6e 0x1102068c36f06e2 0x75e21086d11352 0x75c3d380b1076d) (w 0x200c31c892304ee 0x198c332866d0d06 0x14740f580d10a56 0x15cc2bb87bb0f56)) (q (w 0x5c4062856709f2 0xdc412d86d70f6e 0x3163ae848b06de 0x1cba068c18b0495) (w 0x7a613b828f10ca 0x21c0f5c1770495 0xb8c45a885505f3 0x200c0f487a3080e))))) (q (q (q (q (w 0x1edc33287f71082 0x15dc3dd87ab0192 0x140428f85670ae6 0x8e43d787b30f22) (w 0x31438984a3094e 0x15c1b683730eba 0x147c24087b2818b 0x1d72064c36f06e6)) (q (w 0x288c262872f0466 0x1ebc3d187b3091a 0x159c1b783730902 0x3243db81710f56) (w 0x5c605582548193 0x31427d80c909fd 0x3261b9836d00ae 0x13ec06485770eb9))) (q (q (w 0xdcc1b68057018a 0x31605183aa80af 0x1502064c09f11b9 0x3f407f41e99116) (w 0x3fe0ac82c881fb 0xe92182c66104e1 0xe34499431785ee 0x42e481828663)) (q (w 0x1bc03a81c08673 0x46c1fa80f88677 0x15c02e40f98226 0xa8e02b82a280bb) (w 0x17f21a3c0571011 0x15c422436d80ae 0x88e02b822286df 0xb3a1b8c05710e1)))) (q (q (q (w 0x15c43a42cf80ae 0xec602b88fe86e7 0x242220dc057108d 0x15c35444f980ae) (w 0x2e02b800a8acb 0x22110c0570441 0x15c40b400980ae 0x7b602b81ec8b93)) (q (w 0x89a2fec0571201 0x15c44c422780ae 0x19a602b89348cc3 0x279234cc0571339) (w 0x15c4c8469d80ae 0x1ace02b8a128d53 0x206a36bc05713b5 0x15c4de471380ae))) (q (q (w 0x168e02b85a28e5f 0x210a3a2c05712f5 0x15c0fc475d80ae 0x15e02b826c83f3) (w 0x9c2136c4e10905 0xa5c127479193aa 0x20c43ea47a3831e 0x8c12747a78fa6)) (q (w 0x219c42947ab8042 0x1ece18183ae8f5f 0x17a23dbc4e500b9 0x128427d47bb8016) (w 0xe2441f480989c2 0x13844294817847a 0xdec21f481b8ae6 0x127c24d87989087)))))) (q (q (q (q (q (w 0x211e0cb805c908b 0x218628f85210f99 0x8e38980231429 0x1bc2389c3d512c9) (w 0xe6a378c509093a 0x219e28582e3079a 0xdc2438c03100b9 0x16da43ac9f70762)) (q (w 0x1faa2dbc23502ae 0x10d42ae487d844e 0x22660588872886b 0x237e0b1815100b9) (w 0x1cbe0cd872f0381 0x93a47fc3891235 0x68c3f749018336 0x9c06947ef91be))) (q (q (w 0x66c0c389509213 0x2144488a06924f 0x24ee0ab836e926b 0x9660d182b104b1) (w 0x96612c888700b9 0xac605580ed0109 0x195a443c0990c55 0x33449d49658132)) (q (w 0x8142ff854e92f7 0x1c5c18487148bff 0x2814067887c9323 0xe24cec19b04aa) (w 0x34a4d4c2bb00a6 0x26f6029812b0072 0x21043fb892d1169 0x10e41db49db85c6)))) (q (q (q (w 0x34c0d189a893bb 0x26624d4c25504a6 0xa5c12849e18842 0x14aa4f2c19b0da2) (w 0x12643b24a138cc6 0x26941d34a318eb2 0x187c34189e50a22 0x26963b084210336)) (q (w 0x46c199833d0831 0xa2c12c82b100ce 0x25ec04f80d313ee 0x2c41f089d31352) (w 0x284a12cc97b013e 0x1d94250849b0f12 0xee43af83e5071a 0x10843b4852d0ada))) (q (q (w 0x1c2412c87630ec2 0xcf44ee42598ed6 0x92a158c09b05be 0x10844a649a984ee) (w 0x279604d863a93bb 0x92c0bb89db0ec9 0x1d64159849f0562 0xf8412989d30ebe)) (q (w 0x1d8c4fb83b90162 0x5040a2829c8563 0x108432d880d040a 0x1cfc13b82b10ec2) (w 0x14b420688e11246 0x1a0c40186390ed2 0xee433186650cda 0x1bb438486a10eb6))))) (q (q (q (q (w 0x1d8c3b5856d04b2 0x51624d852a8283 0x15b40a082598eca 0xee43b587090ec6) (w 0x21c20a0c9f7133a 0x2774399401f803e 0x47c03285be853b 0xac61028441087e)) (q (w 0x944438c20d143d 0xb8c0d54a3384de 0x4e413982ba8357 0x84c50f83b71122) (w 0xf8412a82530606 0x12bc29548918162 0x22444828277095f 0x22460a083b907c2))) (q (q (w 0x1184171884f08e1 0x110407e82b0909f 0x1d84210838d01fb 0x14b420388910a8a) (w 0x1fdc40186390ed2 0x198c332866d0d06 0x1d6c1dc80bb0a56 0x12543b1856d0d42)) (q (w 0x1d7c0a087670e12 0x280c02e42b18ed6 0x25ec10980d3005e 0x2c44fb825304aa) (w 0x14444a783b69123 0x155423b852a92f7 0x187c3418821074a 0x93a23bc6330c6e)))) (q (q (q (w 0x1a222aac7ab108e 0x55c06946598cb2 0x1e8c23e4847805e 0xe9428885150aa6) (w 0x1d921d2c61f0c92 0x198c29587a3891a 0x1d841dc894d0c3e 0x224604f88909407)) (q (w 0x287e249848d0f31 0x287c3cd84990fb5 0x27c49d80d2946b 0x28de31c866c9277) (w 0x163a51cc1870c61 0xb8c3b24a3b891a 0x1a0c3fb897b0736 0x14ac20486630cca))) (q (q (w 0xa5c44884930dda 0x94c3af83030eb2 0x1d9c15883b907c2 0x24ea448c56d0282) (w 0x16242ed493b806a 0x494046825d014e 0x187c3fb894d073a 0x1104319863508ee)) (q (w 0x4f449d86ed0812 0x69c1dc80bb01a6 0xe3401a84210ada 0x1fdc43f41258ebe) (w 0x64c0c3839d037e 0x27c376863b0812 0xe3409280870136 0x1d841f280350ebe))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c15883b91122 0x18ea092c56d0282 0x280c3af41bf830e 0x28c05887610842) (w 0x5043b3856d024a 0x50634183a4824b 0x6462be85cb0321 0x1d8a158c1870019)) (q (w 0x8b402e4125824a 0x6160c281bb043e 0x1daa1d2c58f0a89 0x107c4444125824a) (w 0x15f61ba844288ef 0xe9a2c4c66711d9 0x1ac1b743a78842 0x2c42e5c0d701aa))) (q (q (w 0x1184248877890ff 0x253405185ca8923 0xf1429586630c3e 0x10843af887f0ec2) (w 0x1254092887f0ec2 0x11f2444c56d0e12 0x199432487f7124a 0xf3c204852b0cc6)) (q (w 0x3640ab86ed0ebe 0x674159805d003e 0x9543b78253031e 0x1c2424a86a308ea) (w 0xeca0abc0b1010e 0x94c10982bb0272 0xbd4181815704aa 0x11d409280b1076a)))) (q (q (q (w 0x14aa0abc8890ada 0x1d7c204838d1182 0xf14043809f0dda 0x15b444481570ec2) (w 0x55e3b18709092a 0xed44e9809b05bd 0x3f2444c0b110fe 0x19b434187f70c72)) (q (w 0xc2412c86630cca 0xe343b4852d080e 0x1a843ad80bb079e 0x1d843af84210ada) (w 0x49438487671112 0x50207ec76302ae 0x32062c61f018a 0xa5c2a941418136))) (q (q (w 0x3143314157883a 0xbdc21080c58a56 0x207e40f847c84b3 0xeae1d582f70f25) (w 0x14aa12cc49304b1 0xbdc0624891946e 0x155c1d540c58926 0x26c05580d68757)) (q (w 0x230642c800c81af 0x2c445d885905bd 0x2496253836285bf 0x1d62335c58b0cd5) (w 0x1d8421080c5124a 0xf3c2b682df004a 0x35c3b387630ebe 0x96216fc12501fa))))) (q (q (q (q (w 0x22ec3b042598ada 0xd43ac830304b2 0x3f4092876705be 0x9663b1875f079e) (w 0x14ac518803510f9 0x66c4d28a050cc6 0x1d7c1e782591112 0x15b407e86a3024a)) (q (w 0x215207ec76b0ec6 0xb8c395412585c6 0x169c04b42598e6e 0x5e40bf83910b06) (w 0x1fdc4ed88b50736 0x194c265409785c6 0xb7e0c4886e82f3 0x3d204bc49d012d))) (q (q (w 0xd2c0bc44cb8262 0x9bc265827282f3 0x132e42a87668697 0x160e1e7849913b5) (w 0x92a2d3c48d118d 0x27c4f14653810e 0xf6449086d890df 0xd3c1a884729113)) (q (w 0x14d420f8552869f 0x119c308884286a3 0x12744ed46118b1a 0x17962f28378893b) (w 0x210e50282270375 0x2a21d9c0b50765 0x194c1d040198032 0x194e3fb80a984ee)))) (q (q (q (w 0x3d2463c0ab04a5 0x9bc0578173067a 0x27c129825104e2 0x3d646387ab0496) (w 0x1eae38281890bf1 0x1eac0c581870be1 0xfbc1c880e68f57 0xe341df839c87df)) (q (w 0x13143218894924b 0xd04213464390ca 0xe7a49dc985084f 0x10042a2439f891e) (w 0xe341de8316934b 0x280e1e9852a93c7 0x28c620882e70735 0x225251ec1870cad))) (q (q (w 0x122c47d4a3f8976 0x23ee244848305ea 0x1b0e32488d30d85 0x6f2469c02f01b5) (w 0x275c02e4a418326 0x2124ebc4a7044e 0x6f2059c0b301d2 0x129c11389d7032e)) (q (w 0xa400a877c9487 0x11b200ac03d0302 0x195a014c2d505b6 0x1c3216ac701013a) (w 0xe341b3836b06d2 0x166c18a470d8f4a 0x1df600487ba862b 0xbdc30f88e70d85)))))) (q (q (q (q (q (w 0x1eee25d84fa8d87 0x239e20784c30a81 0x172522c0a311ed 0x6ea010c021016e) (w 0xa3c0684a47805e 0x222621e88889493 0x196a16bc16305ad 0xa2416f465b8ad6)) (q (w 0x233629388cc85bf 0x1d124f1c52713c5 0x149c1cf47458ae6 0x160028184873f) (w 0x181a0c2c52513c1 0x69c34846078ad6 0x16e247805a8d23 0x26f202bc9f700ad))) (q (q (w 0xb6c2c049bd826a 0xeae29383aa85b7 0x288a0bcc36502f1 0x142c4bd45818ade) (w 0x210e4fb884292f7 0x23ea00ac2e50029 0x257c30842e58a42 0x6161dd81848c23)) (q (w 0x213a02dc52700b5 0xf344ed484f891e 0x560478014879b 0x62047c01f063d) (w 0x1b8a00cc12100f6 0x11b2090c7cf0162 0x6c23e48fb8986 0x131446c401d803a)))) (q (q (q (w 0x5dc3fc86f091b3 0x5d40e889508de3 0x276e267850492a3 0x2786200838f1265) (w 0x130626484c106f1 0x37c211850d1389 0xf1c40e44c98a6e 0x207601a886c8a1b)) (q (w 0x259a436c4a70a05 0xf2429549678802 0x129c40e4a238932 0x11c44d8846c903b) (w 0x1da16dc96705b6 0x72444749b18066 0x14b43da4a4b847e 0x14c44d24885910a))) (q (q (w 0x261625b8984934b 0x20a22f5c5eb0b71 0x20aa357c7770d5e 0x89c4d8477787ee) (w 0x157c21987b69057 0x1e923dbc5710ac2 0x1aba4d8c3671332 0xda44d846af8f4a)) (q (w 0xe0c11a89da949b 0xe0e2048102846b 0x20624edc38f0739 0xad41284819935e) (w 0x29460198320949f 0xc823dbc3b10f6d 0x20c2529c2e10916 0xe244554a558c7e))))) (q (q (q (q (w 0x273604889cc9157 0xfa43d949a7934e 0x2014020805c8f67 0x296604e85fa94af) (w 0x136a186c30d06f5 0x1c02028c36b00a2 0x1da4043809111ba 0xbdc249847c89b7)) (q (w 0x237c07e4a5b8a42 0x5bc1284a5d82ca 0x25244fa834694bf 0x132c3b24a618472) (w 0x298e4ad87088997 0x15142a485331369 0x29962468604936b 0x299e29587f11369))) (q (q (w 0x1da4392827b0e7d 0x1c940be870894d3 0x13144504a6b8eca 0x29b625188e49143) (w 0x1c9439f84c50fe5 0x12537c7650ed2 0x15bc1d240058326 0xd042684a71881a)) (q (w 0x15a43b44335866a 0x29d6251826c94e7 0xa6413282010aa1 0x18fe31f84728403) (w 0xa6c13381230aa5 0x73e15081ce94ef 0x2512150c3890a05 0xc824a2c7f71006)))) (q (q (q (w 0x30c0138327075a 0x17bc30643ad8146 0x1d9c246837b05da 0xc3c3ac83ad13d6) (w 0x2ec2958a630916 0xd241ba86650b5e 0x1dc428589cd0ec2 0x18d4221806105c2)) (q (w 0x1654083800f128a 0x50c46a85450d02 0x2441e884130742 0x30c18683a885db) (w 0x18b4073842900f6 0xde42e885bb0c16 0xd3428385110a5e 0x26942a2812300c2))) (q (q (w 0xe0c08388130c0e 0x187430b85950cf6 0x18d4221880d05da 0x1d544a286210b5e) (w 0xf4420980910eb6 0x12f42a040618286 0xa2c376407b8a5e 0x48e040827081cf)) (q (w 0x27fa176c6370a19 0x1b603680550712 0x19fc04885910741 0x5d2186c4130a82) (w 0x13144f44349896a 0x37c07086b0869b 0xe0e29b8267111e 0xb4c16581630545))))))) (q (q (q (q (q (q (w 0xd361a68490875b 0xed225ac2ab1165 0xd74179450d815a 0x4ce1fb813286bb) (w 0x298a2ddc99f08dd 0x69c3b5851d01fa 0xec446340fd887a 0x21bc52f863a8bdf)) (q (w 0x16dc35183b10bde 0x3f63ac80fd12b6 0x219c30c86f110dd 0x2ec04b8665028a) (w 0x101c1e7856f01f6 0x3f43b28a63012f 0x1d7c0d386a10eaa 0x13143b240fd8ed2))) (q (q (w 0x3f63b480fd0e4a 0x152417385e50501 0x2104401839b0ef2 0x14c40a286650fee) (w 0x267c28385110a5e 0x28ac12543b18936 0xec42a0867b0c82 0x1d6c3aa825f0516)) (q (w 0x267c4ad809f01f6 0xf3c07e856f0936 0x97e3b4875f080e 0x25fc43f83e10eb1) (w 0x148430b86410ec2 0x14cc2a085810cf6 0x15bc24d825f0e7e 0x1da43af8407079e)))) (q (q (q (w 0x3f64ad809f01fa 0x1d9212fc7f10a91 0x200c45240fd81fa 0x5f4450428b9082) (w 0x150a1d8c8031082 0x189a297c267102a 0xa6c26445b78312 0x1c055876e8993)) (q (w 0x17be04d89128bcb 0x36401883031175 0x22cc27c81630162 0x280a306c7670d76) (w 0xedc3f6841d0b12 0x1e6c2b687db0fc2 0xf7c1f087d50606 0xa5c05882550c1a))) (q (q (w 0x12d445787e31166 0x1c722c4c7c30ece 0x180c313460d84b6 0xc0c50386268c5b) (w 0x13e44878a19083a 0x189a31bc6bb052e 0x18dc3f146a3927a 0xe9424586a30556)) (q (w 0x233c4a2850b0d0e 0x162437083d50ece 0x18de29987c30826 0x15bc3f18a610fa9) (w 0x1d9c35d86370ad2 0x136440c86548c6f 0x154428c84b1038e 0x185c4dc826704d2))))) (q (q (q (q (w 0x19ec06e85df0d06 0x9ec43280850cea 0x189c39c8079016a 0x1e0c35c81870316) (w 0x162437087c307aa 0x14cc45782970fb6 0x1f8c2b4829f0e9e 0x9243f087670556)) (q (w 0x12c62c486e10c1a 0xfec045807b0fe9 0x255c34883eb02d6 0x1bfc46e815d010e) (w 0x1afc487881311ce 0x199434187f71006 0x1ae424d81450cc6 0x1f0c1ea87b10f06))) (q (q (w 0xa5c3ed85890dc2 0x14cc45786bb09f2 0x1f8c2b4829f0e9e 0x12c43f087670556) (w 0xcc2bb87b287d7 0x255c35481930376 0x12c427c85890dfe 0xaa41f5871d0eba)) (q (w 0x136612386bb0ece 0x3ec13e87290c6d 0xa7c3a787e10b12 0xfac38e84b10ece) (w 0x122c32c4655810e 0x64c20e81bd0aa6 0xf5432a895709b2 0xa5c2c486e10f86)))) (q (q (q (w 0xa7c3a78533115e 0x1f8415587e30ad2 0xfac38e875d0962 0x136635d87670552) (w 0xbac0b585df0705 0x25dc31b85190cea 0x1ce404888cf1026 0x92c52486ff04ee)) (q (w 0xfac38e84d911ba 0x1f8c02f85690962 0xa7c15584f90e9e 0x1e0c35d86b9052e) (w 0x1f0c1ea87670f62 0x1f843ed85890dc2 0xfac49e862c87d7 0x1bfc4ab88dc87d7))) (q (q (w 0xfac30644b18ece 0x6921f5c5890dc2 0x250a26cc007130e 0x16410380b902ce) (w 0xb4411e87b68173 0x94c26c80b9068e 0x1f541558a6104a2 0x159c2b4856f0fc6)) (q (w 0x2e61f587670d76 0x12c41a3c8130f85 0x209c38e44b18172 0x1d9c06486e104b6) (w 0xd1c37f44d987d6 0x218a1a3c4b109b2 0x12c639c87db04f6 0x1ce426cc5e50b6d)))))) (q (q (q (q (q (w 0x13143ed458984f6 0x16242a184d90e72 0x14cc0d3825b0dc2 0x62c25844d9868e) (w 0x14cc1a384d90e3a 0x213446f80d2868f 0x12c6055809b006a 0x19a437f89cd0f85)) (q (w 0xfac3e687670d76 0x65c153825089b3 0x1d9c25886e109b2 0x1bd43ea44d98d76) (w 0xb4414885770dfe 0x1f8c1f587cd0592 0x240a2c4c7671292 0x196c2a887d509a6))) (q (q (w 0x25243f18589052e 0xfac43087cd0ece 0x8e425886e109b2 0x1aec0c38627146a) (w 0x1f6a26cc48b0ece 0x136438e8589828a 0x185c33a86830a66 0x2084295867f0c72)) (q (w 0xfac43083470cf6 0x16de209892489b3 0x16261f588610b11 0x65c0c986d70c4d) (w 0x288c3cd89b71432 0x13642c4871d0fb6 0x19ec410852b0916 0x21843e68767068e)))) (q (q (q (w 0x1f0a05cc0b907d6 0xfac3e680b9077e 0xbb630b82ec8173 0xb4c16682a90eb9) (w 0x2e605c87e0868f 0x1d9c14f82831465 0x1d3a26cc0b90e9e 0x16263b380b9142a)) (q (w 0x94c4ea80ab0c4d 0x227c26c85890326 0x1d3c141829f07d6 0x217205cc7670172) (w 0x15f444643eb8812 0x2274168805d027a 0x8e41558573101e 0x15f64a2866489b3))) (q (q (w 0xa1e143829f01fd 0x16262b9889d10e9 0x129c28189df1155 0x180a306c38900aa) (w 0x14c44f04627853e 0xb3411882a28a63 0xf8447e423185a6 0x237c066884c8c5b)) (q (w 0x18de203885e819b 0xe9a32ac29f04dd 0x213446f43a7878a 0x196601a80b10c5a) (w 0x9c210bc21709cd 0x9ba351c0070eee 0x157c2b086a30422 0x1a8e20e88ec8423))))) (q (q (q (q (w 0x1582358c56911b1 0x238430746b98ae6 0x51e0a384428d77 0x2e235fc40113b5) (w 0x11d418146e18fd6 0x139e23a84e68607 0x2e2012c4750049 0x120405c44e189c2)) (q (w 0x121e24380b88903 0x2e2241c4830171 0x122405c4485890a 0x69623a81a48913) (w 0x12a2250c4a10171 0x129405c44a988ea 0x128e25180b8894b 0x2e20cdc19b0171))) (q (q (w 0x138c05c447f88fe 0xbfe17f80b889c7 0x2e20d0c1a10171 0x68c05c4195832a) (w 0x67e0cf80b88347 0x2e2378c8970171 0x11d448246f59236 0x6660cc80b88dff)) (q (w 0x2e238ec9690171 0x198405c472992da 0x1ce63c480b88cc3 0x2e23a7c94b0171) (w 0x239405c46b78d6e 0x137626e80b88ecf 0x2e22f3c5e70171 0x11d4438476f9076)))) (q (q (q (w 0x1e0e4f580b88eef 0x2e2397c72f0171 0x202405c47899036 0x1ec63f780b88f37) (w 0x22ba3d9c9010171 0x21f405c47b788ea 0x1f3647f80b88f87 0x2e23d3c4750f4d)) (q (w 0x274c05c47d5924e 0x1f8623a8a328fb7 0x2e23f1c99d0171 0xb9405c47eb918a) (w 0x9b613680b885cb 0x2e2265c4750995 0x29b405c47ef94ea 0x1b623a806c8173))) (q (q (w 0x18322f2c4750bc9 0x11d410b460d88ea 0x144c28c88d0842f 0x1394156856288eb) (w 0x203625186f09013 0x203e253838914a1 0x47e211811f0881 0x1721c1c2790705)) (q (w 0x27dc151405d93ee 0x20564fb889a8547 0x82a1b6c9f706d9 0x27dc111420b93ee) (w 0xdc64fb83708447 0xdca167c9f7059d 0x27dc20d437393ee 0x13e64fb84f88837)))))))) (q (q (q (q (q (q (q (w 0xcca2b2c9f70ac9 0x27dc19f433393ee 0x20664fb8850867f 0xb7219ec9f70679) (w 0x27dc11042dd93ee 0x17264fb85c88443 0x89a0f6c9f703d9 0x27dc330422793ee)) (q (w 0x19a64fb86688cc3 0x1a7234cc9f70d31 0x27dc354469d93ee 0x1ace4fb86b28d53) (w 0x1d122d1c9f70b45 0x27dc3ae474593ee 0x1cbe4fb872e8ebb 0x1ec23d7c9f70f5d))) (q (q (w 0x27dc3e147b193ee 0x206e4fb88de8f87 0x290a3f1c9f70fc5 0x27dc4eb483b93ee) (w 0x20ae4fb882a90a3 0xeb242ec9f714ad 0x27dc52e43ad93ee 0x12c64fb84b090bf)) (q (w 0x8c226cc9f709b1 0x27dc066423193ee 0x19664fb8658819b 0xd2a1a3c9f7068d) (w 0xd2e00381d103f2 0x172424c2371091 0xb34103812900e2 0x187c324897080e3)))) (q (q (q (w 0x1c744868250840f 0x2bc02e48618342 0x9c4075875c90c7 0x95c3ae48718592) (w 0x8f427c487d8586 0xaac2c4488f85a6 0x1f9c32c89288b13 0x225e27c82d08cb3)) (q (w 0x226e3f5802f09f1 0x172416582a71035 0x229615182709143 0xe0a457c81b01b1) (w 0x128c24248c59496 0xd449487be91ab 0x2396270855c91bf 0xdb2286c2ff0a19))) (q (q (w 0x23f6450815182a2 0x273247fc4131281 0xd320f4c41303d2 0xa3c37d87350826) (w 0x24063eb82770522 0x248a481c0af13a1 0x13e43f549058ad2 0xb3a486c19b11e2)) (q (w 0x289c51142cf8cd2 0xd439749138ad2 0xcc620983308e5f 0x5141dc814101a9) (w 0xec43ec86650a3a 0x94c38c86ad0556 0x1f5c3d887db0f06 0x1c620a0c7d30e6a))))) (q (q (q (q (w 0x2084248852b0cb2 0x104c2a4867b0c82 0x131404f86fb0f7e 0x123428f87d70e6a) (w 0xb5c27c82528cb3 0x1f6443c874a8f63 0x5f433e88d90a66 0x118432c87b10e32)) (q (w 0x1cd43eb8141091a 0x1f9c19841418fa6 0x502198c0870f7e 0x1f5c4a987d90ad2) (w 0x9ec439874a8283 0x50639a87d70282 0x199232cc36d050d 0x159c48dc1450762))) (q (q (w 0x19643a5827b0b92 0x1f9c38c86ad0fa6 0x56c14880c90562 0x2bc05587350fae) (w 0x50405887c90a42 0x1c642b381448cb3 0x1f4c12282b11142 0x24a62b487d8924f)) (q (w 0x1c6448081450f12 0x1e5c493824b1076 0x185c410839b05c6 0x234433d808706da) (w 0x104c1c684c50a8e 0x2ac3df87e70fa6 0x2c43e48521015e 0x196437d827f0282)))) (q (q (q (w 0x2522468c7350fae 0x58c330490186da 0x24ee49d8654924f 0x1f6414f8283149e) (w 0x2344299852d0e96 0x50405580af0cb2 0xcc20a0c7630fae 0x1f243eb85690a5a)) (q (w 0x1d2c14187628663 0x19663eb85470a66 0xdca468c2830759 0xdce3a282cb02c6) (w 0x92a469c16311a5 0x1c62003c0070142 0x50436e894384b6 0x1fbe0ca87ee9297))) (q (q (w 0x61c0ca84a3136d 0x2624167821092af 0x104c32c42118ae6 0x1f5c13b82910df6) (w 0xc0405a82b0859f 0x24340cd880d136e 0xac64a584a30f06 0xb3c29589c11251)) (q (w 0x1904420867b0cca 0x50436e87bf07aa 0x147c3eb8735098a 0xb3e3e982b1091a) (w 0x1640c986d70019 0x129c41d89b71432 0x1e9c44a879702ee 0x13143df8239059e)))))) (q (q (q (q (q (w 0xac43eb87350fa6 0x1d8c0a086dd1286 0xac625389d88283 0x14843e480b10f05) (w 0x42c51442cf8a3e 0x2922149c2930cd2 0x1e5a32cc14112c2 0x122c24684990e5e)) (q (w 0x8ac14782ca8e5f 0x1e9e03489ba8e6b 0x1f264558a3f0f99 0x35c3f380b11181) (w 0x1efa3e6c8df0772 0xe923e6c7cd1242 0x1234299827d0ad2 0x1e0c3a587d90a3e))) (q (q (w 0x3403f887312a6 0x1c3df87d30826 0x1d8c0c5828f1492 0x1f3407d81410fae) (w 0x23060a0881d0fcf 0x259c30085d704b9 0x104c17188e700f6 0x199440187f70a5a)) (q (w 0x1b822ebc5690a56 0x175c3df489b9136 0x1ea43bd85890fb2 0x1f5c05d87cd034e) (w 0x1e5c3f3872f059e 0x22b442642cf9182 0x1f4a2c4c81b032e 0x32167c763059e)))) (q (q (q (w 0x87c02e45d78156 0x64c32c421f845a 0x168a116c2cf0ec6 0x1aa40de829309ee) (w 0xa5446e86590456 0x1bec11687630316 0x3e2116c141059e 0x7b412a8a050156)) (q (w 0xa3c0ad809f050e 0x6242eb825481f3 0xa1e0a0828f0496 0xcc450a827d0e95) (w 0x3e437d82871146 0xa3c4e087d90fae 0xe9207cc7630282 0x93413e80d90772))) (q (q (w 0x7c4164874b00ce 0x5cc40d8655008e 0x34209816f033a 0x27c04d86fb0f7e) (w 0x504356828f0fae 0xbd418a4047845a 0x51417189350cda 0xc41dc879707ca)) (q (w 0xb1406980d5004e 0x179446380ab0cc2 0x92c0c4800d0f7e 0x14b428e80f9008e) (w 0x270445087d90ace 0x1f4c14787190fae 0x8b43b181410d5a 0x96c36e87630466))))) (q (q (q (q (w 0x3611687190282 0x110a023c57306e5 0x11e207cc3770816 0xc5a0a0c36706d6) (w 0x8e447441f18792 0x1ed42b48884845b 0x123c1718996850f 0xdac1b3836508c2)) (q (w 0x101c2b7895e8527 0xc56043898e859f 0xd0a198c2ff090d 0x32004c00b0012) (w 0x15d4006400b82c2 0xd0e227800c82c3 0x321b9c5770019 0x57c0064377888a))) (q (q (w 0x102e2b8800c82bf 0x3220bc4170019 0x112400643818702 0x10be217800c888b) (w 0x32215c42b0019 0x10cc006442d885a 0x10c6218800c8867 0x32223c4470019)) (q (w 0xe1400644498896 0xe1e1c3800c870b 0x321c5c38b0019 0x1134006444b88a6) (w 0xf8e1f1800c889b 0x321eec3dd0019 0x59c00643df87be 0x113e228800c82cf)))) (q (q (q (w 0x3220ac4150019 0x54c006415582aa 0x53e0a7800c82a7 0x320b4c1690019) (w 0x117c006416582ca 0x114e22a800c88a3 0x3222ac4590019 0x115c006445988b6)) (q (w 0x3622e800c88af 0x106221cc43d0871 0x10f41f44419887a 0xf9621e83e487d3) (w 0x217a21ec43d0af1 0x15cc404445b80aa 0x117e0b1884888bb 0x268a243c3e10a19))) (q (q (w 0x129c116450d8256 0x15c6029882a845b 0x84218bc527062d 0x6c0c84211854a) (w 0x6465348a6e8037 0x16fa2bac53714ed 0x14dc100411d823a 0x14be299852e8403)) (q (w 0x1b0a062c5230189 0x9e446245778a4e 0xf8c0b384508af3 0xdb427185028baf) (w 0x4b40b4865980ba 0xb2a096c45308a2 0x5a41b686ad89f2 0x280a361c5c902aa))))))) (q (q (q (q (q (q (w 0x126417183110cd6 0x19ae1e9836706ca 0x141236ec42f0d5d 0x1cc22946fb870a) (w 0x8e43ad471988aa 0x138421a80088e5f 0x148436e87b88e97 0x13c026804b0a3a)) (q (w 0x1b76196832b0652 0x1d6a0a0c4610281 0x12340a0476386e6 0x1ee42b9875a8283) (w 0x15cc3dc477b8a3a 0xb3c3198683050e 0x1d6c3bd87a10f6a 0xf3c1b947638ec6))) (q (q (w 0x1d8e3ad87a10ec6 0x14241cd853b0cd5 0x22dc2398471072e 0xc442fb87f71082) (w 0xd941e9849905c6 0x1dee3da87a106ce 0xf743cbc3850639 0xf7418e47a985fe)) (q (w 0x10cc2b1431d85fe 0x138437a836d055e 0x1a2414387b90eb6 0xda418e89b10c46) (w 0x1efe25087630f42 0x1e842b78891059d 0xe143df47cd8f6a 0x1ea435747bf8f9a)))) (q (q (q (w 0x13402583bf079e 0xcb41958329009e 0x1d9a3d4c4a10f42 0x14843dc86af05fe) (w 0x13c026804b0a3a 0x1284196832b0652 0x126c3b787108ecf 0x1e3c3d487670f7e)) (q (w 0x1f4e3d681770ef6 0x1ee437a81af04d9 0x26c43118689050e 0x1d8c3d083690fa6) (w 0x1efc24d87110942 0x1dec3c787a90ece 0x1ee2136c7ad02ee 0x293414382ff0172))) (q (q (w 0xb3c319861f0d06 0x126c388826d070a 0x1ed43d487670f7e 0x5dc3bd878f0f42) (w 0x205422940b98f5a 0xf3c3e9c45104db 0x1f5e3b187a10772 0xf7438881b906c5)) (q (w 0x1c34167814505fe 0x1a2431c88210fae 0x14b428e854f0d1a 0x14143dc84e30ad2) (w 0xd641a9879b09f6 0x2e425082f313da 0xdac0bb877b0f1e 0x1d8c3d087b506d2))))) (q (q (q (q (w 0xf743e940b98f5a 0x1474386866b0f1e 0x138c3dc85690a5a 0xd6c27d850509c2) (w 0x1d8c3d087b506b2 0x23e21a9c2f30f5a 0xb3c31a87f70152 0x1ed43d084070ade)) (q (w 0xd4c25082f08153 0xbc605c82e10152 0x1b543dc84b50eb5 0x1e8412d8a4d050e) (w 0x140420d856286a7 0x12ec1fd84e108b2 0x1b743c0839b0f72 0xd4c284850b0a3a))) (q (q (w 0x17dc30f86830fee 0xb8c18880a90bea 0x1284251878f0e22 0x1e841b383650916) (w 0xd8e05c87ad0ec6 0x126417187bb0f01 0x1d9c3dc878f09c2 0xd9c1b285090a3a)) (q (w 0xd8c3d687630f42 0x138441687108a13 0x1a0c3ad87b906a6 0x19ac2fa85690c3e) (w 0xd9424c82e30622 0x1d8c3d087b506ce 0xd4e28483630f5a 0x19ae3b1872f0de9)))) (q (q (q (w 0x1a3418e8639059d 0x15a429682870e1a 0x126c388866b0f72 0x14241a9878f0f7e) (w 0x1e843da82f106c6 0x1d2c3dc42f18f5a 0x1d9c5268a010d6e 0xb3c319861f0d06)) (q (w 0xda41b5837f070a 0xbc43b187a10f6a 0x10d44b78008859f 0x26c2004c763085e) (w 0x1e841b487a50a42 0xe04270800886a7 0xd4c17880b90152 0xd9c18885f50c3e))) (q (q (w 0x1e3c24c87a105c6 0x261b287ad059e 0x243dc851d050d 0xb8c18885f50d06) (w 0xd94167878f0932 0x263d687a106ce 0x13ec28284310415 0xd641ad845308a2)) (q (w 0x12841c287a905e6 0xf3c1e986af0f1e 0x12c00483b9077e 0xcac194804f009a) (w 0x263b187a1065a 0x1ee43ad828f0f5d 0x1a2424882870e5a 0x504325864d1082)))))) (q (q (q (q (q (w 0x2428f87630f6a 0x13c026804b12ba 0x2a6196832b0652 0x13e43ae80330375) (w 0x61c0c98603140a 0xe1c0b4800c8173 0x1acc27c89108417 0x1c443ad820b059f)) (q (w 0x2a61ee87630152 0x147c1e9829312b9 0xcac02687a10012 0xcb4025804f0652) (w 0x2572054c0a90f1e 0x13428f81418282 0x12c02783290656 0x1a2c2c98009065a))) (q (q (w 0x2a421787b9050e 0x1b0a054c0090a3e 0x55402e42878522 0x18942c981408527) (w 0x2a43d283bf1332 0x147c1b383690f42 0x13c194832b009a 0x2a6004832d0096)) (q (w 0xf3c3e6848d12b9 0x1e84004851f0152 0x13c194832b065a 0x1812004c04b009a) (w 0x1f2c1288193127a 0x15bc533404b891a 0xf3c37c87cf0826 0x15bc2038a66809b)))) (q (q (q (w 0x784092404f879e 0x16543fc81071062 0x1e74504861d0c32 0x1c0426d88510812) (w 0x48451e87dd0e76 0x14e4026893d009e 0x1a7413b8283027a 0x8e44e089490e6a)) (q (w 0x27d44a9851f0ae6 0x28dc220404b8096 0x15240bb89a8809b 0x101c2be852a8153) (w 0xb2a0a0c3cf0ade 0x1b7a178c5730472 0x18e437e877109b2 0x19fc245848d0c2e))) (q (q (w 0x147c4da804f0cf6 0xe3420383cf0ade 0xa4414782770096 0x12e15582f10506) (w 0x6242a5819312a1 0x147c3d18580809f 0x13c3b587ef0816 0xce2027c7690a66)) (q (w 0x22544df851b0026 0x118428f87f71082 0x6f4274885c8027 0x27d40c98a050aba) (w 0x147c3d185810856 0x7e439f85330fde 0x62449f80450cbe 0x4c4344045852a))))) (q (q (q (q (w 0x5ac3aa86a10f46 0x1dac2b4851d0faa 0x20dc0278765008a 0x1da429983d5034e) (w 0x18ec04381f90e7e 0x27c3668725013a 0x274413863a8027 0x10dc02e4045813e)) (q (w 0x10408781cd07f2 0x17f40fd81f30212 0x62414a8837127e 0x11425d809d0c76) (w 0x27c53187250026 0xb4c15482208027 0x13e34c8045859a 0x1722084c387063d))) (q (q (w 0x96c36441f991fa 0xc7e1c0845085e3 0xa9c194c16f0349 0x5a195c25504a6) (w 0x2430040178012 0xce60048586865b 0x167a1a9c0090b39 0x242c643598012)) (q (w 0xd8e004837886b7 0x16121b2c0090ba1 0x242bd43678012 0xcbe004832e86d3) (w 0x20a21b5c0090bd9 0x2443d43798012 0xfe600485be86ff 0x1fd200cc0090031)))) (q (q (q (w 0x2426044358012 0xb6e00482da886f 0xe0a260c0090f09 0x2408e43838012) (w 0x260048578823b 0xdcc0b481550cb1 0x114448582f289b3 0xf7417f84d9063a)) (q (w 0x19ca179c3850942 0x136e451887f0136 0x1f7a21cc3f70871 0x1b0407789c706fe) (w 0x25c3ef40ef8f16 0x3bc07b88dd031a 0x69c339809b010a 0x141c2b7878b0d82))) (q (q (w 0x165c3cf87db1146 0x1f1c45982a91132 0x14843e880b10a3e 0x25e12d86e50ed6) (w 0x1f1a077c1450fbd 0x15bc04b80ef079e 0x9dc299834c812f 0x1e7c1e987c681df)) (q (w 0xc427c88b28a0f 0x2c40b380d90a13 0xefc3e8876b0af3 0x1b941dc85070f8e) (w 0x136a283c09704b6 0x136e29087d107be 0x15ee3e388ff0f3d 0x23fc3e3457d87c6)))))))))) (q (q (q (q (q (w 0x15ee2bd87de8b0b 0x10ec1a680530cc1 0x114400683fb07e6 0x15f42bd8579070a) (w 0x1cf43a987030a66 0x9dc14782830522 0x136c0a2856703f2 0x126c283876b02ce)) (q (w 0x25c12d86e50fbe 0x136e0298902812f 0x225a283c4a70df5 0xc92225c38b0896) (w 0x5a402e457b870a 0x88c280457d82aa 0xb2c28682208b0f 0x1d7c14f82890462))) (q (q (w 0x1d7c14a804e8463 0xa3c0fc404f8dee 0x163612d875f0db2 0x1c27c82a70f4d) (w 0xa3c0fc85c90e6a 0x1d7c003c22f0316 0x13c07d858d0e2a 0x2224538404f8462)) (q (w 0x163604f88b08463 0x6f22cbc5690aa1 0x62c0cd84a3045e 0x167e45987bc8b3b) (w 0xb2c16681550eb9 0x38407184348b7f 0x13e40b483468ba3 0x22241e2859e8bdb)))) (q (q (q (w 0x17d613d87468b3f 0xf242b684210189 0x1f1413f8912818b 0x1cc406282870dee) (w 0x1d7c28f87c1009e 0xeac20e86b88bfb 0x63c52d86510b42 0x254c15580a304a2)) (q (w 0xf242fe87c70ebe 0x17f618387c108c2 0x10bc0b4845d0d65 0x1f1437b853314e2) (w 0x9dc14182910e8e 0xdb41ed89c11292 0x254c25a80b70db2 0x9fc35486f6816f))) (q (q (w 0x12442a1871504ee 0x180626288411006 0x1b6445981571261 0x1a1c29583b907b6) (w 0x15a429686010cca 0x123428f804f0e62 0x1ef418383030f82 0x2dc3e387c50bfa)) (q (w 0x1ef43e0848d0a3e 0x1fca05bc75f0bfa 0x8e441f415784f6 0x3bc3a345fd894e) (w 0x13c39888d105a6 0x1f1c13b86b081df 0xdb409c8433059a 0xfec246846101de))))) (q (q (w 0xfcc2fe871502fa 0xe140b38451001a 0x1f0405b879307c6 0x3be3e2804f0e62) (w 0x1d7a300c4a71119 0xab42cf40ef81de 0x2104332852b0ebe 0x123428f84910ade)) (w 0x1cc43e080ef0f8a 0x59f809e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(1,986391685037916307),(2,779215655207682184),(3,9445602262733565534364),(4,427415755685924351888863206407067406483460),(5,106113677893728),(6,9445732883617782431840),(9,864777450117832748),(10,257522057164194992526507319301),(11,21762362033678585266511876),(12,387334858533429264),(13,19948973304261590514810884),(14,13208400238713586335751),(15,905319193217540233),(16,118209178165392),(17,106115422822557),(18,14362927207),(20,1603340847951945795),(21,812120101421584147896101838865),(22,9740205152083120300036),(27,109961364504713),(28,109962438246537),(34,1153027620096811168),(35,1148524020469465241),(36,4482927558662444386088048768786577),(37,77076142204822125189800021),(38,113945981302062516437450784),(39,17181286484),(40,38085258972452033805811718),(43,102815679955088),(45,32644797613785568709779494),(46,11678236816),(48,475407665323936608019368091673),(49,99135754527523827993837585),(54,77380624446271335833870439),(56,77378373754336014241161367),(61,14020102025498220863580),(62,130869245464505973024653331),(69,12544200349672429264915),(71,534852968530387177594783252633),(75,1693493106324774953),(83,1252017190694215698),(84,114853413676165068653035557),(89,87421711712403),(91,140744401256521),(92,110513871986851),(94,4686035998007800537113),(95,89070441889820),(98,572013784035156041),(100,106113879220377),(102,977387233354195097),(104,103365704229012),(107,118757524660360),(115,105565801373724),(119,1153005624159371348),(121,38387305919409498479984711),(122,855787295844106393),(124,871548477895258297637496496160),(126,105563653152809),(127,7121298999746992775321),(132,65289410742128094764662880),(142,19042278908019373257129990),(143,63477776523861256272513163484960849951),(144,83021450100760),(145,855787295843983507),(146,13134545706773861965860),(150,633895425929192633554361434208),(153,122608030015634),(159,703177749821822150881258446868),(160,37783285762986250428973076),(162,13872528069059850993705),(163,871548476862218111511825686545),(167,88521357631584),(168,106114751668377),(169,88521357598816),(170,106113677910112),(171,14020102025498287628333),(173,88521223381088),(175,88521223315552),(176,141304358510688),(178,88520954880096),(179,106113677860960),(180,106113677795424),(182,124825391170226766032961571),(184,11141324947),(188,37480722275692617059024940),(194,12618144956902162473030),(200,1711473424000712832),(202,92919941062758),(204,11745435750),(205,11342766182),(207,96218475946086),(208,11208515686),(209,11745419366),(210,783718705347706983),(213,6957158679035360798901875314835497),(223,105564459016338),(231,869298094726308013),(235,4259921482563412628500044710071160497125392471),(236,1153027620096925856),(244,316950433490412298115232276505),(245,12617678885),(246,7121222423158889545869),(248,103367511472574634396368969),(252,140750441906329),(255,89464606297067124970258440),(256,7748657933629921552881087796363311),(258,115457138711704186634616879),(259,8376927351593282970459234346778646),(261,77379443782593027605930080),(264,1148524020469555372),(267,1144045712696664167),(269,742796666782169733297973993489),(271,97318390276254),(272,106114751766686),(273,11879686302),(275,11879653534),(278,905329639316308121),(280,376371555376155596653318340637),(282,1153049061714403473),(299,104464746012825),(300,900814489178906668),(303,13909421561056030588988),(310,633891799004123791236437123168),(323,140750441652320),(325,1032479775680835256241600561188),(329,869290396399829088),(334,846815670748801462532628119574),(336,9445804950007443751057),(337,106115691405456),(344,905320293467455641),(359,118210453381264),(362,89070442086428),(363,7121204404911619604625),(364,1531274456747122755),(365,266421884743309767549925436180803735999758357164507140),(366,13221773458),(367,1062952328209211555),(370,589309633844180916378721206294),(374,844313797104766910084247978009),(375,13691846853),(376,94568200896553),(377,9445701350173046521952),(380,12616769557),(381,179227241021511),(382,812187197062890231090507186184),(383,118210990497894),(384,14362935495),(385,13423403111),(386,70729281737447804434161818),(388,4686035998007800537148),(390,2596457951153457550663585053777945),(393,972865491113812104),(394,368941798487124218888057430086),(395,103366958029716727928602697),(398,70125630574459423805980768),(399,9445723876418326364256),(404,783718705347731559),(405,869287098133430375),(406,1783483732595408962),(407,1824016129241743426),(408,1044953324540182630),(409,13758644370),(410,15906594988),(412,1751925545827958790),(413,1044950023857815697),(414,14698168466),(415,15771910290),(417,141302077005920),(419,1153027620096778400),(420,1067482315444486307),(421,981888085410554019),(422,309521885859327508242703425577),(423,13134550210374026240036),(424,115457138711701986202050622),(425,1765436344710070278),(426,1153052361323290800),(427,1153052362061488304),(428,1805968741356404742),(429,1841997538375368710),(430,1613965),(433,1837526928123854914),(434,1769972933713297474),(435,1806001730732261442),(436,1751958535203815490),(437,37726371519691933227391262780672832271979590500356),(438,12953460894),(439,10805756048),(440,104464947290256),(441,17248559200),(443,122610379333728),(444,262470491963644309505084358662),(445,1513254010118275088),(446,1513262256791060496),(447,174245343525658697456788760473825303666694),(448,14027432032),(449,3501389870579092290673567386909221339546042372),(450,14027399264),(451,114912455172192),(453,14026940512),(459,107598235323379625314517013),(463,31133566489239492302782484),(466,316950433490457343457825062972),(467,103367843581523604846297110),(469,103370536738602722829983766),(470,9445602263834016743577),(472,1032480683002389265717458739241),(473,122060287959187),(481,15089733908562725355524),(486,1032473428561996332260836057124),(494,119311441666144),(495,119311441272928),(497,119310501748832),(498,119311374549089),(500,119310434631777),(501,871548476862200095464048795673),(503,10404346509174138716187),(504,124826276785104381853261853),(508,13903864545800483934175238),(517,17249067104),(522,121510732996704),(523,121509793472608),(524,121510666272865),(525,12819243169),(530,2576128491667288936085706539925510),(531,71031402511887018530930834),(532,12913288357382577635358),(533,140202699612256),(534,122610244640864),(535,140202699579488),(536,122609976205408),(537,140202699120736),(538,262470491963644302907209203716),(539,15053106174029839482925),(540,1144036911503073377),(541,1144036915530088606),(542,141304291393633),(546,141302211256416),(547,122610379268192),(548,122610378874976),(549,9445710361770348380256),(550,122610110832736),(551,121510598811744),(552,9445723876418527690848),(553,9445732885817342951520),(554,9445732885817342558304),(555,8191345279406278180960),(556,9445732885816805687392),(557,1144002826306986102),(558,140202632290479),(559,7674714822310257369228),(563,2576128492272046993798200480104454),(570,309517654213071936775535353876),(571,871548477969045275582340440096),(575,131407277252710),(576,130857454583910),(577,130857454321766),(578,1071984267951915110),(579,968384431072108646),(580,130855172620390),(584,13134644787066249257001),(590,8458014897930527936529354805551140),(592,15638012006),(593,15637749862),(594,128106594902118),(596,128106527785063),(598,13134581738870691110980),(599,316951038064047615214669725756),(600,905329639316201619),(602,140202162528409),(608,32039854998554296940249104),(612,7748657933629921458304944926089245),(613,1603387027372933156),(620,8560226105037402456160),(621,7969894252137715851417),(622,129205905178726),(624,17114718310),(625,16040452198),(627,1144045712696524903),(636,12953575568),(643,9445795925764081000544),(644,968384433756512393),(646,1319071),(653,126035018231857714397929491),(663,316950432973696283623354155034),(664,38690238323562511285583892),(668,17114079391),(682,855776848537370768),(683,103367511432038939215175702),(690,869297544030847129),(696,7674750851107746095244),(698,7748657933629921552881087796363295),(699,124825391359401593171230793),(700,7969961824276282810464),(701,8560262138234951237728),(702,106114550341728),(703,1825580282690812405835944039596036),(704,37783433399995283477897301),(705,126034243374027727887212580),(706,345747822668210380565629220532508997034013),(707,9445804952206936744094),(708,7121235938906043850905),(709,3481929),(710,8117436690524915572876),(711,1715941834692034648),(712,3514709),(713,3481959),(714,3547421),(715,115457101809208839960903742),(716,3252489),(717,3514697),(718,11611218022),(719,77380661083027913394782249),(720,3514711),(721,71333744593204226374762653),(722,3416379),(723,13208400242012121243718),(724,3186967),(725,1032487029973717286405496569941),(726,102258675392541),(728,2924825),(729,115153431089379335219609608),(730,3219739),(731,12544348967910376710164),(733,7220854769332968556382571364810788),(734,1044941228167471240),(735,9445602264933595422816),(737,3350817),(738,3547437),(740,140750441906336),(741,118757524684948),(742,2793769),(743,3547433),(744,2150123604822501335320604474130436),(747,77379369959587935748825184),(750,3350841),(751,3383611),(752,3252551),(754,92369245593703),(755,63475342852612864268951356175966716006),(756,109962035609672),(757,2760987),(758,9445602265483351236704),(759,87971199082632),(760,94568872820780),(761,3285319),(762,837738255805292589),(764,92369849565224),(765,139648849559678),(766,633892101309401717029830402217),(767,519972726879294643526573485491114769743938),(768,9445881498006969508009),(769,12752068771),(770,10872832100),(771,14020097521897922068509),(774,77380624306646005100716135),(775,89070912028700),(776,263409364515664910702711220642207776411029629382557702),(778,933445479859504793384852684860),(779,3449173),(781,2596457946921479298736985873817625),(783,3383639),(785,3449175),(787,106115422822563),(789,117658617004118),(790,968384431541919880),(792,10872832084),(795,114852675792875926682304571),(796,3514721),(797,12886229138),(799,13909331477518141128740),(800,3449189),(801,316951038063980059568843890724),(804,3383655),(807,89070643593240),(809,126036567641260818130567229),(810,106115490078890),(811,10872832124),(813,14093884498192760496190),(814,2474709017822220544144454808125460),(815,128657491853504),(816,106113140916326),(819,3137913),(820,106114550341789),(824,58492847021105095271810230176469745680),(827,103368729025237493704482901),(828,7416383839136856023180),(830,2596457951153310035264936822022185),(833,3383679),(834,109961364119641),(840,8117405149934025441321),(842,117661167190105),(846,9445881489758954528925),(847,102263239450682),(849,115460643593079840716890174),(851,12751986841),(852,1153027620096778397),(854,1153027620096835728),(857,118210453422224),(861,940883397108625148325019787323),(863,12544348970109601751060),(865,140750441906272),(872,115457138711704185225273406),(875,106114550227088),(880,96768365756518),(888,127556637761638),(895,109962437927015),(905,13422501913),(908,9445732885817342435424),(910,130857454297190),(916,130855373922406),(924,68626101118375367079492482929819050066),(928,102265454215226),(930,140200686092448),(935,129208186880102),(939,115457138711690440658632763),(942,106114751733918),(951,118210990252134),(954,117658885488789),(955,94019519832167),(956,107599010100150317097525289),(958,1053962173263970376),(960,2190757759251544668352068463411268),(961,11342626918),(964,17114341478),(966,115457138711701986201788447),(968,7896062250843532099735),(971,8560262138234951729248),(973,9445881513400602271846),(981,90719507546152),(983,140754602696892),(984,869287647083937940),(985,104464947265638),(987,17046626407),(993,92919336861798),(996,7221171721276546169902663818059812),(1005,10939973734),(1008,855787295844139111),(1009,119308354265190),(1012,117657945514073),(1013,12752068710),(1014,109962370818149),(1016,3121529),(1019,3416405),(1020,3481957),(1021,12544222869320035377172),(1022,94569275629715),(1023,2941285),(1024,107900983327660189825122342),(1025,3416445),(1026,584378427639960483573290868876),(1027,12544673261168609632338),(1029,855787295844180131),(1030,13288939622),(1031,905332389907341457),(1032,15237560108916392214578),(1033,14020102025496744124445),(1035,633895425966095133299619405969),(1036,8560262138232535400584),(1037,106114550341785),(1038,110512529809561),(1039,113945612398711187842842662),(1040,3449209),(1041,2596457946921811353640012016230425),(1042,2596457951153051749319410840993824),(1043,117659086905496),(1046,9445804950007913652393),(1047,756693258352721960),(1048,13134568225872584286281),(1049,92919806328876),(1050,3088725),(1051,11879653420),(1052,869289847181066376),(1053,110512261333150),(1054,1531271707766587412),(1056,3416421),(1057,92919873962120),(1058,13422633001),(1059,6235706646178032681105),(1061,104464947372182),(1062,106114617516182),(1063,255046176864330879080394727460),(1065,140754603065537),(1066,1603338098971279396),(1067,792726454156943496),(1068,11342733462),(1069,1044941228033253512),(1070,4787228079226556281432398797979805),(1072,945856313725783277123857727590),(1073,95667780509840),(1074,114852675801898520173576237),(1075,102763085447249917576388681),(1076,1873567821650002008),(1077,17114063001),(1078,9445804936813304217769),(1079,95118762942617),(1080,58337681405933412934746269),(1081,12953542806),(1082,140199075192976),(1083,3137917),(1084,17114292374),(1086,9482495745932913852569),(1087,118761685459092),(1088,103366643802285),(1089,104466155413658),(1091,7895936133009253769302),(1092,10201342041),(1093,3121493),(1095,1153027620298260640),(1097,14020102026598940508220),(1098,1603340847884836900),(1099,1153027619291398288),(1101,869291496448401510),(1102,9445602264932320223377),(1103,106115490078874),(1105,14429765785),(1106,869298094726135952),(1107,65894427000194634572046484),(1108,108205022599511867673821254),(1109,9445795925764081000593),(1111,7969862730238389305480),(1113,14429962393),(1114,102762421346446116274118676),(1115,7221379649562506678158901750562836),(1116,102762421346442267177754644),(1117,118761685827737),(1118,14429765779),(1119,516119),(1121,316948317353701132848966860836),(1123,12751937683),(1124,5152197557981082816339049771278437),(1125,14056905430107817787460),(1126,13208332683068834390054),(1127,316950432235930115561029345305),(1128,1153027620029726873),(1129,7969862727489610219665),(1130,1071965574308085862),(1131,102763306790159455309414420),(1132,2596462903820161541497008299548708),(1133,309517654655852345188011106340),(1134,106113879220372),(1136,14020102025497549430813),(1137,115154538218325817017548838),(1138,140754602934374),(1139,114852675792889671651598413),(1141,1693422186348159063),(1142,115457101809206639528230974),(1143,8560194570494699421841),(1144,110512261349521),(1145,13134563722822712401961),(1146,1715941833752502360),(1147,103367511405016791560798230),(1149,107599010100150317097787460),(1151,20771662145633012813227876524625338397),(1152,140200685863070),(1154,1711437685778513980),(1155,479165427428918230971432000754586971471888),(1156,720660063086346249),(1158,110513871986790),(1159,115457138711705835902058558),(1160,12752117929),(1161,314474553264236059777560969261),(1162,12544200349122673451028),(1163,122060287959193),(1164,121510666272797),(1165,2596457949944384215644810089177129),(1166,1153052360249286801),(1167,13134568226422339739683),(1169,14020102026598940377148),(1170,1531274456680013844),(1171,106113677860966),(1173,316950433490457345657653657688),(1174,59157542089216054855065195877165727765),(1175,7969898756287098986644),(1176,999917878962077849),(1177,2596457951152867254853227287904276),(1179,14429962399),(1180,117657945448533),(1181,3914975527546114215208375482024082),(1182,14429962387),(1183,8670816488142069334179),(1184,20771662145633012960815346511126167597),(1186,1032480683002335215376782557204),(1187,108203214782563847118823462),(1188,140200685994144),(1190,1540282755446382614),(1191,115460643597584540124495934),(1193,17114341526),(1194,17114341542),(1195,106114214813798),(1196,10201563177),(1197,12886147113),(1201,106115556016156),(1202,729669461565677692),(1203,12544348970109601751108),(1205,1032473428561955796012945801221),(1209,13134568228071808999492),(1210,14056833363716612964420),(1211,316950432235930107864447950873),(1212,2596457951153457591195981700079636),(1213,945851177082421079851427061822),(1214,7221379650771543236788617971671108),(1216,140750441783456),(1217,869298644414054428),(1218,131403183644839),(1221,2190757759251544686370865824809028),(1222,2596457951152719667388187985289241),(1223,292182262422707962826025648148),(1224,64683730027417305918963752),(1225,871548477969045276132096270416),(1226,886400735498763035597200875593),(1229,1810629),(1232,14020102025498287956060),(1235,13245325242711339671577),(1237,15384998937023700680772),(1238,13245176624473392693316),(1239,118780098020886115820675078),(1241,871548477895258300936567914521),(1242,114854815826874704591552572),(1243,1044941227764793508),(1245,465521676315952699018382164108),(1246,7379557909382296707220),(1248,140200686092464),(1249,102763306790159455309299732),(1250,777463219196379063835288641562),(1251,9371783744745506840637),(1252,2596457951153051749317209938460701),(1253,1044928033423917201),(1254,12544348967910376710169),(1255,115154907256802178608382014),(1256,65289373713512167852130448),(1258,117658147291287),(1260,8560194570494699405465),(1262,12618144956902162472982),(1265,12618036868861838139465),(1266,105563989155989),(1267,1153027620096925872),(1271,1144007225158811774),(1272,9445777915215808602288),(1273,12751904915),(1274,17114194089),(1276,13171551798107648524348),(1277,881516070650823149021578207252),(1278,2535603290470288584192343247396889),(1281,13872528069060052295753),(1282,1360031),(1283,122060220711059),(1284,102762421346442267177754649),(1285,15385161086953734373468),(1286,869299193499615293),(1287,12550791337),(1288,8560190063046580011160),(1289,1855553423140520024),(1290,12953542822),(1291,102762421305909871135760404),(1292,8560194579840548241553),(1293,534836342184368728903346888740),(1294,1144036915731415198),(1295,13422633063),(1296,107606942218116409842016276),(1297,13872528069059850985545),(1298,777463219196383572382852685850),(1302,11275149396),(1303,881490082140001427098180558933),(1304,102762421305909871135793181),(1308,92919806705748),(1309,14056995509797080834136),(1310,92919806705788),(1312,1044931881915941027),(1314,103368729025234195102474310),(1315,6494015113553259995281),(1316,106114483298452),(1317,94905362591999278646140963),(1321,7674750867049053757509),(1322,13909331476968385454153),(1324,1144003376331268222),(1327,12752036003),(1329,12886278296),(1330,89070240604263),(1331,3772954076342963314837251825532988),(1332,105565599924285),(1333,105564660367397),(1336,309521886412743344003530326045),(1337,12885958783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292552,get4 s2292552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a326c9010ebd 0x167c02e864d02c6 0x5dc40087c88b3f 0x70c02e84d3031e) (w 0x89c30085030382 0x167c38a84a7006a 0x1f0424684610a3e 0x1d7a300c0b70f26)) (q (w 0x21ac300464d8472 0x9dc46c87c48c03 0x1cc40be81f90ca3 0x1f042468461009e) (w 0x19663af80ef0ada 0x8e44ec84b11471 0x1d7c32c8715094e 0x2dc3c986010f8e))) (q (q (w 0x1d1c13d88d88963 0x1f144ec88d102ee 0x1cc42b6875f0472 0x1f042468461009e) (w 0x2dc3c984a701de 0x1f1c435859e81df 0x21d43e3459f8cb2 0xe242cf871501de)) (q (w 0x3be05b87930962 0xb2c13b88650f89 0x13c398823909f2 0x1994401875f0f82) (w 0x147c444856d0a56 0x1f1c07787c1091a 0x5540bb883a8963 0x16fc16885690ca2)))) (q (q (q (w 0x1d7c11c84f90f8a 0x118402787310962 0x2dc3c987c1091a 0x8ec30644b18f8e) (w 0x2dc3c984b10b3f 0x193438a40b78e2a 0x5a429982308963 0xa0c02e87c50e8e)) (q (w 0x27d429c86f704ee 0x1d7c4a4869d1382 0x147c38a80b70962 0x2de07787c1091a) (w 0x82c22e82930019 0x32118c385085e 0x2da149c1550862 0x2de07786d904b6))) (q (q (w 0x1ef2077c25b0e29 0x2d413d851d1226 0xaac51c87470f8e 0x128c3c989b7142a) (w 0x24343c1819b0fd6 0x14e612d87150963 0x1f122dfc2391135 0x1cc43e080b70962)) (q (w 0xba41bc44b1809e 0xe0c100847307da 0x190448785750a5e 0x145c23184650bbe) (w 0x19f433a867b0d0e 0x14742b488650762 0x1d1c3e382970a66 0xa0c4a482d10dee))))) (q (q (q (q (w 0x8f40b182770522 0x5f433081f900be 0x1b642588715145a 0x2dc35587730a72) (w 0x13c39887c5098a 0xa0c108404f8f82 0x13e027875e816f 0x29c2108c42b11c9)) (q (w 0x14341b642e9878a 0xa0c1c1c5c913ce 0x12c61fd845887db 0xe2c341894f08b1) (w 0xe94538866307f6 0x143629685690a56 0x172118c3dd0461 0x129c3cb452f82be))) (q (q (w 0x211c059805c8a73 0x1ec204cc0ab0132 0x291a059c09b0156 0x212c0c984f9046e) (w 0x8de05989ef0bf6 0x27bc06388570bf5 0xac4517889a8c03 0x14cc2a3867b0c82)) (q (w 0x1f7c3a98413098a 0x1cf413b82830f8e 0x1d743008a490496 0x3243818237015e) (w 0x25f211bc0b313de 0x10d2300c7f71082 0x2541cb864d82f6 0xe6c1d0838f0722)))) (q (q (q (w 0x1d3a1cbc7f71082 0x1f92328c4a30336 0x23743814237846e 0x11cc47f808702ee) (w 0xb8c262827b13f6 0x196629983d30932 0xf0c201841106c5 0x1194008808d0736)) (q (w 0x27ec23989730a2a 0xf4c24c82e308da 0x131c25f864c8807 0x66c50287c28823) (w 0x2a605485ba8c9b 0x18b4058845b06dd 0x129c1c283268cd7 0x8de11b876a8ce7))) (q (q (w 0x49c10184ad00a1 0x23dc466847900c6 0x1924420859b13c6 0x198c332866d0c3e) (w 0x14617b846105c6 0x1f7a031c3731301 0x24343db8a71091a 0x49e11b86e507b2)) (q (w 0x15bc2908a230fbd 0x124c53842038f3e 0x27bc4db44798f6e 0x11e40cd84a3117a) (w 0x49c3cf82030fa2 0x15bc470867b1042 0x14cc11b86e507b2 0x1b941ea87c6824f)))))) (q (q (q (q (q (w 0x24442734203846e 0x141c28184b3042e 0x8e4253890d070a 0xdcc225447986e6) (w 0x1f7c24c85848897 0x80c23c879f0e7a 0x49c2998373000e 0x1dac3818753138e)) (q (w 0x21cc04185fa800f 0x1c141889f0c4e 0x1e7a003c76b0fca 0x190432c8895121a) (w 0x13140ab867b0c2e 0x1f940bb818b0e7a 0x1aa42b387c70fbe 0x1c01187530522))) (q (q (w 0x25e41b940838ed6 0x6ec17180671192 0x64c167879f0586 0x296441380b90c06) (w 0x14cc04188dd010e 0x1f943ef85670ea6 0xa443e386a90046 0x8dc372876b000e)) (q (w 0xf5c24c83a4800f 0x1c39040238ade 0x2852093c25b0107 0xf5c29542038336) (w 0xb0e1b985ec846f 0x8e416183730595 0xdcc0b382d08587 0x196032843e88f3)))) (q (q (q (w 0x10fe0e581c706f1 0x206a032c0650881 0x260c39f4225844a 0x161414180e68b0b) (w 0x161611c82c881cf 0x13ea07ec0fd0dd9 0xf8c49745ed870a 0x196626c84588bf7)) (q (w 0xdb2345c38508a1 0xb3416981170262 0xe141f34117813e 0xcc234cc45908aa) (w 0xe1c0064195832a 0x54c02e469d82ca 0xbc44b46a982ca 0x1d02357c1bb0b12))) (q (q (w 0x104c4a246b18d76 0xb1c1f284788d6f 0xb1c15882c11166 0x3243588656858f) (w 0x14ac33288030166 0x6ec0e181930916 0x161427c829f005e 0x3341dc85670472)) (q (w 0xdcc16385bf0a3e 0xb1e20e8a068193 0x1ae601784f906e1 0x35235dc87d0376) (w 0x1b0640d88d310c6 0x64c05580b10c55 0xb3c31546d58d76 0x1b5406c80b3005e))))) (q (q (q (q (w 0x65c40d81930192 0x1ae406c46d58d76 0x1aec0cb881b0192 0xb7440785e88d73) (w 0x64c2df83a3004a 0x2bc02e80ab0daa 0x1b7635d81970d72 0xf24103c2071425)) (q (w 0x70c24586dd05ee 0x28c05780c70eba 0x63c2b386d50d72 0x32435d81970d82) (w 0x81a063c5bf0a3e 0xf2417b84930a3e 0x21d4155889c8193 0x8942c44207818e))) (q (q (w 0x93444e805c844b 0xaf412b4589815e 0x8941a386af0eba 0x31c2c446af818e) (w 0xc4a2c4c6af032e 0xb442aa81b507ca 0x1abc11280c7113a 0xf9406c46b98b12)) (q (w 0x89435c84f9005e 0x1d5a35cc3a30b12 0x1832333c52b0cce 0xb42306c4f9057a) (w 0x1ae430686bb8472 0x31c1128347040e 0xf8c06c460d8b7e 0x6d444b46b9806a)))) (q (q (q (w 0x1abc11280c7005e 0x1b56063804e8d83 0x149c13b850d0fb9 0x70c24584f9052e) (w 0x3641dc86bb057a 0x8941a385bf0b12 0x117a36ec6c1018e 0xaf427c810d0896)) (q (w 0x34c06c860d0d76 0x8941a385890d82 0x1b7437e410d818e 0x14343ce444b821a) (w 0x9dc225839f0de6 0xa5c2938087031e 0xaf40e1848b09f2 0xee430686b90d76))) (q (q (w 0x1abc2c480d301b2 0x31c11283470b7e 0x43608686d50d82 0x4343cf839f0fbd) (w 0x16fc30686b90daa 0x21c357818f040e 0x8942c486c101a6 0x25ec50b804e821b)) (q (w 0x198c33286830fee 0x25ec1ce444b8a56 0x117e34187f70812 0x259433186650dfa) (w 0x112c3e081411406 0xee413b856d07ca 0x112e3db8303010e 0x221c37c850d0f9d))))))) (q (q (q (q (q (q (w 0xa5c1dc827707be 0x13e40e1848b0f6e 0x34c086823905a2 0x64c2c486c101b2) (w 0x31c11283470d5e 0x1bca086c5bf040e 0x2594331866508be 0xf943c981410a56)) (q (w 0x9dc086856d0896 0xc0c14b80870772 0xb440e1848b0f6e 0x36406982390562) (w 0x1abc0c985890d82 0x81c0638225068e 0x31e10380070b7e 0x93a086c3090fb9))) (q (q (w 0x31c0d8802f09f2 0x213440d80d28363 0x89642688ae840f 0x1142158c187018d) (w 0x2cc51c40498092 0xaa412b444b818e 0x1c0c184870084af 0x924063445f8df2)) (q (w 0xf9640783e48493 0x11e2103c249040d 0x3242f4424987ca 0x6cc0c783230c56) (w 0x64c05582dd0146 0x159c2df80b1004a 0x206c103824d05a2 0x92406381af032e)))) (q (q (q (w 0x93416e805d004a 0x81c05580af0162 0x16fc0cb8193035e 0x8b42f440c9818e) (w 0x81e3028177024a 0x14cc20988db1021 0x1d0451e860f098a 0xd1c13b82830522)) (q (w 0x2104332852b0ace 0x299423082070c7a 0x18ac1c687ab0c0a 0x147c0638177034e) (w 0xee4064844b0b7e 0x2ce15880b3019a 0x181450d84a70bd1 0x70422581770c56))) (q (q (w 0x16fc06482570eba 0x31c05982250156 0x1142059c0c7030e 0x228c05940cd8716) (w 0x23dc31840b38192 0xf2429586630c3e 0x18ac2f4849305ee 0x28c01a85bf0a3e)) (q (w 0xb442b380b10156 0x6c4065802f09f2 0x61c06380b30372 0x124c3ac40b3818e) (w 0x2cc3ac40c78166 0x32e05987608193 0xfdc21c887901ed 0x2640428a070262))))) (q (q (q (q (w 0x18ec43f83df0162 0x65c43f83e10606 0x1e0c12a825313ca 0x26605888590166) (w 0x32a07bc2f5103d 0x59406c40998132 0x9a20d8c02f0197 0xde20dcc2630a26)) (q (w 0x15ea06fc0e301be 0x11420e0c03507c6 0x1dc06d8049021e 0x32a024c165005e) (w 0x934109805d003e 0x36417a8a4480ef 0x17400f81650212 0x4261ef887e8197))) (q (q (w 0x702087c3010911 0x7bc28241c1894e 0x81e11783730586 0xaa427c875d11dd) (w 0x50c2d98606844b 0xf0426289fc845b 0x14142598216845f 0xe242b842178a06)) (q (w 0x167a124c4f9058a 0xb42131c4f90582 0xac61b982698afa 0x1ba2134c16104d1) (w 0x1cf418480ff04fa 0x7e42b9837309e6 0x138216ec8b30e66 0xc24174873d092a)))) (q (q (q (w 0xdb2191c5210e62 0xf9623c83c18d4e 0xb7413b89630646 0x14cc39888b30e66) (w 0x108439c42dd8e46 0x1cf2191c38d0776 0x85412843f78f5e 0x112e02f84f88873)) (q (w 0x1b2439985790e55 0xfe2279c3bf07a6 0x11dc1028065023e 0x22ea23bc41f0a6a) (w 0x26c2f881a10606 0x144e08488a307be 0x1cec39b84070939 0x1da24ec17707a6))) (q (q (w 0x12940ca457187c6 0x6842508330832b 0x63c4a3819a8663 0x123410187048af7) (w 0x141a2c4c7250936 0x129411245b386e6 0x15a439d42258336 0xaac306c73d0b7f)) (q (w 0x96c382462b8e4a 0x20ca357c6c90d4f 0x13e41128a19091a 0x126439b46bb8916) (w 0x14ac35d872b0d83 0x1cf428e87330796 0x2cc364862b0556 0x1b0429543cb8e4a)))))) (q (q (q (q (q (w 0x1c9405986c907b6 0x1b064fa82b087b7 0x1cac3998033059d 0x122c249838d0386) (w 0x96c1d288cf0e0a 0x258c20982770ad2 0xa0c39185330e62 0x1b5628f87250e76)) (q (w 0x1a9c360c04b0d81 0x1cec39886d50e7a 0x8e435346d58e4a 0x1a9a36ac7250daa) (w 0x1cda36ac6d50fd6 0x1b7639d83a50936 0x1bd623c886b06d9 0x1b742b4856f0e7a))) (q (q (w 0x22cc38287330a42 0x14cc36a86c90166 0x258c14184130e46 0x1c9439d873104ee) (w 0x159c2b483f68dab 0x15cc3d743f78e4a 0x162429546dd8e4a 0x233c3fb87230cca)) (q (w 0x16263988413073a 0x96c12c883b0e09 0x1b2449d872312ee 0xfdc12888b3126e) (w 0x1cec36a873101f6 0x3d439146fb8e4a 0x24cc2c4827d0d92 0x14b437d8733071a)))) (q (q (q (w 0x104c36e873d0a3a 0x1cdc12580870e62 0x3d639d86d507ee 0x1b242f886030d4d) (w 0x92c07a86e9013e 0x2c414e40f58daa 0x28521fbc7310146 0x83632a8669041a)) (q (w 0x1722c4c15506d9 0x1c416546698252 0x1b764f9824a80e3 0x1c1207ac0f50daa) (w 0x96412d8a670d76 0x1ba44bb841304fa 0x92c04d809d0d92 0x1c8c398873b0ad2))) (q (q (w 0xaac39e851d053e 0xb4a36ac72501ea 0x15b42be86fb86da 0x223c07a470d8ace) (w 0x1c4639283730e4a 0x1cac1ed88351169 0x147415487311076 0x1cb639282ab0e7a)) (q (w 0x9642f884d70e51 0x15441d0846709a6 0x130c34187f70aa6 0x16043318665097a) (w 0x1cb4382849b028a 0x101c12580870e6e 0x1cc4393869b0e76 0x147427c805f052e))))) (q (q (q (q (w 0x1c3414f87230a6e 0xa9c15482ab0e7a 0x1b54388872501ea 0x96c39687048dab) (w 0x1cc420480910e6e 0x58c364815d0dd2 0x1b5439284f902d2 0x1cf415482a70e1a)) (q (w 0x1b5639280f50556 0x70c374c49f0e09 0x140c1c4806f0e56 0x1a0c2a884d30916) (w 0x204c20983a50cea 0xb044b1862b0e76 0x14dc36a8277057a 0x13e439e87230a3a))) (q (q (w 0x3d414b82ab053e 0x13ca07ac7310e4a 0x1c941dc83d5079e 0x125433044f38e62) (w 0x14cc20983a50062 0x90c39d872301b6 0x3d439889630506 0x1c94059870509e6)) (q (w 0x2bc1b646d584ee 0x13e4168824301aa 0x159c27980f50e4a 0xc412180da8e1b) (w 0x13cc07a86d50e1a 0x15e4399852102ce 0x1142121c72507c6 0x13e403a869d143a)))) (q (q (q (w 0xb3416982ab0552 0x1d60b383e30af2 0xc4065880701b5 0x32e1c683e300aa) (w 0x1c94121837300e9 0xb342c482ca80eb 0x1626392824386e6 0xaa42be83730df5)) (q (w 0x1a763928589054e 0x18ac36ac8130e75 0x1c9414f872312c6 0x273439d46fb8e62) (w 0x1c36398872512c6 0xb0c38247118fee 0x1b24388869c8e5b 0x1a9a34ec73300ea))) (q (q (w 0x1cbe2c487118796 0x117413488370349 0x28c3cd894d083a 0x254c4aa838514be) (w 0x151c2b3873d0976 0x104c29988cf120a 0x185c39d87230cf6 0x1c944b1870d0506)) (q (w 0x1ccc1c684f301ea 0x1c4413b86210e62 0x1b2434e86650e5e 0x24f42f8445d80ea) (w 0x3d422e85f194be 0x167c0d2469d89e6 0x1c9415584f9054e 0x1c9411286a6834b)))))))) (q (q (q (q (q (q (q (w 0xfcc2fe86a68b3f 0x1d4364820b08a2 0xa9c2be845d07ba 0x1c9434e84f9070e) (w 0x18b203ac72506e6 0x167c364420b803e 0xc840c780f6870f 0x23c4230852b06ba)) (q (w 0x1aec1248033094e 0xe1c1c486af1066 0xa9c27980f50416 0x15b428e84f90552) (w 0xb14155873d00ea 0x51439b40f78e4a 0x1a2441083cb0e0a 0x13cc07b87330eae))) (q (q (w 0x147414f8723052e 0x1c94155873d0ada 0x7e436440f780ea 0x200c41086fb0e22) (w 0x1ccc3ab86870d12 0x15b414f8723052e 0xc8639282ab0e7a 0x22f21aec81b0415)) (q (w 0x1eac1128187034a 0xd74364825b0e0a 0xa9c15480f70642 0x1d427980f50e4a) (w 0x13cc2f880f481ef 0x187c1d341a581ee 0x12c475873d0cc6 0x1fac419848d0e76)))) (q (q (q (w 0x3d439280a30d4e 0x148407b807509e6 0x1cc40d28733071a 0x512025c0f704a6) (w 0xfdc30f87370cc6 0x1c94059870509e6 0x3dc03a82530ada 0x1b240d287330a42)) (q (w 0xb7442940758096 0x2de39d8573016e 0x1c1407b80750e7a 0x1c9402586c90166) (w 0x208424f8a028097 0x1b440cd86890e0a 0x12c3958731018a 0x199203ac56d0a3a))) (q (q (w 0x1c1424f8a03093a 0x1cac27980f50e62 0x3162b6851d0096 0x66c1f483030769) (w 0x1d439980c50166 0x12c1298255052e 0x1c9443987230a6e 0x2d430f829c80eb)) (q (w 0x69c1ed87ab0cc6 0x1cac27980f50e62 0x28c2b6851d0096 0x1c1203ac0c500ea) (w 0x1c9415580b3016e 0x1faa05bc0750e7a 0x96c38282390d82 0x1cec05b86c90e62))))) (q (q (q (q (w 0x1c9403a873d0556 0x2de15586f480eb 0x1c143fc81250335 0xb8c1d0825b0c32) (w 0x13cc07a81770e62 0x1a9a062c04b0e56 0x3d404880c51066 0x1cc439d841309e6)) (q (w 0x584128807112c6 0x1c94155895300ea 0x31405b86c8818b 0x1622062c0750e4a) (w 0x9644bb40f780ea 0x258c14187230e76 0x12c27987310e4a 0x1cf407b85bf034b))) (q (q (w 0x314306429d818a 0x258c36a872285bb 0x199440180f70506 0x1c1424f82dd1406) (w 0x1c9414e86c90166 0x1474025872b0e62 0x280a07bc0c50e7a 0x1b2441080b30dd2)) (q (w 0x1c9437d81a50cf6 0x1474025872b0e62 0x69607b80c50e7a 0x109439d853f0401) (w 0x11c4256834f0a2e 0x15442a9839b08e6 0x177c34187f71082 0xe3450186630cca)))) (q (q (q (w 0x1ccc24f873704b2 0x1a6c05985130e0a 0x3d40bb87310e4e 0x1d4025872b09e6) (w 0x13e402f82970a3a 0x3dc14f87230a6e 0x12e062873d0e4a 0x1d439282f10e59)) (q (w 0x3dc315804b034a 0x1d61f085e68097 0x3160ad8373022d 0x126411b83cd0cc9) (w 0xe4447d82da81eb 0x130c1b140f78a2a 0x13f203dc07b0a82 0x21c208bc837094e))) (q (q (w 0x43a0d2c20d053e 0x8da087c1a10e52 0x96c384420d8932 0xa760a7852e84b3) (w 0x131c0f085d10209 0x494418818102f6 0x187430c85950ff2 0x41617183d30742)) (q (w 0x126417182d9072d 0xb6e26384bf0fee 0xf0a16ec3fd0735 0xc72178c36302d6) (w 0x2254170831d8942 0xc72190c38508e6 0x814308431d870a 0xa140e7434f80ca)))))) (q (q (q (q (q (w 0x8d611a804a839f 0x1502119c2330095 0x1aa40064363880e 0x147451d8864870f) (w 0x9fc30d43978ad2 0xccc19e8418874f 0xcf61dd81d68667 0x141422c842d06d9)) (q (w 0x15621ddc37309b2 0x27221e1c5a50d0e 0x15ac0a18421078e 0xe142eb43c78a5a) (w 0xb240e7881a8797 0xfcc0064285850a 0xe141f184d90796 0xf5c015835a87b7))) (q (q (w 0xa44062402b8846 0x3161fd84130dfa 0x52e1ac85c10295 0x169a1c3c385070d) (w 0x1fa429c43f78a3e 0x10961dc8695004a 0x92216c91d0095 0x89222ec32707ba)) (q (w 0x1b5c327422584c6 0x18e031804a84c7 0x1a7c3a8449d82ce 0x13ce04c870889b3) (w 0xe4c03e86290751 0x1f612080e10112 0x282044c2df0095 0xa7c141824b0dba)))) (q (q (q (w 0xb8c30a8a0281c3 0x1f82120c3d30932 0x24b44e142df853e 0xe4e20387f71082) (w 0xe4c13b82f91385 0x19943fb84070c2a 0x21042d580a885f3 0xa3e147804a8153)) (q (w 0x12a14ac2950095 0x62c025428d851a 0x6260c4804a8317 0x12a144c2890095) (w 0x133c02541ef83de 0x1336266804a899f 0x12a0fdc1fb0095 0x10c02541f383e6))) (q (q (w 0x7de0fb804a8087 0x12a0fac1f50095 0x76c0ea4513900a 0x6360ed818c83ab) (w 0x12a115c22b0095 0x76c26841d183a2 0x74e0e9804a89a3 0x12a0e6c1cd0095)) (q (w 0x20e402540418082 0x14be42d804a8a2b 0x12a29cc8810095 0x159402542238446) (w 0x886110804a8a7f 0x12a0f6c1ed0095 0x26ec02545659302 0x167e441804a8b13))))) (q (q (q (q (w 0xa2d2c93f0095 0x168c025400383b6 0xc160ed83048b47 0x12a2d3c80b0095) (w 0x21bc02545ab9492 0x170640e804a8b7f 0x12a2ebc1db1309 0x34402545e790ba)) (q (w 0x17c60ed8a6a81a3 0x29a20c8c1db0321 0x1402545fd83b6 0x18360ed89b4800b) (w 0xcd2308c1db0ff9 0x73c025433583b6 0x116022804a839f 0x12a10fc21f0095))) (q (q (w 0x1674025434b8696 0x161e2c3804a8b3b 0x12a024c1db0091 0xa1402541db840e) (w 0x204c00986ec8097 0xbac04988b68027 0xa160c5871a840f 0x1602176c2ed1229)) (q (w 0x2341ce46158976 0x12342ce461b8722 0x97400085da8c53 0x60488095011a) (w 0x85e1b982170561 0x176e14f82830591 0x18ae29685370ea2 0x1f9429985db0ea5)))) (q (q (q (w 0xa4438145db8c56 0x200c13b8545081a 0x46a315c0970cca 0xd040e9841914b2) (w 0x12ec28981f7066e 0x101c13d85410082 0x238438187c70c6e 0xa9c27c829f0ea6)) (q (w 0x1994401862b0592 0x176c04187e5012e 0x20e4a4856706e6 0x74e3bb832903e9) (w 0x26520fbc41b0a01 0x4343ef4329892e 0xb340a883ac821b 0xeb411e82a2859b))) (q (q (w 0x9fc08e42cd859a 0x1b442208065040a 0x14b42b584210612 0xa0c166411d880e) (w 0xb3613f822e840b 0x7621d6c27f078d 0xd4a151c2a302d2 0xd9220dc0e50b6a)) (q (w 0x131414544978396 0xfb403189c702fa 0xa2a2dac3730936 0xa2e0be84c504fe) (w 0x1c82315c9270a7d 0x11dc21a462d9322 0x1be42bc86f28d37 0x8e415586c08d3b))))))) (q (q (q (q (q (q (w 0x1a7e380825b0dce 0x1b9a353c0b70d8a 0x1a7c38146af84b6 0x1d140a880468d3f) (w 0x11e34f86c50e06 0x14cc1d2848d0df9 0x11c28f827701ce 0x1a9c203856f079e)) (q (w 0x183a023c7010e06 0x16ac12581890bca 0x18e4175869a82a3 0x19b417c86830a36) (w 0xf3c29586630cca 0x73440d8063080e 0x62404481f30dd6 0x54404d860f02d6))) (q (q (w 0x131425e84c30466 0x2ec37e848d08c2 0x15a428f86ef0d26 0x12ec38080470a5a) (w 0x39428c826a82a3 0x47c46b82970502 0x18c16484070282 0x1a0c2ef82330a5a)) (q (w 0x1afc33686390cc6 0x15a429586650fee 0x18c034836e80c7 0x714050807900fe) (w 0x21c11981f303f6 0x1aba031c6c507aa 0x178c2dc80630316 0x21c35f832f06ce)))) (q (q (q (w 0x14ac33287f70dde 0x1c040238569091a 0x18e36283d50a3e 0x130c03185ab0d5d) (w 0x12ec38084c5097a 0x18e37e81510d8a 0x18c14784c50df9 0x13542cb40638e02)) (q (w 0x1004408836b04c2 0x150447382eb072a 0x146c418846d0a86 0x199434188411006) (w 0x1234230852b0cc6 0x15a428f86930dfa 0x18c38080470a5a 0x1604121406987aa))) (q (q (w 0x11c296851f091a 0xa7c37e80630e02 0x1b1403486eb01ce 0x12342c0849c80d3) (w 0x11c296851f0dfa 0x1fe03480630e02 0xee41df83d30d39 0x147c246858100d2)) (q (w 0x1c04023852d00c6 0x1bac1b981d881cb 0x3941cb827704f6 0x147c246858102ce) (w 0x18c38080470a5a 0xf2a023c07f00d2 0x11c37e406386e6 0x1a641b8506808f))))) (q (q (q (q (w 0xbe2023c0470dd9 0xf3c380849b05c6 0x1de426289a080ff 0x117a072c8031082) (w 0x22cc23c82c904ee 0x198411e81631292 0x127c3794141808e 0xf3c22f83a50416)) (q (w 0x1c042968569080e 0x4220a8c7030a3a 0x1fc40a2416b848e 0x1be41df86fd10ca) (w 0x9dc147815102d6 0x1c042b4805300aa 0x58c4a487030a3a 0x5460238661047a))) (q (q (w 0x1bcc368835d0df1 0x14ac331807f0d06 0x1bf41b9849b079e 0x50414b815103f2) (w 0x1c0c2b4852d0a3a 0x14c11e81631292 0x1bb4362866100aa 0x1fe380804704b6)) (q (w 0x15a420380f50df9 0x3d60bb851d0e02 0x134c0ab88770b2d 0x76c28285030976) (w 0xa5c19d80f506e6 0x1b840de87eb006e 0x66c48686eb0de6 0x11c25182030166)))) (q (q (q (w 0x15a403f86e70472 0x1fe28e87010a5a 0x138c2cb82970561 0x3d628e852d09a6) (w 0x11c03f87890e05 0x121c40c40478dda 0x1fe2528035032a 0x55a0a0c35709a1)) (q (w 0x147c262848d0b1e 0x65624d891a82a3 0x90a023c0470ded 0x1d4c0ecc3730546) (w 0xec40ab840704ee 0x199440184c501ca 0x14e40ce86b082af 0xb1440d8251118e))) (q (q (w 0x7e41b9808302b2 0xa3c11981270dca 0x1994401849b02ae 0x55e3ef87e5012e) (w 0x59c20985b50fbd 0x49c14386e5008e 0x19940ab85670ade 0x11a04bc7e5012e)) (q (w 0x25c3e3400b8016 0x3da003c0070e42 0x101c1c9839b02fe 0x1daa04bc8410fee) (w 0xbc4314007800e 0x3de35480db01aa 0x1fa093c4f90591 0x2874006407f87c2)))))) (q (q (q (q (q (w 0x56c023415788a2 0x5fe284866a82b7 0x1a0edc4611019 0x13b40ab42038422) (w 0xf14333415789c2 0x14ac18783a08417 0x18d4332850b0886 0x84620486b71266)) (q (w 0x20841cd8a530a55 0x126438d42478c2e 0x22e402342618e1e 0x100a135c087013e) (w 0xdb423c428185b6 0x1bfc1e9850c850f 0x5fc14b84f90e1e 0xa8e003851d1166))) (q (q (w 0x1c5c1df83970e35 0x1c7c00383730546 0xa6c05388f68547 0x1754525830b0b52) (w 0xe6c12e80010e1e 0x16dc06583a50c36 0x1c5c02983bf071a 0x185c151816b0cc2)) (q (w 0x19d433d85df0c3e 0x1c28e85691246 0x1a5c385882f016e 0x11c209828f04ee) (w 0xa0c38385330522 0x29e36387090e3e 0x17641d485f305f5 0xc1c4a9825d0146)))) (q (q (q (w 0xe34174862d04c2 0x14cc38483a30a42 0x15bc31b86750c3e 0x12d436340b7879e) (w 0x11d410040cb8e2e 0x17c52583590002 0x17743308297086e 0x132412e88b30bb2)) (q (w 0x32c003851d07e2 0x1a5c38580b70e2e 0xf3c36384130e12 0x18dc33a86830bbe) (w 0x12d40bf40018ade 0x40a8871a816f 0x9dc05383cf0ade 0x1c1c1488047051e))) (q (q (w 0x6384871f0506 0x6400bc0170459 0x41c081803b007a 0x13e421c40a78286) (w 0xc7403682170a06 0xe14193829306da 0xc1c05383dd06e6 0x14741d2848b0e2e)) (q (w 0x15a449186810b2a 0xb8c38d406d800e 0x15d4100806d0e1e 0x146417086870bbe) (w 0x26344bb89450cea 0x1c28e85691246 0x2441ea85330826 0x1acc11e826880db))))) (q (q (q (q (w 0xaac4aa8563042a 0x1b438b842f02c2 0x18dc4458210814f 0x1c3c053856f0286) (w 0x29e04883d50a66 0x28c2cc802d0185 0xec01e89530c5e 0x165409f81070852)) (q (w 0x14c441286810b5e 0x15bc0a18637128a 0x2441ea85330826 0x29c183806d0a96) (w 0xb40b08230805b 0xb638b806d014e 0x4016822f0e35 0x1c7c02387070a66))) (q (q (w 0x1c2414782910506 0x18da000c71504ee 0x3f4384402d84f6 0x123c171878080db) (w 0x71c06f40a788c2 0x1df2065c265138a 0x37e18f8451070a 0x3f623184bf08dd)) (q (w 0xb8c17382eb06d5 0x123424a871a827f 0x5fe0c0841082d7 0xf4c3fb88410501) (w 0xe04136831e8303 0x94c0d18668838f 0x19dc129421784a2 0x72c21a422d8c3e)))) (q (q (q (w 0x23408081e50392 0x20f4518839b012a 0x191c32285c50b22 0xe3417183d308e6) (w 0x4061c28502811b 0x7620e4c56d0415 0xa5c50641cb8506 0x116c11e865b021a)) (q (w 0x2dc33087cb145a 0x1e64003851d092a 0x1d940d386df093e 0xbd412341d98936) (w 0xe24018838d030a 0x101c05b86610f96 0x1f042b6851d079e 0x76434686890b42))) (q (q (w 0x127c3cc8495000e 0x1f7424d87650dbe 0x19820ecc25b0936 0xf8c1e583db102e) (w 0x7641b9825b0dbe 0x127c24587990eca 0x10fa0ecc49b092a 0xfe0f381e3007e)) (q (w 0xb20f1c3730d85 0xe2c28241e58ad6 0x1ea0f3c4f9057a 0xdcc179420b8ad6) (w 0x138c1098484845f 0x97605585ca8463 0xc6018816501b5 0xc208dc11b008d))))))))) (q (q (q (q (q (q (q (q (w 0x1a2419e403187c6 0x59630f86230c66 0x98617183bd0cb9 0xe92132c5690fb9) (w 0x1274062874d04f6 0x9943e0851d040a 0x1f74296876506e6 0x272c50f819a84d3)) (q (w 0x87401f81771076 0xce41ad85d3086e 0x1c6c167805f00a6 0x17142ba82010f96) (w 0x96c24585df0d06 0x1a0428c838f071a 0x204c4c683a50cea 0xa0c023874d0826))) (q (q (w 0x1dfc13b8291051e 0x14b4132851d0d6a 0xfe3b287c107aa 0x80400c800f002d) (w 0x14641088103020e 0x25dc4c680910286 0x1a042ca85df04b6 0x1a0c08f867b0c2e)) (q (w 0x19fc31c851d0cea 0x14b41ea84070a8a 0x80420d8266801f 0x16ac2bf8a24802f) (w 0x26bc043809306a6 0x5c28c823f073a 0x5742c2829706a2 0x47c2ef800f008e)))) (q (q (q (w 0x18e428e86750d06 0x19ec30b808b0cfe 0xf54203852d0a8a 0x7540c5401780be) (w 0x180c21380e104de 0x1d3414f81a5127a 0xb3c02a8053002e 0x4343e5825b0e36)) (q (w 0x152c3e086b50efe 0x1b7c01f81e304ca 0x5cc30240178eca 0xa7c128893d04de) (w 0x22e13b87650033 0xc0c1f48133075d 0xb241248119013a 0xd1c02085ab0b3a))) (q (q (w 0x9ec13e871b008e 0x994045874d0d22 0x8f43e580bb04ee 0x287c30a408b8eca) (w 0xa142ce82490b46 0x24e041851d0e36 0x179c19b83410831 0x24c0ec85810976)) (q (w 0x14743a6827b0082 0xb2404185db053e 0x9dc0f185c90e8a 0x8f40ae805300aa) (w 0x1c25a87ca8107 0x1982049c51d0a42 0x163430280830bca 0x16fc04f81ed0312))))) (q (q (q (q (w 0x18dc4b1804702b2 0x2cc3ee81e511c2 0x882041c8030f82 0xa4407f87c1005a) (w 0x21ac3ee88e1008e 0x200c04180070556 0x206c1b682d0805b 0x21ac2b98853042a)) (q (w 0x20e00382ab12aa 0x1a070c42f000d 0xa3402340ff8816 0x2440a18106821b) (w 0x4ce1c089f08233 0x1c6128807104a5 0x40c083803d0ba1 0x41e2158006807b))) (q (q (w 0x26aa0d2c29d008d 0xc4451185f70a76 0xb8c17b8051014e 0x1d641c68a1f077e) (w 0x1da43b086a10eca 0x13ec11384a8814f 0x8ec45541d58a02 0x7961f1857883b3)) (q (w 0x1bfa0f6c2390b65 0xf441f540c7818e 0x7c629081f08423 0x89210ac52d0b2d) (w 0xe3c16e421d8556 0x8ee1f18386844b 0x462124c5270651 0x2cc19541198812)))) (q (q (q (w 0x1f6052807c84cb 0x1962052c5210391 0xb040f341c986e6 0x99e13f88fe83cf) (w 0x55a062c4070189 0x149c028415789de 0x476292811c80a3 0x32a054c8030151)) (q (w 0x9e408240cb84f2 0x9b62b98006820b 0x1a137c2b5000d 0x138400342798ab6) (w 0xa3626f80068503 0x1a149c4e5000d 0xa94003429b8556 0xa8e15c8006853b))) (q (q (w 0x1a152c2b7000d 0xabc00342ab855a 0x5860b08006855b 0x1a157c433000d) (w 0x157c00342b58ac6 0xae62b08006856f 0x10ea003c55d000d 0x152c27342c18a96)) (q (w 0xaee2a582ba85b7 0x11a16ec54b0879 0x3a402340ed81da 0x3ae075804681d3) (w 0x11a078c0f1008d 0x274023409f813e 0xa461488046813b 0x11a0acc159008d)))))) (q (q (q (q (q (w 0x444023415d82ba 0x42e08580468223 0x11a020c041008d 0x1054023414d829a) (w 0xbae20b804685d3 0x11a0afc15f008d 0xa54023414f829e 0x45608a8046852b)) (q (w 0x282023c113008d 0x23c402b40a181f6 0xe2c0fb845080af 0x12e415b820f00ba) (w 0x27c06a40fb851a 0x120405184a314c6 0x184c30f81f10aae 0xc1c17183010736))) (q (q (w 0x44e1c683bf0a42 0x7c625085710905 0x262c17082a5011d 0x23e2468461098a) (w 0x23a0fbc4cd0b0d 0xe341df81f1004a 0x1d940898759056e 0x112419b81071232)) (q (w 0x3843b083fb06ee 0x111c0fb875f083a 0x15bc2b482af051a 0x89c43641f18ace) (w 0x1d640f88a63041f 0x111c48c87650226 0x159c1fd83770892 0x1d841578107083a)))) (q (q (q (w 0xcdc3af856f01c2 0x1aa2089c569051a 0x298c1f18451054a 0x15bc1578385041e) (w 0x15a42b3828d056e 0x6ac3b241f18226 0x6ae17b83bf0a42 0xbce25d88310ec9)) (q (w 0xbcc280844d01f5 0x21040d58709044e 0xabc20e83170c42 0x3843b0838d077e) (w 0x242417e40fb851a 0xdf453189e502be 0xcb41b285e10c16 0xe6c4b3808d081e))) (q (q (w 0x166c2c8873f0bfa 0x1914137810f049a 0x7dc2f884c508e6 0x1d9402f838b05c6) (w 0x84c24584a300ba 0xc0407d84dd0902 0xadc08981f10eb2 0x1d5435084ab051a)) (q (w 0xe341df82af0ace 0x15bc2b480e10ec2 0x125c0dc40fb8ebe 0x4541be80dd0c16) (w 0xfec01380670632 0xe6c4b380d3011a 0x1aa439f85fd13ca 0x9342ef859b0b22))))) (q (q (q (q (w 0x1914531826f021e 0x17c426284730c7a 0x1d9402f842d05c6 0x122c251829700ba) (w 0x122424082b70426 0x159c3aa86a10502 0x1d841c683bf055e 0x3ec32f83450ebe)) (q (w 0x3841808759020e 0x1402046c56f0ad2 0xfdc3b240dd85e6 0x1c2411380dd09a6) (w 0x18940d588410b26 0x23418b82f70c42 0xabc20e85670eb2 0x3843b0838d077e))) (q (q (w 0x3ec32f83810ebe 0x2362b78569020e 0x89c2538133101d 0x8d4248876481bb) (w 0x38401280dd0e12 0x41c07d865f011a 0x159c2b78569055e 0x4560e982508227)) (q (w 0x13c43b284910086 0x1c2413c811309d2 0x94149805d01ba 0x3ec32f808d01c2) (w 0x15bc2b482af020e 0x8b431e40438ace 0x148420e82790086 0x3843af8761077e)))) (q (q (q (w 0x37a021c56f0ad2 0xf8c354808f07f6 0xefc02e842d14c6 0x941838761071a) (w 0x197c1c0820f0eca 0x159c02182b7054a 0x3ec3af80e1055e 0x2342b78569020e)) (q (w 0x71c1f18a628087 0xadc107835f0412 0x128414084fb0a06 0x197c1c0808d0086) (w 0x159c08382af01f6 0x256a021c56f0ad2 0x1c149856f0476 0x2362b485670086))) (q (q (w 0x374019813308b9 0x129c1c2805d044e 0xa8c0468709011f 0xae400382810526) (w 0x159c2b4856f0086 0x57c1748458811b 0x114c4cd832681bb 0x37e253838507ba)) (q (w 0x1d9424684611315 0x941c6880f05c2 0xcc25d80df0ec2 0x3742098a6303b2) (w 0xa8c02e808d0cbe 0xe1411d86cd07aa 0xa4c15c875f0ade 0x10c0038281051a))))))) (q (q (q (q (q (q (w 0xfda046c5690ace 0x1743b2815f134e 0xbdc1f3800d0256 0xae43af856f0746) (w 0x1c140829309a6 0x1d642b485670086 0xd9206fc0bb011a 0x71430581b901c6)) (q (w 0x1cfc18c81f506fa 0x20dc137802700ce 0x130c25e8a631086 0x5dc25d853d098a) (w 0x11ec265846d031e 0x177c324858b0ff2 0x11841d086130c32 0x104c048876505c6))) (q (q (w 0xa5c269856f0eaa 0x1d7c1e9851f0572 0xa0404687590926 0x15a42b38043000e) (w 0x197a071c05f0176 0x37606e845905d6 0x4d402e80e302be 0x15bc06f8761076e)) (q (w 0xc0c14682930572 0x10c0038281011a 0x26b206fc5690ace 0xbdc3b283f705c6) (w 0xf7c1fd8761071a 0x1b34354800d08b2 0xa4c269856f01be 0x159c02180070502)))) (q (q (q (w 0x2343ac83d30ad2 0xedc05340df8ebe 0xdd41c5805d026a 0x147c046830301be) (w 0x1c15c82930502 0x15a42b7875f0086 0x278c3b040438ace 0x182046c41d01c2)) (q (w 0x27431d40df84fe 0xd2c078827281c7 0xada078c10d03a2 0x12842f640fb84de) (w 0x44e14088d4821b 0x832095c4a10541 0x2882099c8b9106a 0x27c4de41358976))) (q (q (w 0x78a0afc1390476 0x78a0d5c25b0002 0x6ac38441c58522 0x71453141c784b6) (w 0xae20e8c35f1232 0xcd414741d38536 0x7460e88a6303c6 0x24620d5c1ab14c5)) (q (w 0x57c1b641f187ea 0xa4412182d30452 0x25043ac415f82ce 0x1cfc02e85330062) (w 0x4e413782a50bfa 0xc63b482b7000e 0x126c07286650289 0x159c2b4803081cb))))) (q (q (q (q (w 0x14841df849b01ca 0x12cc26687610eca 0x27c32f875f0212 0x1da41af83fb05d2) (w 0x7d619a89188063 0x744384803106be 0xefc48b87608063 0x2a443442098772)) (q (w 0x84e02187688153 0x147428f80ff0405 0x1d7c10482130152 0x1d9432f849b07e6) (w 0x1da43848031099a 0x7441af84bb07f6 0x14742b484ae8063 0x12740fa815e8407))) (q (q (w 0x4420fac37306be 0xfcc160887f1232 0x13e4154838b001a 0xdcc0fc81670536) (w 0x7440fa80308223 0x140c25982da83a3 0x7d602c8447055e 0x7d2040c0810c75)) (q (w 0x6d4040813b088a 0x2cc07b8313036e 0x1ecc127815300b2 0x2060e880af1096) (w 0x2041bb81f10275 0x206057815306be 0x3da074c0e90c75 0x10741bb898f010e)))) (q (q (q (w 0x2043af80e90276 0x212c06482f70792 0x54c05787b30d72 0x148405983fb00b2) (w 0x1552040c1d10132 0x133432f40e98362 0x4ec02483708277 0x11141f9844706ee)) (q (w 0x20411380b306be 0x29cc15c404983a2 0x187c331852b0ace 0x1484059875f11ee) (w 0x32417b83c9018e 0x2641d180250382 0x3a405180490fd6 0x1812024c1d10102))) (q (q (w 0x3a60bb8187109e 0x6ec0c7805b0ec9 0x12ec01785ef01d2 0x1d7c1c683c90fd6) (w 0x6ea02dc0990166 0x65c05580cf037e 0x113c02d805d0aaa 0x940e080c90092)) (q (w 0xfec04082270fd6 0x74404c83a30166 0x5dc42787648093 0x13a4003405b8ebe) (w 0x174113802f0386 0x282a017c2a50546 0x1da4040c6650a5a 0xbc067ca731406)))))) (q (q (q (q (q (w 0x1f8c06380c900b6 0xd0c1f1875f071a 0x12ec1fd83b906ee 0x74404c85210166) (w 0x107418a405b8092 0x3fc152802f01ee 0x31c06482f7019e 0x2cc25d80250382)) (q (w 0x2641df85210746 0x167432884d0805f 0xd7c1fd875f005e 0x16c02481d10166) (w 0x2ac0ad80d4805f 0xcd419f89190136 0xbc0c5818709a2 0xbe0e8835f00b6))) (q (q (w 0x29cc29583d50d99 0x6cc0d785028093 0x28c1d5876080b7 0x16c107893904aa) (w 0x107422380e1055e 0x199402480ff000e 0x147c31e88410c3e 0x1944259848d112a)) (q (w 0x1d7c0c584d10eca 0xbc0e8835f0976 0x15a4321405b82ee 0x1da43b2827f0137) (w 0x1b8c04d86de818f 0xd0448c82908137 0x74402d82c306be 0xb0c0f7835f09a2)))) (q (q (q (w 0xad202dc1d100b6 0xb4415884490526 0x6ea064c3730536 0x5540cb883b006e) (w 0xdcc16882b102d2 0xd2426840cf8472 0x122c10186570aca 0x80a074c239037a)) (q (w 0x64c2f486570926 0x281c1f340e981d2 0xd7c1fd830301d2 0x87411c80c904ee) (w 0xe2c1b9800d0772 0x16c06782bf09f2 0x3de0e882c3005e 0x4ee251819b0379))) (q (q (w 0x1c4c37189cf1209 0xed20a9c51d0a52 0xb040a980e9016a 0x3dc20e83f306ee) (w 0xafc10e813b0606 0x32406782970552 0xdcc11c82c304ee 0xbc0e8835f07f6)) (q (w 0x24f434a40cf80b6 0x2084487852b052e 0x150433a867b0d06 0x14aa074c52d0ad2) (w 0x25043af40f784be 0x136429987650eb2 0x109413785fd01ee 0xbbc07480e1056e))))) (q (q (q (q (w 0x129c245851f083a 0x197c413833e82a7 0x15a4495415586be 0x55407081af8a5a) (w 0x147c1f984bb07f6 0x55438986cc82ab 0x122c253815302ab 0x11143b484bb07f6)) (q (w 0x197c26684b30ca2 0xd7c01780cf07e6 0x3a40aa415383a2 0x940da8325143e) (w 0xabc09b8431049e 0x54c28182270272 0x197c32884b30a3e 0x11141f9844706ee))) (q (q (w 0xd7c25d83fb083a 0xbc067876903a2 0x3fc040852a804b 0x6bc00340818ace) (w 0x3fc00340818102 0x2084024875e81d3 0x3a429685410cf6 0x12cc040c0810a52)) (q (w 0x123428f87690976 0x55641d875882a7 0x210415c88310546 0x65c2bd82db0c96) (w 0x134c27484eb037a 0x134441b875f0102 0xfec3b2848d02a6 0x1da402d835f0976)))) (q (q (q (w 0x147c012802f019e 0x134441b402583a2 0x16c01286510276 0x20b2012c1d106be) (w 0xbe253838506e6 0x16e15682ab00b9 0x206005829105a5 0x6f4067c4d10315)) (q (w 0x6c614781e282a7 0x6ce38983d30da5 0xada0dac0e1000d 0x6ac37141b7854a) (w 0x11fc45181568377 0x4440f383550952 0x9426d836d050e 0x32a088c16706e6))) (q (q (w 0xa5c29b8517098e 0x32423888f308e6 0x8f42ef87f9050e 0x184c30c805f00a6) (w 0xe34427839b0cc2 0xf7c3e287cf05c6 0xfec3ce81110772 0x5f424d87870d7a)) (q (w 0x8143a8815f03c6 0x32e0dd83730e3e 0xfcc1b682c10191 0x6b42e689248193) (w 0x8643e28087004e 0x11e406a80d9031e 0x32409c813704ae 0xf8c0f2800d0f9e)))))))) (q (q (q (q (q (q (w 0x6ec0b380cb070a 0xfec38f849b02fa 0xb0413c40c986e6 0x94006850107e6) (w 0x2cc08881f88197 0x61c52040d586e6 0xa6c0b082d08223 0xa0413682b6826f)) (q (w 0x8f413682d08273 0x55e33081630536 0x4e20d6c09f0495 0xf144c9405b80b6) (w 0x47c1a741398ada 0x198c341866d0c72 0x74615282168377 0x5c42f781a3003d))) (q (q (w 0x7be2eb825083cb 0x18120f8c2a504a1 0x9bc1294187830e 0x8260f1876483eb) (w 0x1ab2109c15d00b9 0x1140a6815d0442 0xb3c035852e842f 0x122c12d87cb0e36)) (q (w 0x85c13e8a71078e 0x147402283830e9a 0x8241ec87650a5a 0x1ae14d8070808b) (w 0x1d92022c765008a 0x8e438d407180d6 0x8663b282cb04b6 0xeb4110c00f0f81)))) (q (q (q (w 0x8242b7834702ba 0x17c022827b00e2 0x11610c876509f2 0x116022825b0e35) (w 0x114038c29f0e99 0x882022c7650432 0x96c38d82cf00be 0x9dc14783ad0f96)) (q (w 0x1d9414882830e9a 0x10740e9815d8ade 0x15bc2068143104a 0x14cc148827707b2) (w 0x1d9402282830e9a 0x4de11c813683a7 0x96c38d81970afa 0x74c3b2829b04a2))) (q (q (w 0x74c01f804483a7 0x2294075805c807f 0x1040768046808b 0xa0c0e780450c0a) (w 0x106404540458eca 0x229418282c5066e 0xa0c00180ed04e2 0x9b43b240038eca)) (q (w 0x9ec001874c8117 0x1f0400b80bd04fe 0x1c6c14281870116 0xe01f80bb04b6) (w 0x1f2a045c08b007d 0x9f4176874d0032 0x21c3b285670286 0xfc05d80170496))))) (q (q (q (q (w 0x22c0ae87c1080e 0x5ac38e40198006 0x13ac27b81af0222 0x49a075c51d0976) (w 0x3ac0fd810b0082 0x1952075c24b0466 0x9ec3a68a1502e6 0x101c00c80bf01d6)) (q (w 0x57412587c1002e 0x1d941ec80030116 0xfc1b9803f0176 0x107c0dd40038eca) (w 0xa1a00bc52d07fe 0x6613682b5055e 0xc36f80830ec9 0x23ac0b58660807f))) (q (q (w 0x22e00186df0eca 0x1d9205fc8b30f95 0x3ae00186df0782 0x1f2c210804d0115) (w 0x1f041e780b31166 0x4f40ac8163081a 0x11e401f85690592 0xc36f876501d6)) (q (w 0x2fc18487c0809b 0x13413b80030dbe 0x1b7c3b280eb08f2 0x1b7a026c03f0006) (w 0x22e3b280030166 0xe9405fc0c50f81 0x24c3cc884507ae 0x14b43b280030dbe)))) (q (q (q (w 0x22c38d803f0ad2 0x1b7c05f8764818b 0x2dc3e540bf8006 0x3ae33a86830da2) (w 0x9ec06280bf120a 0x1d9400186df0126 0xa5c01f85690a5a 0x1d940268071009a)) (q (w 0x1e644228236817f 0xb42f281e50cca 0x114302874d0552 0x27c12580bf0312) (w 0x1b7c049829102b2 0xfc2b487650006 0xb6045871b009a 0x9f447080eb0189))) (q (q (w 0x1d9400186df0126 0xa5c01f85690a5a 0x1d94038802d009a 0x32c228402d809a) (w 0xf8c4228268808b 0x2dc06a40718772 0xe2c038804508a2 0x7e427c82a9057a)) (q (w 0xdcc026803f0126 0xc36f802d02ce 0x2cc38d402d8eca 0x1d9400186df005a) (w 0xba41a188a68007 0xa7c03380470236 0x1f72016c16709f2 0xa7415b40038006)))))) (q (q (q (q (w 0x11e11582c8807f 0x4b2026c2af0475 0xe14250810d004a 0x1c6012845280cf) (w 0x22e14d89110af9 0x24e136812b00b5 0x92c05581890c75 0x171c0c140bf8b96)) (q (w 0x25cc008846506d2 0x1264510847308da 0x133c32f401185c6 0xa4c062c1f70b0e) (w 0x35615282b48197 0x46a075c5210ec1 0xe4074804106ee 0x51402885ef0502))) (q (q (w 0x14843ac863b0086 0xee41f181890ed2 0x2fc12587610ebe 0x1a840ad809f0212) (w 0xc24d8a63052a 0x2fe1f1868a8073 0x1994074c0430289 0x5f417184731082)) (q (w 0xe426285210936 0x4243b083bf0006 0x2a2085ca63013e 0x1d6405f83fb0086) (w 0x56c24d83bf0216 0x27c08487610a42 0xc01c84c514c6 0x1c243b4875f01fe)))) (w 0x73 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12684951592),(1,100),(2,761197957827592236),(3,140753462083710),(4,427415755685924351888863206407067406483460),(5,106113677393948),(6,9445732883617782431840),(7,174245675893494965651851652164357177155600),(8,484618584875987559182727135520127948521512),(9,940892463793936774566651584556),(10,257522057164194992526507319301),(11,34438059750186319946913066745789730785214799036422),(12,8781519478277702402144),(13,19948973304261590514810884),(14,13208400238713586335751),(15,905319193217540233),(16,118209178165392),(17,309521886412729833204916756540),(18,15906611296),(20,1603340847951945795),(21,556756453206606048288759752616345313026054),(22,5213057170726788007242928568926236),(23,1071967225186164832),(24,1067474620607955040),(27,109961364504713),(28,864783495888371740),(30,25942836127355588952794822908137608699918113996806),(31,1153052359444095102),(32,79724055724060),(33,12885958781),(34,5192831713317004968010873360859232),(35,7121298999746523037740),(36,113646111278116417158578261),(37,7121298999197236928556),(38,77378668830167655026507872),(39,2097236),(40,62642425142496882358918166440638488582),(43,110513469333670),(45,106112536789094),(46,11678236816),(48,475407665323936608019368091673),(49,990902431893364832),(50,106390194929471084095537169),(51,77380034078403386311229536),(52,9445795925763610640428),(53,140750441906302),(54,105564391350300),(56,9445800440911265136736),(58,63475342850132751179124513347940040806),(59,65289410710586955327021152),(61,8276163991409976885160648888762434),(62,292180448849430019954954149907),(63,968384432145899622),(64,1153027619290873884),(65,12953264254),(68,1062952328209129516),(69,869287647620612192),(70,846818391569760858096299319369),(71,633887264978744787379294101600),(73,8781555508725532311654),(75,567611759321180188354830473542636532998150),(76,11342651478),(77,45943867082254380853133336),(78,10000424988),(79,10268876828),(80,83572884127773),(82,4685941422415625568315),(83,529898790189240731851175927888),(84,2596457949944531803115347621118037),(89,12953395353),(91,968384433756512374),(92,110513871986851),(94,4686035998007800537113),(95,9445723868168969199712),(98,77380034087414433790017580),(99,7084121738085012897821),(100,66800272733593627687387181),(101,633891194245994020047873359916),(102,9445723876415306342496),(103,1067481768238850213),(104,103365435621420),(106,1153052361390153854),(107,118757524660360),(110,5192876281576270885424830605951004),(111,475407665323936608018361458713),(112,122609975935072),(113,105563989123100),(114,316950433342806823077144797225),(115,12684050460),(116,113646111156514278276268073),(117,14362869879),(118,102814740275228),(119,11274977305),(120,102815276302364),(121,38387305919409498479984711),(122,945858430452988419929801539680),(123,316950433342838354871874945084),(124,871548477895258297637496496160),(125,140753461796990),(126,13134563722822712401956),(127,17248010336),(128,9445804950007443751008),(130,1182079708640664092088310837836760895400869894),(131,122610244370528),(132,118207768854624),(135,130856246337638),(136,127555161366691),(137,891805646093008998),(138,584365129013168817287482630188),(139,9445804952206466949164),(140,85837312243827926678839308),(141,8117414157133011845148),(142,520009945263184042463725801048050069864454),(143,63477776523861256272513163484960849951),(144,83021450100760),(145,855787295843983507),(146,13134545706773861965860),(153,316948317095415180722157363220),(154,107606942799080761772810260),(155,869287647553503328),(156,12987079838376689066064),(157,96768365985894),(159,4605269960899894220033884055410376224876412934),(160,77380034172997123045720109),(162,13872528069059850993705),(163,871548476862218111511825686545),(165,29015916919841163460083718),(166,106113677910044),(167,88521357131804),(168,38690238377612853840928813),(169,71637488933340550220030118),(170,864784048194830408),(171,106113140768870),(172,106113677860892),(173,88520954478620),(175,9445602252836618108956),(176,141300197212256),(178,466899478854454682037838509455905827512405),(179,106113677860960),(180,106113677795424),(182,124825391170226766032961571),(184,11141324947),(188,37480722275692617059024940),(191,269901457261869364899290955782),(192,8458014896419112340029594753277958),(194,12618144956902162473030),(196,11074297900),(197,11342749740),(198,92370051022893),(200,1711473424000352301),(202,316950433342806820876242493481),(204,11745435750),(205,11342766182),(207,96218475946086),(208,11208515686),(209,11745419366),(210,95668316930076),(213,92369178066969),(214,103365100118044),(215,38388006990267040322519128),(216,12952797228),(217,109961364054101),(218,1153052360919990368),(219,140753461698686),(220,11584834534455803985946),(221,282116585473522249616708791520854756089899409000120326),(223,105564459016338),(224,905332388095271008),(226,12952797212),(227,11275075609),(228,70125888882923499357519968),(229,12953542752),(230,96218744381484),(231,106115422871596),(232,788218455140581478),(234,77380034168479227619557479),(235,4259921482563412628500044710071160497125392471),(236,1153051260469190801),(237,108862993375331),(241,12953550944),(243,8707908144020149739616),(244,316950433490412298115232276505),(245,12617678885),(246,1062960025931423840),(247,131404391604269),(248,11745411198),(249,8707709976289287110700),(250,12550586494),(253,8707709976288884260908),(255,89464606297067124970258440),(256,7748657933629921552881087796363311),(257,4686036001856426803260),(258,140750441898137),(259,7221379649562506678158899602989061),(261,67798335415154650564665277895857094722),(262,13872528069059851067465),(263,9445804936813304160414),(264,106390194929466135487422489),(265,869290396399943708),(266,14093884498194169970750),(267,1153027620095754268),(269,742796666782169733297973993489),(270,905329640792891561),(271,97318121750572),(273,11879563308),(274,12544222869320035377220),(275,11879653534),(277,106114751733804),(279,968384433756094560),(280,1044943978020331622),(281,12953460780),(285,9445732875369163464800),(288,316950433342806823076943700028),(289,106115624304736),(291,573070069900005375982761868556523574829138),(292,108202919603130170765549609),(300,12886278169),(302,118757524668563),(304,302088503152122026567689191444),(305,7121226927857692966936),(306,869285448060682343),(307,2535603289261842384427231020949533),(309,102764340042021911298482249),(310,17248559230),(311,12819325054),(320,16040050790),(323,869299192291598432),(324,12685107244),(325,1032479775533247787902085439517),(326,16040943742),(327,12953559084),(328,12953559068),(329,16040452222),(330,12683935772),(333,12953575550),(337,12819095678),(338,12819226750),(343,122606217838688),(344,869299193499730016),(346,1153052361390276734),(349,7084410014099555205247),(352,1004422578033639551),(355,118210788745311),(358,309521885785477477703784570905),(359,118210453381264),(362,89070442086428),(363,7121204404911619604625),(364,1531274456747122755),(365,1076488965479981159),(366,141300130111585),(367,869298094726250599),(370,589309633844180916378721206294),(372,121510732496924),(373,121509792972828),(374,2596462895357238019279291559387156),(376,403600492662010000414735384580),(380,7646785371009506047819875791577156),(383,118210990497894),(384,14362935495),(385,13423403111),(388,4686035998007800537148),(390,2596457951153457550663585053777945),(398,968384433957421152),(399,9445723876418326364256),(400,881478295150072605618696093732),(401,8377209609176680551695859933962325),(408,118210990202982),(409,121506907701345),(410,15906594861),(414,4259921482563412628500044710071160497125384277),(422,309521885859327508242703425577),(424,115457138711701986202050622),(433,114852675792889672121458773),(434,1769972933713297474),(436,1751958535203815490),(438,12953460894),(441,17248559200),(443,122610379333728),(444,262470491963644309505084358662),(445,1513254010118275088),(447,174245343525658697456788760473825303666694),(450,14027399264),(453,14026940512),(459,38388006922709196547260461),(463,31133566489239492302782484),(466,316950433490457343457825062972),(467,2596457946921479298736984867184665),(470,38388006895679899315707929),(473,122060287959187),(477,584377824357790933357278576736),(481,95207594317150802842206270),(486,1032473428561996332260836057124),(494,119311441666144),(495,119311441272928),(497,119310501748832),(498,106115624018016),(500,119310434631777),(502,17181450427),(503,10404346509174138716187),(504,124826276785104381853261853),(507,1612349146651205702),(508,13903864545800483934175238),(513,7221379650771432484256134839115782),(536,122609976205408),(538,262470491963644302907209203716),(547,122610379268192),(548,122610378874976),(549,12953575441),(550,122610110832736),(553,9445732885817342951520),(554,9445732885817342558304),(555,8191345279406278180960),(556,9445732885816805687392),(563,2576128492272046993798200480104454),(571,34897276696675924313303985907417418868548287266822),(575,131407277252710),(584,13134644787066249257001),(592,15638012006),(593,15637749862),(598,13134581738870691110980),(600,9445732879216514170973),(608,32039854998554296940249104),(625,16040452198),(633,105563384627240),(636,12953575568),(643,9445795925764081000544),(649,584378427639960483573290598444),(650,869287647956238380),(671,869297543158374444),(683,103367511432038939215175702),(696,7416451396979892887648),(698,7748657933629921552881087796363295),(699,124825391359401593171230793),(701,108205096607172241304387685),(702,106114550341728),(704,37783433399995283477897301),(705,126034243374027727887212580),(706,869299194304995488),(707,9445804952206936621100),(708,465521676315952694070445441068),(711,1715941834692034648),(712,3514709),(714,3547421),(717,3514697),(718,11342233644),(719,104466155257900),(720,3514711),(722,8670816488141465346092),(723,855787295844098092),(725,106114214690860),(726,102258675392541),(728,2924825),(731,12544348967910376710164),(733,7220854769332968556382571364810788),(734,1044941228167471240),(736,110512261242924),(737,3350817),(738,3547437),(741,118757524684948),(743,3547433),(744,2150123604822501335320604474130436),(751,3383611),(754,92369245593703),(756,109962035609672),(757,2760987),(759,87971199082632),(760,105564390924325),(762,837738255805292589),(764,92369849565224),(765,7416352313939464454240),(766,105565599014957),(767,519972726879294643526573485491114769743938),(768,1032474637598514425730978979908),(769,12752068771),(771,14020097521897922068509),(774,114854815628714669504954413),(776,92370050900013),(779,3449173),(781,12544200349672429297683),(783,3383639),(787,106115422822563),(788,92915779805228),(789,869297542688194604),(792,10872832084),(796,3514721),(797,12886229138),(799,13909331477518141128740),(800,3449189),(804,3383655),(806,11342512230),(807,89070643593240),(808,15771967590),(809,126036567641260818130567229),(811,10872832124),(815,128657491853504),(816,106113140916326),(824,58492847021105095271810230176469745680),(825,7969898771131109802080),(828,7416383839136856023180),(830,2596457951153310035264936822022185),(833,3383679),(834,109961364119641),(844,77379443800614570726457440),(849,115460643593079840716890174),(852,95668317397088),(857,118210453422224),(878,104466222448787),(888,127556637761638),(905,13422501913),(908,9445732885817342435424),(951,118210990252134),(954,117658885488789),(961,11342626918),(966,115457138711701986201788447),(968,7896062250843532099735),(981,90719507546152),(1005,10939973734),(1013,12752068710),(1014,109962370818149),(1019,3416405),(1020,3481957),(1021,12544222869320035377172),(1023,2941285),(1025,3416445),(1030,13288939622),(1033,14020102025496744124445),(1037,106114550341785),(1040,3449209),(1041,2596457946921811353640012016230425),(1042,2596457951153051749319410840993824),(1043,117659086905496),(1048,13134568225872584286281),(1051,11879653420),(1053,110512261333150),(1056,3416421),(1062,106114617516182),(1063,255046176864330879080394727460),(1066,1603338098971279396),(1072,945856313725783277123857727590),(1074,114852675801898520173576237),(1075,102763085447249917576388681),(1081,12953542806),(1083,3137917),(1087,118761685459092),(1092,10201342041),(1097,14020102026598940508220),(1098,1603340847884836900),(1103,106115490078874),(1105,14429765785),(1108,108205022599511867673821254),(1113,14429962393),(1114,102762421346446116274118676),(1118,14429765779),(1119,516119),(1121,316948317353701132848966860836),(1123,12751937683),(1125,14056905430107817787460),(1131,102763306790159455309414420),(1133,309517654655852345188011106340),(1136,14020102025497549430813),(1137,115154538218325817017548838),(1141,1693422186348159063),(1142,115457101809206639528230974),(1144,110512261349521),(1145,13134563722822712401961),(1146,1715941833752502360),(1155,479165427428918230971432000754586971471888),(1158,110513871986790),(1159,115457138711705835902058558),(1164,121510666272797),(1167,13134568226422339739683),(1169,14020102026598940377148),(1176,999917878962077849),(1179,14429962399),(1180,117657945448533),(1182,14429962387),(1184,20771662145633012960815346511126167597),(1190,1540282755446382614),(1195,106114214813798),(1196,10201563177),(1197,12886147113),(1201,106115556016156),(1205,1032473428561955796012945801221),(1210,14056833363716612964420),(1221,2190757759251544686370865824809028),(1224,64683730027417305918963752),(1241,871548477895258300936567914521),(1249,102763306790159455309299732),(1256,65289373713512167852130448),(1258,117658147291287),(1262,12618144956902162472982),(1265,12618036868861838139465),(1266,105563989155989),(1276,13171551798107648524348),(1281,13872528069060052295753),(1282,1360031),(1283,122060220711059),(1284,102762421346442267177754649),(1287,12550791337),(1288,8560190063046580011160),(1291,102762421305909871135760404),(1292,8560194579840548241553),(1302,11275149396),(1308,92919806705748),(1310,92919806705788),(1322,13909331476968385454153),(1329,12886278296),(1337,12885958783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa8c0d080770605 0x21fc459893113ca 0x164026410b9146 0x43613e873e809b) (w 0xa02093c28d0369 0x1141b08293022a 0x112411189190b0e 0x1161578107088e)) (q (w 0x161a003c281000d 0xe14026823b0526 0x14602880e8822b 0x11400381150eb2) (w 0x1d841df85210d42 0x1a022c49b0ebe 0xf8c1bb875900a2 0x298c3508031008a))) (q (q (w 0x1d7c3b083bf0a42 0x27942e540318936 0x155c14080a3021e 0xe6c309861f011a) (w 0xefc1c6852105c6 0x1aa2022c41d0ec2 0x1d641c280bf0196 0x1461578107008a)) (q (w 0xe1435480a703a1 0x114c22a871906ea 0x1d84290800300a2 0x23414080c480a3) (w 0x2361578107089a 0xbdc42781a908f9 0x1924046800708c2 0xb8c1cd86130c3e)))) (q (q (q (w 0xc402883e30eb2 0xefc1c6852114c6 0xe43af84130ec2 0x952003c0030936) (w 0x1d64051825300ee 0x107415780450aae 0xc63b083bf0a42 0xb8c4a0850f1315)) (q (w 0xa4c06a4045898a 0xf8c01840518476 0x1884022875900a2 0xefc003827f0516) (w 0xc24d8761071a 0xe43af841314c6 0x3841ef810a800f 0xc400387688063))) (q (q (w 0x7bc13a400794c6 0x1a018c0fb04de 0xa8c02e400781fe 0x1e00387088073) (w 0x1460ad809f0bf5 0x38c00980f10e7d 0x7ec09a87588027 0x10401986170c82)) (q (w 0x8410f80050cf6 0x1dd45028013054a 0x64c021825104aa 0x92c0d6808701c6) (w 0x1c001818b052a 0x66c08940058ebe 0x90432986648043 0xf4c17184990a56))))) (q (q (q (q (w 0x23629084f280ef 0x62c209804300ed 0x10e2ce851f0ebe 0xa8c129812908b1) (w 0x1a441d8025055e 0x3fc0218759070a 0x1c00180050316 0x10e0cb81f0800b)) (q (w 0x126414081010eb1 0x1a607f848b091a 0x112002c0050ed1 0x104c13f82670a22) (w 0x18f42bb8020808b 0x126417181db08da 0xe8c00187590602 0x20ea010c3bf071a))) (q (q (w 0xd406b81bf009a 0x1c04c802107c6 0xc00284c50ebe 0x13ea026c76901fe) (w 0xbac012865f051a 0xabc34c40a785d2 0x23c06740bf829e 0x141c14682930502)) (q (w 0x2fc113820f1076 0x842538385014e 0x1da426280070ec2 0x1343af8003000a) (w 0x23e15189368043 0x23c02e838b01b9 0x3840938043034a 0x7d2010c0070042)))) (q (q (q (w 0x29e13780e70f22 0x7d2010c0ff0041 0x14cc39f803113aa 0xc63668761059a) (w 0xf7441d83b3037d 0x89c03480450eb2 0xf5401880e1011e 0xc3af87690d9a)) (q (w 0x840268005000e 0x104c28580f6800b 0x1e13f83d5074e 0x6b2002c0ff0009) (w 0xc60c58021852a 0x141a022c4d30af5 0xee40d9838500e2 0x1a64ba8546809b))) (q (q (w 0x584038c28f00d5 0xa6c00240bf800a 0x1162062c00507ca 0xa1c00c82af09ea) (w 0x13d4258834c8033 0xdb415782b50502 0x6da065c16105a2 0x14cc065857d0526)) (q (w 0x1ac1f682770d96 0xc06286c70536 0x31605f800502c2 0xa6c16880c90031) (w 0x2fc06286e302ce 0x71c00281610006 0x2fe000806a8033 0x4da062c25b0e3d)))))) (q (q (q (q (q (w 0x1600280190116 0xa242d388c70c75 0xf842e5401984de 0x235c3b080870162) (w 0x185c28585210eb2 0x9f433d83a506fe 0x1d5435085331026 0x126c1e7856f0826)) (q (w 0x22cc07580e48117 0x22c39f826f0032 0x1b34209856f079e 0xc03687090ed2) (w 0x6612c875f000a 0x62c2e080770eb1 0x1da42b784070117 0x1b343af81a7011a))) (q (q (w 0x167447a80128197 0x62c1ec856f0496 0x33e314875f052a 0x167c097807702a9) (w 0x167413781f50a3e 0x18413e873f0316 0x643af8407019e 0x32c002856f0006)) (q (w 0x6400280030ed2 0x222420380a880c3 0xb9c30040cb8ebe 0x18042028010819f) (w 0xf3c17182251082 0xd432640118fee 0x2a424684990eb2 0x15bc26283cf080e)))) (q (q (q (w 0x1d7c0d3808d0ed2 0x1400c800300c2 0x6fc071824a811b 0x29c137893d0c06) (w 0x1da413b827b0bfa 0x1d64047883a814f 0x16ec433876102ee 0x101c1ec80cb11d6)) (q (w 0x23e2b786cd0ebe 0x1d640198a0500b9 0x123424c864d0336 0x19044108043011e) (w 0x29c2a4867b0c2e 0x15bc262875f080e 0x14001808d0ed2 0xe2047c01900c2))) (q (q (w 0xce32687eb0066 0xe6246851f1185 0x3da019c0430065 0x131413f856f081a) (w 0x123428f8769014f 0xf64001808f00c2 0x2a6002808d0d9a 0x462019c0190066)) (q (w 0x49423681e103be 0x187430c85950ff2 0x3562308a0905c6 0x16ec0cd81771421) (w 0x10342a4867b0c82 0x1da4262827f0ade 0x6404680a90946 0xc24c808f00c2))))) (q (q (q (q (w 0x14019875907ae 0x10344fc84908033 0xce262827f0ade 0x186262856f0071) (w 0x1aa041c0830031 0x2224053408d8522 0x23428f848d0dc6 0x1ffc2bd408f84da)) (q (w 0x83c0bb84d3112a 0x2a628f848d1076 0x3563ce80d5009d 0x3540ec84bb0151) (w 0xb44094805d00e6 0xa6c12882530086 0x12341ec80a704da 0x29c38f82390a3e))) (q (q (w 0x9b4046808f07b2 0x64002851f091a 0x1aa021c0030106 0x2562035c29104da) (w 0x20c021806b0066 0xce00c80050006 0x84a021c0b30e29 0x9140e1406b829a)) (q (w 0x16c039806f05a6 0xa0425182390a06 0x1be00c803304da 0x64037826d017d) (w 0xcc0ab801880df 0x20e037895900e7 0xa04049823d00b5 0x190434285ba80b7)))) (q (q (q (w 0x9fc206860d0cf6 0xfc02d8073011a 0xcc00c826d0502 0x1314037849b02fa) (w 0x14041856f0006 0xce4b18216800b 0x1c201fc2e3012d 0x1600c800504da)) (q (w 0x6ea00cc0b30e3d 0x33a02dc41f07fa 0x13f2037c405098e 0x283c03540718282) (w 0x664098805c80d7 0x48202ec08505ae 0x632039c0a313ba 0x187c03982650fb6))) (q (q (w 0x1f141e781450cc6 0x27c1258019034e 0x142b6851d0006 0x6637187690522) (w 0x4943ce80b90189 0x123429586651082 0x1428e856d07b2 0x5fa041c2d50006)) (q (w 0x1e744188a170722 0x20c0be871f0172 0x1da404382d50ff6 0x7433288410fee) (w 0xf6429586630c92 0x1474230856d0032 0x1e1c001848d000a 0x63c45e87ce8107))))))) (q (q (q (q (q (q (w 0x10d409f816d071a 0x14dc02d80790f0e 0x198c324801d00de 0x3f4092878708c2) (w 0x14ac332884110aa 0x1474001856d091a 0x3b444f405b800a 0x16e148805b0ea2)) (q (w 0x92c02d8a3d0189 0x1fdc3b48291040e 0xf6429586651082 0x1428e856d0032) (w 0x7ac0418003091a 0x16e3b482910106 0x6416a89570189 0xc0203cc76900b6))) (q (q (w 0x1e0c4068083816a 0x92c062890d147a 0x1da402d82910032 0x1d8200cc7c500f2) (w 0x1b43ac83230ede 0x16e002852d0ada 0x21842fc890d0bd1 0x161203cc51d013a)) (q (w 0x17a40ac80ad00ba 0xa444ab86d30f2a 0x18e411c81d7121a 0x39434180790cfe) (w 0xd8c33a805b0522 0x1604245848d0932 0x131429684070a3a 0x15b41e780030032)))) (q (q (q (w 0x1d438b405d800a 0x1b1c34b870f023a 0xf3c20380e500ba 0x19d433f86390d06) (w 0x123424c856d06c6 0x14b428e85810916 0x6400184c5000a 0x1e5405a85e880bb)) (q (w 0x17e203ac90d0f06 0x2f443080750c22 0xa4403c824b00ba 0x126433a868300b6) (w 0xd8c072848b091a 0x14741e784070b02 0x14b400184c50ada 0x1d7c02dc0050032))) (q (q (w 0x1d604f86d880bb 0x19f203cc0b30db1 0x1c5423082df0bea 0x1ef41dc887e811b) (w 0x1d1c13d80a5032a 0x8f41648297053e 0x1c540ac808d0cc2 0x14740018a2d0db2)) (q (w 0xa44002852d0ada 0x16c02e807900ea 0x189c3a3408d8032 0x274318895702a2) (w 0x64002856d0006 0x17404683d900b6 0x243404186f0811f 0xa441258a390f06))))) (q (q (q (q (w 0x23c0f580610946 0xa4402d80030032 0x3bc04683d900ba 0x199200cc05b011a) (w 0x16e204820d0302 0x21c4f287fb05e1 0xaea02ec6a10eaa 0x1fc3b040618462)) (q (w 0xc241cb87090d9a 0x1da413f80e501be 0x1d54350805b0eb2 0xf3c2b6851d0006) (w 0x1fe00280190812 0x6ec03285350981 0x2dc3e784210272 0x2104037863911e6))) (q (q (w 0x5143ce86650cda 0x1e1c38f805b0936 0x147400180b30d7a 0x10241e780050ada) (w 0x16e371807f0032 0x2644c880b70e1d 0x8c2b680e500fe 0xf3c18484090a5a)) (q (w 0x16c13f80050a3a 0x1b6a032c0030032 0x19436386d30ede 0x3940118309072e) (w 0xc02d852d04fe 0xf3c002856d0a3a 0x15ea02dc0190812 0x17c47884c109aa)))) (q (q (q (w 0x1f3a032c0050006 0x1e52032c065059e 0xfa41818083875e 0x844220841d00ca) (w 0x1bc31c82d90ff6 0x199433686490fee 0xf3c246852b0cc6 0x147409980bb00fe)) (q (w 0x15b4204809105da 0x1400180190286 0x24343ce406580b6 0x244099807f00ca) (w 0x1428e856d00b6 0x16c06280030032 0xdec2f583ee80cb 0x464081803b001e))) (q (q (w 0x1a0417384230b2a 0xc341d388251046 0x1314296827f0c0e 0x24409982ed00ca) (w 0xf3c204805b0286 0x142b6851d0006 0xee3e2800f8032 0x17a202dc0790ebd)) (q (w 0x24343ca87ed117a 0xeb4053839712ae 0x14b4011805b07b2 0x9fc002840d0a3a) (w 0x1ef202dc75f0006 0x28b43c988eb016e 0x196002851d0db2 0x103428e852d0046)))))) (q (q (q (q (q (w 0x14303867b1042 0x16c3af800304fe 0x3c01d805b01de 0x3344e8400f8032) (w 0x1b8c3e7812107be 0x278c2a682488033 0x19243328a030032 0x49431e88410c3e)) (q (w 0x126c002851d08c2 0xee3ce80030e3e 0x1a3405185a11299 0x134c23f855904aa) (w 0xb0419a83bb0a02 0xac422c8297083a 0x14c1c5823d0746 0xec330801900aa))) (q (q (w 0x32438f806302fa 0x59c28e80030166 0x1b8c10287510a6e 0x14007876906e6) (w 0x16c444a40198f8a 0x28c01381770186 0x21342de813d1076 0x12ec15882d100b2)) (q (w 0xf540f684a7043a 0xdcc11c80810122 0xf0c0dc403b83c6 0x7740ea85d109a6) (w 0x12ec26384bf02f6 0x14dc28e846d10aa 0xc2468461000a 0x2428c8a1680b7)))) (q (q (q (w 0x18f432285df0b22 0x412004c0050006 0x16c25f841d0962 0xac414b800908da) (w 0x15402981690716 0x1234230837300be 0x6a004c00305c6 0xe7c0fe807d047e)) (q (w 0x1f3c15882f704c2 0x5400482cf09f2 0x1184246803b0f3a 0x1e1c35e851d0006) (w 0x1d4429b85ad034e 0x6404883d50396 0x1da41b982390102 0xf9a004c00f000a))) (q (q (w 0x28f4012831f016a 0x4ec15f81e702a6 0x1fac0cd86510f06 0x24251890d03c6) (w 0xdcc11c80190176 0x6ac3e2800f0ed2 0x2600780190176 0x19cc43282e11195)) (q (w 0x1441f1803504fe 0x24262800f000a 0x295450140158006 0x1234002851d0eb2) (w 0x5400cc75f0006 0x11840048569098a 0x560028003091a 0x21fc3af83bf0ec1))))) (q (q (q (q (w 0xe406383b9013e 0xc26280150be2 0x5600480050ad2 0xb841df838d00d1) (w 0xbfc33984130ec2 0x70401a827f0ebe 0x1314007805107c6 0x14004852d0006)) (q (w 0x9dc0d6401b802a 0x200c239889302ee 0xb8c50186651082 0x1d6424c83d304ce) (w 0x14742968003098a 0x1d7c00480050ad2 0x67c172401b8036 0xefc1c6863b09c6))) (q (q (w 0x28c05780ab003e 0x21fc2e580db0ec2 0x961f1809f02b6 0xefc32083210ec1) (w 0x9fc43281950cf6 0x17c4384849b004a 0x15a428e8003098a 0x6c00a8009000a)) (q (w 0x126c3844015801e 0x5600a875e804b 0xd6171863f1405 0x17c400a87590ebe) (w 0x14742b4801b004a 0x2426280050d9a 0x6e05980158006 0x5442a7841d0099)))) (q (q (q (w 0x1b4c017890d09a6 0x147429684c50806 0x190430b86750d06 0x20413f88650cf6) (w 0x142b483730472 0x1b3c34780030012 0x540e5801b0d96 0x541b9804f001e)) (q (w 0xd34000401b801e 0xa5c269824300ce 0xfec20e890f0a9e 0xf8c1c28063001a) (w 0x1a0c0b3851d0a5a 0x57c13f88650cea 0x3c00d801506e6 0xc00480050ad2))) (q (q (w 0x8040a5803c8003 0x236c17383990aea 0x86c479891f08e6 0x1c3c0be849b028a) (w 0x904352876d0e86 0x1474262800f0826 0x165433a86830bbe 0x208432086810b8a)) (q (w 0x15a413f88650cf6 0x13c0018009000a 0xdcc102815f0002 0x600d800f002a) (w 0x3c04d827703c5 0x1b1c0be8005002a 0x36001801b0002 0x210420e88f30bfd)))))))) (q (q (q (q (q (q (q (w 0x198c33281c90d06 0x14ac1fd8401081e 0x1474296893901ca 0x1b3c00480050ad2) (w 0x6c00086c70936 0x8bc25083850006 0x13c0078015001a 0x36007801506e6)) (q (w 0x343698035009d 0x4363817d0936 0xdcc28e85690036 0xc262800f002a) (w 0x38a000c0050012 0x20ec12582b30c06 0x1c13b85fd02ee 0x131424683970072))) (q (q (w 0x1c241ea80090ad2 0x4002800304b6 0x243c43b8190800f 0x1fac0cd829700ae) (w 0xe1428e8457083a 0x15a412d8709000e 0x3c00480050002 0x1c0cc81a4801b)) (q (w 0x3c000825b0e12 0xba4328865e802b 0x54006401b85d6 0x96c38480070036) (w 0x182006c00f0002 0x193450280570636 0x129c00687eb0336 0x4002825b0e12)))) (q (q (q (w 0xb8418e400d800e 0x340f4830d0ec2 0x131400783d5000e 0x15a4000852d0006) (w 0x1e3af8009000a 0x15a400184c50031 0x4ea006c009000a 0x5dc0cd8a05044e)) (q (w 0x1d643848499006a 0x147400184c504b6 0x400680090ad2 0x1e3af8005000e) (w 0x6aa006c00f038a 0x3c1ea8397121a 0x9fc00380010176 0xc0048005001a))) (q (q (w 0x3c0038373009e 0x3d43288070802b 0x14ac0d5848b0472 0x19d433d86831042) (w 0x3413f8893072e 0x5428e85690e26 0x405d800706e6 0x24262800f000a)) (q (w 0x6844f240018006 0x1d82003c1091146 0xa4008400990fe 0xc24c88410002) (w 0x13e436e8656801b 0xa3c0c58a190222 0x20dc3b4879d094e 0x9ac2d5400f8002))))) (q (q (q (q (w 0x4600080030ed2 0x5cc02080370a29 0x12ec16a81fb03e6 0x282414785ab0316) (w 0x443b486e3001a 0xc1c10686650fee 0x40018837001e 0x1c7c002856d0a3a)) (q (w 0x22c001400d8f8a 0x142b6851d0002 0x12dc16d400f880e 0x12ec13b811703e6) (w 0x20ec06583a500b2 0xc3ac859d0c52 0xf3c296856d0a3a 0x20dc00782dd080e))) (q (q (w 0x1dc000818b000a 0xc00087090316 0x101c002856d0a3a 0x46059800f801a) (w 0x286441d805904c5 0x129c119818b0222 0x119c1ba8146802b 0xfdc26984d709fe)) (q (w 0x7416c81bb01e6 0x19b432487f70c72 0x12f426186630cca 0x12342c0852b0976) (w 0x15b428e800308c2 0x101c1e780050a5a 0x8cc2538015121a 0x108404140158002)))) (q (q (q (w 0x12f426181bb083a 0x18a418185810a56 0x1a943b683e90b3a 0x14740018001002a) (w 0x101c1e7852d0ada 0x14006800f0022 0x22d404385aa8023 0x4410686650fee)) (q (w 0x142b6851d0006 0x4007800d080e 0xb8c17c820c8023 0x1a2200ac3cf0932) (w 0x23b400f8389048e 0xa5c15382a909f2 0x61405182f504a6 0xe34210816513ba))) (q (q (w 0x5438780b70e2e 0x15b428e8003051e 0x101c1e780050a5a 0x40078233001a) (w 0x112c12840198022 0x11f426b818f06f2 0x192421180f307ee 0x130c33180170376)) (q (w 0x12342c0852b097a 0x15b428e800308c2 0x101c1e780050a5a 0x1eaa00bc6970e16) (w 0x30412589b3058e 0xd8c23589c3010e 0x1a343fb88030c72 0x14b400080030d0e)))))) (q (q (q (q (q (w 0xa5c351401b800a 0x17e200ec93d140e 0x6c00e40258662 0xa3c1e782ff004a) (w 0x15b400a870f0002 0x6e00180050a3a 0x1400d80bd0e2d 0xbfc00e80248037)) (q (w 0x6ec34184210e2e 0x14ac25e84c30cc6 0x1c3c00b801b0b02 0x1a5c00c86c7002a) (w 0x101c00780110e16 0x15b428e8003079e 0x3e002800d0a5a 0x852008c0010361))) (q (q (w 0x5e28e829909ae 0x13fc0de86490089 0xe1425386630976 0x20dc3ac8049035e) (w 0x1c240c580770c52 0xc2b4841304b6 0x1b341ea851d0002 0x663b4875f000a)) (q (w 0x22cc45182b30ae1 0x9604a896a8037 0x1da42b484130115 0x147400080030e12) (w 0xa600c875f000a 0x6241f1825d0c75 0x21c171824b0eb2 0x9dc3fb85b70736)))) (q (q (q (w 0xefc0a283a50cca 0x14740038761071a 0x14b453980030936 0xa400087690826) (w 0x1e3af80050032 0x24c449182f511c5 0x7c00d8431021a 0x1aa403b80d90eb2)) (q (w 0x27940c7819d02de 0xf7c08480b11146 0x104c539849b0a3a 0x1400c80290ed2) (w 0xc00384610ebe 0x6242f2863a8037 0x1fdc2db80870496 0x5141d2866504ee))) (q (q (w 0x1c00d8761077e 0x1da4539852d0826 0x6401481a70936 0x147400080030ebe) (w 0x92a003c011000a 0x4e0c582950026 0x15a400986290b1d 0xc436683d50ed2)) (q (w 0xc00080110e12 0x4e00380050a3a 0x27c08d80410cc1 0x256c009401992c6) (w 0x3b415d401b8022 0x179404281310346 0x18ec05588c702e2 0x6c010809f0312))))) (q (q (q (q (w 0x400981a70022 0xb4a008c007000a 0x1c005896306e6 0x1d7c00087150456) (w 0xb42f740138022 0x840c48631118e 0x96c36c804f00ea 0x1d7c4b1800b0026)) (q (w 0x1e00080070022 0x5dc0a485830ce1 0xda40fd85c30c12 0xd4402f80410416) (w 0x564164829709f2 0xb6440180bb0002 0x101c08f80030fee 0x15ac1e7851d0a5a))) (q (q (w 0x1d0a005c007000a 0x12a008c749016e 0x9f400a8011053e 0x4119833d0016) (w 0x130c25e84bb0cca 0x126c1d28277035e 0x198c341852d080e 0xf3c0a2866d0c72)) (q (w 0x147400180070ad6 0x3c003400b800a 0x1d841f08008801f 0x186c3ac842100ba) (w 0x1fdc012803f0376 0x6bc33284bd0986 0x14741e7849b028a 0x2c03687550d42)))) (q (q (q (w 0x142b5852d0006 0x3c0d38007080e 0x1acc0ce82508013 0xdec483400b89f2) (w 0x94445481a28023 0x4402f84f90d66 0x182c21080f30db6 0xd940dd84690b86)) (q (w 0x11dc01f809700f6 0x6bc26184bd0d1e 0xb6440186490936 0x18e408f86650fee) (w 0x1a0c29684070cda 0x3c1e781450cc6 0x142b5851d0006 0x46007825b000e))) (q (q (w 0x1b6c14f893d0c9d 0xfc04481bb0842 0x12f425d868f0d96 0x1fdc16c81af0986) (w 0x411981450cca 0x126c1d2801104fa 0x14741e7800f0006 0x142b5852d080e)) (q (w 0x24007825b000e 0x3c0d3800914c6 0x5dc1fd83cc8013 0x1e7404f80210236) (w 0xb2427c80410cf2 0x514332849b02b2 0x1c1e7856d001a 0x258c002851d0006))))))) (q (q (q (q (q (w 0x3e00080090466 0x126c4ee88bf0149 0x340a286630c3e 0x1c1e7856d0012) (w 0x46002851d0006 0x24006800f12b1 0x12b40bc400f800e 0xbd417184030622)) (q (w 0x107405b83b70f3a 0x442a885530f9e 0x1d4414b853707e2 0x1b8c039887304a6) (w 0x198c341861f0002 0x166c33288410fee 0xf3c2b681450cda 0x3c35e80050a3a))) (q (q (w 0x1c004800d0936 0x24006825b0006 0x1da40048787000e 0xbd401540098012) (w 0x9c00e820b03fe 0x64069833307f6 0x23b41a8821500ea 0x1a0c2e788030b36)) (q (w 0x19bc332866d02ee 0x1f6c10685890cc6 0x1ef433c80b10f26 0xa9c27c80a50082) (w 0x126c11982c9052e 0x14b42b587470a3a 0x1f1402181590c56 0x1400186ab0db2)))) (q (q (q (w 0x44b18009000e 0x135407c8466801b 0x1e3410a88ed07f2 0x19b43418639002e) (w 0x1e4c1eb820d0cc6 0x13e402f80410cf2 0x1d1c11982c9052e 0x1c00186ab0f8a)) (q (w 0x3429189630012 0x14fc0198567000a 0x2436c800102b2 0xa7c0358046801b) (w 0x104289400f92c6 0x16940ba81cd09ee 0x64c08888270016 0x16ac0c5809d0c62))) (q (q (w 0x85c007822b0012 0x3405d800112c6 0x1dcc006800901de 0x243af400b8012) (w 0xa7c091400b8016 0x80c13e87470142 0x96c38a80d10c52 0x2c00187c5081a)) (q (w 0x1c44486d9000a 0x243af8001051e 0x19ec4108064801b 0xc13e88e10046) (w 0x243af856d0a3a 0x1c20680050a5a 0x73c40d40038016 0x1f1400187470a7e))))) (w 0x1d7c05980bb0002 0xd0012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h28 h32 h56 h60 h66 h89 h90 h91 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292552 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1145 7),Z2335,Z3665⟩,⟨(R u65 Z418 65),(R (R Z1521 u26 26) u32 32),(R (R Z2641 u113 113) u123 123),Z3879⟩,⟨Z670,Z1813,(R u120 Z2909 120),(R Z3978 u126 126)⟩,⟨Z883,(R u120 Z2051 120),Z3322,(R Z4092 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1210,Z2388,Z3718⟩,⟨(R (R Z488 u66 66) u106 106),Z1581,(R u120 Z2679 120),(R Z3909 u32 32)⟩,⟨(R u7 Z716 7),Z1867,(R u60 (R u57 Z3002 57) 60),Z3998⟩,⟨(R u91 Z958 91),(R Z2143 u58 58),Z3388,(R Z4114 u106 106)⟩⟩,⟨⟨Z287,(R u57 Z1254 57),Z2458,Z3778⟩,⟨(R u28 Z558 28),Z1636,Z2762,Z3937⟩,⟨Z762,(R u101 Z1901 101),(R Z3179 u58 58),Z4052⟩,⟨(R Z1021 u92 92),Z2227,Z3472,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨(R u7 Z338 7),Z1448,(R u57 Z2490 57),Z3854⟩,⟨Z605,Z1712,(R u120 Z2837 120),Z3955⟩,⟨Z800,(R u101 Z1940 101),(R (R Z3260 u123 123) u125 125),(R Z4071 u32 32)⟩,⟨Z1095,Z2258,Z3591,(R Z4160 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1163 71),Z2342,Z3689⟩,⟨Z441,(R u90 Z1531 90),(R (R Z2646 u113 113) u123 123),Z3883⟩,⟨Z683,Z1819,(R u57 Z2920 57),(R Z3984 u32 32)⟩,⟨(R u90 Z895 90),(R u120 Z2056 120),Z3326,(R Z4100 u126 126)⟩⟩,⟨⟨Z156,(R u120 Z1217 120),Z2408,Z3724⟩,⟨(R Z519 u27 27),(R u91 Z1585 91),(R (R Z2697 u114 114) u124 124),Z3919⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),(R u60 (R u28 Z3071 28) 60),Z4004⟩,⟨(R u28 Z972 28),Z2194,Z3422,Z4118⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u122 (R u90 Z1334 90) 122),Z2464,Z3784⟩,⟨Z576,(R Z1653 u92 92),Z2773,Z3941⟩,⟨(R Z779 u32 32),(R u37 Z1907 37),(R Z3184 u58 58),Z4057⟩,⟨Z1028,(R u60 Z2231 60),Z3495,Z4140⟩⟩,⟨⟨(R u71 Z362 71),Z1471,Z2547,Z3861⟩,⟨Z626,Z1731,(R u120 Z2886 120),Z3961⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R u60 Z3265 60),(R (R Z4077 u32 32) u126 126)⟩,⟨Z1106,(R (R Z2275 u106 106) u124 124),Z3613,Z1106⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1171 71),Z2347,Z3696⟩,⟨Z453,(R u90 Z1538 90),Z2651,Z3896⟩,⟨Z697,Z1839,(R u57 Z2924 57),Z3988⟩,⟨(R Z938 u27 27),(R u57 Z2074 57),Z3337,Z4104⟩⟩,⟨⟨Z185,Z1222,Z2415,Z3756⟩,⟨(R u91 Z529 91),(R u91 Z1590 91),(R u37 Z2716 37),Z3924⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),(R u57 Z3111 57),(R Z4008 u106 106)⟩,⟨Z999,(R Z2218 u105 105),Z3436,Z4122⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2474,Z3791⟩,⟨Z583,(R Z1657 u92 92),(R (R Z2804 u114 114) u126 126),Z3947⟩,⟨Z790,(R u37 Z1913 37),Z3233,(R Z4063 u126 126)⟩,⟨Z1054,Z2236,Z3534,Z4146⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1496 u89 89) u125 125),(R Z2565 u58 58),Z3866⟩,⟨Z635,(R (R (R Z1762 u66 66) u106 106) u114 114),(R u120 Z2892 120),Z3967⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1999 71) 101),(R u120 Z3298 120),Z4083⟩,⟨Z1123,Z2299,Z3645,Z1123⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,(R (R Z2376 u106 106) u126 126),Z3712⟩,⟨Z467,Z1568,(R u60 Z2661 60),Z3900⟩,⟨Z702,Z1844,(R u57 Z2928 57),Z3992⟩,⟨Z950,Z2132,Z3353,(R Z4108 u114 114)⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1226 120),Z2432,Z3762⟩,⟨Z541,(R u91 Z1598 91),(R (R Z2748 u113 113) u125 125),Z3929⟩,⟨(R u71 Z751 71),(R u101 Z1895 101),(R u57 Z3124 57),Z4012⟩,⟨Z1008,Z2223,Z3446,Z4130⟩⟩,⟨⟨(R u71 Z330 71),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2484,Z3824⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1677 1) 37),(R Z2829 u56 56),(R Z3951 u106 106)⟩,⟨Z796,(R u101 Z1936 101),Z3237,(R Z4067 u32 32)⟩,⟨(R Z1075 u69 69),(R u60 Z2242 60),Z3585,Z4152⟩⟩,⟨⟨Z387,Z1508,Z2615,Z3875⟩,⟨(R Z651 u69 69),Z1787,(R u120 Z2903 120),Z3972⟩,⟨Z868,Z2029,(R (R Z3313 u124 124) u126 126),Z4088⟩,⟨Z1127,(R (R Z2325 u105 105) u125 125),Z3656,Z1127⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u7 Z1148 7),Z2336,Z3666⟩,⟨(R u65 Z424 65),(R u90 Z1527 90),(R (R Z2642 u113 113) u123 123),Z3880⟩,⟨Z675,Z1814,(R u120 Z2910 120),Z3979⟩,⟨(R Z885 u26 26),(R u120 Z2053 120),Z3323,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1212 120),Z2392,Z3719⟩,⟨Z493,Z1582,(R u120 Z2680 120),(R Z3910 u32 32)⟩,⟨(R u7 Z720 7),Z1868,(R u57 Z3010 57),Z4001⟩,⟨(R u91 Z961 91),Z2170,Z3390,(R Z4115 u106 106)⟩⟩,⟨⟨Z289,(R u90 Z1331 90),Z2461,Z3780⟩,⟨Z568,Z1641,Z2770,Z3938⟩,⟨Z771,(R u101 (R Z1904 u69 69) 101),(R Z3180 u58 58),Z4053⟩,⟨(R Z1022 u92 92),Z2228,Z3475,(R Z4135 u106 106)⟩⟩,⟨⟨(R u7 Z341 7),Z1468,(R u57 Z2493 57),Z3858⟩,⟨Z609,Z1726,(R u120 Z2839 120),(R Z3958 u126 126)⟩,⟨Z801,(R u101 Z1941 101),(R Z3262 u123 123),(R Z4072 u32 32)⟩,⟨Z1098,Z2267,Z3603,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1165 71),Z2343,Z3690⟩,⟨Z444,(R u90 Z1532 90),Z2647,Z3884⟩,⟨Z689,Z1821,(R u57 Z2921 57),Z3985⟩,⟨(R u90 Z901 90),(R u120 Z2057 120),Z3327,Z4101⟩⟩,⟨⟨Z160,Z1219,Z2411,Z3733⟩,⟨(R u91 Z522 91),(R u91 Z1586 91),Z2700,(R Z3921 u106 106)⟩,⟨(R u71 Z739 71),(R u37 Z1879 37),(R u60 (R Z3073 u58 58) 60),Z4005⟩,⟨Z973,Z2195,Z3427,Z4119⟩⟩,⟨⟨(R u7 Z306 7),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2465,Z3786⟩,⟨Z577,(R Z1654 u92 92),(R Z2777 u56 56),Z3944⟩,⟨(R Z783 u32 32),(R u37 Z1908 37),Z3211,Z4058⟩,⟨Z1032,(R u60 Z2233 60),Z3500,(R Z4141 u114 114)⟩⟩,⟨⟨(R u71 Z365 71),Z1473,Z2553,Z3862⟩,⟨Z628,Z1732,(R u120 Z2887 120),Z3964⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z3267,(R Z4078 u32 32)⟩,⟨Z1111,(R u37 Z2278 37),Z3620,Z1111⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2348,Z3707⟩,⟨Z455,Z1540,(R u60 Z2655 60),Z3897⟩,⟨Z699,Z1841,(R u57 Z2925 57),Z3989⟩,⟨(R u91 Z945 91),(R u57 Z2080 57),Z3338,(R Z4105 u106 106)⟩⟩,⟨⟨Z186,(R u120 Z1223 120),Z2418,Z3758⟩,⟨(R u91 Z531 91),(R u91 Z1591 91),(R u101 Z2729 101),Z3926⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),(R u57 Z3112 57),Z4009⟩,⟨Z1000,(R (R Z2219 u105 105) u123 123),Z3437,Z4123⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2479,Z3816⟩,⟨(R Z593 u92 92),(R Z1658 u92 92),Z2806,Z3948⟩,⟨Z791,(R u101 Z1932 101),Z3234,Z4064⟩,⟨Z1056,(R u60 Z2237 60),Z3545,(R Z4147 u114 114)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1498 u89 89) u125 125),(R Z2567 u58 58),Z3868⟩,⟨Z644,(R (R (R Z1763 u66 66) u106 106) u114 114),(R u120 Z2894 120),Z3968⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z2000 71) 101),(R u120 Z3299 120),(R Z4085 u106 106)⟩,⟨Z1124,(R u101 Z2304 101),Z3647,Z1124⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1194,(R (R Z2380 u106 106) u126 126),Z3713⟩,⟨(R u90 Z469 90),Z1569,(R u60 Z2662 60),Z3901⟩,⟨Z704,Z1853,(R (R u57 Z2929 57) u58 58),(R Z3993 u114 114)⟩,⟨(R u91 Z952 91),(R Z2138 u58 58),Z3382,Z4109⟩⟩,⟨⟨Z261,(R u120 Z1227 120),Z2434,Z3763⟩,⟨Z546,Z1603,Z2753,Z3930⟩,⟨Z754,(R u101 Z1896 101),Z3172,(R Z4015 u126 126)⟩,⟨(R Z1017 u92 92),Z2224,Z3449,Z4131⟩⟩,⟨⟨(R u71 Z332 71),(R u60 (R u28 Z1414 28) 60),Z2485,Z3830⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1678 1) 37),(R Z2830 u56 56),Z3952⟩,⟨Z797,(R u101 Z1937 101),Z3257,(R Z4068 u32 32)⟩,⟨Z1076,(R u60 Z2243 60),Z3586,(R Z4153 u114 114)⟩⟩,⟨⟨(R u1 Z398 1),Z1509,Z2616,Z3876⟩,⟨Z652,Z1788,(R u120 Z2906 120),Z3973⟩,⟨Z871,(R Z2034 u56 56),Z3318,Z4089⟩,⟨Z1128,Z2329,Z3658,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u7 Z1149 7),Z2340,Z3668⟩,⟨(R (R Z436 u89 89) u105 105),Z1528,(R Z2643 u113 113),Z3881⟩,⟨Z677,Z1817,(R u120 Z2911 120),Z3980⟩,⟨Z891,(R u120 Z2054 120),Z3324,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1213,Z2394,Z3721⟩,⟨Z497,Z1583,Z2683,Z3915⟩,⟨(R u7 Z722 7),Z1869,(R u57 Z3011 57),(R Z4002 u32 32)⟩,⟨Z966,Z2191,Z3410,Z4116⟩⟩,⟨⟨Z293,(R u122 (R u90 Z1332 90) 122),Z2462,Z3782⟩,⟨Z573,Z1642,Z2771,Z3939⟩,⟨Z773,Z1905,(R Z3181 u58 58),Z4055⟩,⟨Z1023,(R u60 Z2229 60),Z3477,(R (R Z4138 u106 106) u126 126)⟩⟩,⟨⟨(R u7 Z343 7),Z1469,(R u57 Z2497 57),Z3859⟩,⟨(R Z621 u5 5),Z1728,(R u120 Z2841 120),Z3959⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),(R (R Z3263 u123 123) u125 125),(R (R Z4073 u32 32) u114 114)⟩,⟨Z1101,(R (R Z2270 u106 106) u124 124),Z3604,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u71 Z1167 71),Z2345,Z3691⟩,⟨Z447,Z1534,(R u60 Z2649 60),Z3885⟩,⟨Z695,Z1825,(R u57 Z2922 57),Z3986⟩,⟨(R (R Z913 u66 66) u114 114),(R u57 Z2067 57),Z3328,Z4102⟩⟩,⟨⟨Z164,Z1220,Z2412,Z3752⟩,⟨Z523,Z1588,(R u37 Z2703 37),(R Z3922 u106 106)⟩,⟨(R u71 Z740 71),(R u37 Z1880 37),(R u57 Z3106 57),Z4006⟩,⟨Z993,Z2205,Z3428,(R Z4120 u114 114)⟩⟩,⟨⟨(R u7 Z315 7),(R u91 Z1384 91),Z2466,Z3787⟩,⟨Z579,(R Z1655 u92 92),(R u120 Z2783 120),(R Z3945 u32 32)⟩,⟨Z787,(R u37 Z1909 37),Z3219,(R Z4059 u114 114)⟩,⟨Z1050,Z2234,Z3514,Z4142⟩⟩,⟨⟨(R u71 Z366 71),(R Z1494 u89 89),(R Z2562 u58 58),Z3863⟩,⟨Z631,Z1735,(R u120 Z2890 120),(R Z3965 u32 32)⟩,⟨Z833,(R u101 (R u71 Z1988 71) 101),(R u60 Z3270 60),Z4079⟩,⟨Z1114,(R u37 Z2291 37),Z3632,Z1114⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1174 71),Z2359,Z3708⟩,⟨Z458,(R u90 Z1543 90),(R u60 Z2656 60),Z3898⟩,⟨Z700,Z1842,(R u57 Z2926 57),(R Z3990 u106 106)⟩,⟨Z947,Z2122,Z3339,Z4106⟩⟩,⟨⟨Z187,(R u120 Z1224 120),Z2420,Z3759⟩,⟨(R u91 Z535 91),(R u91 Z1592 91),(R u101 Z2736 101),(R Z3927 u114 114)⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),(R u57 Z3117 57),Z4010⟩,⟨Z1002,(R (R Z2220 u105 105) u123 123),Z3443,(R Z4128 u126 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2482,Z3820⟩,⟨(R Z595 u92 92),(R u37 (R u1 Z1666 1) 37),Z2817,Z3949⟩,⟨Z794,(R u101 Z1933 101),Z3235,(R Z4065 u32 32)⟩,⟨(R Z1072 u69 69),(R u60 Z2239 60),Z3581,Z4148⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1499 u89 89) u125 125),Z2594,Z3873⟩,⟨(R Z647 u69 69),Z1765,(R u120 Z2895 120),Z3970⟩,⟨(R (R Z859 u89 89) u113 113),Z2011,Z3300,(R Z4086 u106 106)⟩,⟨Z1125,(R u101 Z2311 101),Z3652,Z1125⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1207 u32 32) u56 56),Z2382,Z3715⟩,⟨(R u90 Z472 90),(R (R Z1574 u27 27) u32 32),Z2663,Z3902⟩,⟨(R u7 Z713 7),Z1865,(R u60 (R u57 Z3000 57) 60),Z3994⟩,⟨(R u91 Z954 91),(R Z2140 u58 58),Z3384,(R Z4112 u126 126)⟩⟩,⟨⟨Z264,(R u120 Z1228 120),Z2435,Z3775⟩,⟨(R u28 Z549 28),Z1634,Z2758,(R Z3935 u126 126)⟩,⟨Z758,(R u101 Z1898 101),Z3173,Z4016⟩,⟨(R Z1018 u92 92),Z2225,Z3458,(R Z4132 u106 106)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R u28 (R (R Z1415 u26 26) u27 27) 28) u32 32),Z2486,Z3833⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R u120 Z2833 120),Z3953⟩,⟨Z798,(R u101 Z1938 101),(R (R Z3258 u123 123) u125 125),(R Z4069 u32 32)⟩,⟨Z1083,Z2254,Z3587,(R (R Z4156 u114 114) u126 126)⟩⟩,⟨⟨Z410,Z1510,Z2618,Z3877⟩,⟨Z664,Z1791,(R u120 Z2907 120),(R Z3974 u114 114)⟩,⟨Z877,(R Z2035 u56 56),Z3319,Z4090⟩,⟨Z1129,Z2330,Z3661,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1161 71),Z2341,Z3670⟩,⟨Z440,Z1529,(R (R Z2644 u113 113) u123 123),Z3882⟩,⟨Z678,Z1818,(R u57 Z2919 57),Z3983⟩,⟨(R u90 Z892 90),Z2055,Z3325,(R Z4099 u126 126)⟩⟩,⟨⟨Z141,(R u120 Z1215 120),Z2401,Z3722⟩,⟨(R Z514 u27 27),(R u91 Z1584 91),(R u120 Z2692 120),Z3916⟩,⟨(R u7 Z723 7),Z1870,(R u57 Z3013 57),Z4003⟩,⟨Z970,Z2193,Z3417,Z4117⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u122 (R u90 Z1333 90) 122),Z2463,Z3783⟩,⟨Z574,Z1647,Z2772,Z3940⟩,⟨Z776,(R u37 Z1906 37),(R Z3183 u58 58),(R Z4056 u106 106)⟩,⟨Z1025,Z2230,Z3488,(R Z4139 u106 106)⟩⟩,⟨⟨(R u71 Z361 71),Z1470,(R u57 Z2503 57),Z3860⟩,⟨(R Z625 u5 5),Z1729,Z2858,Z3960⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),Z3264,(R Z4074 u32 32)⟩,⟨Z1102,(R (R Z2273 u106 106) u124 124),Z3610,Z1102⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1169 71),Z2346,Z3692⟩,⟨Z451,(R u90 Z1537 90),Z2650,Z3895⟩,⟨Z696,Z1830,(R u57 Z2923 57),Z3987⟩,⟨Z917,(R u57 Z2070 57),Z3331,Z4103⟩⟩,⟨⟨Z184,(R u120 Z1221 120),Z2414,Z3753⟩,⟨(R u91 Z525 91),Z1589,(R u37 Z2712 37),Z3923⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R u57 Z3110 57),Z4007⟩,⟨Z997,(R (R Z2217 u105 105) u123 123),Z3433,(R Z4121 u114 114)⟩⟩,⟨⟨(R u7 Z316 7),(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2473,Z3789⟩,⟨Z581,Z1656,(R u120 Z2795 120),Z3946⟩,⟨Z788,(R u37 Z1910 37),Z3232,Z4060⟩,⟨Z1051,(R u60 Z2235 60),Z3515,(R Z4145 u126 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1495 u89 89) u125 125),(R Z2563 u58 58),Z3864⟩,⟨Z632,(R (R Z1761 u66 66) u114 114),(R u120 Z2891 120),Z3966⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1997 71) 101),(R u60 Z3276 60),Z4080⟩,⟨Z1120,(R u37 Z2294 37),Z3635,Z1120⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1175 71),Z2370,Z3710⟩,⟨(R Z461 u26 26),Z1553,Z2657,Z3899⟩,⟨Z701,Z1843,(R u57 Z2927 57),Z3991⟩,⟨(R u91 Z948 91),Z2126,Z3351,Z4107⟩⟩,⟨⟨(R Z189 u66 66),Z1225,Z2421,Z3760⟩,⟨(R u91 Z538 91),(R u91 Z1597 91),(R u101 Z2742 101),(R Z3928 u114 114)⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),(R u57 Z3118 57),(R Z4011 u114 114)⟩,⟨Z1006,(R (R Z2222 u105 105) u123 123),Z3445,(R Z4129 u126 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R u91 Z1392 91) u92 92) u123 123),Z2483,Z3823⟩,⟨(R Z596 u92 92),(R u37 (R u1 Z1672 1) 37),Z2824,Z3950⟩,⟨Z795,(R u101 Z1934 101),Z3236,(R Z4066 u32 32)⟩,⟨(R Z1073 u69 69),(R u60 Z2240 60),Z3583,(R Z4151 u126 126)⟩⟩,⟨⟨Z386,Z1500,Z2600,Z3874⟩,⟨(R Z649 u69 69),Z1773,(R u120 Z2896 120),(R Z3971 u106 106)⟩,⟨Z864,Z2022,(R u120 Z3310 120),Z4087⟩,⟨Z1126,(R u101 Z2317 101),Z3653,Z1126⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1209,Z2385,Z3716⟩,⟨(R u90 Z478 90),(R u91 Z1580 91),(R u60 Z2667 60),Z3908⟩,⟨(R u7 Z714 7),Z1866,(R u60 (R u57 Z3001 57) 60),(R Z3997 u126 126)⟩,⟨Z956,(R Z2141 u58 58),Z3386,Z4113⟩⟩,⟨⟨Z267,(R u57 Z1253 57),Z2456,Z3776⟩,⟨(R u28 Z552 28),Z1635,Z2760,(R Z3936 u126 126)⟩,⟨Z759,(R u101 Z1899 101),Z3178,(R Z4050 u32 32)⟩,⟨(R Z1020 u92 92),(R u60 Z2226 60),Z3469,(R Z4133 u106 106)⟩⟩,⟨⟨Z334,Z1447,Z2487,Z3835⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),(R u120 Z2834 120),(R Z3954 u114 114)⟩,⟨Z799,(R u101 Z1939 101),(R (R Z3259 u123 123) u125 125),(R (R Z4070 u32 32) u106 106)⟩,⟨Z1094,Z2256,Z3589,(R Z4157 u114 114)⟩⟩,⟨⟨(R u65 Z415 65),Z1520,Z2627,Z3878⟩,⟨Z668,Z1799,(R u120 Z2908 120),Z3975⟩,⟨Z880,(R u120 Z2049 120),Z3321,(R Z4091 u114 114)⟩,⟨(R u7 Z1139 7),Z2332,Z3663,(R u7 Z1139 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
