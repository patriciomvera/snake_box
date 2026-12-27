import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (lf 1053937981860438178) (lf 1712209) (lf 2023607)) (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 1098981675319574692) (lf 66526426865689) (lf 70927023743041)) (node (node (lf 118209782210711) (lf 16913129596) (lf 118209782210711) (lf 118209782210711)) (lf 68723570745373) (lf 69825498701855) (lf 3277119)) (node (lf 35736342732817) (lf 1153027620096835744) (lf 1135037413930401964) (lf 3506557))) (node (node (node (lf 9463472261) (lf 548904) (lf 9463472261) (lf 9463472261)) (lf 8707709974640019669132) (lf 6107619411) (lf 16980598971)) (node (node (lf 1812111379) (lf 12483166266) (lf 1812111379) (lf 1812111379)) (lf 3691421737) (lf 14832853147) (lf 141304291885280)) (node (node (lf 32437673631771) (lf 139653010145376) (lf 32437673631771) (lf 32437673631771)) (lf 103915996946589) (lf 106390194929471083827036192) (lf 3244363)) (node (lf 123705863905425) (lf 14295801989) (lf 1007733) (lf 12080021511))) (node (node (node (lf 1368199) (lf 11543273516) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 121510330785989) (lf 139105067180221)) (node (node (lf 46731190509573) (lf 589891) (lf 46731190509573) (lf 46731190509573)) (lf 1531963) (lf 53332555702301) (lf 3178765)) (node (lf 51131384602653) (lf 106115691405487) (lf 2007205) (lf 3490145)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 2056439) (lf 1106032))) (node (node (node (lf 112710479126669) (lf 13087703092) (lf 112710479126669) (lf 112710479126669)) (lf 3959840787) (lf 9076770979996205891734) (lf 115457138711701987074490430)) (node (node (lf 117110136348821) (lf 647240) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026781) (lf 123709890863261) (lf 3375401)) (node (lf 4228112407) (lf 9371810785588751483038) (lf 16846250155) (lf 3252619)) (node (lf 12282355879) (lf 14027432133) (lf 16980549813) (lf 10201194520)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 59926403964965) (lf 53331750395921) (lf 2056315)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 1098981675319459988) (lf 66526426767385) (lf 70926889590849)) (node (node (lf 84628054144109948558278664) (lf 14227996756) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472891) (lf 140202833862875) (lf 3506497)) (node (lf 87046201075363972919787536) (lf 680003) (lf 69826572574767) (lf 3408255))) (node (node (node (lf 10000375941) (lf 1695784) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 14698602707) (lf 16846250171)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 3691323417) (lf 16846119067) (lf 3195139)) (node (node (lf 102815008792731) (lf 16912449656) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401632412) (lf 141302345490653) (lf 3391829)) (node (lf 2885984291) (lf 12027664488512300269574) (lf 974931) (lf 12885426183))) (node (node (node (lf 40134925950981) (lf 13892943916) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446957) (lf 8117540287063797563540) (lf 9445872513900345131228)) (node (node (lf 86321931657363) (lf 14228676692) (lf 86321931657363) (lf 86321931657363)) (lf 94905178124557991190806554) (lf 68725718556701) (lf 3260687)) (node (lf 121506572230805) (lf 106115691372703) (lf 1630375) (lf 3539307)) (node (lf 99517413499043) (lf 1925325) (lf 2056371) (lf 16912539772))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (lf 12148170899) (lf 53332287348821) (lf 9445881521099733975230)) (node (node (lf 7822230218758660702340) (lf 983112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570860085) (lf 139103053717661) (lf 3440941)) (node (lf 12819112095) (lf 4362575905) (lf 62129722712109) (lf 3424633)) (node (lf 10920688686960707141640) (lf 13758931085) (lf 2023543) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 10469965852) (lf 1335443) (lf 1335443)) (lf 97318390292645) (lf 62128917192721) (lf 8389615675)) (node (node (lf 10805715081) (lf 139650191573046) (lf 10805715081) (lf 10805715081)) (lf 105015642742935) (lf 123709622493337) (lf 70926621089889)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 103916399599773) (lf 8265145767599913156766) (lf 3227975)) (node (lf 123705863954585) (lf 1728707) (lf 1144045712696787118) (lf 10200743943))) (node (node (node (lf 13221666949) (lf 917544) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 1744981) (lf 114852675792889672658419804)) (node (node (lf 1220629) (lf 13893107776) (lf 1220629) (lf 1220629)) (lf 8120705077) (lf 68725987057755) (lf 3350935)) (node (lf 837756402579759250) (lf 69823350956087) (lf 9445746397716005126304) (lf 3359063)) (node (lf 11476967587) (lf 12101460473106039095364) (lf 811091) (lf 1105992))) (node (node (node (lf 84122371432581) (lf 11543642156) (lf 84122371432581) (lf 84122371432581)) (lf 62125695639569) (lf 9003002018649834291348) (lf 9335178535360133824700)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 9224227824150620029098) (lf 123709890977949) (lf 3522841)) (node (lf 8117288054694580748428) (lf 105015911309487) (lf 7449976939) (lf 3375473)) (node (lf 12148121765) (lf 1925315) (lf 8389599349) (lf 94568200896536))) (node (node (node (lf 9961593105864873607174) (lf 12080578612) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 66526963769431) (lf 2105473)) (node (node (lf 84023517546408279781031942) (lf 14228774996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738221977629) (lf 9298167940976811344028) (lf 3391797)) (node (lf 14966579355) (lf 141300197744801) (lf 62129722466349) (lf 3539321)) (node (lf 58827831877675) (lf 663631) (lf 8523800663) (lf 139648178307096)))) (node (node (node (node (lf 1089541) (lf 12080021544) (lf 1089541) (lf 1089541)) (lf 130303739076749) (lf 1728595) (lf 8255135803)) (node (node (lf 14027071633) (lf 12482895930) (lf 14027071633) (lf 14027071633)) (lf 1107986125593821334) (lf 6376104027) (lf 141304359002337)) (node (node (lf 972861642219094152) (lf 139652339056726) (lf 972861642219094152) (lf 972861642219094152)) (lf 139101174472885) (lf 1843297) (lf 3424585)) (node (lf 123705863938201) (lf 46734143692805) (lf 13577312605488510795824) (lf 327687))) (node (node (node (lf 188423) (lf 98967589650476) (lf 188423) (lf 188423)) (lf 12819226795) (lf 102762974708232082422267924) (lf 114852565098911132447113276)) (node (node (lf 29139004497941) (lf 12885819456) (lf 29139004497941) (lf 29139004497941)) (lf 4362412057) (lf 53332555767885) (lf 3457285)) (node (lf 981886983952621714) (lf 69823216672815) (lf 1594332548849745954) (lf 3490135)) (node (lf 1351717) (lf 647245) (lf 2023669) (lf 14362001415))) (node (node (node (lf 24740957888517) (lf 100067638165556) (lf 24740957888517) (lf 24740957888517)) (lf 1466419) (lf 103367511432038939215151126) (lf 115457138711704186634747998)) (node (node (lf 99516071190661) (lf 1597560) (lf 99516071190661) (lf 99516071190661)) (lf 9224227823600260169882) (lf 123709890928845) (lf 3178785)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 7449960491) (lf 3482023)) (node (lf 1368103) (lf 6241787981) (lf 8389566517) (lf 105563317338136))) (node (node (node (lf 1302663) (lf 105565330604086) (lf 1302663) (lf 1302663)) (lf 93091568025196665124454420) (lf 66526963769429) (lf 70927023808625)) (node (node (lf 118208171548823) (lf 1695856) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311901) (lf 1826911) (lf 3522869)) (node (lf 1318945) (lf 1153027620231151792) (lf 16980484301) (lf 3391869)) (node (lf 102816082665643) (lf 1712335) (lf 2089207) (lf 100066027552796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469572636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430763) (lf 53331750395977) (lf 16577650871)) (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 1098981675319574676) (lf 66526963769417) (lf 70927023611969)) (node (node (lf 7895918115861830975622) (lf 17046683727) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187765) (lf 69825364451415) (lf 3350935)) (node (lf 53328528777233) (lf 1597507) (lf 1957999) (lf 3539325))) (node (node (node (lf 10000343173) (lf 1597480) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 14430150867) (lf 17114816747)) (node (node (lf 10134659219) (lf 12483231802) (lf 10134659219) (lf 10134659219)) (lf 8120623157) (lf 16846151899) (lf 141304291655872)) (node (node (lf 32437539397651) (lf 983152) (lf 32437539397651) (lf 32437539397651)) (lf 139100905971885) (lf 106390194929469984315408416) (lf 3342667)) (node (lf 123708011454617) (lf 954875284410613892) (lf 958547) (lf 12080701492))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 121510330785941) (lf 139105067049149)) (node (node (lf 46732801187861) (lf 1597512) (lf 46732801187861) (lf 46732801187861)) (lf 94905178124558541550665770) (lf 68725987057693) (lf 3162383)) (node (lf 51131384569877) (lf 106115691405471) (lf 1613989) (lf 3514795)) (node (lf 24741763391493) (lf 1695949) (lf 2023635) (lf 983047))) (node (node (node (lf 112711552868493) (lf 12080185396) (lf 112711552868493) (lf 112711552868493)) (lf 12282405043) (lf 9076798002144061472918) (lf 140204578824383)) (node (node (lf 117110136283269) (lf 14227767368) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311931) (lf 139103322218653) (lf 3408169)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 1126030764565946538) (lf 3277175)) (node (lf 819750800901554310) (lf 14832771277) (lf 2007253) (lf 13892780056)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 90671650296583557193433100) (lf 62128917192777) (lf 8523849851)) (node (node (lf 5436088337) (lf 12214730806) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 123709622509781) (lf 70926889525345)) (node (node (lf 88520954929301) (lf 14228062292) (lf 88520954929301) (lf 88520954929301)) (lf 103916399665325) (lf 140202833862871) (lf 3522881)) (node (lf 88521357631641) (lf 811075) (lf 13503521126143666798638) (lf 3441023))) (node (node (node (lf 11074117765) (lf 14227767336) (lf 11074117765) (lf 11074117765)) (lf 7449468971) (lf 14430134419) (lf 16846119099)) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (lf 8120623145) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 120407194837147) (lf 17046683768) (lf 120407194837147) (lf 120407194837147)) (lf 9298010295745849426076) (lf 141302345474265) (lf 3424597)) (node (lf 6644129827) (lf 963883583311200390) (lf 974899) (lf 12886007872))) (node (node (node (lf 40134926016521) (lf 116559775957036) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672337) (lf 9003002018649834406036) (lf 9445872513900345131196)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (lf 105016045559979) (lf 68725718491165) (lf 3326223)) (node (lf 121506572181645) (lf 140200686117047) (lf 16040648871) (lf 3211631)) (node (lf 11611185315) (lf 1794255) (lf 1728691) (lf 17046757502))) (node (node (node (lf 647185) (lf 117659824472116) (lf 647185) (lf 647185)) (lf 12550856883) (lf 48934106603593) (lf 9445881521099197104318)) (node (node (lf 7822230220957683957892) (lf 16912449608) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33539064438813) (lf 139103053652125) (lf 3457325)) (node (lf 14966595743) (lf 96718788228421268288176160) (lf 68726792478765) (lf 3449251)) (node (lf 1400875) (lf 15906611405) (lf 8523817079) (lf 10201464856)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 123709085556881) (lf 8523833451)) (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 855784546461073558) (lf 123159866687700) (lf 70926621089857)) (node (node (lf 720660063086346376) (lf 14362214486) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 9371954918371161129118) (lf 3260743)) (node (lf 123708011454623) (lf 1613893) (lf 62129856716849) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 983080) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 102762974726248130400632900) (lf 114852675792889672658419772)) (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 3557105689) (lf 53332555816989) (lf 3391749)) (node (lf 981871590655615122) (lf 69823216705591) (lf 9445746397715736690848) (lf 3408215)) (node (lf 12013838499) (lf 12101460469257547055112) (lf 811059) (lf 1105999))) (node (node (node (lf 79174032212100) (lf 11543707692) (lf 79174032212100) (lf 79174032212100)) (lf 106114751783085) (lf 1761367) (lf 9445872510601273245884)) (node (node (lf 86321931657349) (lf 917571) (lf 86321931657349) (lf 86321931657349)) (lf 9224227824150620029082) (lf 139103053766869) (lf 3195163)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 7315742763) (lf 3408241)) (node (lf 11611185285) (lf 1925339) (lf 8121131093) (lf 98966247473176))) (node (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 66526426882121) (lf 70927023841401)) (node (node (lf 100615582834835) (lf 14362001487) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311925) (lf 9298167940976811278492) (lf 3424565)) (node (lf 12819095703) (lf 141300197728417) (lf 68726792233005) (lf 3187075)) (node (lf 58827831894059) (lf 647239) (lf 8523800631) (lf 10469310492)))) (node (node (node (node (lf 1409392645) (lf 12214255656) (lf 1409392645) (lf 1409392645)) (lf 130304812884109) (lf 5839167571) (lf 17114833147)) (node (node (lf 14027202705) (lf 13893058618) (lf 14027202705) (lf 14027202705)) (lf 1107989974220062870) (lf 104576584825608357357961242) (lf 141304359002305)) (node (node (lf 972865490711134344) (lf 15033303136) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557073053) (lf 106390194929471084095537232) (lf 3457353)) (node (lf 106113677893777) (lf 11953832472922519257092) (lf 13577380161132323012656) (lf 1105960))) (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (lf 12819226791) (lf 102762974726246480931749908) (lf 114852675792886373586534460)) (node (node (lf 46731190542357) (lf 12885884992) (lf 46731190542357) (lf 46731190542357)) (lf 8120705065) (lf 68725987057749) (lf 3514795)) (node (lf 1286173) (lf 69823216672799) (lf 2007277) (lf 3359067)) (node (lf 24741763391523) (lf 745549) (lf 2056437) (lf 14362402902))) (node (node (node (lf 42334217805837) (lf 102266661453876) (lf 42334217805837) (lf 42334217805837)) (lf 3959857203) (lf 103367511432038939215052822) (lf 115457138711704186634747966)) (node (node (lf 117108257235077) (lf 16912449603) (lf 117108257235077) (lf 117108257235077)) (lf 1548349) (lf 139103322218709) (lf 3277089)) (node (lf 4228128799) (lf 140200551833775) (lf 109412288176133265261609002) (lf 3506545)) (node (lf 25841275035683) (lf 6241755205) (lf 7852433461) (lf 10201096216))) (node (node (node (lf 1433735) (lf 12214362166) (lf 1433735) (lf 1433735)) (lf 103915996995749) (lf 53332287332377) (lf 70927023808609)) (node (node (lf 118209782161559) (lf 983119) (lf 118209782161559) (lf 118209782161559)) (lf 33538661785629) (lf 53332690034775) (lf 3359035)) (node (lf 18144022470681) (lf 1153027620231151776) (lf 16980484269) (lf 3416479)) (node (lf 102815948431523) (lf 1695943) (lf 17114783959) (lf 102265050841116))))) (node (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 1053944579064422562) (lf 62127843418185) (lf 8658034805)) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 1098977826827436180) (lf 53332287234073) (lf 70926889590897)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557187757) (lf 69825364418591) (lf 3375425)) (node (lf 53330676293661) (lf 565315) (lf 69826572574827) (lf 3359103))) (node (node (node (lf 11074084997) (lf 589864) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14698586323) (lf 17114816731)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 4362526761) (lf 14967070875) (lf 141304157438144)) (node (node (lf 50031738724379) (lf 16912449648) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971869) (lf 123710025212121) (lf 3457357)) (node (lf 123708011454609) (lf 1630279) (lf 958515) (lf 12214919222))) (node (node (node (lf 1122313) (lf 11543314476) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 46732801122309) (lf 1597519) (lf 46732801122309) (lf 46732801122309)) (lf 94905178124558541550665754) (lf 68725718556749) (lf 3211535)) (node (lf 85837127663781805736280084) (lf 140200686117051) (lf 134156257886372) (lf 3342691)) (node (lf 29139809902597) (lf 1679555) (lf 2023603) (lf 1106040))) (node (node (node (lf 95118293049477) (lf 12080242740) (lf 95118293049477) (lf 95118293049477)) (lf 12550840499) (lf 9076798001593970114710) (lf 9445881521099734106334)) (node (node (lf 6641530511650192507012) (lf 14362001480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33539064504365) (lf 139103053717709) (lf 3506473)) (node (lf 10805829787) (lf 1581121) (lf 1941613) (lf 3375481)) (node (lf 3288670245) (lf 15906513101) (lf 2007221) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 53331750363153) (lf 8389615723)) (node (node (lf 5436219409) (lf 12214796342) (lf 5436219409) (lf 5436219409)) (lf 4228309015) (lf 119311441764505) (lf 70926889525313)) (node (node (lf 84122774184073) (lf 138552693194836) (lf 84122774184073) (lf 84122774184073)) (lf 103916399665309) (lf 140202833862815) (lf 3547567)) (node (lf 106113677910173) (lf 1614019) (lf 17114718443) (lf 3506559))) (node (node (node (lf 13221601413) (lf 14362001448) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 14698569875) (lf 9372081034554964132026)) (node (node (lf 14161240211) (lf 12885491776) (lf 14161240211) (lf 14161240211)) (lf 8120623129) (lf 1810525) (lf 3252619)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 9445746397716005191888) (lf 3473749)) (node (lf 87650737709102135901454371) (lf 44535120453701) (lf 1007699) (lf 1105987))) (node (node (node (lf 40134926082057) (lf 117659287601196) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 9002984002601856041108) (lf 9445872513900345000124)) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (lf 105015911211163) (lf 123709890978005) (lf 3178773)) (node (lf 121508719730837) (lf 140200686117039) (lf 135255903748262) (lf 3285391)) (node (lf 12148056227) (lf 1925327) (lf 1126035163149123762) (lf 85772107743256))) (node (node (node (lf 647199) (lf 123157382692916) (lf 647199) (lf 647199)) (lf 12282388643) (lf 66526426882133) (lf 9445881518900173848766)) (node (node (lf 1237015) (lf 17046683720) (lf 1237015) (lf 1237015)) (lf 68723570860077) (lf 9298167940976811344076) (lf 3522861)) (node (lf 10671579287) (lf 141300197744829) (lf 68727060930637) (lf 3473785)) (node (lf 32438747504683) (lf 15906480269) (lf 8121147479) (lf 10201530392)))) (node (node (node (node (lf 1597603) (lf 139648446742556) (lf 1597603) (lf 1597603)) (lf 95119232770189) (lf 123159329751244) (lf 8523833435)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (lf 1107989974220161190) (lf 123159866671256) (lf 70926620958785)) (node (node (lf 7969714099905612644488) (lf 14362280022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557138605) (lf 9371954918370892693662) (lf 3342663)) (node (lf 88521223381137) (lf 46734412161093) (lf 13577380161132323242064) (lf 10469212167))) (node (node (node (lf 7231862348606289805445) (lf 16912449576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 102762089264516544363790356) (lf 114852675792889672658288700)) (node (node (lf 46731190509587) (lf 117660629778496) (lf 46731190509587) (lf 46731190509587)) (lf 8120606761) (lf 68725718605909) (lf 3416479)) (node (lf 981886983952629915) (lf 69823216705583) (lf 9445746396616225063072) (lf 3424599)) (node (lf 11476983971) (lf 12101460473106039095304) (lf 679987) (lf 1695879))) (node (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 65427317907527) (lf 2089087)) (node (node (lf 99516339658901) (lf 1597552) (lf 99516339658901) (lf 99516339658901)) (lf 9224227824150619963546) (lf 121510733455517) (lf 3326235)) (node (lf 8117414157133615939724) (lf 140200551866551) (lf 7449960547) (lf 3441009)) (node (lf 12148056197) (lf 1053962173398220994) (lf 8121131061) (lf 100065759117336))) (node (node (node (lf 1433745) (lf 139650057355316) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 66526426882073) (lf 70927023841393)) (node (node (lf 118207768879251) (lf 14362992726) (lf 118207768879251) (lf 118207768879251)) (lf 35738221912093) (lf 9298154428528259072156) (lf 3473717)) (node (lf 14966841503) (lf 141300197630113) (lf 16980484331) (lf 3219847)) (node (lf 58827831861283) (lf 778319) (lf 7986667575) (lf 94568469331996)))) (node (node (node (node (lf 4630683653) (lf 12482723880) (lf 4630683653) (lf 4630683653)) (lf 6936768500368374268044) (lf 6107603027) (lf 16980599019)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653868811560468630) (lf 14967087323) (lf 141304358772929)) (node (node (lf 972865490711117960) (lf 15033368672) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472877) (lf 106390194929471084095537184) (lf 3490121)) (node (lf 123708011454621) (lf 14295867589) (lf 13577380161132188794928) (lf 11543085063))) (node (node (node (lf 1122439) (lf 102266124582956) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 102762974726248130400518164) (lf 141304224768221)) (node (node (lf 46730922074117) (lf 138551351017536) (lf 46730922074117) (lf 46730922074117)) (lf 8120705049) (lf 53332555767837) (lf 3547567)) (node (lf 15944730714125) (lf 96111964126363120197550110) (lf 1941701) (lf 3375457)) (node (lf 29139809902627) (lf 745551) (lf 2007251) (lf 15033171975))) (node (node (node (lf 9887797112474236461060) (lf 105565196386356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959873587) (lf 8191327264458147414166) (lf 115457138711704186634616894)) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (lf 35738222026805) (lf 123709890928797) (lf 3457315)) (node (lf 6375612447) (lf 140200551833759) (lf 16846282987) (lf 3539313)) (node (lf 100617059360931) (lf 7315628109) (lf 2072821) (lf 13087473688))) (node (node (node (lf 1433759) (lf 13087719478) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 66526426865737) (lf 70927023808577)) (node (node (lf 100615985488019) (lf 1695864) (lf 100615985488019) (lf 100615985488019)) (lf 68723570810925) (lf 69825498701915) (lf 3473723)) (node (lf 53328528793629) (lf 9445602264933595480224) (lf 15906480301) (lf 3441021)) (node (lf 129204227498147) (lf 1827023) (lf 17114783927) (lf 105563585773596))))) (node (node (node (node (node (lf 1204357) (lf 13892812828) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 62128917192781) (lf 13872528070710259515480)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 9002857884217955877012) (lf 66526963769369) (lf 70926889590881)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 123710025195735) (lf 3408193)) (node (lf 87045020344130017658339344) (lf 581699) (lf 62129856929839) (lf 3383707))) (node (node (node (lf 13221568645) (lf 647208) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 14295916691) (lf 17114816699)) (node (node (lf 14161191059) (lf 139650460008506) (lf 14161191059) (lf 14161191059)) (lf 8120705079) (lf 14698569883) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 17046683760) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7084401006900703232156) (lf 123710025212113) (lf 3375445)) (node (lf 1335331) (lf 12027628456416746422278) (lf 1007735) (lf 12483354682))) (node (node (node (lf 40133315338245) (lf 11543371820) (lf 40133315338245) (lf 40133315338245)) (lf 62125695672361) (lf 9003002018649834406084) (lf 141304224653501)) (node (node (lf 83418980732527781374738436) (lf 1695939) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 94905178115550791936065562) (lf 51132995575837) (lf 3244303)) (node (lf 85837127663781805736230924) (lf 106115691372719) (lf 1958055) (lf 3359083)) (node (lf 29140078338053) (lf 1794253) (lf 2056403) (lf 16912449543))) (node (node (node (lf 112710479093893) (lf 13893009460) (lf 112710479093893) (lf 112710479093893)) (lf 12148170915) (lf 1777753) (lf 9445881521099734106302)) (node (node (lf 7822122132367603810436) (lf 917576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33539064504349) (lf 121510330736797) (lf 3522857)) (node (lf 10805829783) (lf 4362592317) (lf 68727060930667) (lf 3408249)) (node (lf 2751766537) (lf 14832738501) (lf 16443416757) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 10469900316) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 62127843385361) (lf 8389615707)) (node (node (lf 9731940489) (lf 138550679928886) (lf 9731940489) (lf 9731940489)) (lf 100617327796375) (lf 123709622509721) (lf 70926889394241)) (node (node (lf 119307280507029) (lf 139652204838996) (lf 119307280507029) (lf 119307280507029)) (lf 139100906021045) (lf 140202699579551) (lf 3195205)) (node (lf 106113677910169) (lf 1630403) (lf 17114718383) (lf 3539327))) (node (node (node (lf 11074183301) (lf 15033172008) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 12885549120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362510377) (lf 53332555817045) (lf 3326211)) (node (lf 120409073885339) (lf 69823350956091) (lf 9445746397716005191840) (lf 3490133)) (node (lf 11208532131) (lf 40136939708425) (lf 1007667) (lf 1597575))) (node (node (node (lf 79791760605864921497911300) (lf 123156845821996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446953) (lf 9003002017000365523092) (lf 9445872513899808129212)) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (lf 7010609527555859234970) (lf 139103322218715) (lf 3227927)) (node (lf 6936696433977169445004) (lf 140200686117023) (lf 1925227) (lf 3342703)) (node (lf 99517413499013) (lf 1794243) (lf 2007157) (lf 10200875032))) (node (node (node (lf 647215) (lf 12080513076) (lf 647215) (lf 647215)) (lf 12282388627) (lf 53332287348809) (lf 9408965512754617893054)) (node (node (lf 47832447049751) (lf 14227767375) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3375413)) (node (lf 12819095707) (lf 141300197744817) (lf 68727060930605) (lf 3506553)) (node (lf 32438613270563) (lf 8707854109071898083468) (lf 8121147447) (lf 138548666662936)))) (node (node (node (node (lf 873787397950718084) (lf 11543085096) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304812884139) (lf 114912791199888) (lf 8523833403)) (node (node (lf 11879587985) (lf 12482838586) (lf 11879587985) (lf 11879587985)) (lf 1107989974220161174) (lf 1794139) (lf 70926084087873)) (node (node (lf 972865490711134356) (lf 138552827412566) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557138589) (lf 9371950412022486253726) (lf 3375433)) (node (lf 106113677893785) (lf 42336097181701) (lf 13577380161132323242032) (lf 10470088732))) (node (node (node (lf 73735) (lf 17046683688) (lf 73735) (lf 73735)) (lf 11745452199) (lf 102762974726248130400632852) (lf 114852675792889672121417788)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 8120606745) (lf 51133398294557) (lf 3449251)) (node (lf 981886983818403986) (lf 69823216705567) (lf 7181459491) (lf 3473751)) (node (lf 801734203301724323) (lf 12101460473106039078920) (lf 111830139851395718072385586) (lf 14228185172))) (node (node (node (lf 24740957921293) (lf 139649520484396) (lf 24740957921293) (lf 24740957921293)) (lf 97318457409680) (lf 103367511432038939215151174) (lf 69826438225983)) (node (node (lf 117108525703317) (lf 983107) (lf 117108525703317) (lf 117108525703317)) (lf 9224218816401005428890) (lf 139103053766813) (lf 3522845)) (node (lf 8117414155484147122316) (lf 140200551866543) (lf 8255299691) (lf 3457393)) (node (lf 810742502000967812) (lf 1679437) (lf 8389566549) (lf 102264782405656))) (node (node (node (lf 1695889) (lf 102266795671606) (lf 1695889) (lf 1695889)) (lf 3557072917) (lf 53332287332425) (lf 70927023841377)) (node (node (lf 100615985504407) (lf 917583) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311917) (lf 9298167940976408625308) (lf 3506485)) (node (lf 8191210140627843104918) (lf 869299194305052832) (lf 15906726061) (lf 3375485)) (node (lf 96218878664867) (lf 909391) (lf 13798732086666477617206) (lf 98966515908636)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12885426216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707709976289488486540) (lf 5704933395) (lf 16980599003)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 4362526773) (lf 14832853203) (lf 141304224555201)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 139101174472861) (lf 106390194929471084095471648) (lf 3195211)) (node (lf 106113677861009) (lf 13758931077) (lf 974965) (lf 11543830572))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 121510599237843) (lf 141304224768189)) (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (lf 8120508441) (lf 68725987057741) (lf 3178761)) (node (lf 33537319477269) (lf 106115691405495) (lf 1941669) (lf 3408225)) (node (lf 29140078338083) (lf 876623) (lf 2007219) (lf 15033491552))) (node (node (node (lf 95118293082253) (lf 12080144436) (lf 95118293082253) (lf 95118293082253)) (lf 3959840803) (lf 9076798002144061571222) (lf 115457138711704186097745982)) (node (node (lf 99516339626117) (lf 17047249022) (lf 99516339626117) (lf 99516339626117)) (lf 35738222026797) (lf 139103322218701) (lf 3522851)) (node (lf 6375596059) (lf 7084410014100092207262) (lf 16040943787) (lf 3359091)) (node (lf 12282290339) (lf 100344827939109294114897932) (lf 16980549845) (lf 10201137176))) (node (node (node (lf 1695903) (lf 12214403126) (lf 1695903) (lf 1695903)) (lf 846776247694688404) (lf 48933972287513) (lf 70927023743073)) (node (node (lf 118209782145171) (lf 16912449615) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810909) (lf 69825498701911) (lf 3522875)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 139104127393965) (lf 3473789)) (node (lf 837765199746654370) (lf 1958095) (lf 2023639) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e943d582a70f89 0xa7c1538870925f 0x241423889069263 0x10d42d1843c9267) (w 0xf461e88016886b 0x10f6311862507a9 0x1d9c378c77b0de1 0x1de43bd8766926b)) (q (w 0x24e63088632926f 0x13d249dc6b70de5 0xc64325493d87a6 0x1aac3b08720927f) (w 0xd7a4a0c0030782 0x1ca21afc07300ea 0x1af438549438ef6 0xc35686aa8e17))) (q (q (w 0x1aa43ba86c48d57 0x484356c00300e2 0x51c0a280590246 0x25163bd8778828f) (w 0x6c410249478e0e 0x1cba4a4c223043e 0x24ec3be494b8d76 0x253e261851c929b)) (q (w 0x1ac603886b10d95 0x1dcc35f46cb8e2a 0x13e038804f0d86 0x18d22dbc75f0b6d) (w 0x109c22546bf8992 0x1e1c3bb4715819a 0x1be635e86f88ebf 0xf5223ac47511c9)))) (q (q (q (w 0x1c124a8c4e109a2 0x1dac39a47058f0e 0x254e13780168e6b 0x25560e681d5002d) (w 0x1da24abc5ff0b99 0x1e1c3c249598ed6 0x257608f82c492b7 0x257e47482bb1049)) (q (w 0x1e124b0c0f3052d 0x34414147058e0a 0x256c3a8478584d2 0x25964a2875292c7) (w 0x1cfa4b3c42308c1 0x25ae3bc89698ef6 0x1d0c3a0496d8a3a 0x192a384c7090e83))) (q (q (w 0x5cc081496f8c36 0x13ca081c2950532 0x1dd438f497187a6 0x25ce03883c10d8a) (w 0x1cf24bac3330cb9 0x25e632c897792b6 0x5a382c70506d5 0x2ba3d3c8950f4e)) (q (w 0x232400b497b884e 0x17742bd864a9193 0x25fe2de80ae92fb 0x1ba24b4c9690e51) (w 0x32c14146e98ed6 0x3444bd498184d2 0x1ba637486f29307 0x117a369c7750da5))))) (q (q (q (q (w 0x32c4aa45fb8bf6 0x10e24aac2810506 0xa024c2c46d0836 0x1d64375498784ce) (w 0x1b5a4c4c77f0dd7 0xd1c14946d78d7a 0x26360b480829317 0xa6a4c7c7430f01)) (q (w 0x262c1a389918b8a 0xd0e1a180829317 0xe041bb834b0d41 0xd2c2fe86669327) (w 0x83c4c48632932b 0x265e2a5866e9313 0x266621d85ad0c69 0x181a4cdc6110c69))) (q (q (w 0x1c4a35ac6b50ece 0x186c32447138e9a 0x267e1918280933b 0xd7414b49a18bc2) (w 0x7244cf49a38bfa 0x724143499f8bc2 0x176c48549a58646 0xcfc14b49a790e2)) (q (w 0x1a2c25d85229353 0xd341a780829357 0x26be1aa8296935b 0xd0a4d8c4ff0cb9) (w 0x7ec16b43438682 0x254e13689529367 0x20a4dac6f904f1 0xa5a1abc35706b2)))) (q (q (q (w 0xb7c45243598bfa 0xd461a882d0936f 0x25ba4dcc71f0781 0x7e41a8496f8d36) (w 0x4a41a982d286a3 0x194a1a8c3510106 0x2662327c64f0b76 0x1adc35d877d0e5e)) (q (w 0x1caa35bc6f30dee 0x1bce3be86bb8ed6 0x16bc2da86350876 0x1ade2ec86b704f2) (w 0x1ada4a3c94706d5 0x16bc32e46b78976 0x185c16149998b56 0x19842d3865e9377))) (q (q (w 0xecc04383b08cbf 0x198620d8458810f 0x26f60b884a50a25 0xba413c894d0c65) (w 0x182c31949bf84b6 0x25c11a80829383 0x270e06d844c812f 0x1bea4e2c425088d)) (q (w 0x3dc041475f8ebe 0x272618c864c938f 0x1b324e5c425089d 0xc06386a70ee6) (w 0x1b243a68700818f 0xc0c13282808d4f 0x4ca380c5e50d9b 0x1cc24e6c0a50942)))))) (q (q (q (q (q (w 0x134c4e547318f0e 0x273e0b681329397 0x274616882cf0c56 0x173416c8425139d) (w 0x9fc2df8288939f 0xa2607d829884ff 0x4e24e9c40b0769 0x6d410249d582da)) (q (w 0xe742a249d7846e 0x276e15a883693b3 0x276a4eec48311d9 0xfa42a249df8c36) (w 0xcb4120837693c3 0x5524f1c2c5041e 0x277c43a49e580c2 0x65c0ac49df8c36))) (q (q (w 0x27a607d829693cf 0x11824eac0a913a9 0x79c13c49eb81f6 0x186c4ef892a93db) (w 0x1c8639083c093bf 0x148a4f7c5ef1121 0x16ec4aa49f18816 0xafc3f849558b92)) (q (w 0x20dc3e588df12aa 0x255630d892b13be 0x22fc4f9c2bb106d 0x24ac4aa831913eb) (w 0xa1a4aac61b13be 0xafc49549df83a2 0xa0a4fbc7f1106e 0x194a4fcc2990146)))) (q (q (q (w 0x80a329c3e507c6 0x38414142318462 0x27f61ce844e93f7 0xc644ffc0dd0505) (w 0x1b1636280709403 0xa0235ec6bd0da1 0x12144f846d1862a 0x28160bf85229407)) (q (w 0x281e12a82530105 0x18cc504c9650b39 0x283637984369417 0x1512507c5d70c72) (w 0x10da508c3930aca 0x12ec21b4a138b5a 0x16f42284a158bae 0xc5c13f44498892))) (q (q (w 0x285e2e5844c88a3 0x266a50cc5e7050a 0x1bcc31a4a1b85d2 0x10ac05746f3942a) (w 0xa5c11d898c942b 0x10341da498d8532 0x28762e58296876b 0xa5a50fc4d30955)) (q (w 0xc2c1434a2192a6 0x1c8c1e04a2384ca 0x287650e845e8e47 0x1844512c4c30c69) (w 0x118c2148512944f 0x1dac3aa4a2988c2 0x6540ac4a2b8ed2 0x1a1c3034a2d80be))))) (q (q (q (q (w 0x19dc32e4a2f8bda 0x13ec22b4a318c16 0xba413c44218842 0xad441744fb84b6) (w 0x13dc1e384f09467 0x13de205859c89e3 0xfac2c083d309d9 0xa542a3866e946b)) (q (w 0x16fc2dc881b0696 0x124c08e4a378a8a 0xe8c14d802701f6 0xd2c2fe866f0a8e) (w 0xe4c35b80b11036 0xf3c312849d146e 0x28d415a868709da 0x10c42788197040e))) (q (q (w 0x1ade17e82a30c5e 0xa5c07d80f70a21 0x16ec51b881b0696 0xf9c2a285bf0b72) (w 0xad435b83c3078e 0x18bc2188207146a 0x9408946b78546 0xa6c020895301a6)) (q (w 0x286c49b8a2e946b 0x28d407d881d105a 0x28d634385d904d6 0x15bc51789370c75) (w 0xa5c07d8831105a 0xf3c2764a378d0e 0x28d451b4a39878a 0xad427882fd0bb2)))) (q (q (q (w 0x10c451c84ad08f2 0xd2c2fe86b70c5e 0x18bc21884f1032e 0xa8c15a881b1466) (w 0x9dc2d484368d6f 0x1de43bd87670c0e 0x9de3be876b0e56 0x1cae397898f0c75)) (q (w 0x18ec397c56f1061 0x1adc17e85d904ee 0x28cc23c82b50d0e 0xad415b87cf095a) (w 0x1ade08f814e84ef 0x9dc4c7c2b5103d 0x24f61e4893c84ef 0x189c21e84e10655))) (q (q (w 0x19b42e0866a887b 0xfc01e811a8cd7 0x14cc1fe850d0106 0xd6c1ae80828cdb) (w 0xadc15a87ce86bb 0xb640048200946b 0x24f44e680eb04d6 0x46c0a680a30656)) (q (w 0x8d43368093023a 0x199c29385250a1a 0xdec1bf85fd0cd2 0x5361a5869d0346) (w 0x9d421e82b51045 0x19aa21ec2070c5e 0x53421e83ff07fa 0x1a740d1834b06f6))))))) (q (q (q (q (q (q (w 0x81c218862f04ea 0x53613b8a35131e 0x9de15182b51035 0xd1c041414d829a) (w 0x3b422c443d8692 0x17b423686068a4f 0x276a4e6c7670cdb 0x1d9c3038a378bd6)) (q (w 0x15bc31d87790ef6 0x28ee17e85d90d0a 0x11f451ec2b51049 0x5342568a3b147f) (w 0x290623e86069477 0x1dec3b388e70bd6 0x182c33986350ef2 0x12b42ec8a3b124e))) (q (q (w 0x13c20a6c14d05fa 0x44a51dc1970346 0x1ad43bc4a4381e6 0x291607686608d6b) (w 0x207404786b70589 0xcb419f843d06da 0x106c21b46b79052 0x292609d84f4948f)) (q (w 0x225644a89510ff5 0x254615182b70fa9 0x221a525c60b0cb9 0x13b2443c5ed0bde) (w 0x2442276c3c30796 0x1fa2526c47908da 0x27ba527c4790902 0x172416749ef8bd6)))) (q (q (q (w 0x1d3436442cf85aa 0x1a9e353807085ab 0x13d61e183cb09e9 0xbfc364c60b0c69) (w 0x176450d8895114e 0x170c231474d895a 0x1634333445d88ba 0x1b0c3b986d888c7)) (q (w 0x115a44ac071030e 0x25ca528c51b075a 0xb4a529c5050a06 0xba43fd4a558266) (w 0x1a841c04a5785fe 0x13b41a5843d0336 0x296631784310636 0x1f3a52dc2b51061))) (q (q (w 0x9dc52c83771476 0x263c18d862f0862 0x264a52cc2b5056e 0xadc52c87931476) (w 0xc6c13b84310c5e 0x152c2324a59931e 0x53c0b884930cde 0x254c03280d3022e)) (q (w 0xa6c14b85c90b96 0xdea14dc5fd01ee 0x28ec14d854b8d42 0x1e6c3e78083087a) (w 0x94c12a82b7056a 0x13b44c7831b14b2 0x9dc218862f1472 0x13b649b86308537))))) (q (q (q (q (w 0x45a473c47d11cd 0x1e4c21e4a3993aa 0xcfc40e4a598fc6 0x15940dc89be94bb) (w 0x53c10f821d0162 0x1ada10fc6110bb2 0x52c52c811d007a 0x47c0f5821f00be)) (q (w 0x1e1c37d82c50586 0x18441748a1b0eee 0x19c42958a5d04b6 0xcb415b82b50702) (w 0xc6c0ce84ad0bb2 0x52e18d819d06ee 0x20a210fc2b50f35 0x87c21e86b7856a))) (q (q (w 0x5dc0a4811694b3 0x14a410f808301ee 0x28d40ce837b0a56 0x94c12a8a590d6e) (w 0xa6c4c7831b0296 0x283431a414984ee 0x1a1433989268297 0xf407581128537)) (q (w 0x3ae006803f000a 0x1dec41287671481 0x17ac31a8779056a 0x295c4ed860b0ce6) (w 0x12b42ec834b067e 0x17ac2ec86068d6f 0x3ec50e4a0d93b6 0x11b415a882d0c06)))) (q (q (q (w 0x1de43bd8767141a 0x1a7429585290e9a 0xddc1bf83050ce2 0x24f42788a3b0d6e) (w 0x28d4317843109ea 0x283630082968d6f 0x19a250ec0f704d6 0x14344d18a5d8b92)) (q (w 0x180c5104a5f8bfa 0x46c08b882d0046 0x208c303846708da 0x17ac3bd8767056a) (w 0x17643a689db0ef2 0x18bc27a893d09e2 0xa6c13a843101d6 0x20c50e80f714be))) (q (q (w 0x95452c84f501d6 0x13c435b82531476 0x1d3613a84310c5e 0x5dc25080a5026d) (w 0x1d342958529022e 0x296404180f7143a 0x13c413a8a3b01d6 0x94c317843109ea)) (q (w 0xa5a075c6b704aa 0x1f9a080c6030202 0x28d2250c46d0902 0x9dc0a4898f01d6) (w 0x52615a881681d7 0x522278c68510a1 0x872075c14d01d6 0x5361888155059a)))))) (q (q (q (q (q (w 0x1d2a166c95b0ec9 0xf042c5871f0eea 0x7f60fe81b68783 0x1d1227ac62905a1) (w 0xc29c86af0e06 0x14c424785168a53 0x1e1c2db45398a6a 0x1abe4cb829c8b6f)) (q (w 0x554017812d01d1 0x53602f814d02b2 0x18e235bc0ff052d 0x1e1c37d471f8efa) (w 0xb1438686fe8df7 0x1d1627c866e8dff 0x16742c2825112e5 0x14ec2e6474d8b2a))) (q (q (w 0x129c4a489530c02 0x4e41e983cf0952 0x28b40aa80c901a6 0xd1c1a4843d00be) (w 0xddc19f82768a77 0x9da49ec31b0ef3 0xc6c1bb893d0a76 0x263c07582b51052)) (q (w 0xc6c0a683428a77 0x816102821c829b 0x812001c6a90005 0x4e4004802f07a6) (w 0x5540ac80a501d2 0xd1c1a4843d00be 0x1a9c19e42058636 0x17f4313866e843b)))) (q (q (q (w 0x1f8c0a68204867b 0x14ec15b895106ee 0x3ac21882750636 0xb54038414d931e) (w 0x263c1828778840b 0x14ee15a87f285ab 0x1ca4353ca130c69 0x1d9c3b5877b0efa)) (q (w 0x16a40a546a98ed2 0x30c35486070b4e 0x295c2ec853b0992 0x5360a682d5147e) (w 0xeaa16ac3fd1379 0xff428a43ab871e 0x14461fe85108a2b 0x164228bc3fd0a2d))) (q (q (w 0xe44217453b87fe 0x144e1fe8512885f 0x78a2c8ca4d1265 0xfc08241e38082) (w 0x10561fc8414820b 0x14a1fcc3f9082d 0xe341d1403d807a 0xe8e2f3878480a7)) (q (w 0x272a20bc267133d 0xffc04b46a98bbe 0xcf61aa833c812f 0xe9a078c03901e1) (w 0xec1d443a78076 0xffe1fb858a8753 0x26921cdc3850735 0x174c4c2458b84ce))))) (q (q (q (q (w 0x1da62ec8a1a8e53 0x13ea3bcc425143d 0x11c451744fb8bb2 0x13e01b804e8f0b) (w 0xf02499c5d9137d 0x9ac1a843c187ee 0x24f62378a5086a3 0x7a0a3c2eb028d)) (q (w 0x1ae400f46b38d66 0x1ae63638070803f 0x6b2038c6c300e1 0x1b7c0d646c38dba) (w 0xf7e39283de835b 0x156a24dc73b0935 0x1d1c2ad46c78e92 0x17de3b185f68ab7))) (q (q (w 0x156a24dc7870935 0x1d6438d455b8f0e 0x1b7e3ac87568dbb 0x1b0a00fc759003d) (w 0x1d641ef46c38eb2 0x1c6e3a1871c87bf 0x1aca38ec7430e71 0x1dac38c46b38ef6)) (q (w 0x1bb638686ec8e33 0x6b2373c70d0dcd 0x1dcc03841ad8e1a 0x1c363ba870e80e3) (w 0x26e2001c7750005 0x1d84388470f8eea 0x1b3e3b086ce8e23 0x5a36ac7030da9)))) (q (q (q (w 0xf1400b438d871a 0xe461c88016878b 0x5a1c1c383002d 0xf3c00b438f871e) (w 0x1c0e4628016879f 0x5a392c8c7002d 0x210c00b47399186 0x1d0e41180168e77)) (q (w 0x5a3a3c8df002d 0x233400b47499002 0x1d6643080168eaf 0x5a3b0c8ab002d) (w 0x236400b476390fa 0x1dce3ee80168ed7 0x5a3bac8dd002d 0x235400b477b91a2))) (q (q (w 0x4e00983d4802f 0xf52005c00b07a9 0x1ebc1ea4015802a 0xe9e1c383a687ab) (w 0xe9a1d4c3870751 0xfcc1d443a787e6 0x1c963da87248753 0xe0a1d5c3fb0755)) (q (w 0x10c1c743838f5a 0x1c0e3d98702871f 0x162a1eac7b507a9 0x187c3bc458b8bc2) (w 0x1ce63d887388ef3 0x1d0a39dc79f0e75 0x1f2c3a347438f36 0x1d263cb87488e8f)))))))) (q (q (q (q (q (q (q (w 0x23223abc7bb0ead 0x1e8c3ac47878f6e 0x1d863d587608eb3 0x1daa3b1c7a50ec5) (w 0x1e4c3b9476b8f8a 0x1dd63e487748ee7 0x5a3bdc7bf0ef5 0x17443c240178f82)) (q (w 0x1e4e30889328f0b 0x113a1a8c31106a1 0x4c3c34797871a 0x16fc2e5844e8f3f) (w 0x16ec2e3844c8f57 0x1ebe13882d68f5b 0xd0c0418129059d 0x1ece2f185448f63))) (q (q (w 0xc1412982550f61 0x17ac0ef87468f63 0x9cc13883ce8f6b 0x1eee2f185cc8f6f) (w 0x1efe23984890fcd 0x11d63df84750fbd 0x13d60fd84f50029 0xc141bb8a1d140d)) (q (w 0x16342b14305867e 0x16ec2e3844a8f7f 0x1f2603982568f83 0x1f2e17082f51079) (w 0x1f2c3fa82df0ff5 0xfcc36583a885bf 0x1f2e123859c8d97 0x1ab23eec3990869)))) (q (q (q (w 0x4c3b546ad83da 0x70c3594801802a 0x30402c83990092 0x1e7e00a879e8d67) (w 0x208e00a80130e91 0x210e00a80130f4d 0x218600a80130ee5 0xa0a43ec40712e5)) (q (w 0xa02455c269019e 0x1daa461c2670392 0x1d82462c0df019e 0x231e00a80130016) (w 0x54009800b0eb1 0x23364b1859c9193 0x83a468c41f086d 0x25ca122c24500ae))) (q (q (w 0x117a46ac4fd0a02 0x236627c8495892a 0x15e4400c00b1001 0x237e2ee864c91bb) (w 0x210a499c2a90fd9 0x1c441d348438016 0x17c44d843a78d72 0x26162c2870e92a7)) (q (w 0x100e206840311a9 0x10da4cbc61712a5 0x11ec05d899f897a 0x1d6e3a0875a934b) (w 0x5400580130ec5 0x219c46449b19106 0x185c19789529193 0x15e42ba88c89373))))) (q (q (q (q (w 0x208e0058822937b 0x281a463c8b1118d 0x26fe1c0837b0692 0x11624e5c123058d) (w 0x2c3cf49db89f2 0x18742ba86508f3f 0x287615c87ec9437 0x245250fc9630b2d)) (q (w 0x7441404a218be2 0x98c18c85e1145b 0x28ee0e688c4945f 0x28ec07380a70b99) (w 0xa0c300802f04c6 0x28ee2f082630502 0xa6421e89d513c9 0x23f446281af052a))) (q (q (w 0x1b924f2c2630f8a 0x102c0f485230e82 0xa640ec88e9009a 0x39c0bf84bd0146) (w 0x187c40089e51022 0x91c51d85c10c3a 0xbc23d8a2f10a6 0xa0448e89230372)) (q (w 0x22ec18c869f0506 0x23f43f6890b143a 0x11ee44682630bc2 0x1b9618c82b91175) (w 0x193a4f2c5e10c9a 0x23f430f88010af2 0x1fb423d89e50c3a 0x197223dc7ed0dca)))) (q (q (q (w 0x12bc21b46e5866e 0xacc3f649e5883a 0x21c2517c871143b 0x11ec5174a3b8566) (w 0x26fa23dc9291266 0x4c3a149bf863a 0x1972517c00b002a 0xc943f94a3f865e)) (q (w 0x293605880bb0506 0x28ba528c1cf04fd 0x11ec4194a2f9052 0xcd42c4865a88f7) (w 0x101c4c24a578c2e 0x1b924c2c59d0b2e 0x196252cc6170a02 0x197252fc3f707ea))) (q (q (w 0x1b920adc15b02ba 0x126a0aec61702c6 0x58e20e84af09fa 0x1954351c5190d45) (w 0x107424c84368dcb 0x29862ee86508933 0xe1421c4a638af6 0x126424d4a658712)) (q (w 0x126620e8125096e 0x10e20a0c141086d 0x22ba1edc43707b6 0x173224dc9030d36) (w 0xfdc2cd4a678722 0x98c1414a6987e2 0xc6419287fc94d7 0x29be15f847a94db)))))) (q (q (q (q (q (w 0x1aac36285870e41 0x37c3b945878006 0xaec3ec4a71819e 0x29d63f8869b14e7) (w 0x29c253bc47d0fbd 0x98c5358281039a 0x1b1253cc3330faa 0x26162ce89850822)) (q (w 0x15141c980870fbd 0x235438883a9039a 0x1f6c00a83d70e42 0x1fa43f187e10f22) (w 0x194430f861d0d3e 0x21e2f083190aca 0x29c40a989d50929 0x19442e3861f010e))) (q (q (w 0xc642f0869f0aca 0x21e3f385ff09f2 0x1b6425c81870a45 0x9442c9807111aa) (w 0x265c2c28087130a 0x1f3453c865d0cb6 0x185c3f087910fb6 0x1b7c3b787410e36)) (q (w 0x256c52c8a570eda 0x174c3f586070eca 0x1a7c3f485eb149e 0x21e3ec83190bc2) (w 0x15120c3c1830a45 0x187c43042518af6 0x197224ac7e30c3a 0x180c14b832d11b2)))) (q (q (q (w 0x29c051841b0fce 0x4ec25e80e7086e 0x2c401789e5010e 0xc641318a6b0502) (w 0xaac3e987d50bc2 0x1d9c4ad8943056a 0x293c3f486070eca 0x185c15d87d90d3e)) (q (w 0x174c5378a750bd6 0x37c3d3408788f6 0x1b6613182808b27 0x21c3c8c2bf0fad) (w 0x17b4330408788f6 0x2c009801690c3 0x94246cc8f9002a 0xc643e942518bba))) (q (q (w 0x293e15d82b50fb2 0x18743f1800b0929 0x19342bc84958c3e 0x29bc527864f0bba) (w 0x1e7a043c47b010e 0x1224471479f91e2 0x29be15f87e4949f 0x29ba53ac4f90cb9)) (q (w 0xa52043c47b010e 0x17f453cc2630696 0x29f615f87ee94f7 0xdea043c47b010e) (w 0x7343a14a7f8696 0xa0406780df1503 0x13a541c26314d6 0x51c20581090002))))) (q (q (q (q (w 0x205c20d852301e2 0x7444d284bd013e 0x1b3c54187f301ce 0x20843cc88270d72) (w 0x206c535802f0f9e 0x6bc14a40019056 0x20b406786030e86 0x148425e84ff0fe6)) (q (w 0x214208843d0a46 0x20a4415879b0002 0x29ac1318281005e 0x2a0c3f940019036) (w 0x295c52c800102fe 0x1b5c35e89430e82 0x1dc43b3876f12b6 0x29342f586070eca))) (q (q (w 0x98c41b882f1062 0x178418c869b0d3e 0xab440c881f1036 0x120441a82b7057a) (w 0x641585d30f9e 0xdea027c5e11391 0x92c4c240e7865a 0x20bc27e88d514b2)) (q (w 0x196c27c85850a62 0x15fc40b80e70cba 0x159451783d70ca6 0x13c327861d0c3e) (w 0x1e6441385e10632 0x185c3b686df1042 0x181c3b2895b14ae 0x13c4aa88310bd6)))) (q (q (q (w 0xadc15e8819103e 0x1f3c24088350002 0x21c40e882b0ba6 0xfdc2ca400188f6) (w 0x9a43b140e787e2 0x13142b6863081e3 0xc5c18a87f48213 0xd661a5835888f7)) (q (w 0x196a262c5850cb5 0x77c14a457f8666 0x1af60ea827e8ca7 0x1b3e2f281d10da1) (w 0x28d43e946d18fa2 0x9a4133859291ab 0x164e0e8828104fe 0x26963ca87ff12e5))) (q (q (w 0x1afa4e4c02d00a5 0x1e1a526c61105de 0xffa541c0df019e 0xaac3ea474b8e96) (w 0xe0412a89ac950b 0x107c21c4a8786f6 0x1df435d84329513 0x58e09281629517)) (q (w 0x2a3621682690b99 0x11fc205817f1355 0x4840bd81449357 0x5ee2aa85b6828b) (w 0x155613482670ed5 0x175c526896b1355 0x1fe406f87629357 0x1fd4455873a951f))))))) (q (q (q (q (q (q (w 0x2a4e0ea873a9523 0x9fc134826703a2 0x7345484a958506 0x20e2548c1d103aa) (w 0x146a54bc7f70636 0xc54543497992f2 0x15bc1238a0a950f 0x49c36a87229533)) (q (w 0x154e16182c50aa6 0x10d44f2839512e5 0x13fc32c46d588ee 0x164c3fd47238be2) (w 0xbdc17c885b107a 0x165a2c9c2db05e6 0x2a764e08a9b92ca 0xe3254fc3170ff5))) (q (q (w 0xa62550c26d04de 0x7844e34aa384c6 0x271e21e8295052e 0x8024d4c26b1351) (w 0x164a552c237036a 0xc1c099459385c6 0xe32553c2d905a2 0x7543d34aa98742)) (q (w 0xa0c13f83a30366 0x174445285cf0632 0x1732555c5d510b6 0x172c2254aad8c3a) (w 0x2ac615d881c955f 0x2aa2555caab1126 0xa1450c826904ce 0x72c0e983d09553)))) (q (q (q (w 0x2aae55588a29567 0x2aac44e85d31145 0x227406e885a9557 0x2aae55585d30baa) (w 0x2aac3eb82bf1039 0x16b43914aab9146 0x2ade4a18436956b 0x21f255cc40b0b35)) (q (w 0x9c08c487d8822 0x25ca55dc0db089a 0x108c2234abd8c2a 0x2b0620d8456957f) (w 0x10ca55ec6131579 0xd8414b496992d2 0x1c4360805c9587 0x172c0ba810080bb))) (q (q (w 0x1c622e84611452 0x1b0632f89631571 0xa72514c40b0a41 0xa76136860103be) (w 0x2b160e581d30f4d 0x1b6252eca5d052d 0x13b43034ac7862a 0x3740e88aa889db)) (q (w 0x18c44b5851a9593 0x2b36562883c9597 0x18d255bcab70e7d 0x12ec379496d92da) (w 0x16144b946f38836 0x19d44e04acf8b12 0x2826504863a95a3 0x29760b3816b14b9))))) (q (q (q (q (w 0x196a569c2471411 0x25dc28e4a1f943e 0x15ac3194ad58cba 0x297404b456b8c1a) (w 0xd2c2fe837b06f2 0x66c0c68082812f 0x4740b381188c1b 0x163c1a6866682cf)) (q (w 0x2b5e49b89c094bb 0x146a4e3c601138d 0x148a259c4b309fa 0x29720a1c13f0286) (w 0x2c413c4a5d8bf2 0x180c246896695b3 0x102c28d496781f6 0x2b76509863095b7))) (q (q (w 0x2b7e009800b01c9 0x261a570c2eb0589 0x27824c3c5e5039a 0x8ec0db43ed87da) (w 0x15d446e423b8472 0x264414948dd91fa 0x25a64b4851a8527 0x2892403c8071045)) (q (w 0x130c4b648238c16 0x30c05c87e49323 0x2786136838e8173 0x24ec4a5877d0d4d) (w 0x11a44164ae38dee 0x21e2572c82b105e 0x206a573c2af0542 0xa7e573881f053e)))) (q (q (q (w 0x8e08b80230235 0xa62574c03d0235 0x144a575c26d03be 0x18943344aed8692) (w 0x7cc35c4aef8a12 0xcbc45d41f38e42 0x2bc618783191146 0x2bce069806702a1)) (q (w 0x10ea57ac68312a5 0xa5a1c2c389070a 0x9fa07ec08301fa 0x10f407e4af78642) (w 0x175c52640fd84de 0x1bce2eb86f2949b 0x256c330828d12a5 0x2be62f884ff0e62))) (q (q (w 0x2b8a55bcab70a39 0x2b8e2ec84fb05d2 0x149a57dc31714d5 0x175c0a545278e62) (w 0x99418782d28297 0x1cac21b4afd8c42 0x1cae2eb80bb0992 0x265a57fc30d0505)) (q (w 0x12f455b4b018666 0x25943184ab7830a 0x18ec2d086369607 0x109c051844e8c6f) (w 0x148c4b586368c77 0xa62582c17f0986 0x1442583c03f0082 0x5d6333866502ea)))))) (q (q (q (q (q (w 0x1214205868b1609 0x26ae34589aa890b 0x2c1631383550ccd 0xa52584c03100a5) (w 0x115a585c29902e6 0x2bd627f8af50b5a 0x1192206c40d0a41 0x193a586c42b01fe)) (q (w 0x20a587c31f09d6 0xeaa080c43d0202 0x2c1c08140438086 0xeae2ba864a8207) (w 0x2c4641982b71031 0xa52589c2bf1475 0x88a58ac33f04d6 0x9bc3b54b178af6))) (q (q (w 0x2c465898b109633 0x2a9e16c816d154d 0x2c4e48584231229 0x45c08c80910079) (w 0x2c7634586369637 0x15120b3c1670209 0x23f44004b1f8056 0x210e44d88429003)) (q (w 0x29c23dfc6230f7d 0x3845414a7181aa 0x286e2ee8a1a9507 0x2c3254bc47b152d) (w 0x1ed44f74b0d8c06 0x1b2e01d86ca8f6b 0x26e2430c46d10c1 0x179454a49b98d06)))) (q (q (q (w 0x27ae30189ea952b 0x4220b1c61902c5 0x179454841098bae 0x289e1778a269523) (w 0x13d24c6cb071319 0x20144d244f584e2 0x2aa62f18aa8934b 0x1bca564c5e71591)) (q (w 0x3407e46f388d2 0x3f630c8498801b 0x294a24cc6751539 0x19fc360461987ea) (w 0x21f61f8887c8d83 0x2b72529c3f7159d 0x11a457c4a9d8bae 0x2b762f88af4959f))) (q (q (w 0x161a201c3f50805 0x19fc4c2458787ee 0xe161c286d4930b 0xe9a36ac0e70e99) (w 0xe428e851b0116 0x8bc330816107ee 0x1e043a0893d12a6 0x115c3be86bb0866)) (q (w 0x1cc420d85f109fe 0x1ddc4ad872308d2 0x175c33b860b0c6a 0x354141474d8976) (w 0x1aaa2e2c5b90b8a 0x2bfa49ec1c5037a 0xf3c3164af581aa 0xd8257cca6707a2))))) (q (q (q (q (w 0x2c2c14a81b70472 0x106c235814a95ff 0x11bc56a4b218992 0x2c8e261818509fe) (w 0x18e2592c2670505 0x18442ec84fb129a 0x1ebe31487ae929b 0x2a764a189451539)) (q (w 0x1962593c2bf1035 0x3c2117c65d045e 0x256430340f184ce 0x12ec23c84ec9653) (w 0x2cae1d087aa89db 0x9fc1408267151d 0x2cb40ea80f0965b 0xb3a596c13b1156))) (q (q (w 0x261c54743418682 0x4ec4558b2d0506 0x2cc4684a8f8bca 0x18ac3db89b28167) (w 0x25c2097c311025e 0x99414147b78792 0xed602583b492e3 0x26ce32583eb0c99)) (q (w 0x1052596c57d0029 0x8642b143e587ca 0xd441b1823b047e 0xd5c3d7862902de) (w 0x1a402f80150686 0x24097831104e2 0x2cb210cc1fb001e 0x182c4a943438aee)))) (q (q (q (w 0x72c2be89d886af 0x72c1a1822086c7 0x1a410c84f48687 0x3c004812f0622) (w 0xaec15a885c8433 0x7ec10c8342882b 0xc440078009025e 0x4be11a853a801f)) (q (w 0x2b9c42e82a510b1 0x8b411481e883f7 0x9dc150888c8433 0x8b630086528453) (w 0x206c11ac2a71065 0x1c921a1c81f0543 0x9341b544f5825a 0x1ebe06a8afa849b))) (q (q (w 0x2bea4ecc5e714d5 0xb3a573c0e10bce 0x8440e481cf09ea 0x17940e88a228423) (w 0x13d658688f4859f 0x193a511c30f0505 0x180c4f443138626 0x2cb6079829893d3)) (q (w 0x27ea597c2630509 0xd9c56a49fb8bce 0x6d40f1436986d2 0x2cc606a845083c7) (w 0x2ada599c0d904fd 0x113255bc41b09fe 0x23f259ac42301ba 0x3545354b378576))))))))) (q (q (q (q (q (q (q (q (w 0x50259dc5e11673 0x374535413f827e 0x2cf615a88668283 0x23f259fc1cd0e49) (w 0x17845354b41857e 0x2d0c0178b3e9687 0x219c2f086d91302 0x1f8c47e8901056a)) (q (w 0xafc3f14b419682 0x2d0418c8b3c968b 0x2cdc458890111fa 0x240415588829203) (w 0x15bc319490191fa 0x277e2f289de9683 0x44a5a2cb4511f9 0x22c40cb8b47807a))) (q (q (w 0x1c47e80770576 0x4d409c89d50192 0x2d141e5807f0582 0x114410882569693) (w 0x20403b819706ee 0x179459c407781aa 0x220c19f80768103 0x23f415d82ab1162)) (q (w 0xf0c5a48843168a 0x23f203bc3cd0796 0x1dc59e4211856a 0x16e44d4407791fa) (w 0xaac14188b11106 0x84443388fd0576 0x4cc13980a9014a 0x2d24421807f00ee)))) (q (q (q (w 0x1de1e683cb0786 0x2cdc43383031161 0x2d2442180770422 0x1de1e583cd0786) (w 0xc0c03fc2bb1161 0x17b427a40a991fa 0xfec1fe85ef1106 0x1fe03f88fc8423)) (q (w 0x25ec47a846d11e1 0x3cc0658b0d0c0e 0x1df43f1888312b2 0x15bc31982bf0556) (w 0x184403f83151092 0xff413480a91136 0x240434285d107f6 0x23f4108807711f2))) (q (q (w 0x1fe47e8b3d05b6 0x32c4c080f312fd 0x219c3f1888304d2 0x1fc15a82bf0556) (w 0x219a03bc07711fa 0x1fe47e82b50bca 0x1fc14281d5167d 0xad4433826300ee)) (q (w 0x2a647e82ab1106 0x1b3c2c080530a89 0xaec458862f039a 0x1c94155888304c6) (w 0x2a406e807701b2 0xad443382bf0fc6 0x24041e183cd11fa 0x181a03bc82900fe))))) (q (q (q (q (w 0x10440c3407f8ba2 0x61e1928b3a8153 0x181a108c3950865 0x9ac14c427388f2) (w 0x134c27288068787 0xf6429043cb89d2 0xc455043cd8a3a 0x187c40043d98896)) (q (w 0xdc414b43fb8c3a 0x134c272880087fb 0x111c018844a89eb 0x1f8e18f83808e4b) (w 0xd42041c0770105 0x1dc4c6435180ee 0x20a603b89ac900f 0x14e21aec07706b9))) (q (q (w 0x1dc21e453980ee 0xc1603b8304887b 0x1ec200ac0770029 0x1dc50347b180ee) (w 0x4e03b80129087 0x26fa005c0770015 0x1dc4e3484980ee 0x220e03b8a8690cf)) (q (w 0x1c2306c0770c19 0x1dc080407180ee 0x3603b800c8203 0x3a44dc07715bd) (w 0x15840db400f80ee 0x158618e897c80ef 0x27c2458c4e5118d 0x10414948f18d2e)))) (q (q (q (w 0x25c4ca48f5807e 0x23f61368b1891f3 0x1ce2480c26b0b99 0x189c480497f802a) (w 0x40e0ef81029203 0x20424c6c26b135d 0x237442984d705f6 0xb6c326896f12fa)) (q (w 0x146a4b7c5dd0d36 0x26524bec76f0e82 0x15e44ce49ad8b1a 0x26fe2f184e5135f) (w 0xf5400980150719 0x75a4e3c3a1073a 0x543bd49f18016 0x2afa503c0130016))) (q (q (w 0x108c24585cd07b2 0x543ab43d989b6 0x26ba543c00b0026 0x26b24d7c5dd09be) (w 0x9bc4f049ad8c46 0x2b7e21585cc93c3 0x281a58cc8fd0b99 0x188c3dd4a0789ca)) (q (w 0x2c162c18b04966f 0x200259dc5750a89 0x1ff259ec4d709d6 0x23e259fc89305ce) (w 0x1fea5a2c69b0c36 0xb7659f82f105ba 0x2002178c58d0a99 0x12045274b3f8b1a)))))) (q (q (q (q (q (w 0x186c34c8664949f 0x23f435b876a9693 0x2d3613a8b109697 0x2d3e45d82af1065) (w 0x2afc30e861f138d 0xf662ee84db07b2 0x2d4645f85f310f1 0x20a54dca9b0c65)) (q (w 0xa5414b81e101ee 0x4721aecb0706ba 0x77c1784b5380a2 0x1094213880114ce) (w 0xe841ce88fd0b9a 0x18944e3439d8f8a 0x199a1cec39d0c46 0x200259fcaef167e))) (q (q (w 0x16625aac8dd0f7e 0x2d242b284010b06 0x133c284899d0a62 0x1b7c16181eb16aa) (w 0x16ac37786f50df6 0x2cfc19685dd0b4e 0x26be2f4861b135e 0x242c58983a11631)) (q (w 0x2cfe28c86a49633 0x173422680db11f9 0x242c5898b19091a 0x1aac0f94b1988a6) (w 0xb0c09181250242 0x7ce2d385ab058a 0x20025a4c0130ee5 0x20425abc57d0aee)))) (q (q (q (w 0x3ec4d44b59967a 0x249c2f8891296b7 0x67c0c7808296bb 0x23f40f0802316bf) (w 0x2d863e282970526 0x17345b1c5dd1251 0x12f417384a30296 0x117c40884770a26)) (q (w 0x33421580c91216 0x23f414c81df0ed6 0xdc408b80230162 0x169c4748b610692) (w 0x228c07d86710b52 0x22342f8891516b6 0x2d343f6892b0be6 0x2d9648e85e9169e))) (q (q (w 0x34c0ac80210225 0x12b425e8811063e 0x8418f814e96cf 0x2c406181131022) (w 0x146c39f8943086e 0x2d3c2d4859f16ce 0x22342f8891501f6 0x2d7c5a687ed0be6)) (q (w 0x152423284f905aa 0xa4c2e588fd03c2 0x2d3c3e285e9052e 0x22342f8891501f6) (w 0x2d343f6892b0be6 0xbc2a24021923a 0x237402881130062 0x1f14214842b0722))))) (q (q (q (q (w 0x187c28942d58bba 0x77c16a85cd08ca 0x177407d82990a92 0x2741f285448e7f) (w 0x44c0188029005e 0xdbc39f88fd00a2 0x841a4843d06e2 0x17a4491840b0bba)) (q (w 0x3ec5a786710f8a 0x119c48e85f3111a 0x2d94474848d1216 0x1fb449585f1122a) (w 0x7ca014c6a1169a 0x10ec0d481c5072a 0x1be435d89bb09f6 0x1ddc3c1877d0df6))) (q (q (w 0x242c4088a4d0992 0x77c3b580cd0192 0x21414c88e91066 0x10f405888fd05d2) (w 0x45c0118929065a 0x123c0d1869f16c2 0x3ec5ad88a30052 0x17cc2f8888d122a)) (q (w 0x16ac2f4859f1256 0x235c47d8b4f0b52 0x2d343f687c50f86 0xbf454c40298ce2) (w 0x1eca04ec5a70b3e 0x13ea0d4c3a103a6 0x11408e80b103ce 0x1d0428d845513a6)))) (q (q (q (w 0x1df43c086f90e32 0x20442618a270f06 0x210c45183770636 0x11bc04e8853060a) (w 0x1f142cf88e90816 0x2d3c1a58b6101ee 0x1fb42fa888d0bd2 0xe8422641c5969a)) (q (w 0x42c1ae85cb11fa 0xd2c5b085e3033e 0x79c0e2883283cf 0x19c45a687ed0bd2) (w 0x24a4491869d123a 0x2d3c2fa888d0d36 0x942a241c58052 0x268c2b2811311fa))) (q (q (w 0x9044218a0b01ee 0x79e3e285a70b3e 0x7ce47e86530ed5 0x74c01a821b0f65) (w 0x11408980f303e6 0x1d0428d845513a6 0x289c3be87810e32 0xddc18d88110986)) (q (w 0x178c2f4859f03ce 0xc14451840b0696 0xd62fa888d0f8a 0x43c06d88fd052d) (w 0xd417488a283cf 0x1fb43e28b4f060a 0x214c2fa888d169a 0xa4a01ac40b013a))))))) (q (q (q (q (q (q (w 0x63c088808303c2 0xd4419409d833e 0x10c1ce81e7013a 0xd2c0e2846711d2) (w 0x17a448a85f5111a 0x19c45a687ed0f8a 0x24a4491869d123a 0x178c5a780290d36)) (q (w 0x3ec5b041c59216 0x1234114821b8696 0x17a45a78b4d0fda 0x242c0e280291066) (w 0xa3c2c7854c838b 0x144021835d0106 0xbfc408428f81ee 0x47405880d30de6))) (q (q (w 0x2d8407981f3051e 0x1fb43e285a70bd2 0x17d4446834b169a 0x24742498b4f122a) (w 0x8a4419435d8862 0x2d343f6821b06df 0xd742f4821b969e 0x1a7434d8929038a)) (q (w 0xdc63388029169e 0x1c64089804513a5 0xea40a5877d0162 0x228c38982e90ed2) (w 0xa2c07d8b5b0bee 0x2d3c2d485a70bd2 0x12ec32a8b4d0fda 0x23a41f2c36f08a6)))) (q (q (q (w 0x19c41ae837108ce 0x1a6c49481c51246 0x2d3c014869d123a 0x52c23b88e886e3) (w 0x65c40880c305fe 0x1fb42d485a706e2 0x71425d8671169a 0x1a7448e869b1252)) (q (w 0x2bb2014cb4f0052 0x187c5b0845f07b2 0x242c5898b19091a 0x177448a80fb0f8a) (w 0x190c29c8512838b 0xb542e6845f0c3e 0x25414c838103be 0xd2421e88fd0126))) (q (q (w 0x1f145b0811b0046 0x71216ac5dd01f6 0x2d3c2f9888d0042 0x247420584670bd2) (w 0x17c448a88e9091e 0x865a687ed1256 0x10dc39f8b6711f9 0x167c13c86f71296)) (q (w 0x71407d85a90b56 0x119c5ad88a305ca 0x10f41a4848f123a 0x212442981c10042) (w 0x17cc44682d50f8a 0x24542f48b4f0052 0x2d343f6892b0be2 0x204404987e286e3))))) (q (q (q (q (w 0xf6605880c30226 0x10f41ec83711065 0x71407d87c50042 0x22342f8891505aa) (w 0x1fb4014892b0be6 0x19fc2f48b4f169a 0xb54247891d1246 0x17cc44689150052)) (q (w 0x2d343f6892b0be2 0x2d82010c5e9169e 0x1f140cf843d013a 0x245407d8021013b) (w 0x24ac2f985f1111a 0x2d343f68b4f0bd2 0x23a420585988043 0x26bc2b286df123a))) (q (q (w 0xbc13c85450dea 0x4740e080b10062 0x7cc04180511066 0x167c5b080f301ee) (w 0x177452e85ab0bd2 0x26542c1892312de 0xdfc120884910a6 0x23e418488a30696)) (q (w 0x1fb43e2861b0052 0x7165a78021169a 0x2d5216ac5470525 0xdc64df83a10d52) (w 0x26bc4a5899f1239 0x242c06182790dee 0x7cc41981c106e2 0x119c16a80f3021e)))) (q (q (q (w 0x8c44518811038a 0xc2418f88530482 0x23e4424837f1246 0x167c1a589ad132a) (w 0x1f142d485ab0bd2 0x25bc0148b4d0fda 0x7165a780210c36 0x8c62b8805b041d)) (q (w 0x29745af81c506dd 0x1f145a780210c36 0x860148b4d0fda 0x1dac215854913d5) (w 0x8c47e829903be 0x17c448a80fb013a 0x2d343f685f3111a 0x95a0e2c5e9169e))) (q (q (w 0xa4c18d82330126 0x17a404e837b06fe 0x77c50a876a8127 0x14408f88fd0532) (w 0x24c196843d058a 0x30c37d81131022 0x1da40a587770162 0x242c48e86770976)) (q (w 0x714233848d091e 0x2d6c04e88a305d2 0x17c4446891501f6 0x169c2d585e90be6) (w 0x1fb43e28b4f0b52 0x844948029169a 0x27631184628127 0x204449d84c90e3d)))))) (q (q (q (q (q (w 0x36c06982791216 0x4740e0856f0162 0xa3c42988331246 0x3cc07b81f31086) (w 0x16ac2f4859f16c2 0x2d343f687c50b4e 0xb6c1bf80211252 0x17d4446834b06f6)) (q (w 0x2d3c049892b122a 0x1a2c01a41c58052 0x10c48e839d1246 0x79c24885e311d2) (w 0x20cc01089291216 0x2234049892b0696 0x2d343f689150bea 0x71423385e9169e))) (q (q (w 0x24a4345835c806b 0xd4049892b0042 0x3dc4d141e7923a 0x172416a8994851f) (w 0x2bca1aec34b052e 0x2044183837193aa 0xdc21cec4ad0992 0x30c408830709c2)) (q (w 0x214c2b7839d141e 0x3cc07b81f31086 0x79c577880106ba 0x17a40e28467006a) (w 0x8449485a90b4e 0x248c1bd82db135a 0x2234014834b06fe 0x24c49589150bea)))) (q (q (q (w 0x2d3c3e28b4d0fda 0x24c495821b006b 0x1a2c1f241c58bd2 0x123c474890b123a) (w 0x1fb40e28467091a 0x24ac0108929169a 0xd649180350126 0x147c0e2c40b11d1)) (q (w 0x1a2c51387810e82 0x13e426181790b3e 0x19ac31388a31246 0x204448e858f14ba) (w 0x65c0d18b5f1052 0x24c4958035033e 0x1f145a780211252 0x860148b4d0fda))) (q (q (w 0x82014c3a11385 0x28dc0104035856a 0x2d7c0f0898a8127 0xa62f1802883cf) (w 0x86e34486931249 0xd763448695123d 0xdc600580151691 0x2d121cec06102b1)) (q (w 0xb521ecc34b11ea 0xac401042d581f6 0xd45a687ce87cb 0x842f6882c8877) (w 0xf9440f4455806a 0x2aec1c74463806a 0x147e07d848d12ce 0xd2c4ca82d51059))))) (q (q (q (q (w 0x17b421d84630d36 0x24c30d80350042 0xd401085ef1036 0x146c2a3874485ab) (w 0x12ec31a87810e82 0x2094415840b0906 0x9bc174851f1062 0x20742df85c90b96)) (q (w 0x2d6c14b829d0526 0x3ec1f2881f0696 0x167c3e78835105e 0x845a685a70bd2) (w 0x115416a80350126 0x20d4343882e853b 0xb5401a8021053a 0xd401085ef1036))) (q (q (w 0xd2c158881e853b 0x17ec2e585c70d5e 0x3ec285848f08ba 0x2d342f487cf105a) (w 0xd404980210bda 0x17bc01a881b053a 0x288449540218042 0x24e0088102806b)) (q (w 0x21c2081c195100d 0x10fc2e6429d969e 0x17c096814e85ab 0x3c1a8876b032a) (w 0x444081412d8f8a 0x8bc1e086588207 0x20b43a6882a832b 0xf9633f8ada86a3)))) (q (q (q (w 0x7a221dc0730079 0x115637381d9008a 0x3cc3c18aa30226 0x1dac2eb84bb0c6a) (w 0x7340ea89290c2e 0xb6c19288a30372 0x179459c8af5050a 0x1a0c131810301aa)) (q (w 0x1176491824f123a 0x214c4dc856f1199 0x2bd448a83211146 0x179c24689fb0816) (w 0x93c22e890b11d2 0x247434182631246 0x10ea22ec1871252 0x2bd41428361004a))) (q (q (w 0x73c096443b81aa 0x9fc42988a30b76 0xb6c17b82e314d6 0x4b60c3892901aa) (w 0x24ac45d860108b9 0x1daa22ec29d1066 0xf2231c0cb01b2 0x1cc0b48113004a)) (q (w 0x18d4121894682d3 0x24a4429860b0bae 0x5a41b0830f0616 0x1794141828505b6) (w 0x7840ef832d08c6 0x124c07d8aa3052e 0x98c3008431097a 0x61449586831066)))))))) (q (q (q (q (q (q (q (w 0x26e229cc91d1176 0x214c45182430e0a 0x1a0c5788323061e 0x149c14b45f185b6) (w 0x253c2d1832d0e7a 0x182c261896d1646 0xb6c27f85f11252 0x123406e8283122a)) (q (w 0x23a429c890b0bce 0x20cc131860108ce 0x20440c2892b0d06 0xa7448e88bb08ba) (w 0x149e2f08a2288bb 0x119229cc60115d5 0xaec40c45138a26 0x26e441e42b18562))) (q (q (w 0x15bc0ca45f7909a 0x245c4dc88a4832b 0x12c425f81948bf7 0xb562ef82d4832b) (w 0x1cc41c38add1195 0xfcc1d3465392b6 0x1a4e158845c874f 0x2172206c1830819)) (q (w 0x117434986af931e 0x12f40618a468d27 0x15bc27e83c08de7 0x8942b5865b07ba) (w 0x182c4e08a310d92 0xc842fd83610bee 0x179c4fd8af505b6 0x194c4a28493065a)))) (q (q (q (w 0x119c3b2876712b6 0x2c2c22e818706ba 0xa541968aa301f6 0x181c300869304c6) (w 0x11740c3835d08ce 0x7543ba42258d26 0x173c2e88285039a 0xd7411289f286bb)) (q (w 0x61c3008aa301e6 0x1174349826301aa 0x17de15d882e844b 0x10ea112c45d044a) (w 0xa5c08985fb8bca 0x98c08180d501f6 0x8940f086930c02 0xa5c21d81128ca7))) (q (q (w 0x2be221dc0d504c6 0x2bd421d80f303aa 0x2c1c24985e7050a 0x1804131810301aa) (w 0x77c0f08693030e 0x17ea112c653044a 0x2a8c14b811303c2 0x98c08180d501f6)) (q (w 0x1e122fdc6930c02 0xcb41ab878b12b2 0x194e33d8263052a 0x3cc382c1d50ec1) (w 0x124c2f382850876 0x22d432981e103be 0x22fc45b88bd0bf6 0x3540c38103044a))))) (q (q (q (q (w 0x1a4c131845d0c02 0x32c06c8a668207 0xc3c3108a6b044b 0x10ee2f08263160e) (w 0x1d0a2fdc1690509 0x194e06580d90576 0x178421d83610bf6 0x144a389c263052e)) (q (w 0x3641c783cf0722 0x1744364471f8196 0xaec41a87f30986 0x29aa39fc67d05b6) (w 0xd4c38f873f0bca 0x98c07d8297160e 0x2be239fc767128a 0x1d162fd80cb01b2))) (q (q (w 0x1da640e8a270fe5 0x1d142e782bb106a 0x2514389873f06c2 0x3ec14b8b070ece) (w 0xd8239fc67d04c6 0xa5c2f0843b0bf6 0x1fc41a474584c6 0x1cfc32987450576)) (q (w 0x119c2fb867d01f6 0x78429c810308ba 0x180434980fb1546 0x2072329c45d13e6) (w 0x1cfe15d882d1372 0x256c30085390876 0xc3c39f47e38eca 0x17843f1810f14d6)))) (q (q (q (w 0x117239fc76512b6 0xd5c41647e38576 0xa5c19687e3106a 0x256c34a82630c02) (w 0x1a4c329873f0eca 0x13fc43047e388ba 0x182c17c8a249053 0xd7415d88350fe6)) (q (w 0x1cfc3f180f3021e 0x1a4c1318767128a 0x117434a86530206 0x14e40f087128e7f) (w 0x181a389c6011546 0x1e3438e84590b46 0x20b440e84ff1372 0x43c535830f0576))) (q (q (w 0x119c2f0871301da 0xbe44c847138d2a 0x174427f87e3830a 0x20d441687f30c16) (w 0x119c39f87130576 0x1a5432981030d26 0x194e22e89f308ba 0x17da34ac1cf0ef5)) (q (w 0x1d82329c45d0ca6 0x1d14389c0cb01b2 0x3ec551853903c2 0x265c449473f8c02) (w 0xa5c29c832d0876 0x113a3a2c2630c02 0x77c27283c50066 0xcb43bc8295118e)))))) (q (q (q (q (q (w 0xc3c55689530262 0xa1445984190b5a 0x218422c851514d6 0x3b407980f7021e) (w 0x1cfc45a84ff0e8a 0x98c58384670bc2 0x19ec08186930c02 0x117432988b7117e)) (q (w 0x2a5228ac95b0e62 0xa5c29c83530e3e 0x18041318b0701f6 0x5f40c1821c86a7) (w 0x13fc1ab894f045e 0xb6c1808353116a 0x130c51386c91126 0x145445e860b0ba2))) (q (q (w 0x1dbc4ad89450e82 0x119c14587650ece 0x1ff43d488af0d26 0x22dc45f867b0206) (w 0x17ea081c45d0ca6 0x98c30082970bc2 0x78421d83610e26 0x180455182970a72)) (q (w 0x734382421d84c6 0x3cc087828506a7 0x87613185e1043a 0x40c10e807f1179) (w 0x194c45f88b70cf6 0x1fe349845d08ce 0x116a081c2dd10b5 0x115a01cc0390076)))) (q (q (q (w 0xe1c1c488cb09fe 0x56c0458894843b 0xb76117851d0a36 0x26421c3c5e713fd) (w 0x7343bd4389830a 0x4fc16e445d83aa 0x4fc28e45158a3a 0x16b6594878a827f)) (q (w 0x21ca329c3910f2d 0xa12349c5d10baa 0x1d34494470581b2 0x24a2096c187025a) (w 0x1d043b7471f95e2 0x1de62f282848e7f 0x14823cbc6b50c69 0x13fc22c408d811a))) (q (q (w 0x45c048880690c3 0x3ec466c1190123 0xc3c14049478c06 0xb84081494f8bc2) (w 0x17c40c288108207 0x3cc3b545f1830e 0x5e40ea81cd022e 0x14e24b6c24306d6)) (q (w 0x109c1c6845901da 0x112422580330832 0x1c7425684bd1056 0x26e40c2878d15aa) (w 0xa143f98617065e 0x149c2f08187103a 0x13fc3008b070d06 0x1c761318947105a))))) (q (q (q (q (w 0x20ac1a884bb06d1 0x182c41684ff0d06 0x734213838c86a3 0x12b4224844b0742) (w 0x26e43c489450d92 0xe243f9830d103a 0x179c142828305b6 0x20d430585d106a2)) (q (w 0x20b427f84710e3a 0xac41318947160e 0x1a0c03f82bb0c02 0x174c2ea886886a3) (w 0x1c429c838e86d3 0x2ada1c4c60101f6 0x20ac4168ae50ba6 0x36406e83890fe6))) (q (q (w 0xaec15880cb01aa 0x1a0c03f83510162 0x20cc157887086a3 0x129c217471d86a2) (w 0xe242e682d70f1b 0xa0400880090362 0x178421d830f0c42 0x24521c4c2630c02)) (q (w 0x98c06a812d128e 0x251c29c8462825b 0x24a221dc26301f6 0xa5c1c4832d06ae) (w 0x11644dc80ed1146 0x147439e873112b6 0x61425e84690836 0x1a0c485812d1022)))) (q (q (q (w 0x245427f82630c02 0x15bc491412d8876 0x1c1c4a286370713 0x1edc10089ce8e0f) (w 0x1dac01984490f5a 0xa5407981e103be 0x1c1c1b5832d052e 0x214c0c284c30486)) (q (w 0x1a0c57a830b1022 0x24a416d82850c02 0x3742f382830be2 0x17c621d891504c6) (w 0x1c2c4b68ac910a5 0x228c19789970f1e 0xa1414182db0be2 0x245409680dd0bce))) (q (q (w 0x1f1438e82630876 0x1fc34183511066 0xd4635788ba825b 0x3641c745f1825a) (w 0x251c03885390196 0x1c6131860101f6 0x256c22c80ed0e89 0x181a341c4ff0e62)) (q (w 0x19ec34187078eca 0x1a0e20d85d308f2 0x256c4a187410a29 0x181c3b287670ede) (w 0x22f430584bb0e9a 0x11e42e9841b0d06 0x19ec3d488af020e 0x134c458451589fe))))))) (q (q (q (q (q (q (w 0x1c76556844b0d07 0x180438e842706a5 0x179c13180dd050a 0x6521a9c5151166) (w 0x1d0416e89c10ad6 0x1d9c3b7895b128a 0x20fa0cac60b0eca 0x208c3fe81950642)) (q (w 0x17443c28767128a 0xa0c16d8353117a 0x11c445980dd0bce 0x1c445a84ff0a2a) (w 0x22ec33d85f104c6 0x4b445788a90f52 0x247203fc07f020e 0x20bc096c8b70576))) (q (q (w 0xf0c1b0407f80fe 0x10403c807b11ea 0x36c3b5403f807e 0x1e639f86068083) (w 0x1ee06580f30231 0x24aa0cac6dd0ed9 0x1fe03f82dd93ea 0xd4e198832f10ed)) (q (w 0x2a021e1c1d50ec5 0x224046451583aa 0x23629f864a8113 0x17c6305810914a5) (w 0x223238ec2650a4d 0x22ea39fc2a50576 0x1cfe39f88790556 0x1fe03f83438686)))) (q (q (q (w 0xf0a3a2c2b11065 0x1cfc15043c3839a 0x1b5620586d48543 0x99431082250a4d) (w 0x1ea62698a06844b 0x1eb644682bb1035 0x7343dbc1d50ed5 0x22c6167881690ef)) (q (w 0x20444b6c2bb0fe5 0x32c06c874292df 0x263e1328af49317 0x29424c8c1c90e91) (w 0x6c43b1499581b2 0xb4414080cb01b2 0x5bc099499f8a4e 0x173416882d70852))) (q (q (w 0xc3c11282810362 0x23c20b7c62104ca 0x2dc46842d788ee 0x2af432d44298bb6) (w 0x4411248d194a6 0x1a4c494416f82de 0x20f2112c2750bb2 0x1ac2478c85505c6)) (q (w 0xffc1e0874f0812 0x6c06343ff90fa 0x31e28a82848037 0x1132204c5cb084e) (w 0x11bc1f246b18a86 0x1a5413f474f89fe 0x246e2b7891a8d2b 0x26b61fb83f50cbd))))) (q (q (q (q (w 0x2de2ed80b71511 0x25c616d89710b25 0xa124d7c9810ef5 0x1d1a4dcc2690196) (w 0x1af24dfc0cb01b2 0x261c3a389c381b2 0x274e06a8af6939f 0x27ce30a84fd0cb9)) (q (w 0x148a1b4c369134d 0x1f3a203c4b9080e 0x18f404344b98576 0x148e15c8832810f) (w 0x148a4d3c5a11425 0x75414349f5857a 0x281e0078a7093ff 0x1fc505c4b90fd9))) (q (q (w 0x3e00788c49427 0x1f42509c9f51425 0xbdc2c98971140e 0x28b22c9c2f90f9a) (w 0xd945094a078616 0x3c4084a138caa 0x2314408400f90a6 0xae415d87ec918b)) (q (w 0x253e132894e942b 0xa5a510c6191221 0x29ac0798a238b72 0x73c0e484630ed6) (w 0x2602512c26310a6 0x288e13180f31446 0x3dc0da83cf0265 0xa5c14a82d305a2)))) (q (q (q (w 0x16e42dd80d501b2 0x23d4131828104fe 0x2ac445141b59446 0xcb411684628b73) (w 0xaec3bc88f584c6 0x11b421b4a2d84c6 0x3ec4164a318836 0x23d45188601052e)) (q (w 0x1aec131832d0162 0x175c26486350efa 0x282c1b387790c16 0xc3451687f304c6) (w 0xd9e19785b91416 0xa5407981af0f6d 0xaec3008263052e 0x3cc28a4779865a))) (q (q (w 0x1fca3dbc263052e 0x1eda47ac81d061a 0xcb41b387790c02 0x21dc0da43679416) (w 0x288c19782bb1146 0x6d440e4779865a 0xcbc50583670ef2 0x288c3bc8515065a)) (q (w 0x1eb4505832d06ce 0xc3c41a43678662 0xcbc38f82bb103a 0xa042f088a48e3f) (w 0xcb4505871f036a 0x1de61318367065e 0xb4405281b10ee5 0xc3c3108afd005e)))))) (q (q (q (q (w 0x2963eb87ef0e3a 0x1eb631081b105a1 0x1d0a3dbc92908c6 0x1edc15d88350f5a) (w 0xaec41a47ad805e 0x1eb429387b79252 0x1c7c2dc8a2304c6 0xcb41318779014a)) (q (w 0x267a052c367065e 0x9942f0830f0c42 0x2941a987d5111e 0x296198832d06ce) (w 0xd4e1e9862914a9 0xaec4384367954a 0x294293c745055e 0x18642358210814b))) (q (q (w 0x75400b42118836 0xbe435f45b9839a 0x60412646298bae 0x93623182828303) (w 0x105e2f08323082e 0x145235fc1d903d1 0x1794187894f1302 0x1d1617c8b208e3f)) (q (w 0x6042c285890421 0x1c2c35d8a4b0cb6 0x1ddc3c1877d12b6 0x182c2eb84c90c52) (w 0x3543a288108303 0x123c21d42118162 0x20440c089228e17 0x5a40f08361131e)))) (q (w 0x21dc0798aa3052e 0x24541088971050a 0x182c131865506ca 0x20cc3e188d70bca) (w 0x606509870b0c02 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281455228),(1,14499438098204019703812),(5,128657491853445),(6,9076667379610173989008),(7,6899897517021596057628),(9,128657491853459),(10,128657491853475),(11,89070240825456),(13,1703885825068828578298268649365510),(15,128450877253388956818538501),(16,974901),(17,972865490711134341),(20,972894631594500229),(26,139652339007607),(28,12618104422856315822087),(30,9664798852),(31,1144049558168723591),(32,7859042642662542950520),(33,1753287),(39,9445872513898734166197),(41,116561924366468),(46,1582216129874555527191914881269764),(56,76775054659769703767384217),(59,9261323968782303264931),(60,13023977843319620141144),(61,7969817698090406273160),(63,1144037463540572278),(64,846777347407585433),(65,95668115996806),(67,42706581435730125942261988743508361257),(68,106390194929471083826782225),(70,9445872513900344737957),(72,609131788074976341059878158473),(73,9076761955202617335960),(75,77380661371280285484114054),(78,1153061708850094270),(82,4722938486755928039448),(84,871548477452536442068228349969),(89,102762974726248130400165907),(91,12544182333623511719955),(92,954846687443263509),(99,9002826357369283428392),(115,1657395039200706639),(117,8154023897059201384501),(120,819754649997312054),(126,8377477000597060416286307802914836),(128,64986884071755370049175686),(129,58035302341031319535329309),(130,963870386419851410),(132,114852675792889672456904781),(150,123158187999273),(151,139654017663153),(159,3925393960230403081482054938404299856004227101),(160,9002970478057266520217),(161,871548476862200092713994657813),(162,703177749821822150881258446868),(163,25942680003081725013854013281011702741382419578886),(164,94566120595500),(165,2596457951152867254853227287904276),(166,29246525160310897252075375594937253941),(173,115457138711704186634117151),(174,115457138711701983651422231),(177,124826276785104381853261853),(179,534854781217937638013594124424),(180,7047399417517008142484),(183,5132058769975608963070626299584646),(186,633902378359595186578265948374),(189,1022575349041176433238810968114),(192,2040764575523284659188402526362277120561389630),(195,1139511323186667673),(202,3088713),(212,129756667682949),(214,130869835760325128897200163),(218,57430913249740348370223257),(226,65978281762897),(241,100067236470951),(243,7121267459704650645638),(249,9076653868809412706424),(253,105565331554345),(254,8670771450496058425507),(258,14794640053176776130566),(268,10920972417035967692808),(269,138547123134529),(270,103371053355536372497842243),(271,9060687925),(274,16912392245),(276,12214247465),(278,104465887019171),(279,115457138711704186634616879),(280,742798178566701107933872422941),(282,4362526760),(285,860285397108031651),(290,742796666782169733297973993489),(294,73751411787513494410305656),(296,139101375668388),(313,113643749955258445950885973),(315,12214804533),(319,103366241058964),(324,9076766458802244731033),(327,1148518522240098457),(329,104465886920854),(333,139646634795129),(334,12886376568),(335,12886392885),(336,12886392897),(344,12080586817),(358,3137913),(359,102816485318804),(362,76473782570669169008353458),(363,871543943390394555002683662368),(366,17047224446),(367,837764099160416317),(376,1148553160681898150),(386,58337570702943275355152518),(393,9445872506202152722589),(414,1148548761762881719),(416,7121289991997915218074),(417,1573046),(424,12886376512),(425,581889249377378466800635969682),(427,115457138711705834492715070),(428,1148524020133937302),(430,76169005158798428195463285),(431,864796144299327633),(433,1098995420825493667),(435,31572978455940616733660362287638347922),(436,14228553845),(439,12214796341),(440,1053962173263577112),(449,89070240825411),(450,31058203380799044118089469299689727936318880743430),(451,959370086871089305),(452,68727530692653),(454,887298196832829572),(455,109412279795844),(456,950348591616016516),(461,1459208065542299652),(462,66498484090639526938181777),(465,117110606307475),(467,2656650927478499573766),(468,21878194247),(469,9445872513900345123004),(474,99135496273106796059893777),(480,33854018603825024037568558),(481,819754649057902646),(482,923326993851793540),(485,1139539363417989148),(486,106390194929471083827011616),(487,986377388634980484),(488,1058434982672908420),(490,128657491853447),(492,1148557006153941175),(493,102762974708232082422341652),(495,128452353245149422426816524),(498,871548175221081539510715220041),(502,134154177249421),(508,14027423888),(509,139105066909816),(510,77682560577619534917410966),(511,18445188617121266254634220855740317702),(513,2576128492272047016320048250077190),(515,871548477452536439869004161056),(516,9002970490701515751464),(518,871548476862227118710610698257),(522,105565196853289),(523,9334867750697733136504),(528,103367511445551387431854150),(532,12544200349672429494291),(535,981902380739747986),(538,12544200349672429617172),(541,7969961814379872854136),(542,869299743725060230),(548,990910679573102740),(552,869294244891959444),(554,15975632544290010636324),(558,1008905833407463520),(561,815240603264786552),(570,117657945710681),(573,869298644078395420),(578,309519165960682791220285775897),(586,1139548708125474840),(588,314474553190503139324983738416),(589,1157564200911495232),(592,963853891261898837),(601,871548477969045275582340399133),(604,83571004416024),(610,945824880326280696912057032766),(630,2596457951153937301134535438377045),(632,774690062797316140),(634,1139539363417989240),(635,111225898279994891749105712),(637,11363757331797655191572),(648,1008928926708973726),(649,5152341173534742342002605238239382),(650,99516876472360),(651,1144036915530088606),(655,604179726793328692407116701842),(657,8053596185),(659,1474625),(660,32040186972370535933067268),(668,12282257558),(669,139654017663150),(677,76776087713454534363152544),(681,234973840395912376422046390803157348393671558875545618),(682,99517815881848),(685,124826092376219787239112746),(688,1153060609606557869),(693,114852675792886373519163437),(703,945824880326280696911855312951),(707,153826074712310752356334116195437035700228),(709,1139510223138218132),(712,1008923978503233625),(713,73751153402462929714389016),(726,14130782487742193238104),(731,124826092412252981700476978),(732,99516876472432),(738,1112492474201514137),(760,4237315833396711931479075551540147848564834310),(763,123153423269953),(765,604172472057675255531837767828),(774,869290396399935622),(780,2576128491667288936085706539925510),(788,114852675792889670577692701),(795,14020102025498287898684),(797,9003002016999425630355),(807,1153060608667254972),(809,604181237950387018668943917188),(815,14093889002892771967038),(816,103367511432038939215175702),(821,1153061708313116862),(822,13872528070710125060181),(833,9335106465120168443968),(841,138550545686645),(842,554653963791872817214786781280),(849,141304291393633),(851,63145226135999178799854289615189409812),(852,1139531116543770772),(853,14647012050793696116740),(854,106179065807071620372715647736749119029252),(855,105565196853312),(856,9002984002601855787156),(857,126033652970105136648265733),(858,14056995511447355031640),(859,9076766462650871070867),(860,14610172612439680614406),(861,3449173),(862,103366240927877),(863,10921224619164856254472),(864,314470926191611300160465256496),(865,128451984121095870547787811),(866,14462598659850004201478),(867,130568490019389275818967082),(868,114852675801898521180471356),(869,387348603703902224),(870,1098984424501321892),(871,106115020243117),(872,7121258461851176763416),(873,3219739),(874,275381985928689197142699504272834319026922810180354054),(875,3547421),(876,1098981675453816996),(878,3481929),(879,3481969),(882,141300130111585),(883,3547433),(884,2531629),(885,3481901),(886,3547437),(888,3416373),(889,841834289141892126078793064477),(892,3547445),(893,3383611),(895,130870721258093759498174490),(896,106115422920868),(897,89070240825423),(898,9002826357370357227653),(899,15200693644017347231832),(900,2892097),(902,3219781),(903,14499618272979467206722),(904,3252551),(905,7084364964907732607040),(906,9003002018649833939091),(908,3449161),(909,3514697),(910,139100771754132),(911,1139513522209890344),(912,14610298737421724516418),(913,115457138711704186097770583),(914,9003002018649834406021),(916,12544330953511867547668),(917,2596457946921479298736985873817625),(919,68726791970856),(920,3383639),(922,3449175),(924,89070240825416),(925,774708206148550700),(927,12886392873),(928,3514721),(929,89070240825384),(930,2596457951152682773895093099405332),(931,1144003375592931454),(932,729668911339962396),(933,1765472634030342190),(934,4686035998007800537148),(935,106390158108042179981795401),(939,963859390498111574),(940,810737003167514676),(941,3023201),(943,3121467),(944,864780198695960640),(945,819744202422255670),(948,940890650663461769656903933992),(949,89070240825464),(953,729666712316706840),(954,1134996176338190460),(957,1008895386771816544),(962,1693422187489009751),(963,954852191243370580),(966,963886882651070610),(968,837753101695270953),(969,38690238400107759884599316),(971,2596457951153937301134534364561468),(975,1053962173800874068),(979,837758600931737658),(980,9335106466769972928608),(981,990909029164671124),(983,9002880403315805626521),(984,58337570675921678262050950),(985,129756667871396),(986,9371698170855431282807),(987,16912449601),(989,1126035161068748978),(991,140203572158634),(992,1130524467246309524),(996,97318457409695),(997,111225898279994890608025641),(1006,102762089264516543759417349),(1009,2596457951153752739106110197735453),(1024,128657491853432),(1027,9076622340864248823952),(1041,940873120169152685510756892701),(1044,103367843595034403728433174),(1057,869292046472691846),(1060,77380587377132909221904518),(1072,846789374619841371450957774870),(1075,7121267469050499432582),(1083,99516876472440),(1086,2292174757820739162940200003551238),(1089,77380661164108104548483206),(1091,117659958976631),(1098,1582186419313723367543556622385158),(1101,70730204146705234585125013),(1109,1098981675319402643),(1112,842272646053068840),(1121,1098981675319533731),(1122,815240602996113436),(1123,1053962173263904832),(1124,1053962173263806516),(1126,74356907723996135383285908),(1128,285858029665083915738347426710799560954318923168350214),(1130,98966248038424),(1132,128657491853424),(1134,139104127500408),(1135,1153060609606779068),(1139,66527970402389),(1144,9297996777242667491372),(1146,851279839267979292),(1148,77380661420819881385189510),(1150,100617327509624),(1152,9408947497254717448375),(1165,1008875043323379757),(1175,12886392967),(1176,12080128055),(1177,83570937225257),(1178,3088693),(1179,3121529),(1180,114852675792886373586272315),(1181,3449141),(1182,119988322805682997972582406),(1183,77380587633871627314798773),(1184,2150158270771006118228631549427716),(1185,3416405),(1186,3416445),(1187,7969961814379671527572),(1188,584378427639960483573290868876),(1189,3514709),(1190,309517654212945821691847933972),(1191,139100771754148),(1192,100065759666229),(1193,115457138711704185225273406),(1194,16980598910),(1195,1126034061691338930),(1196,3449209),(1197,3383679),(1198,94906395879884483602112562),(1199,589889),(1200,9076653868811560362131),(1201,3137905),(1202,3121521),(1203,968391031162069145),(1204,21270000932261458332952081026184249412),(1205,3121505),(1206,85770027671580),(1207,10469515292),(1209,2150158270771006118235229424582662),(1210,945824880326280696910781571127),(1211,3137889),(1212,21270224100671354684636769964616515664),(1213,7859114700806403817619),(1214,113945981302062516437450832),(1215,8634058123374821933128),(1216,1098981675319369875),(1217,7859128224799693914259),(1218,4103509998749566675668713971934376837274386438),(1219,12617949347),(1220,21270183535851542844432479982553694220),(1221,815240603264786472),(1222,1148553157460549782),(1223,1098981125563588761),(1224,54710276654191183882387484),(1225,76170591646364754343493792),(1226,846776247359053957),(1227,115457138711690440658632763),(1228,14093889002891697963059),(1229,114852675792886372512530491),(1230,9445881522748867313884),(1232,1139510223473844388),(1233,1148518522240098454),(1234,386269332112014665571836854288),(1235,12544339963460102823956),(1236,1107991623756079254),(1237,309519165554800378403080085529),(1238,1720445434923180094),(1239,604182445953955005702612222048),(1240,1053962173263822902),(1241,9445872513900344877244),(1242,130870499888153826834022420),(1243,9297996750854388424749),(1244,1098977825887821971),(1245,94905362591999278646181930),(1246,1139541012483833908),(1247,9371761230047717007486),(1248,114852675801898521180602428),(1249,103366240968837),(1250,9003002020299303198916),(1251,128657491927237),(1252,116561924366477),(1253,777463219122592087540249108499),(1254,15348267596606889189461),(1255,9371792765690469040254),(1256,470474041341850409802881228946),(1257,815246651317002393),(1258,119859250946199),(1259,128655344099495),(1260,959370087005331604),(1261,103371385356380809277882390),(1262,1143983582705623129),(1263,846776247694762132),(1264,109413689352324),(1265,234990100538392385368650638242613601571246093445054476),(1266,102762974748767778006278164),(1267,66498041368780108373065868),(1268,968378385771675801),(1269,7969961829224420925593),(1270,762606125262411080699866152969),(1271,139650191532151),(1272,70730204146705235658973346),(1273,115457138711701986202050622),(1274,532505),(1275,17046896766),(1276,609140250740203617594375454867),(1277,959370086871089309),(1278,9003002017000365596820),(1279,9002857884217955745925),(1280,76473561061106101211512985),(1281,871548477452536442067221741593),(1282,871548476862218111511825719321),(1283,1098981125563760813),(1284,2596457949340253378758220030902320),(1285,10201079832),(1286,104465887019158),(1287,2535603290470436162648534027829268),(1288,134151425335365),(1289,123153826103361),(1290,10201079849),(1291,9002984002600916377748),(1292,7969952814327443783828),(1293,139103993299132),(1294,83570937208873),(1295,2596462902913983739669896105541680),(1296,304928560186176601732599363992270003109894),(1297,7010609525357037166739),(1298,470474041194289965263106277420),(1299,114852675792886372848066589),(1300,871548477452536443167740338208),(1301,3088753),(1303,128657491853352),(1304,102763159301777457710538772),(1305,123153423269941),(1306,10201538613),(1308,65894427000194634572046484),(1309,98964099899417),(1310,8120762421),(1311,945824880326280696910781620283),(1312,113643749955258445950787657),(1313,6752228991040648011912),(1314,103368729025237493704482901),(1316,9298154428528259072029),(1317,115457138711705835902058558),(1318,14020102025496744124445),(1319,116556353445913),(1321,2576145827663652890332513010057222),(1323,115457138711701987275530287),(1324,115457138711701986201788447),(1325,8121090101),(1327,14093889002893577470031),(1328,1139548160517701820),(1329,1139548159443697837),(1330,12544308436063486500884),(1331,619044377583409274917980520580),(1332,1657395039200469040),(1333,1098981675453816980),(1334,1139514621720789020),(1335,954846692007116841),(1336,815240603533221912),(1337,864774699459354648),(1338,115460643597584540124495934),(1339,684613669787181080),(1340,9408947469215358951590),(1341,1148524020133961894),(1342,1134990677303566377),(1343,9445881489759759949984),(1345,815240603533221972),(1346,819738703185649688),(1347,1053962173935091798),(1349,115154464377298079441371204),(1350,9224480056518225862803),(1351,846776797651771446),(1352,846776246821290012),(1353,6678496064539347533868),(1354,103366240927788),(1355,869298635421351964),(1356,2596457951153752811156005775056937),(1357,2596457951153752811172501670821936),(1358,1032480683002407275170045272084),(1359,7121294495048188510236),(1360,887309743919513732),(1361,1107986125795147926),(1362,128654404575399),(1363,5071142201107727433211534411751570),(1364,7969952806079965593734),(1365,12483207226),(1367,9003002018649834152084),(1369,1058441031262027910),(1370,115457138711697588155506771),(1372,111225898279995991260733488),(1374,2576170576490284032236265043787782),(1375,9003002018649968648388),(1376,103367511432038939215175750),(1377,5152341163862155049332072556773526),(1378,837764649520873530),(1379,9002880403315805757604),(1381,21270183535851542844599138460688384080),(1382,837760250198573100),(1383,1022577162761974262409185632311),(1384,114852638899398226503106620),(1385,21270183520995355678787338493151780905),(1387,113945981437187549299572796),(1388,93092785762510957579747364),(1391,9224480056517957402771),(1392,777463219196379063835288641562),(1393,2596457942085776020265824321568788),(1395,959372835784401053),(1396,7969714099905612611716),(1405,9002880403315805626516),(1407,5152341163862155049332072019951779),(1408,115457138711690440658608183),(1409,111528129788949442427977820),(1410,9445881518896750977135),(1411,135252212596871),(1412,116561924366485),(1413,1107986125593821343),(1414,999917328065290387),(1415,9445872506201146138781),(1416,1474585),(1418,1107991623756079270),(1419,9334899274795613192332),(1421,972861642219094148),(1422,114852565058374337016070204),(1423,1099008064604971141),(1424,2596457951152682773895092763861012),(1426,1098981675319451796),(1427,100063678742553),(1429,990909028023566469),(1430,9076622340864584392851),(1431,1098978926540390548),(1432,869294244891959449),(1433,846776246755074181),(1434,73752444958323253211209881),(1435,9408947492307116638386),(1436,9002857885317668774041),(1437,1139544861915512996),(1438,1139539363417530488),(1439,141304157175905),(1440,940873120095352198418110316589),(1441,1139514072100151444),(1443,5903647236803349577860),(1445,74356870862035934738677880),(1446,434201),(1448,1144019870683160640),(1449,7969714099905478402181),(1451,130306759041144),(1452,1139539363417227292),(1453,9076766464300406988953),(1454,139652338999408),(1455,869290396399902854),(1457,16442687608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8460b481e106c1 0x21dc0ef894f15fd 0x180413180cb08c6 0x2a8c10882968e17) (w 0xa1443b821181e6 0x24a4300870b0e3a 0x19541b281810bca 0x14e44c5418184c6)) (q (w 0x1c2e24780fb128e 0x2c406a87450fe5 0x1df44ac8a408e8b 0xd8416088f50c52) (w 0x2a8c14b816903c2 0xa14535851501e6 0x19541b2882d0e8a 0x18042f285d304c6))) (q (q (w 0x98c38541698c16 0x1d0c0ef8afe8c53 0x98c06c80cb0a2a 0x84428a470b8c02) (w 0x20d438f870b050a 0xd94300862902d2 0x6041318a130caa 0x257c0c082bb0bca)) (q (w 0x29629380a51416 0x20620b4c73f1065 0xa820c0c29f03f6 0x29605281fb86ca) (w 0x29433e86811245 0x258c53440a593ea 0x2c4bf421194be 0x26443fa429f8026)))) (q (q (q (w 0x2ce44c0828101b2 0xbdc16d859314d6 0xa22150c26305f2 0x3c16742898c06) (w 0xbe443888531146 0x164e3008294801f 0x18a64d089811589 0x21c2385c56514c1)) (q (w 0x173220bc853082e 0x98c07847458c02 0x78e11b81e281e3 0xbc211bc3170b89) (w 0x17e404e42f18bf2 0x17162fe898c813b 0x1ea23bcc5dd1675 0x19dc1ab47a989b6))) (q (q (w 0x1eb618b8a8e86af 0x2402116c26d0459 0x4ec08149018bfa 0xee01d83a68207) (w 0x281a1d3c5d31461 0xba44a6495f8bca 0x24e1368092929b 0x1bca411c6771045)) (q (w 0xd7434946f38bb6 0x258e2e98a4086bb 0x7ca28fc4230a3d 0x180c5a541f38c02) (w 0x1f8e34787e292e3 0x13b2204c5e30811 0x17840b744ed8d0e 0x25fe1368afe82df))))) (q (q (q (q (w 0xffa0b9c1730bf5 0x19d42f843f787ee 0x17c64d688d087ff 0x2d6a1b1c5e306c5) (w 0x72c12845fb8c06 0x40e1b2810284a3 0x24a468c26512bd 0x11a437940938c02)) (q (w 0x13b62eb84ec88d3 0x18a236ac67f0da9 0xb7c08182630bc2 0x40e09d82db05c2) (w 0xb7e408818710e1 0x2072314c47d1089 0x32c39c42e185c2 0xa8454c88528de7))) (q (q (w 0x118c20585e5059e 0x123c29c891d11d2 0x24a401a843b01f6 0x5ca150c5a70b3e) (w 0x118c1b082cf8bca 0x3ec551853903c2 0xd94131803513d2 0x1c2416b495f8bd2)) (q (w 0x61625e818506d6 0xb5e05285eb0fd9 0x223441982a112bd 0x84340865510e2) (w 0xb5c05285eb0be6 0x24740c288e88543 0x123c0818249065a 0xb7c20b89e902de)))) (q (q (q (w 0xfc0c380350876 0x1a0432a836504c6 0x2942f580210bd2 0x17cc44682a105ae) (w 0x17ac43880a50bd6 0x20cc15c80a50042 0x299a01fc0a50bd6 0x1e32081c00b002a)) (q (w 0x10c2a6416f815a 0x6d2150c5830493 0x6d6429830b144a 0xae605785c3100d) (w 0xa1216bc03f1245 0x1ea185c0d903aa 0xa1443b80f30122 0x179448580dd0922))) (q (q (w 0x2463f6826305ae 0x242c01a848d00e1 0x19541b2809100fe 0xd630087ed05ae) (w 0x1c607180d10ee5 0x1ac2048c0270239 0x1f145548877084e 0x22342f9807f0922)) (q (w 0x179c32a8365006a 0x1fb416b890b01ba 0xb5e06d8b52806b 0xe321b5c9c7088d) (w 0xd429340338066 0xe8406d8448806b 0x1a06498888c8877 0x1f8a020c0cd0081)))))) (q (q (q (q (q (w 0x77c3a4470989fe 0x1c2630587088f1b 0x201e07180d1002d 0x24c6132830d13f5) (w 0x28ba4afc0e30e91 0x18ac2e6498b89ce 0x12d420e814a8c57 0x3e17b800e896b)) (q (w 0x3a01ac5230069 0x1daa007c2e305e6 0xdaa179c0e301a2 0xdae2e3861d0c3e) (w 0x484280899915c1 0x98c4f445238c2e 0x26460648158931b 0x29601a85eb0149))) (q (q (w 0x22c21f4c3e91391 0x20d43f982f701aa 0x20d4171881c9163 0xbdc4db42e39162) (w 0x7bc4dd42f791e2 0x157c55248b184be 0x232c3dc897291e3 0x179406f89fe8f73)) (q (w 0x1a343448922933f 0x26865ab88528d1b 0x23ec40083d712e5 0x1ee24d6c8d70f86) (w 0x4c08147b991e6 0xd5414a410387aa 0x17742f28872936f 0x128e25185169393)))) (q (q (q (w 0x1d1a4fdc1cd14cd 0x1ada503c0df019e 0x103c2f846b784de 0x98c14a4a0b880a) (w 0x6bc0d982949427 0x289631285cc8367 0x262a516c6230b99 0xaf425c498b89aa)) (q (w 0x207c15f87d89463 0xaf44004a379462 0x231a1b8c8c706e2 0xaec4c54a41945a) (w 0x98c2f38a41166e 0x139c26a85fd15ce 0x98c59b88009317 0x262c27384d50bfa))) (q (q (w 0x2c1c0ea89fa9317 0x171c21380e1050a 0x17f42f382631316 0x20fc17688929317) (w 0xe4217bc2f7117a 0x28944e349fb839a 0xcc213844f166e 0x179c142898b039a)) (q (w 0x17f41318b0701c2 0x27ee0ea89fa944b 0x2c1c512844f084e 0x98c2fe898b050a) (w 0x1d824c5c0e10bce 0x73420488770576 0xa0c213831703aa 0x3842f387ab089e))))) (q (q (q (q (w 0x24bc1c644098a86 0x26e413387ab0742 0x3842048b31050a 0x462204c5e71316) (w 0x1a1c3cb411982ce 0x89c55e41678986 0xea113c6590cbe 0x3be22c845701de)) (q (w 0x1d8222cc6210c99 0x105401780d1039a 0x196a32cc81f1176 0x8ae19a82c30456) (w 0xcd640f82b51175 0x6c4165823903fd 0xd0204ec7bf013a 0x6c6188860d03f2))) (q (q (w 0x181a0fcc31911a9 0x57c32e42399456 0x26da0afc337058a 0x9ac2c942cb8bfa) (w 0x164e2f587968683 0x6da306ca310069 0x2514353465f8406 0x18da353c5d71286)) (q (w 0x251a3dfc56f0602 0x7444e9492f84c6 0x274e2b78a9a936f 0x2a62512cb5100fd) (w 0x261c3b04a418816 0xc343fe4a479156 0x2f605e87dc94a3 0x1794186899f148d)))) (q (q (q (w 0x267e30885b68fbb 0x1e0405d894b0869 0x291a52ac4c90c62 0x20fc1908a9501be) (w 0x15fe30b857e948f 0x111a52ec5c30205 0x2c009838d0722 0x21aa1eac3d5002a)) (q (w 0x2ba252fc0210bda 0x48c3564a818046 0x185c16289bb0242 0x25861a589608d5b) (w 0x2a26261868b0f7d 0x83a547c34b1319 0x70412382790dd2 0x6ec0e189408dd3))) (q (q (w 0x2a962fe8b048387 0x9a413383a10ec1 0x113428c8a25145a 0x139c26a88c70bfe) (w 0x3842f3848d0896 0x123449782b510ba 0x24be15a885d01c2 0x3842f384e713f9)) (q (w 0x1634352817493fb 0x5d62fc88c70c46 0x27f40ba84d50811 0x24bc45a85ed00fe) (w 0x5d615a885d0a32 0x146403f898b0685 0x22d42f682b510ba 0x5d651b81750846))))))) (q (q (q (q (q (q (w 0x217410385e5148d 0xcb44ae4409856a 0x741cd46a5815e 0x20fc2b788b8803b) (w 0x1a921cdc8bd0812 0x16ac45a82970856 0x1bec27687850bd2 0x18c43be89590eee)) (q (w 0x174425d86870c22 0x7340ea876101e6 0x26dc13182f7050a 0x22cc45e88930e7e) (w 0x28dc06a839b02ea 0x5d615a885d0bca 0x1f7217bc9370c6d 0xad442e817504ca))) (q (q (w 0xe6e01d845a82eb 0x6c618881b102a9 0xc46162875f0c65 0x52a204c3370a45) (w 0x290a22dc5a70b52 0x13241d345238196 0x19c431780868c67 0x1a9625e8a04810f)) (q (w 0x7a3afc0e304fd 0x12c41fb4047808e 0x195c2c2851d0a42 0x1f761768b4087ef) (w 0x1f2a497c61712e9 0x9a44c147cb8ade 0x25d6353876692bb 0x260e211848d0895)))) (q (q (q (w 0x27f617e856f15a5 0x9e225ac60f0969 0x298a307c607126a 0x89c2cd4935863a) (w 0x1484206817d14a6 0x12cc3a784ff0982 0x12ec4cd417d8816 0xcfc13582d0844f)) (q (w 0x1036238886085a3 0x186c1a5869b0cd1 0x18443ee4a058bfa 0x17643498870944b) (w 0x140788b06945b 0x87c3d140058f4a 0x1e9430080050f8a 0x14155879a800b))) (q (q (w 0x87e29d854c800b 0x2b423cdc5e1127d 0x17ac01a47a3928a 0x1600287c48f4b) (w 0x283a3e2c68512c5 0x18e22d7c5af0b6a 0x123c28945b5934e 0x144e30189eb01f6)) (q (w 0xf5249fc2470b2d 0x1ea628c84910f52 0x1daa22cc30f08b1 0xfc00b49eb857a) (w 0x177c3d44a438f0e 0x19543d2807f1486 0xd941e283cf07a2 0x1fe00289eb0ee6))))) (q (q (q (q (w 0x1d8c07885fd14cd 0x56c28e47a9800a 0xbac356415b8a02 0x1ab615588308a03) (w 0x1404149eb9116 0x10f6002843c8107 0xc120a6c0050299 0x141e24305800a)) (q (w 0x1ec600287b0878b 0xf421c8c0050721 0x141e743d1800a 0xe36002838c879f) (w 0x2122421c0051085 0x145334849800a 0x291e0028aa89487 0x220a433c00510cd))) (q (q (w 0x145594883800a 0x2a860028aa094cf 0x40204bc005012d 0x1447c4101800a) (w 0x79e00281e691f3 0x194a554c00516bd 0x140194653800a 0x27ee00289fa8067)) (q (w 0x2362002c0050361 0x255a0d8c4e509a6 0x177c50049578846 0x2ac652d886e955b) (w 0x5e06c8981002d 0x208e2ec82ff1045 0x9e2559c0dd1305 0x3dc1494ab785ce)))) (q (q (q (w 0x28ce519891c9577 0x17321d5c5dd0755 0x140255ec60104da 0x3644d74ac59162) (w 0x247c519886d0bc2 0x2b262468946935f 0x27fa185c2630615 0x26bc35e49ff81b2)) (q (w 0x17844c089870ef6 0x247c519886d0632 0x22dc41782bf0fd2 0x11322fbc91d0bee) (w 0xba449c46bd8066 0x24e607b8a80923f 0x1248fc5d9123d 0x1ec442182130252))) (q (q (w 0x4a633986c8800b 0x28cc43682631419 0x32c29c877a8427 0x28823bdca3310da) (w 0x292c2b5848d0432 0x1b9c4a289070cb6 0x1d9c26484cb12b6 0x181c3cb87650ee2)) (q (w 0x20bc0dc8467008a 0x1dec14281170226 0xd1c21e8aa9010a 0xc2c4068213065a) (w 0x233c3de85e50f5e 0x17ac30585d1109e 0x98c1ac89210ce6 0x17dc519886d123a)))))) (q (q (q (q (q (w 0x203411b89a88427 0x84c1768301113e 0x28cc436884f0bee 0x21b418b80808427) (w 0x179443640819466 0x246c50742199466 0x241c2c884c90836 0x21b448e80b101ba)) (q (w 0x84c07d89111466 0x17dc040880d0602 0x67c4334237909e 0x8dc22e82848997) (w 0x84c07982630432 0xb4210cca3310da 0xcfc18182cb06ce 0x1844305889f1242))) (q (q (w 0x3dc04082190c12 0x98c2fb821301e6 0x20bc0968a3310da 0x2224155882e8103) (w 0x267a040c91d0102 0x24dc3e2412d84ba 0x18442e886850fba 0x8660ef81b68427)) (q (w 0x2043f482bf105d 0x77c53c4081923a 0x13242da42378bf2 0xb464a289430602) (w 0x17121b3c26f1659 0x77434a445d81e6 0x17f41ac8a130216 0x10f41bc8a230d42)))) (q (q (q (w 0x18bc4c9819f1552 0x20418a82630bee 0x268c2a5456b916e 0x210c0c780f70692) (w 0x222413183150ad6 0xaac3f4886d116e 0x247415f82b50576 0x20bc04085f70c5e)) (q (w 0x98c18a82828103 0x24072418f8bce 0x1a4447b40098022 0x152e15a88fa81cb) (w 0x120c348823901cd 0x181c0ca83b081cf 0x8e62a58826832b 0x54009800b0e05))) (q (q (w 0x15ae34f80808a97 0x2020cec19d0101 0x1a6404045918d3a 0x136e26d80808b6b) (w 0x202248c4910101 0x1494040452b8a56 0x138e27180808a4b 0x2020ccc1990101)) (q (w 0x137c04044dd89ba 0x1386270808089bf 0x20226cc4d90101 0x1424040450b8a16) (w 0x143628680808a13 0x202209c4130101 0x122c040448f891e 0x68e0d180808917))))) (q (q (q (q (w 0x202266c4cd0101 0x134404044cf899e 0x141e283808089a3 0x2020c9c1930101) (w 0x69404041918322 0x6860d08080834b 0x20229ac5350101 0x14bc040452d8a5a)) (q (w 0x14c629880808a5f 0x1442040c5330101 0x146427745118a32 0x13ce28c84f289df) (w 0x1a82249c5190925 0x18bc51645198a32 0x17de2f9892e8a67 0x6122bfc5f30afd))) (q (q (w 0x185c0af41858d2e 0x8ae30b822a82bf 0xc4234ac5d913f9 0x17d407743118c22) (w 0x1a5e1758ac481df 0x19344d984cf0a95 0x93e12788268d33 0xaec15e871f0fc1)) (q (w 0x93c10886171132 0x1e9401a867d11ee 0x23ea33ec23910ca 0x1a7641388810556) (w 0x91c10885eb11f5 0x1a7413186cf108e 0x219441388f70c2e 0xafc3f042118472)))) (q (q (q (w 0x75438188fb1302 0x261c1088899129e 0x219441383190bc2 0x19e447d42118472) (w 0x19f445788f70422 0x39607284da8423 0x15d447b80e70d31 0x19c4073c64b0aca)) (q (w 0x178410889030c36 0x174c470823910ca 0x19c432680e511de 0x186c11c88650bc2) (w 0x39a072c2111206 0x186c11c88650bc2 0x23bc2e982111206 0x28ac4b140e791c2))) (q (q (w 0x126c47b824f14d2 0x84447088ef01ce 0xaec41340e581ca 0x93e108849b01cf) (w 0x193426985750a95 0x39412789b30c96 0x186c11c88650bc2 0x23e2072c2111206)) (q (w 0x240c30d88af0936 0x3942f788810422 0x14e43d4424f91f6 0x29ac07d802f0196) (w 0x220436c89f50fc2 0x17b42f787b9049e 0x1b403588fb01ca 0xefc1de83b900de)))))))) (q (q (q (q (q (q (q (w 0x186c11c88650bc2 0x23ea072c2111206 0x39418c88af01ce 0x193a072c23910ca) (w 0x264296421189be 0x8e443240998a5e 0x1f8415f8826849f 0x14b63df89a48937)) (q (w 0x46a073c0e7115d 0x126c47d454b8346 0x374523867d8922 0x219441382bf0fc2) (w 0x251429646998472 0x1c543a984ad09ba 0x73442387030f96 0x1f8434c81d503a2))) (q (q (w 0xfc43428827057e 0xee4037806d00d6 0x39447f83bf077a 0x19f411c88650bc6) (w 0x45a296c8f711f6 0x120c0ca467d8346 0xfcc1f8839311c2 0x23fc29686870ba2)) (q (w 0x115c479419581ca 0x38422784190846 0x146c25684c3100a 0x1d943b787310e82) (w 0xfd41f983f10c0e 0x23fc29686870ba2 0x2cd43f040e181ca 0x119c23884870f72)))) (q (q (q (w 0xee4037806d00d6 0x38429683bf077a 0x38612785e3032a 0x1f8c4578a8f0935) (w 0x23fc2e883f50906 0x262c4d288e101ca 0x219448187b91102 0x842f585ed0bde)) (q (w 0x1b403580e10b4e 0xefc1de83b900de 0x1c0a070c8fb0a5a 0x179413189610616) (w 0xad415d8865115e 0x182c2c9419591f6 0x38447785d70ce6 0x93e47d80e511fe))) (q (q (w 0x93c48182370329 0x1ebc4d284c90602 0x211c41382bf0fc2 0x1bc036806b0d9e) (w 0x23fc1df83bd0772 0x23bc47d847d01ca 0x98c30085e501c2 0x39c470823910ca)) (q (w 0xaac413406b91f6 0x1ae47d806b1102 0x1a1c25d89750c0d 0x1e5a036c4790ba6) (w 0x284421a406f85de 0x386264894305a2 0x1732072c3c700a5 0x210a073c4a70952))))) (q (q (q (q (w 0x6561bd83810692 0xa7a11cc01513e1 0x93e30e861f0af2 0x75a1dcca3d11d1) (w 0x1ecc327802f063a 0x113c44d80090af2 0x171c2ee84db0ad6 0xef630e861f138e)) (q (w 0x1021dfc2b50fd9 0xdac227810f0a72 0xefc15a822909ea 0x187c4e385c70bba) (w 0x12441b540418c3a 0xef62ee84db077a 0x1dc40dc80b11369 0x139430387b3089e))) (q (q (w 0x120c12d82e70af2 0x20cc40e8a2f0baa 0x1774010867f0082 0x271c4aa86210b8e) (w 0x248a020c61d0c3e 0xef40208831056a 0x10613a83b90276 0xef63f982b51021)) (q (w 0x28d41dfcb110fd9 0x113c06b83f184ea 0x187c4e385c70796 0xf2e1de85dd0c3a) (w 0x1061e58b4d0081 0x4c00a800b00fd 0xfce2bc83cb918e 0xbc00584e5089d)))) (q (q (q (w 0xfd630f861d0b8e 0x7341dcc3b910c5 0x187430f89c70f66 0x3441dc4457849e) (w 0x1ce400984e5089e 0x93c3d983f508ae 0x187c4e385c70bba 0xafc1fd424f8c3a)) (q (w 0x1044648a01092a 0x54517807f0ec2 0xfd44aa85c90026 0x177430e861f138e) (w 0xd402088ba8773 0x216222bc95510e2 0x43c14c84878556 0xc740eb81af0012))) (q (q (w 0x17042e48041063e 0x9f422b836b07ea 0x171c1dc84e5089e 0x177430e861f138e) (w 0x113c13e8457082a 0x271c2e383b909ca 0x262ee861d0c3e 0x171c22782bb0cb1)) (q (w 0x139430e861f138e 0xf1224ac5dd0772 0x1b0224dc1cd01a2 0x13fc42c85830666) (w 0x10c43585390a9a 0xafc3e9848d021e 0x9440d78839048e 0xdac12789550b82)))))) (q (q (q (q (q (w 0x21bc310885b0ad6 0x10429f80090c9e 0x1394227849b092a 0x271c1fa83b90b8e) (w 0x262ee861d0c3e 0x334127cb110fa5 0x12540208009078a 0xfd42e3844f0936)) (q (w 0x177430e861f138e 0x207a004c3b909ca 0x2440c80410562 0x1394227849b08ae) (w 0x171c2ee83f50772 0x2630e861f138e 0x231c02082811379 0x4c00a800b00fe))) (q (q (w 0x242a285790c82 0x18742e485dd138e 0xa02004c9550c3e 0x2c1c685450c82) (w 0x17242ee8013002a 0x25fa020c61f0c3a 0x1cfc065838d03be 0xafc14083190fb2)) (q (w 0x18842e085c90576 0x15e42a280310c36 0x207a020c5dd0082 0x1044aa807f814a) (w 0x17242ee82810632 0xa1402080091056 0xac4020c5dd0b92 0x9da128c0410d5e)))) (q (q (q (w 0x88442189d71616 0x17042e4831d0446 0xfb4128861d0c42 0x1f221b5c5dd0af2) (w 0x1524289407d80fa 0x124c29843b98512 0xd242a485130946 0x172414b8299022e)) (q (w 0x80a1fac5c10b8e 0x77c01e81b700ea 0xe342988493023a 0x3dc07d80f30946) (w 0x22121fac5c907ea 0xff222bc7f90186 0x2c3c0ab815913aa 0x7741c64157863e))) (q (q (w 0xa5c07b80f30106 0x17042e4843d052a 0x3cc10c838c892b 0x19ec298449b8b92) (w 0x250c3b389630ce2 0x144c41684a30e52 0x80c24d82990a92 0x125403a8073033e)) (q (w 0x17042e385c91056 0x186c30f861d0c42 0x255451a83930bd6 0xad4412839f0012) (w 0x15e42a283e107ce 0xdac13b82510bba 0x115c18f89e68937 0x115e05882a312a2))))) (q (q (q (q (w 0xfd43f9863f02b1 0x1254415819f0186 0x186c30f861d0c42 0x55c3e644958162) (w 0x2c422b84950172 0xdac15a82b70936 0x15141f083e7073e 0x17242ee857907da)) (q (w 0x2430f86210b82 0xad451740b984a2 0x2e430f861d056f 0xdae15a881c8173) (w 0x3ec22bc2bf0fa5 0x68c18e83f4892b 0x2ec2b587d30c9e 0x217c30d862102fa))) (q (q (w 0xf9c1f088690f42 0x218c30f861d1192 0x1fda1f0c06b0162 0x1ca405883e102ae) (w 0xe4c31085c10b92 0x187c30e88c907ce 0x250c3b2895b08fa 0x1b7c3b787410ece)) (q (w 0x21a42f589630eda 0x12c365415790c6 0x296420583b1076e 0x123c3e943e194ae) (w 0xedc1d2804d08c2 0xfd62e085c70762 0x1b2c232833714e9 0x123c2a54461874a)))) (q (q (q (w 0xecc022804d0fa6 0x12541fa840f08c2 0x171c0ab886b07c2 0x11f41c986090b82) (w 0x295c40c876f0e36 0x21a44b1876512b6 0x188442d85eb10c6 0x25544378819090e)) (q (w 0x15141cf83ed04a2 0x187446485dd137a 0x2402080b90c3e 0x11433c886e808b) (w 0x1064aa80410172 0x22ea022c3190db1 0x1044aa80b9806a 0x55c18c828082af))) (q (q (w 0x10443885c90bba 0x164024801e82af 0x49409181f11282 0x1bec57082c31162) (w 0x70413c86ef0dea 0xc7440888530186 0x1f0c46b825b063e 0x7e03580351176)) (q (w 0x256c36e899707c1 0x27b2024c7270e5a 0xf841db878f0df2 0x946205825b0042) (w 0x57c52b85530da9 0x1c6437d895b0eaa 0x12f420d82510e2e 0x96c4f284350872))))))) (q (q (q (q (q (q (w 0x11dc0108049016e 0x279c408404980d6 0x2c405f80c30fda 0x248c338856b0092) (w 0x228c304801f0c9e 0x1f0c46b890b0c42 0x20cc4aa80351176 0x55c13a800906d2)) (q (w 0xf9c1c983ed07ae 0x187c46e854511d2 0x7e02083fb0bba 0xb241d886dd0df9) (w 0x5542a6811f074a 0xdd409781eb13ae 0x88c11084770816 0x204442989230ad6))) (q (q (w 0xb6c17382e50c9e 0x187430485c1003e 0x228c0ab825b0c36 0x22ec004890b0c42) (w 0xe4c1f68955006a 0x23742a288e907ce 0x1041fd85dd0c3e 0xa5c0798a1c803f)) (q (w 0x1262e085c903e6 0x2de14b80f303e5 0xe7c419804902ad 0x177430f88dd0a8a) (w 0xccc446832d07f6 0x255431088a3003e 0x10629f801f8082 0x7343c3898114dd)))) (q (q (q (w 0x20ac2ee831903aa 0x24485801f0012 0x4be15f87de8093 0x75409789810e71) (w 0xc6400f85dd039a 0x1b1a097c8e9104a 0x25040f885850ad2 0x1a5c2d285b301fa)) (q (w 0x1bec4a186b31162 0x7a437086e30dce 0x7644918085048e 0xa64175832d087a) (w 0x2c405188c5052e 0x18242e085c914d6 0x11fc04f87c311ae 0x20cc4c087ed009a))) (q (q (w 0xaa4446415780d6 0xf5c3f6815703d7 0xfec41988531302 0x18842ee88a310ee) (w 0x7440e681b912aa 0x4bc0248319003e 0x17042e489f882af 0x88e15f87ea8443)) (q (w 0x177411189810b71 0x88e1238319003e 0x87a128c0170fd5 0x884509838f068e) (w 0x1b9c0f481d9043f 0x94433c89630ee2 0x6e430d861d0b82 0x12400f81cd03aa))))) (q (q (q (q (w 0x25540ab85eb025e 0xafc18c85dd14d6 0x170410f422182ae 0x106c1ed8618843f) (w 0x26043f342c994ca 0x13e423282c90eae 0xa4432d865d0b0a 0xa4653580b1065a)) (q (w 0xdec3ab817d0ad5 0x1dcc3a48aa913d2 0x152414882970146 0x295c532821f03c2) (w 0x256c4a187410dbe 0x1d943b3876f0eda 0x29c4128867912c6 0x88401b804d0096))) (q (q (w 0x17242ee8a6b0162 0x187430485c10b8e 0x7c0e681d50c36 0x174c4aa85eb0632) (w 0x124097815708fa 0xaac1e1403780d6 0x87e15f8a848097 0x88c01b804b1302)) (q (w 0x55c18c801f0bba 0x12e15f87d0806f 0x177401b873b1302 0x7c0e881cd03aa) (w 0x1e4201bc1570632 0x177401b87a71302 0x7c0e681d50c42 0x84201bc1570632)))) (q (q (q (w 0x22ac3f942118ad6 0x1d04108840b0d4a 0x20c433c89630ede 0x28bc28a89810f9e) (w 0x55c2f5847d006e 0x177418c8049025e 0x7c4aa861f0c3a 0x10f414b40378082)) (q (w 0x5640a9806113aa 0x2c406187f3032e 0x1a44c883c48093 0x205c0cb81cb03a6) (w 0x4be17382e50fe6 0x1be413c804904ed 0x18f409786070ee2 0x8430f85c10b92))) (q (q (w 0x96c51a84790cf6 0x244158621103a 0x7c0dc80410422 0xb9c307404992aa) (w 0x12458787f30186 0x8412d867b08f2 0x2064419881d1056 0x7c0dc89550c42)) (q (w 0x844004803706d2 0x187451740498082 0xe64023412f8c3e 0x7c44d6894100ae) (w 0x22c4090812503da 0x1f0c46b82c50586 0x440eb404780d6 0x19e44184011800e)))))) (q (q (q (q (q (w 0x209440c802112c6 0x9e4378876712aa 0x20ac18f87f30186 0x96c0dc82db0012) (w 0x7c40c8621103a 0xda409780491066 0x2162024c009006e 0x4be1968333052a)) (q (w 0x55e4f483490a25 0xac0be841307dd 0x75c4ad87410dbe 0x6bc3b2876f0eda) (w 0x19e42a6854312c6 0x144c437853b10d6 0x1e8442f85eb0472 0x1ac039807508fa))) (q (q (w 0xac1dc80428057 0x171c2e4886700e6 0x186c30f861d0b82 0xc74321804112aa) (w 0x1fdc0048869003e 0x21643e98863063e 0x12415a82ab1622 0x123c28b402b806e)) (q (w 0x1cc20985310a6a 0x11a41dc8914835f 0x219c039819f035e 0x186c2e385c9143a) (w 0x12411c86430c7e 0x252c18e861d0c3e 0x242c06182790dee 0x6e416d831f1022)))) (q (q (q (w 0x1884451825b003e 0xdc1b4802b10e2 0x48c02341af8012 0x223419982c511d2) (w 0x1bbc37a86fb035e 0x204412d80c304f2 0x228c485885310e2 0xc7411c83d70056)) (q (w 0x188430482db063e 0x6e44aa861f0c3a 0x2401b8369003e 0x11e11480488057) (w 0x11c0d7c48710e1 0x2322023c049006e 0x187c30e83fb056a 0xe72110c049006e))) (q (q (w 0xe72111c867032e 0x20444338197167a 0x2c405f80c30fda 0x1fb205fc61d0b92) (w 0x4e2111c2b30446 0x66c00081550192 0x28c1fe400180e6 0x17042e4808701d2)) (q (w 0x18400040878c42 0x88c017808710ce 0x18bc59e8b0f0ce2 0x187c30e86210b92) (w 0xa242a48156810f 0xacc23487ed122a 0xb9c13c86f71296 0x96c05f80871022))))) (q (q (q (q (w 0x172415a88a31216 0x186c30f86210b8e 0xdc1b4801f0372 0x84402380490012) (w 0x21e02082210056 0x12f41d383b910d5 0x6b40ec812e817f 0xc0fa85370586)) (q (w 0x217c11586c512e6 0x21ba074c06b0f42 0x21ba097c1430816 0x97c00186c514ae) (w 0x2d4060812f01d2 0x219c0428073017e 0x172415f81630fa6 0x187c30485c10b8e))) (q (q (w 0x217c00f81b90c36 0x1bec3b884790f42 0x1dbc3a087671286 0x258c3b2895b14b2) (w 0x17ac33d800910d2 0x1ac310885b12aa 0x1840008158817f 0x13ac1278867032e)) (q (w 0x218c33d80bf0fee 0xf5c108808710e2 0x172431780470442 0x1044aa861f0c42) (w 0xac0248009006e 0xae03581468003 0x1c8201bc06b0d71 0x1ac362404180d6)))) (q (q (q (w 0x1260358204808f 0x25ca030c06b0e1d 0x1ac4c2408780d6 0x3a60358384817f) (w 0x172097c06b0aa5 0x1ac44a405d80d6 0x51e03589408287 0x14020aac06b0385)) (q (w 0x1ac0be415780d6 0x1ae035869682c7 0x5f64aa82bb0069 0x240be80a51055) (w 0x3cc551417d92aa 0xa5c0b98134835b 0x3cc0c380cb015e 0x207c20a873f146e))) (q (q (w 0x17741e2817d1176 0x18842e085c70b92 0x187c4aa80010796 0xac401a417d8c3a) (w 0x7c0ea8351006b 0x20aa0e1c9550002 0xd440528869055e 0x40e1817d039a)) (q (w 0x600f800912aa 0x2620d846b086d 0x242a00fc6ab006d 0x98c3a2417d8576) (w 0x7d618b88aa8387 0x251c01180cb0f69 0x27bc131828901f6 0x8462f280e6840b))))))))) (q (q (q (q (q (q (q (q (w 0x84409a85e503e9 0x1ed421580cb015e 0xd242fd82890bd2 0x27bc07d826313d2) (w 0x17b448c802110ea 0x364028811283eb 0x22fc43381e703ea 0x246413180fb0576)) (q (w 0x842f689ef10ea 0x181a0fac2bf0fe2 0x174434381f513ba 0x846155889083eb) (w 0x1d1a110c0dd022d 0x14e408b8023019a 0xaec45f42238346 0x243c07d82230453))) (q (q (w 0x23b4239847d1232 0x8440fa82bf0fe2 0x123c102421188ce 0x842f688751232) (w 0x88e0398938840b 0x68c102829b0c0d 0x1fc42e882bb117e 0x7d610881f5057e)) (q (w 0x1e1a102c2bb1165 0xc0c4c089ff130e 0x18040d6421184ca 0x8e615d882a835b) (w 0x64e0c981a50105 0x1e1a0d2c40b11c5 0x251c06580d903be 0x22ca128c2630512)))) (q (q (q (w 0xaac415425f854e 0x22ca159c90b0523 0xacc4428ac70472 0x8e62f281d11216) (w 0x2212164c2ab1109 0xacc44242918522 0x5f60be882a8567 0xb9e0918125028d)) (q (w 0x2021a8c4df0c91 0xa3a1c2c52f07c6 0xc3c325428f84c6 0x2a0a1c7c5e50002) (w 0x179418b8afb130e 0x26044e18786873b 0x174454c439f8bca 0xe7a1d2c61105da))) (q (q (w 0xe9e18c839f930e 0x84444e81a50749 0x1794537817d1166 0x20ac11c884b0d22) (w 0x13ba0d2c90b1212 0x15d4324864b064a 0xf4c0d2890d0002 0x8120d2c5e50792)) (q (w 0xec6485882b0632 0x1e7c24f81c30591 0x41d8864d1366 0x694485882b0bca) (w 0x1f943d78884834b 0xafc15588091166 0x1d4c4a28a890576 0x91c348840b0b3a))))) (q (q (q (q (w 0x69448688e30ade 0x179411c884b1056 0x1f920d2c90b1212 0xaec15f88b3074e) (w 0xa421d3c82b1216 0x11cc3f2890504a2 0x25643038467149e 0x174418089c10efa)) (q (w 0x17ac1d3890d0ade 0x202411c884b0cf2 0xec6485890911c6 0xaca1a8c57906a1) (w 0x6960d2848f04a2 0x289444e821104bd 0x17443038767128a 0x165a108c5e50d0a))) (q (q (w 0x2894123889d154a 0x1db44a286df1056 0x84430388850ece 0x24342b786850ba2) (w 0x24142f68473074e 0x238c11c884b034a 0xec4487890b1212 0x1f9415f882a834b)) (q (w 0x69648581a50423 0x694102839d0591 0x14520d2c82b1216 0x5f445942058556) (w 0x177c26d86488473 0x1162f0804484a3 0x1d1a12fca25124d 0xace4c089951186)))) (q (q (q (w 0x281c3a381d508a1 0x2b7a164c9871156 0x1a2c27b439d84d2 0xec62418606874f) (w 0x21641d9c7ad0ff1 0x1d240e7875e876f 0xee62f388c30746 0x22633d84ff0111)) (q (w 0x21a045c08b0a35 0x9fa1e5c1f103da 0x20ac4c080dd0a2a 0x206440f83190f9e) (w 0x173c2e885d3106a 0xf8638e881c87b7 0xf8441580dd0f9d 0xd5e5808357106a))) (q (q (w 0xf863668b310ed1 0x11c433d85ad06ad 0xa8c15582ad07b6 0x1d3a1abc5ef054e) (w 0xfb6238867b00f2 0xa8c15583571031 0xfbe305883486af 0x185c1f7871f1039)) (q (w 0x2b3c38343ef8f9e 0xab41ed84710cf6 0x17bc15382a30556 0xab41f7435786ae) (w 0xa8c40c83570556 0x14541f043578556 0x2b3c16d87771302 0x20d4305874d0bca)))))) (q (q (q (q (q (w 0xa9c33d87cf103e 0xa9e2e982ad0556 0x1f3c4158aad103d 0x58c0a18a2887b7) (w 0x1b7c3b7874112b6 0xe4229821d0eda 0xf8627f87650e62 0xf3428d84c10285)) (q (w 0x2ad42c28a5310fa 0xf8401d80ef0842 0x8743b7874112b6 0x1d94398803908a6) (w 0x22c28e403989fe 0x1a8c18987fc8077 0xc24530408b9126 0x22c155881d0c42))) (q (q (w 0x1db436f859d0aca 0x104429081830112 0xab401c803b095a 0x1dbc3a0833b0672) (w 0x11c427f85ef0c0e 0xd5c19883330cf6 0xe615588310caa 0x99415682ab07b5)) (q (w 0xccc55585d30662 0x2062045c03906ae 0x175404580ef8556 0x15bc41c40398072) (w 0x2241be80bf000a 0x1c8c1fb8a5302f2 0x256c3a086df060e 0x1d943b7876d0fee)))) (q (q (q (w 0x12b426184b1097e 0x146443783ed0c0e 0x216c42e860b10c6 0x217c3d0869310e6) (w 0x11c433d86550bde 0xcec1998331065a 0x1601c83570672 0x22625d89310349)) (q (w 0xcb4044837b1179 0x5e401c83570662 0x19ec23884ff1452 0x22e15587f28113) (w 0xdec44940898112 0xccc198832d0112 0x13fc514817906ae 0x224a044c67b08e2))) (q (q (w 0xc0c5284179953e 0x1d04044417982f2 0x17bc1f686070ede 0xcc40bc84710cf6) (w 0x146435683570666 0x1b32044c6550072 0xaac40f881d0a2a 0x60e1ab83330662)) (q (w 0x60a10ec2ab1069 0x6920c1c5e70746 0x19540c183138a32 0x182c0b341838072) (w 0x17bc18188bd06fb 0xe41ab833108e2 0x22921e6c2db0112 0x17bc16d83cd06fa))))) (q (q (q (q (w 0xe41ab833308e2 0xfb4492437d8112 0x22941818183097a 0xccc19885ef117a) (w 0xf36044803906ae 0x2b3c393873d027d 0x182c27f841b0e9a 0xdf40c1413f8986)) (q (w 0x19ec04483cd027e 0x1cc41cd408988e2 0x11c433d803b0e0e 0x19ec03c84c309fe) (w 0xcec2f7883508e2 0xaac04480390672 0x1e60028357051a 0x1f3209fc1750ff9))) (q (q (w 0x5d63f287d71262 0x60e44b89310625 0x1fec4048265070d 0x5d20c1c1790306) (w 0xcc432a8183055a 0x22401c83570666 0xe41538079000a 0x174410e4005800a)) (q (w 0x161518039000a 0xe624884db0e29 0x203a03cc207064d 0x109c1c840898992) (w 0x6840c880828307 0xc60188aa08323 0x14420d0c4c90d4d 0xb344cb428d893a)))) (q (q (q (w 0x22c40ab42a38c0e 0xa9e12d8ab682af 0x25ea166c3491575 0x4840434313819a) (w 0x59415c4327824a 0x1c0658b4700e6 0x59607b807304c6 0x98c29c89bf059d)) (q (w 0x98c506828f01ee 0x98c0b9428f81ee 0x29429c87868573 0x3dc15c80d901ba) (w 0x1794506828f02ca 0x23320b2c0f704c6 0x3ec29c428f84c6 0x98c24789468573))) (q (q (w 0x7440e6873a859f 0x15d400943318616 0x124c26f43398af2 0xce44ce809d0026) (w 0x27424985b4813b 0x70c1ce8427085a 0x7343d480f3051e 0x98c142828b0616)) (q (w 0x17f42f08a6b0646 0xbc432f409d8c36 0x192c26788dc85e3 0x2d8c30d85b50c9a) (w 0x1de03b85cc8673 0xdfa19dc31d162d 0x55a1abc5910326 0x55e02c805704ba))))))) (q (q (q (q (q (q (w 0x27121bec4910cf9 0x17742e6439b89a6 0x5260a48852879b 0xaec42943db9072) (w 0xa021f0c83f102e 0x260419843ef8bca 0xcc613183ef0bca 0x2a4a1f7c0cb1529)) (q (w 0x9bc2e643f5839a 0x214c33c885087ef 0xf841fdc34b10ae 0x213452b86188823) (w 0xf7404c848b10a2 0x18d45138551095a 0xdb442a85d11382 0x21043ce82db0632))) (q (q (w 0x196c3b38945010a 0x1d944ad865d09f2 0xcb442985eb0c2e 0xf7615f88168133) (w 0x212c42983870fa2 0x10560a4883904c6 0x174430384731089 0x374564884d10a6)) (q (w 0x17ac13182bf0fa2 0x20f4208809910a6 0x10f41a58857067e 0x21544258ae70fea) (w 0x52441c84150632 0x12a04cc81707c2 0x20e42f38b2f01ba 0x205c429884b0292)))) (q (q (q (w 0x17b42398166882b 0x27a4079884d06fa 0x174430882bf0fa2 0xc641818855107a) (w 0xfd406883a305b6 0x2b9c3fa8263082a 0xf8442581491072 0x211440b88530132)) (q (w 0x180c35b86bc8133 0xf7442944158846 0x2642e9879687bb 0xf84022885510a6) (w 0x27a442685ed09e2 0x20f430883dd0fa2 0xb6c54b83030992 0x98c13a809910a6))) (q (q (w 0x10861f0804510aa 0x108421cc5e50db1 0x10e441c442187b6 0x13243cb44398292) (w 0x2a5c022841110aa 0x10e416d81491072 0x215c41e85eb0c2e 0xf84210834b067e)) (q (w 0x108642980990ba6 0x10e604c862910a5 0xf8433883fb06f5 0x140c28283fe87f7) (w 0x10f432e865b010a 0x21521ffc60b065a 0xc642088451949a 0x20f40a48839152e))))) (q (q (q (q (w 0x118604c83e1067e 0x2d0a232c0010799 0x28c39d44698632 0x25644b1402f805e) (w 0xf6c198804a890f 0x258c3b3894508c2 0x17ac4228099102e 0xa5c198c8530cf6)) (q (w 0x98c1ed44958c02 0x75441c4495892a 0x213435b81490e76 0x258c3b287311052) (w 0x19ec2f588450132 0x6cc24a80ed10a6 0x180421c84210662 0x98c4b083f48663))) (q (q (w 0x20e224ac5fd07c2 0x205c4298495056a 0xcc442b84390842 0x127618c83da8937) (w 0x2a5c41e89ab10a1 0x1f4442280990606 0xbc23488550936 0xd2c0d9826306b2)) (q (w 0x108419888570bfa 0xf840a488390872 0x98c1ac802f152a 0x17f40d981491072) (w 0xf8419888570696 0x1f42017c4390842 0x10e421083dd092a 0x127442a414987b6)))) (q (q (q (w 0x52442b867307f6 0xf743e8802f0346 0xfd2017c85307c2 0xf6c21c84211446) (w 0x20f2198c3dd0fa2 0xc0c23d831908a2 0x1d9c4a283db0662 0x2641f0802f12c6)) (q (w 0x52442b85eb108a 0x121c3be402f90a6 0x17ac422809908c2 0xbc429814910ae) (w 0x10841f783f48133 0x214a04cc0990872 0xf6c04c88170096 0x237a017c02f0822))) (q (q (w 0xaac40b404b8002 0xbe429802f1076 0xa1a04cc5bf155d 0x16042a2414993f6) (w 0xcc62af854c850f 0x5ea1edc42713f5 0x5c4288417b8aae 0x108c0824171894a)) (q (w 0x37454a4105884e 0xf86207859c87bb 0xeaa1f7c53d088d 0xaac40f43ab8c3a) (w 0x77c19881b687eb 0x271c1d083d10086 0x109c21289fb0a8a 0xcc613185c30846)))))) (q (q (q (q (q (w 0xfd443c85df0386 0xfd635786470c7e 0x10ca0bac1750fa5 0x259c41543fb895e) (w 0xba208c82d0f9e 0x175c318431d863a 0x212401744218976 0x8bc01d80468873)) (q (w 0x97419989ba8077 0x68c2c8837e845f 0xec451583a6888f 0x15bc2cb44518d22) (w 0xc0439544618d0a 0x106c342856f08f7 0x20c43e788350fe6 0x20cc2508833105a))) (q (q (w 0x1f2c4b28636890f 0x21dc13f44958ade 0x261c4c084630937 0x72c017449d8632) (w 0x133c26f88008397 0x16e400b827e8943 0xc6400bc981130e 0x7543a344a38bba)) (q (w 0x12c62e88796894f 0x74c2a2802d0675 0x12436d8188805b 0x62615888708093) (w 0xba25fc4db0ca1 0x15d41f944c194c6 0x137e30083cc87e7 0x13c601085e50fa5)))) (q (q (q (w 0x274a27bc59114e5 0xd5c16d802f0482 0x1f640c980971106 0x186c3f786851462) (w 0x17a42cf84f70cd2 0x843e987cf0b4e 0x17ac3f8858f0b06 0x13de3e586d0812f)) (q (w 0xc540e784f10db1 0x17ac3f882370ee6 0x17a401087d30d6e 0x5d2278c5ed0fce) (w 0xe9454486310976 0x2514278802f0ade 0x28143f784f70ea6 0x1a4420582bb0fb2))) (q (q (w 0x1fc42d3859f012e 0x98c3e787df0bd6 0x2b1a04bc0210fa6 0xbc35b8773039e) (w 0x102c59f83a5046e 0x1f9c2f587f10bd2 0x1f4c3e787df0bda 0x5d63f786710042)) (q (w 0x186c0ba8591146d 0x19bc33587d70b76 0x1fc42f48097067a 0xd2c51b40978bd6) (w 0x25e2f587f1012e 0x12e43ec831907b1 0x17ac3f880210fa6 0x73e0e8802e82eb))))) (q (q (q (q (w 0x15942b785e50a8a 0x12ec4b48acb0726 0x1f4c2d485a70b3e 0x289a0e8c40b0042) (w 0x130c3eb851b12d6 0x179c21187cd1202 0x1fbc0e887e51316 0x120c348840b02ea)) (q (w 0x1f7c04b84f90a16 0x1fc401087d30b3e 0x1fac2f687e70bd6 0x5d62ef839a812f) (w 0x28120e8c57b005d 0x92c1f042378a16 0xe6e2848a04867b 0xde21d2c60d0fb1))) (q (q (w 0x24d401743d9887a 0xfde0c183f687c3 0x7543b980a70799 0x98c0228469130e) (w 0x7e40008a350fa6 0xba0fcca310fb2 0x7e43f643238646 0x1fb415587ce83f3)) (q (w 0x91c01743cd8faa 0x13c6348893e8973 0x165a0a1c143080d 0x101e2b2857b0972) (w 0x230c25cc38d0a89 0x13de2f28981132a 0x37450c89fb0899 0x69443445018bc6)))) (q (q (q (w 0x254013803c8a07 0x35c29a8449022a 0x1fda08ac49109ba 0x68c24881150442) (w 0x15c417382c6822b 0x1dd2104c2eb0412 0xe841c645139302 0xe7c4c089870a02)) (q (w 0x3d40e680328a03 0x11340d18221148e 0xce2f380dd0846 0xf9207ac6130989) (w 0x1c3400e43e58906 0xec4f283fb07ca 0x256c4a1874102b6 0x181c3b287670ede))) (q (q (w 0x18541dd85eb0cfe 0x7620e85d309fa 0x28f21ddc38d0899 0x1c941c643e58906) (w 0x12342118abf0e2a 0x1076000856087f7 0x20429783e307f1 0x1316247852e87c7)) (q (w 0xba27ec2bf1061 0xaec41845178d9e 0x1fac25188b90a3b 0xaec45c44a389fa) (w 0x5e2f280168a43 0x10dc296c5a90c0d 0x174c2dc8b2f0162 0x20c4155888b0bca)))))))) (q (q (q (q (q (q (w 0x249c2f586068a6b 0x98c29a80f306b2 0x1aec4ac82ab1116 0x203c4508a270efa) (w 0x22e400b83170606 0x1a1c23c84bb0a3a 0x24943f585d31062 0xd645ae86068a6f)) (q (w 0x98c06580f3059e 0x1ebc04485348a97 0x20c4155888b0bca 0xaac44585d30a96) (w 0x293445040899062 0x5c3d78303101e 0x22435d877d0bca 0xaac445851d1172))) (q (q (w 0x276a044c9251062 0x43c07080810e66 0x17942dc8b2f0162 0x106c12b809b101e) (w 0x8cc07683170bda 0x29fc4b08913088e 0x2a3c1a58a7b06b2 0xbc2e982630bfa)) (q (w 0x222a04dc1a31106 0x86c45c809b0556 0x20c404486710536 0x26c4f54089924a) (w 0x228452686710536 0x5c18b8303101e 0x1d9c49287eb128a 0x14843f585370112)))) (q (q (q (w 0x13f425188e71062 0x26e49180899212 0xba070c315005d 0xc6c017421b8642) (w 0x95612a802e8467 0xba0e9c1d3005d 0x81c19541c98392 0xc6e1038328862b)) (q (w 0xba190c57d005d 0x1a4017406380c6 0xca64a4802e80d3 0x7fa101c2070405) (w 0x81c10041ff840e 0x95e10382568403 0xba0ebc20703ad 0x15dc017406580ca))) (q (q (w 0x85e10b802e8657 0xba1acc2070b01 0x7dc017425384a6 0x85610a802e83ef) (w 0xba02fc05f005d 0x53401744478b16 0xc16182802e829b 0xba27ec843005d)) (q (w 0xd8c017451d94ce 0x14864ef802e86c7 0x23c229ac8d1005d 0x7f40174537840e) (w 0x152e4db802e83fb 0x422a8c8c3005d 0x6540174011840e 0x154e4ca802e832b))))) (q (q (q (q (w 0x1f20c7c18f005d 0x6a4017407d840e 0xace159802e8353 0xba1dcc3b9005d) (w 0x81c143433b8676 0x81e10382f0850f 0xba016c02d005d 0x220c01742f189ee)) (q (w 0xbe20e802e89ef 0x1512038c0dd00e1 0x10da20ec1cf03a2 0x11a05ac41f016a) (w 0x12fa093c1270da6 0x15443a344bf8bbe 0x14822abc0e301a2 0x132a290c26901a2))) (q (q (w 0x51a265c30504d6 0xde22b0c5670ada 0x10e4554834704a6 0x2a441784379863a) (w 0x270c3a442f18aca 0x10e62f289871302 0xc2c59781cd0e91 0x22c3fc456d8bca)) (q (w 0x22e04588108aef 0xafc3fb84390f99 0x27ea2bdc811056a 0x11453581c3014e) (w 0x15ec3f940458002 0x1fdc4b68a6c8af7 0x15f6408857b077a 0x10e222cc5e108b1)))) (q (q (q (w 0x1fec1de87f70606 0x1a144a28a250873 0x204c40885d3101e 0x68c27b45818afa) (w 0x9541bb44f78b22 0x251451283ff152e 0x68c43386070ece 0x1a142e987ff0f2a)) (q (w 0x2943fe85eb1026 0x1fdc131857d101e 0xffe408846d077a 0xa2406580d90f19) (w 0x1f341ff880b059e 0x204413187f3057e 0x20442bb83bd0fee 0x25643e2880287ff))) (q (q (w 0x203c2f583ff0f16 0xffe2be88131022 0x2a3c2c089cd1015 0x203c34285d309ee) (w 0x1fdc2be88131022 0x25b43fe44f7877a 0x205440884f70b03 0xafc3f943ff87fe)) (q (w 0xffc2c5c7cd09ef 0xffe40885771022 0x13b416d82ed05e1 0x1fdc34285d30f2e) (w 0x204c25d8611077a 0x203c1ff84790afa 0x2a3c40542f19022 0xbc42f585ed102a)))))) (q (q (q (q (q (w 0x1fe41de87f71022 0x162c40885810116 0x13dc408408b9022 0xd4c100830485e3) (w 0x77c07b89d1033e 0x26a44338a2303c2 0x994300833f162a 0x22c21c42018606)) (q (w 0x20442c082f10f9a 0xbc64b787fc8117 0xee2182c5eb14ad 0x1fdc0458809152e) (w 0x15b21a9c2f1077a 0x45406e83b981e6 0xafc15587cd0ff2 0x1fdc04588091022))) (q (q (w 0x4563f982f1077a 0x124406e83b90441 0xafc15587cd0ff2 0x4542bd83730fe6) (w 0x1fdc04588091022 0x203a08ac2f1077a 0x17443b38945144a 0x2764343836502f2)) (q (w 0x3741a984691026 0x22c40482bf0f9a 0x1fe417883bd0fee 0x45440887f30556) (w 0x2b24409880b0f0a 0x1fe406e826308d2 0x1fcc15f82ab0f9a 0x20441de87f7022a)))) (q (q (q (w 0x456178808b1012 0x178c59783db0899 0x2024068895e8443 0x99c2e6408b8116) (w 0xbc62b5825081a3 0x29aa1a9c2ef1335 0x229c1818987137e 0x17943d78115149a)) (q (w 0x2c4168808a86e7 0xc0c4c38a6b0592 0x249c2b78a25114e 0x145c1b987f10902) (w 0x251413185d70bca 0xa6c49681f50ece 0x155c0c7408b925a 0x20dc045890f0bce))) (q (q (w 0x452164c0e11256 0x384159419d833a 0xf403981048567 0xb464c089ce820b) (w 0xdce4fb85e50632 0x8a2168c5e505a1 0x8a6495883706e6 0x97a1b9c5e51649)) (q (w 0x7d43b389450ba2 0x24ac41b8229125a 0xb4418188a70536 0x24b449585e50566) (w 0xe8c253425f8452 0x229c18186cd130e 0xb240458a25121e 0x1d9c4a285d10bca))))) (q (q (q (q (w 0xa6c493883703ea 0x22e4958229125a 0x20dc12f82a90fe1 0x22e16e808b1122) (w 0x22e04582b510e9 0x7d612381c10461 0x1252045c08b1255 0x15bc1d342298816)) (q (w 0x7dc0db4231848e 0x137408a41f783ba 0x22e045883684bf 0x45214dc0010981) (w 0x35c08a42338466 0xace37f878e81af 0x452164c75b0a35 0x1441641998332))) (q (q (w 0xb7629c874285a3 0x31a086c0cb021a 0xa3c07980c78bca 0x28dc1318051021a) (w 0x7ec300852706ca 0x942f28704821b 0xd9451b810d007a 0xf60fd852704c6)) (q (w 0x85c21780e50a89 0x261c0db80d1040e 0xb2c33185e50a2a 0x2942a6808b047e) (w 0x20ac11681df0086 0x37406c874301f6 0x98c08e85230236 0x3960fd86010a4e)))) (q (q (q (w 0x1d0c29c810b018d 0x364063410b84c6 0xf4072807b0216 0x149c1b28a3704c6) (w 0x11c4151403d83f6 0x52c3b3852c80f7 0xa22072c4bd0342 0x98c1b28a370a92)) (q (w 0x42e02181fb0a4e 0x436065810f05b9 0x29ac22e831b039d 0x434063809d050a) (w 0x43613185e50616 0xf42938365146e 0x7ec052808b0276 0x98c00084de8237))) (q (q (w 0x1c242e2808a840f 0x109c10388350636 0xa140e780c701e6 0x179c06e83870922) (w 0x28dc416811b1056 0x7ec293826306ca 0x46e09d803d08ce 0x22c09d810d0a4d)) (w 0xaf42298411014a 0xd9451b811b03f6 0x85c10b007a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072827),(1,14499438098204019703812),(2,572023679639806007),(4,102762974726247580644745236),(5,128657491853445),(6,9076667379610173989008),(7,68727530332221),(8,98967120666669),(9,128657491853459),(10,128657491853475),(11,103366240968816),(13,1703885825068828578298268649365510),(14,2576165635309002692712599743275014),(15,163421989087109479419942584324),(16,974901),(17,972865490711134341),(20,972894631594500229),(21,3166831053069703132748883200831401373210902534),(22,76473561164688892305121324),(23,140754468479020),(24,108314177724565),(25,65289927318514506191282272),(26,12080635969),(27,1783450743219552262),(28,9335151496714368737376),(29,35811050036078883693792339634375464994697136816134),(30,118755376504872),(31,69826572361793),(32,1783483732595408962),(33,1753287),(34,9335151485721601564853),(35,1765436344710070278),(36,237703832053155936910694285318),(37,140754468700348),(39,9445872513898734166197),(41,116561924366468),(46,188180789725234124029280960516),(47,86321394720812),(48,1769972933713297474),(49,112709673787436),(50,86321126219820),(52,112710479093804),(53,427415755685924351888863206407067406483460),(54,37783396506501087469469716),(55,21270183535853054370894105514487537693),(56,959366237305085976),(59,609140252474319156062939545763),(60,7084401006900703100973),(61,2596462902611752298269889459109947),(62,11879571501),(63,105561639788584),(64,9445732883617782431840),(65,11678236816),(67,262470491963644309505084358662),(68,116560380239984),(69,2080894),(70,9445872513900344737957),(72,7969880736940317376645),(73,117660026429592),(75,824242302813659160),(76,990910679572963476),(77,14228562032),(78,9408978988915057959060),(82,8523522113),(84,871548477452536442068228349969),(89,102762974726248130400165907),(90,102762974726248130400198675),(91,74355948493304302486454392),(92,12885942392),(94,102762089264516543759458309),(95,500916747894234213338466006974054342574086),(99,815249399022239784),(104,9224480056517621883043),(107,117108257234972),(112,106115557138476),(114,174245343525708220801200608276518648651796),(115,1108019663450030235),(116,3791284592382695815196468235783234518427762694),(117,8154023897059201384501),(119,98964167122996),(120,99517815881782),(122,115457138711701987275923518),(126,8377477000597060416286307802914836),(128,7932969247040450445456),(129,75566940623005555088785586),(130,7859263334987336851588),(132,114852675792889672456904781),(133,544999330948644893),(138,1277980),(140,65289890285392777876488328),(147,222843110825224777774106017798),(148,114852638899400975483371580),(150,1022576255735541137062188507191),(151,28683330126454147471867255597749883952221590355986),(159,76169410730434827995389980),(160,9002970478057266520217),(161,263409364359547442652264205503208547176831730816516102),(162,703177749821822150881258446868),(163,262470491963644302907209203716),(164,73752260369267732782416018),(165,2596457951152867254853227287904276),(166,3570100269745503774971533376004140),(170,2150158270166174178968100162125830),(171,427415755685924352191426747748844711288838),(173,63477776523861256272513163484960849951),(174,115457138711701983651422231),(175,7748657933629921552881087796363295),(177,285879954698491327738209409699252592509324706667798534),(178,824258248282677313),(179,2535603294400404433195298781102109),(180,12886392952),(183,117661972979867),(184,122609909063777),(185,73751522467977936466288788),(186,1139531116745236676),(188,851279839670779932),(189,124825944829290444594233394),(190,14227767361),(192,12886393012),(193,117112149655684),(194,2292152471272627305893066048929821),(195,1139511323186667673),(196,12080128052),(199,7859182270745813352492),(200,95668317397088),(201,106114550341728),(202,9445602263833748176940),(204,88520954478620),(206,106113677393948),(208,1032480683002317199327327658004),(209,106113677860960),(210,140751716917332),(212,129756667355180),(214,824258248752439443),(215,100067638149161),(216,1139539363417989232),(217,1107989974220054691),(218,57430876338236701050601516),(225,1126034061355573429),(226,65978281762897),(228,99516876611628),(229,11074297900),(231,12148056108),(232,16980484140),(233,11074052140),(235,810738653508698157),(241,12215214247),(243,869295344202227862),(245,100063611527193),(249,855784544313311352),(250,742798178566701110682651533341),(251,6752310067929642459180),(252,1139545957937119256),(253,1491009),(254,8670771446647633502252),(255,837765199679471661),(256,7121285486199667130521),(257,1053944579064422445),(258,815242252062236727),(260,234973840440539732931088772225833158912640399379054596),(264,116558434082900),(265,309521584181328966144806576173),(266,94019318292524),(268,824256599753523363),(269,103915996815404),(270,138546787590199),(271,100065759666217),(272,7969952814327578140820),(273,972878135564689561),(274,16912392245),(275,940873120095325166373106581563),(276,2596457948432968646168848703529001),(277,7748657933629921552881087796363311),(279,11585127268431583174698),(280,111225787599524400567001129),(281,106115556016156),(282,4362526760),(283,9408979006508049555552),(284,14228652116),(285,860285397108031651),(290,742796666782169733297973993489),(292,135255903879334),(294,73751411787513494410305656),(295,12080840756),(296,9445872513899808071776),(297,106114751782956),(298,106114751537196),(299,97318457180205),(303,121510329843740),(313,113643749955258445950885973),(315,12214804533),(319,103366241058964),(323,76171329700784084413087789),(324,968374537145335961),(326,1004424227301081185),(327,74356907723997784650727572),(328,116560447348820),(329,104465886920854),(333,139102986403884),(334,12886376568),(335,128657491853384),(336,135254292873327),(339,93091568020693064557502484),(344,12080586817),(345,115759148512910894814347290),(347,1053962173263323189),(348,118209782243481),(356,111528129662833258088038480),(358,869295344537821337),(359,7932924209942987178080),(360,7895778487227327635496),(362,76473782570669169008353458),(363,7969952794534355280005),(367,9334876744149534933020),(368,837705268912783389),(369,76169005046162802073731100),(371,2150123604822501335320604474130436),(376,9335178530960543588448),(377,959366237305086072),(379,13909421561056030588988),(386,115457138711703636542971951),(389,1098978926540300421),(392,2596457949340068704134306480930842),(393,7859114700806605160595),(394,9298010295745849294893),(397,9298023808194401501229),(398,139101174472748),(400,15906480172),(401,139100905971756),(403,2150123604822501389363800002658310),(404,584378427639960483573290598444),(405,15906725932),(408,9003074074594470453429),(410,12885426229),(412,9408978991660011552864),(413,9334921792793145868332),(414,111225898279994890138263569),(416,104466155495590),(417,1573046),(424,9445872513900344877152),(425,114852675792886372512522269),(427,9408708776785371054176),(428,1135037413930401837),(430,9297960735256945303669),(431,864796144299327633),(433,117111747010604),(435,1107986124788408467),(436,14228553845),(437,102262702030901),(439,12214796341),(440,1053962173263904920),(441,103366241050772),(444,9445872482560169418796),(446,7859182254251058561120),(449,89070240825411),(450,9445732883617581105248),(451,959370086871089305),(452,68727530692653),(454,108312768168068),(455,1153060608666984629),(456,116009349562500),(461,9408979008707072811104),(462,9224480056517957427347),(463,954866487243513940),(465,117110606307475),(466,105563317854232),(467,111225787599530449491796016),(468,21878194247),(469,140754468823228),(472,113643749955258445950885961),(473,869294795787780124),(474,99135496273106796059893777),(475,869294787264938012),(477,604180029024783584518598705284),(479,12080840824),(480,33854018603825024037568558),(481,819754649057902646),(482,112710814679172),(485,1825605051164074658084741137432582),(486,12215058456),(487,120407396073604),(488,129203489095812),(490,73753109063630655013429452),(492,9445602263833748308112),(494,959370086870884396),(495,128452353245149422426816524),(496,1139548159443738668),(497,9445732883614561075296),(498,66526963769397),(500,14228693133),(502,2576165636820861038084578152734793),(503,9003078582042724311250),(504,1245237),(505,1139541012483932287),(506,77682818922113507938738240),(507,619044377583566912450884427908),(508,14027423888),(509,9003002018100078198937),(510,77682560577619534917410966),(513,2576128492272047016320048250077190),(515,111230510524470669121273897),(516,7748657933629921458304944926089245),(518,846789374730616416433192189974),(521,114912723607648),(522,4949442798375600840768149733523604),(523,9334854226151398080556),(526,1139544859298144300),(528,114852675792889672121458773),(532,12544200349672429494291),(535,981902380739747986),(538,12544200349672429617172),(541,990910679572750469),(542,106115691372688),(547,1139510222467006508),(548,990910679573102740),(552,2535600817613557697242731299545136),(554,15975632544290010636324),(555,810731503930998825),(556,1153060607593242805),(557,316950433379659776628693106708),(560,111225787635561996162039853),(561,815240603264786552),(562,139104731414706),(570,117657945710681),(573,2596457946921479298736984867184665),(578,309519165960682791220285775897),(579,76170222544830296152711208),(581,119311441764448),(583,119311441272928),(584,119311307055200),(585,119311374647393),(586,316950433158298843344454131753),(588,314474553190503139324983738416),(589,846776245681275000),(590,9335151485721131556984),(592,1139539363417227360),(593,139100368609392),(600,316950433490470861953288568892),(601,871548477969045275582340399133),(602,38690238323562511285583892),(604,9003074047653146935428),(607,9335178530960543547488),(610,77379443800615120482279520),(613,869297544701878316),(614,121510733455456),(615,139103053766752),(616,121510732996704),(620,121510330736736),(621,139103053717600),(624,121509793472608),(625,139103053258848),(630,37783433413511580186583125),(631,8154442781860312612961),(632,911160443089542840855797538857),(633,9298154428527721807969),(634,1139539363417989240),(637,11363757331797655191572),(638,106114751643692),(640,9002983988856014184532),(641,140751716122676),(643,122610245099616),(644,140202699612256),(645,140202699579488),(646,140202699120736),(648,1004422578033639521),(649,623995531211619163246871740540),(650,99516876472360),(651,106115020242988),(652,141304291885153),(654,129203690422316),(655,73752408055811411581018258),(656,959370086870835244),(657,6752323570481449033864),(658,122610379333728),(659,1474625),(660,32040186972370535933067268),(661,141302077005920),(663,9445732885817342558304),(664,9445732885816805687392),(665,12080619637),(666,12550840364),(667,131403116503085),(668,12282257558),(669,139654017663150),(677,99516339658796),(680,1098981675319451692),(681,846776246016712748),(682,99517815881848),(685,124826092376219787239112746),(688,2535581007851886594623714654994436),(693,141304224292960),(703,14093889002892771680311),(707,153826074712310752356334116195437035700228),(712,141304358510688),(727,309517654213071936775535353876),(730,141304359002208),(731,124826092412252981700476978),(732,99516876472432),(760,34894779011851063932903738007326286818572054429702),(763,14093889002891697938487),(765,968380035307593881),(780,2576128491667288936085706539925510),(789,9076897082984795431090),(793,102763306898245296610058260),(797,9003002016999425630355),(809,73752592523240602864861316),(816,103367511432038939215175702),(821,1153061708313116862),(822,13872528070710125060181),(832,100067638706241),(833,9335106465120168443968),(838,8658067521),(842,316950433158298843343984369705),(851,1032480683002335215376782557204),(852,1139531116543770772),(853,14647012050793696116740),(855,105565196853312),(856,9002984002601855787156),(857,126033652970105136648265733),(858,14056995511447355031640),(859,1108003718585311379),(861,3449173),(863,10921224619164856254472),(865,128451984121095870547787811),(868,114852675801898521180471356),(870,1098984424501321892),(875,3547421),(876,1098981675453816996),(879,3481969),(882,141300130111585),(883,3547433),(884,19276098118579677124379543765635989516),(885,3481901),(886,3547437),(889,6678451021945131532360),(892,3547445),(893,3383611),(896,106115422920868),(901,1139548159443697773),(904,3252551),(905,7084364964907732607040),(909,3514697),(911,1139513522209890344),(917,2596457946921479298736985873817625),(919,68726791970856),(920,3383639),(922,3449175),(924,89070240825416),(927,12886392873),(928,3514721),(929,89070240825384),(933,1765472634030342190),(934,4686035998007800537148),(935,106390158108042179981795401),(939,963859390498111574),(940,810737003167514676),(944,864780198695960640),(945,819744202422255670),(949,89070240825464),(953,729666712316706840),(954,1134996176338190460),(956,139103993102500),(962,1693422187489009751),(963,954852191243370580),(969,38690238400107759884599316),(971,2596457951153937301134534364561468),(973,9445872513899807908021),(977,126035202730833546369138748),(979,837758600931737658),(981,990909029164671124),(987,16912449601),(989,1126035161068748978),(991,114852675792884723244965917),(992,1130524467246309524),(994,113643639274794003492151369),(1024,128657491853432),(1027,959366237305086064),(1041,14020097521897922011165),(1072,846789374619841371450957774870),(1075,869295345343078544),(1083,99516876472440),(1091,117659958976631),(1112,94905362591999278646140963),(1124,1053962173263806516),(1130,98966248038424),(1132,128657491853424),(1134,139104127500408),(1146,851279839267979292),(1150,100617327509624),(1167,14020102025498287628341),(1177,83570937225257),(1181,3449141),(1182,119988322805682997972582406),(1185,3416405),(1186,3416445),(1189,3514709),(1190,37782916774040687840886804),(1193,115457138711704185225273406),(1194,16980598910),(1195,1126034061691363506),(1196,3449209),(1197,3383679),(1198,959366236768223379),(1201,13872528070710259261513),(1202,3121521),(1203,968391031162069145),(1208,7932955736240494248056),(1211,3137889),(1212,21270224100671354684636769964616515664),(1214,113945981302062516437450832),(1216,1098981675319369875),(1217,9003002018100078125204),(1219,12617949347),(1220,21270183535851542844432479982553694220),(1221,1148535015250239645),(1222,968378385771700377),(1223,1098981125563588761),(1228,14093889002891697963059),(1232,130306758606892),(1235,12544339963460102823956),(1236,1107991623756079254),(1240,1053962173263822902),(1241,9445872513900344877244),(1244,1098977825887821971),(1245,94905362591999278646181930),(1246,1139541012483833908),(1248,114852675801898521180602428),(1251,128657491927237),(1252,16442687540),(1253,777463219122592087540249108499),(1257,2596457951153752811172498449498157),(1260,959370087005331604),(1264,109413689352324),(1265,234990100538392385368650638242613601571246093445054476),(1268,968378385771675801),(1273,115457138711701986202050622),(1274,532505),(1277,116010624786578),(1281,871548477452536442067221741593),(1284,2596457949340253378758220030902320),(1285,34894779011851063932903739518741833777086132895750),(1287,2535603290470436162648534027829268),(1289,1107989974220185766),(1290,10201079849),(1291,9002984002600916377748),(1293,139103993299132),(1295,2596462902913983739669896105541680),(1298,114852675792886373921808429),(1299,114852675792886372848066589),(1303,128657491853352),(1307,12886147193),(1308,65894427000194634572046484),(1309,98964099899417),(1310,8120762421),(1311,945824880326280696910781620283),(1312,21270183535851543029066567650763972649),(1313,75566940622974765004636292),(1314,103368729025237493704482901),(1315,972894629648433300),(1316,9298154428528259072029),(1317,115457138711705835902058558),(1318,14020102025496744124445),(1319,116556353445913),(1321,2576145827663652890332513010057222),(1322,21270183535851542844558601114628628505),(1323,115457138711701987275530287),(1324,115457138711701986201788447),(1325,8121090101),(1326,75566866790984467414089906),(1327,117659824758903),(1333,1098981675453816980),(1339,684613669787181080),(1341,1148524020133961894),(1342,1134990677303566377),(1347,1053962173935091798),(1348,14020088508101597437981),(1349,115154464377298079441371204),(1350,9224480056518225862803),(1351,9408807857626910466201),(1354,103366240927788),(1356,2596457951153752811156005775056937),(1357,2596457951153752811172501670821936),(1358,1032480683002407275170045272084),(1360,108314177724548),(1363,5071142201107727433211534411751570),(1366,9335011874132683276441),(1368,12080586864),(1369,9003002018100078354585),(1372,111225898279995991260733488),(1374,1126034061355573411),(1375,9003002018649968648388),(1376,103367511432038939215175750),(1377,5152341163862155049332072556773526),(1380,7933059319032997683348),(1382,837760250198573100),(1384,114852638899398226503106620),(1387,113945981437187549299572796),(1388,93092785762510957579747364),(1392,777463219196379063835288641562),(1393,2596457942085776020265824321568788),(1395,959372835784401053),(1409,111528129788949442427977820),(1412,116561924366485),(1413,1107986125593821343),(1414,999917328065290387),(1416,1474585),(1421,972861642219094148),(1422,114852565058374337016070204),(1423,1099008064604971141),(1424,2596457951152682773895092763861012),(1427,100063678742553),(1429,990909028023566469),(1431,1098978926540390548),(1433,846776246755074181),(1436,9002857885317668774041),(1443,5903647236803349577860),(1452,1139539363417227292),(1457,16442687608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc51f832f0565 0x3cc189808b023e 0x2074063809d105a 0xb8406e8491091a) (w 0x181441a882b0e3e 0x16842d285d10ba6 0xd9451b810b0b3e 0xf40fd852704c6)) (q (w 0x6b40f08ac2813b 0x17944c7898b0c02 0x98c06a80c701e6 0x43610988308217) (w 0x42c415811b904a 0x20d40b2882d0bda 0x2ce447a854b030e 0x28dc0fd81150bca))) (q (q (w 0x42e293809d06ca 0x1bec16285ab0219 0xcb40578777023e 0x10ac4158227104a) (w 0x42c246848f13d2 0x2ce407988f50c22 0x17942a582e3018e 0x174406a803d04c6)) (q (w 0x4540c388350d12 0xd9451b81fb013a 0x1454140403d8a4e 0x12ec58e409d9302) (w 0x1a142e9866c818f 0x17bc3e288248217 0x42c4168a8f1036 0x1a143df877d12b2)))) (q (q (q (w 0x20d408a84c91062 0xc6418b80e11066 0x22c2f5811a8217 0x207407088330216) (w 0x207c18c88350606 0x19cc3cb410b8f9e 0x13242e9808b0bd6 0x274a08dc4810c22)) (q (w 0xd5c12088310d0a 0x29ec335823d0b06 0x59628585910696 0x59440d85ef0219) (w 0x46c41686110ba6 0x1a1c072410d904a 0x120430885d3021a 0x114c24340e58176))) (q (q (w 0x2074085810701ca 0xc5c1818835022a 0xb6c40f831901c2 0x396419803d1066) (w 0x45418b803d103d 0x4360798b1a8217 0x1e5a08dc5f90115 0x130c343882d0bda)) (q (w 0x18442e88491091a 0x280c418418788ce 0xd4c3c08741104a 0x1744261868702fe) (w 0xc0c40e81870f9e 0xf440f8319106a 0xb6c072882b0216 0x1a1435a8a2482ff))))) (q (q (q (q (w 0x17b441881878ba2 0x119c0bf848b105a 0x207407080e51056 0x207c18c88350606) (w 0xcc3e7417f807a 0x20942398489105a 0x1f3a019c8250906 0x17440b28a8f090a)) (q (w 0x17bc40d41658ade 0x17b4045882d02ca 0x209401986070bd6 0x1a14512877d12b2) (w 0x1744308817f1062 0x3841818835103a 0x42c01e881f0632 0x20cc072882b05b6))) (q (q (w 0x236000808c8067 0x222a072c2ed044d 0xfe43c8885007e 0x207a085c5750ac5) (w 0xa209fc8bb027e 0x8c443741658b96 0x20620bfc76d0dbe 0x3bc42c41af835e)) (q (w 0x81e1b7887081df 0x20b210bc2b51055 0xad43a14227856a 0xf5211ec759045b) (w 0x8fe26d84910bbe 0xb0c57081ed064d 0x7bc0f8814683db 0xa8e28384c4828f)))) (q (q (q (w 0x285a159caa10f75 0x47443380270b7e 0x219a15ec0db05ae 0x59615e819f02ca) (w 0x8fa03dc67b00f5 0x8fe12885790aea 0x1a1430884c900dd 0x135408a406f8ba6)) (q (w 0xb0e135862a84a3 0x179c212861f0385 0xb5e26b81148597 0x2bc07980ff0fcd) (w 0xb76216860101ce 0xb86079836d052d 0x83c106805b0795 0xb8e17688a280b7))) (q (q (w 0x4520f1c1e30ac5 0x23f443342ed95ce 0xc0c4c088768627 0x932193c5e50e02) (w 0x73c597424d930e 0x56408a432f8bca 0x22ec10088a282b3 0x80608a82f905de)) (q (w 0xd5419f80b90115 0x3d430c41b5836a 0x23a207ac0851496 0x1a3407d89151642) (w 0x37448580b10a72 0x184406a8201022a 0x105c49481b51146 0x22ec197846304ea)))))) (q (q (q (q (q (w 0x20ca0dac2630a2e 0x38445d8201854a 0x99c0e485e50502 0x22320e4c1b5111a) (w 0x6d645d81b50402 0x6d4100c0e11529 0x272a0dac1c908c6 0x21c35581f104c2)) (q (w 0x179412641c9806e 0x8ac09382c4849b 0x9862c28460824f 0x9fa00ec4af0039) (w 0x142c04542a58632 0xc361868114865f 0x25320ebc1d70ef1 0x228c49484c90712))) (q (q (w 0xd5e06188330382 0x2d8c25688dd0c91 0x8dc1cd89150012 0x16441ab862f12aa) (w 0xa9c37b894b0116 0x20cc0e085db1146 0x18bc19c42378186 0x24a43468a4c8673)) (q (w 0x8dc45d80790672 0x228c153893b0efa 0x20cc0e085db04ea 0x8de04580c30276) (w 0xce62b5861f009d 0x22a1abc5b50115 0x33408643898a12 0xe6e251886e821b)))) (q (q (q (w 0xf2052c0a502f9 0x180c35b403d8576 0xc2e2f2830a82fb 0xe21dcc0e10aa5) (w 0x41f040398bbe 0xf2e2f38ab2877b 0x42a19cc4cf0671 0x11fc05e410b8c3a)) (q (w 0x4a62e88128817b 0x10720fbc1cb03ed 0x179406843d58bba 0x2362a0808c81a3) (w 0x1aba182c6790609 0x172c0a443db8562 0xf862f6840c8293 0x12721ffc6910761))) (q (q (w 0x1794280440d8bba 0x7d617d81f48823 0x392022c3190089 0x411f40e58bae) (w 0xfb62f683ec847f 0xb220bc5d108a1 0x17b403d402d83a2 0xe2e1c5852880f7)) (q (w 0x59a086c0070219 0x175c52a41678ba2 0xcc62de8330883b 0x55a16ec26f05b9) (w 0x56c01d415785d6 0x56e17581ec8077 0x82202dc2eb00b5 0x189c04541ed8ad2))))) (q (q (q (q (w 0x10b62fe808a8413 0x22a21cc6230115 0x1a6c04544518c4a 0xd561aa808a88a7) (w 0x22a1a5c34b0115 0x163c0454345868a 0x11a6287808a88bb 0x22a1adc35b0115)) (q (w 0xd3c045434d869a 0x121e2c6808a869f 0x22a244c5910115 0x19ac045449d8a1a) (w 0x129e333808a8947 0x22a257c6690115 0x19bc04544c18cca 0x131632a853a8117))) (q (q (w 0xd8226ac6550c59 0x195428c43618caa 0x4ae095811489af 0x45226ec4eb0229) (w 0x19c08a44df89ce 0x1a6034811480cf 0x45206ac0d50229 0x32408a40cf819e)) (q (w 0xc5e18b81148193 0x45218fc31f0229 0xc1c08a4325864a 0x139e2748114860f) (w 0x4520cbc1970229 0x37c08a419b8336 0x34e069811481bf 0x452032c0650229)))) (q (q (q (w 0x63408a405f80be 0x62e0c58114831b 0x452268c4d10229 0x138c08a44e189c2) (w 0x86e10d811489c7 0x4520a9c1530229 0x53c08a415182a2 0x4de09d8136822b)) (q (w 0x4d2098c13b0261 0x4ec09941358276 0x53e09d83148267 0x13ba18ac13b09e5) (w 0x4ec18d44e98276 0x1e609d80788637 0x1d4a09dc67f02c5 0xcbc0214163953a))) (q (q (w 0x13ae24384c10a9a 0x5be2e6816f05a5 0x22a251c5830945 0x1122277c20906aa) (w 0x129a12fc0d704be 0x102c34a444986aa 0x13de06b898289e7 0xd82280c55f0989)) (q (w 0x8ee14a8b0b0476 0x15fc0f880030e95 0x256c115822f1162 0x7fa284c3330df6) (w 0x9dc07741ff83c2 0x228c172887081df 0xb8e17189288a17 0x143615582ad0f9d))))))) (q (q (q (q (q (q (w 0x143e2868b270fa9 0x1466216834b095d 0x12c2294c5e50385 0x14b62f586730c16) (w 0xbdc303453b88ce 0xd3c1a6808285ef 0x124406e8a46869b 0x4c1c883ba8a83)) (q (w 0x3742f3800b002a 0x29da00ac4cd0922 0x10b42244391949e 0x114421c829e8893) (w 0x155e19780808a97 0x245a2afc4451611 0x17ac2f6834b131a 0x15de0ef87748adb))) (q (q (w 0xd2c509829701e6 0x15da2bdc42d04c6 0x284c14b80f30616 0x223c216834b04c6) (w 0xafc15586790fde 0x174c01e8607117a 0x153428081b68aef 0x219c0ef81cd00ea)) (q (w 0x3ec3ba80430c02 0x1406185826301e6 0x22c40018505008d 0x1dd4196809f0cba) (w 0x219c29c8297010a 0x1bec46d87c70c02 0x185c4ad83050cf2 0xb7409a80ae8007)))) (q (q (q (w 0x14e43ba80cb0856 0xc48b898d0692 0xc0c18b88a50d66 0x2724131810705b6) (w 0xc2c2bd850104ea 0x15b42bb87650ece 0x261c2894003906a 0x9d44e4830b0006)) (q (w 0xc15a88728007 0x34c0ac4003906a 0x12241bf409f80ca 0xad449440af8696) (w 0x95a280c83505bb 0x1416253837f08ba 0x219c131850110e5 0x15b615a88348a27))) (q (q (w 0x15de079830b0ee9 0x1ec19682970366 0x4d203dc2630c02 0x3cc4ae80e781ce) (w 0xc5c48b807b06ba 0x3744ec82851592 0xb7443982630bce 0x144c0398601106a)) (q (w 0x271a03dc2c11252 0x78c2a642858872 0x78e08d84870872 0x11c2b8856900c1) (w 0x102418280a9017e 0x1bec4ad87410dbe 0x181c3b2876f0eda 0x6a41fb851c808f))))) (q (q (q (q (w 0xe8415942c18396 0x10b425342b38882 0x109446442dd8696 0xfde247855686bb) (w 0xa5a204c5370529 0xf62220c42d06aa 0x6540c6819b09fa 0x137c0348158831b)) (q (w 0x13442958a3880d3 0xcfc047811502b2 0x1462047c1a3087a 0x4440f341958712) (w 0x2140a185f08223 0x50e1b2832d087a 0xe041bd834f09f9 0xd14183837a8337))) (q (q (w 0x6420cec19d0912 0x1174045430788ba 0xd061aa8340869f 0x13aa1c0c2090891) (w 0x22d21ecc11b0872 0x6d450a44498bda 0x62645d82af0312 0xb62157c2ef1125)) (q (w 0x8241c083550812 0x136400a42d9885a 0x13242d482f6802b 0xe06180848108f6) (w 0x22a204ca8b0c71 0x6d43f6447b8b06 0x134621c88008903 0x1f020bbc49d02ed)))) (q (q (q (w 0x3742488439002a 0x46c1a68504802b 0x654079813289d7 0x82413589a905b2) (w 0xdec216814f00fa 0x12240d1834b06fe 0xe242138132829f 0x12bc2e682d3093a)) (q (w 0x1224181820904ca 0x136440041338bce 0xb66245841485a7 0x38424481a30335) (w 0x10e424384a68337 0x172428c44158236 0x61a245c867093a 0x8dc474449d88ea))) (q (q (w 0x20ca11bc8711216 0x35453544a79476 0x10b621681f88a0b 0x144e06980c90ed5) (w 0x4ae0c5812b02a5 0x1aa43d58a5d089d 0x4f4163418b8bbe 0x114c18f837a8aaf)) (q (w 0x144429b84ee86f7 0xdee1a5837a89df 0x1f40b8828d02a5 0x632146c3770116) (w 0xd3c041418d8466 0x56406b8868869f 0x2d1a29bc4ad0976 0x54c1bb84fd02da)))))) (q (q (q (q (q (w 0x17c03280d7069a 0x12b425d853710d2 0x1342032c1970466 0x12940a9416d88a2) (w 0x218448a44a584a2 0x21aa268c467091a 0x119c238811701f6 0xb8c12e85088a6f)) (q (w 0x17cc3e188d71146 0xcc0a0881a8a13 0x10220a0c82b0f9e 0x284a2bdc46b0836) (w 0x17ec451457d83be 0x25dc3a74581922a 0x1c4a2c5c67f12a6 0x98c167828903be))) (q (q (w 0x163e13687428b1b 0x16fc04c8031157d 0x26617c82ae8063 0xdf201ac03510b9) (w 0x1bca066c0cd01e6 0x77450942af8a72 0x180c131843d0202 0x7761db88788203)) (q (w 0x3ec08685390a3d 0x15441c1410d891a 0x63c2f383a301c6 0xab440d40e381c2) (w 0x4ce1a28132831f 0x27020c7c18f1065 0x87a156c56f0602 0x23a210fc18f020e)))) (q (q (q (w 0x87c0f542f9890a 0xafc41a418f831e 0x114421c88c883d7 0xdf62a483d8843f) (w 0x1f521ecc41710c5 0x3841ee84810a1a 0x12340ea875687bb 0x2604208837304fe)) (q (w 0xdce06e85e30862 0xdcc20bc2ab0065 0x120c296450d800a 0xedc43f83010986) (w 0x260424d44838a1a 0x15cc1cb83de8937 0x48c1e084030a12 0x17dc4f9823103e2))) (q (q (w 0x8bc162857f0456 0x1bec4ad86df02ae 0x19dc30587770efe 0x97417185f30f86) (w 0x55e26188a30666 0xc5c0ab8a891245 0xc9c47488330936 0x3742f18483111a)) (q (w 0x6bc0c783dd079a 0x7340c186b082af 0x55c2a0849103aa 0x63c2f183cd01ba) (w 0x81413f4157835e 0x178c0ee83171302 0xbda102c0dd06ca 0x104400b84670ade))))) (q (q (q (q (w 0x174406e82010862 0xc0434385ef082e 0x5e26180dd0402 0x206c43f82291115) (w 0x81418084c3002e 0x5e06e82010d0e 0xc5c34584c30929 0x126c49182e30816)) (q (w 0x5c19388e91066 0x5e06e82010bc6 0x10440c1827b0b99 0x5424881d5039a) (w 0x46c1e680170a82 0x63c2f1843102ae 0x8d440f4017835e 0x5c1a141578556))) (q (q (w 0x15140f189c6802f 0x874494418f8bc6 0xb0a00bc017111e 0x652100c5e3084a) (w 0x59a0cac48908a2 0x11c426b818d05de 0x13142a642058c22 0x7de0ef81f703fa)) (q (w 0x10c3ac81cb04da 0x12440d180cd057a 0x297c4398601040a 0x434265885b10d6) (w 0x2ae2117c8710bc6 0x87c12084f908f6 0x19403483770a36 0x289c06b81970466)))) (q (q (q (w 0x19643886850816 0x2bc10fc22309f9 0x1b7c03284910346 0x1dbc3b689450e82) (w 0x218c23986070ece 0x21bc11786850696 0x14cc30084cb10b6 0x21ac4388a5f10e6)) (q (w 0xec2032c5e3021a 0x19cc52f886302fe 0x178c086881910e2 0x15bc1508a1e82ff) (w 0xa54196886f048e 0xaf43ac826d03be 0x5fc24881a3019a 0x2064300860b0ce6))) (q (q (w 0x21c42f1810d14be 0x43452f83d882ff 0x178c40c824710e2 0x271c12f422f8ade) (w 0x12240ca814f082a 0xd2c437822f0922 0x5c127806502fe 0x2172032c8730a66)) (q (w 0x19643880650562 0x1b6401983a30a29 0x39a0bfc5e30066 0x25c407f895d0692) (w 0x2cbc18181d510ee 0x98c2f182f313b2 0xafc0bf40e785da 0x2cbc2a1822081ff)))))))) (q (q (q (q (q (q (q (w 0x1d4101422f8bc6 0x6dc03b81010d9a 0x1c403bc1cd03be 0x119c23a8423045e) (w 0xab43be89590c0e 0x19cc2f580ff0fd6 0xbb430085e30ba2 0x39a080c2630a2e)) (q (w 0x18042f1842300ee 0x92203bc2630a2e 0x1e0c2ae86e70d7e 0x133426c87bf0026) (w 0x1342a1844f095a 0x60c29482f911d2 0x2cbc0dc81d510ee 0x19d403b809305e6))) (q (q (w 0x1fb4491856f048e 0x5fc30085e30202 0x98c28b82ed0602 0x24e079895c80ef) (w 0x39e18584a9079e 0x135409a809307a1 0x7340c1852901ce 0x219c597830300e6)) (q (w 0x1dc06e830b070e 0x19417682630bc6 0x8a43f54077802e 0x1a1c26182bf0fbe) (w 0x24e13185170602 0x2cbc26c863b0b71 0x271c2f1880711b2 0x127416c8b2e81cf)))) (q (q (q (w 0xafc04b80710fae 0x654099841501ce 0x145c2f180930912 0x98c14b817f05da) (w 0x18041a58a1303be 0x271c169844e80e3 0x12240ca8183082a 0x15bc597848503aa)) (q (w 0x1fb449188e905e6 0xbb418085e300e2 0x284c0ef82630a2e 0x52038c6010696) (w 0xf3c1e28653062a 0x37418580f31486 0x284c14b81df00e2 0x18042f180770696))) (q (q (w 0x5c03282ed04c6 0x1dd403d80cc80e3 0x2cbc18181cd114a 0x1fbc06e830b070e) (w 0x5fc13185e3057e 0x15dc53e817e80ef 0xd2c509829703be 0x1804038892900ee)) (q (w 0x1c600b806504c6 0x1de05c80ff0749 0x14ea03dc4c50491 0x150c227844d095a) (w 0x2cbc16d81cd0306 0x1dc06e830b070e 0x1de13185e30172 0x178c2948285089d))))) (q (q (q (q (w 0x22ec50a883281cf 0x10940e140ff946e 0x152a080c5e308a2 0x137c34688d90452) (w 0x54256831b027e 0x14a407382090872 0xb6c0e781cd0306 0xc2c1c38141165e)) (q (w 0x40407f810701ba 0xa2c2f1843100ee 0x1edc45e401584c6 0x5c0328071002a) (w 0x5200bc277002b 0x206200bc01706de 0x1114223406588ae 0xc8c2908651071a))) (q (q (w 0x1c60e880010bc6 0x143c44689331065 0x6a403883d480ef 0x114c017407183a2) (w 0x15140fb838c81cf 0xfc400a40ff8c02 0x23a452089228203 0x1d6413784648267)) (q (w 0x6a403886010306 0xd7455e413583a2 0x9b40ef81cb03fa 0x42f1813506c6) (w 0x1b94324413580e2 0x5fe02280648283 0x6de00083310a51 0x1dc2f1817f146d)))) (q (q (q (w 0x27d442e417f8202 0x19420e1c3710596 0x42f184e7063e 0x5fe1f8817e83ef) (w 0x2e4117c0451621 0x178c08081f902fe 0x20820bfc0770c02 0x7e646b87db057e)) (q (w 0x80440e417f82fe 0xc84195891f145e 0x7e408042358aca 0x7e62f1822e8203) (w 0x1dc08081b700c9 0x15e42ba81c280cb 0x40421681f900ca 0x40a032c07702fe))) (q (q (w 0x6da0bfc5790aea 0x19443882cb11ba 0x1961f880770202 0x235c43d82ab1041) (w 0x3341c14017802e 0xc0423981cd02ce 0xc2c30588c1165e 0x232c06e82ed01c6)) (q (w 0x43400a885f11b6 0x4062f585e300ca 0x70e26b88230319 0x1d0c13681cb01fd) (w 0x20b440e8205019a 0x17ac0d48043056a 0x178c08684cb0202 0xfba07fc01700ca)))))) (q (q (q (q (q (w 0x25643c28491099a 0x20b4517877d084a 0xc8419582b5046a 0x194086860101fe) (w 0x19cc00b81010bc6 0x181c2b78ad681ff 0x17ac51e84731062 0xad441682fd0ce6)) (q (w 0x3fc2f18065021a 0x15b400b8101044a 0x23a207fc0170202 0x6343a084c30e9e) (w 0x540e184d70f02 0x434491891511ae 0x24a400b80650bc6 0x7f403d410181fe))) (q (q (w 0x1dac03a81df0396 0x68c15e88fd0626 0x18040808491019a 0x178c0328017021a) (w 0x71454c410181fe 0x182c33b81328387 0x4f400d41339066 0xc443c989890142)) (q (w 0x248c33a856f048e 0xcfc0d388a304b6 0xaf40f9876b065a 0x4cc24880cd0346) (w 0x182c08082fd0382 0x24a441980150bb2 0x10c407f87c311ae 0x6e00b8065020e)))) (q (q (q (w 0x22a2050c85f0029 0xcd2066c015007a 0x40613a80ff8a4e 0x6e00d80b9019a) (w 0x56402f834d069d 0x1144128812b094a 0x1940cb80d70236 0x3cc3d3412b8466)) (q (w 0x234c0e681870606 0x17b42388a6b052e 0x38c1858263165e 0x235c46d88cb01ba) (w 0x43408d80150142 0x6c1a585e300ca 0x10e404540a1802e 0x1a45178171090e))) (q (q (w 0x65c119812b02a6 0x12c40b384ad01ae 0xad41f2881d0c22 0x842f1810d0236) (w 0xd2c34380650996 0x1a4174836a80d3 0xc4a034c0650996 0xddc4d082550352)) (q (w 0xd2c03282330256 0x1940cb80170036 0x4ae47e80b681c7 0x26842ca845108f5) (w 0x13e409581a90aca 0x1e0436f87410a36 0x38c2618a270efe 0x23a4345846f0816))))) (q (q (q (q (w 0x1a449188a3122a 0x8942f1810d0236 0xd2c03284cb0142 0x28428080170036) (w 0x3dc2778aa680d3 0x8241a089a901e6 0x43408d826b0402 0x38e1a585e300ca)) (q (w 0x20744168471030d 0x1940868a5b056a 0x70a099c0210bc6 0x248c451868b0c22) (w 0x89417e81331066 0x5c03480e30142 0x1a605085010036 0x882050c21f00c9))) (q (q (w 0x97c050814f01ba 0x68c20a837f138e 0x1a424881950912 0x5c00d80650696) (w 0x5406688d6802f 0x5600b8101002e 0x9dc00bc071035d 0x5e00a801706de)) (q (w 0x2a1c14f85d507d9 0x151416084f50362 0x12b426984e50566 0x39c08683bd05e2) (w 0x180400080650bc6 0x540e88017026a 0xcd403885268037 0x5400b81350036)))) (q (q (q (w 0x6e168881a802f 0xf0a034c31906e5 0x9a4034827f000a 0x3bc06e8319155a) (w 0x5d2002c01500ca 0x15ac178823f0a7a 0x403280050922 0x23413f4005802a)) (q (w 0x19407780dd0632 0x1600a800508a6 0x99c1dd40698302 0xa403480dd073a) (w 0x12342ff842312ae 0x5400080650bc6 0x1c439f801a80e3 0x3e4098401b800a))) (q (q (w 0xfcc28384ab08be 0xfec1388079097e 0x108c4ab83cb09ee 0x5c00085e30bfe) (w 0x5401c849109b6 0x41458d407980ca 0x10ec2f1844b0232 0xe403c806901ba)) (q (w 0x19400d84db0922 0x2caa00dc005002a 0x15e4081403981b6 0x1e600086511436) (w 0xf3a046c57503c5 0x2a3423280d11656 0x42f1842509a6 0x63a050c06501ba))))))) (q (q (q (q (q (q (w 0x62c21389fb0af2 0x37400085e3089e 0x23408d80a1138e 0x7ec34140a180ca) (w 0x1a4021808d0142 0x6c002801500e2 0x9bc01c83ce800b 0x10942698abd08ca)) (q (w 0x180400080650bc6 0x123401889568037 0x1eaa018c0650bc6 0x178c50d8079138e) (w 0x41f9814080d3 0x35c18f806880e3 0x336000817e80d3 0x1b7c39e878b0275))) (q (q (w 0x35e39b87310e6a 0x217c3d0886307c2 0xf8206ec5eb10d6 0x181c41687650e62) (w 0x2ac406e85d5056a 0x3b40c1816508ce 0xdb414a829703be 0x1e420c80cd0c92)) (q (w 0x1a433d85eb08ca 0x178c000803100e2 0x5400286010036 0xe411e403180ca) (w 0x194018826d04de 0x14dc06e4031800a 0x28f41f6882c8073 0xe4034c5d5056a)))) (q (q (q (w 0x110c58d80ed1562 0x11940cf81650832 0x139c256886705aa 0x5400086010062) (w 0x178c0328005021a 0x3742d183ec8073 0x3b4034886b10c6 0x4443bc80250226)) (q (w 0x36c014800b08ce 0x9b41378ab1047a 0x178c08680390b96 0x139c27284ad00ca) (w 0x6c30080310566 0x2e00280150002 0x2e005803501fe 0x14440b5807309d5))) (q (q (w 0x178c08684530a32 0x6c00b800100ca 0x2c1ed8025802a 0xa44f0400b800a) (w 0x259c246842312ae 0x1532018c0650bc6 0x6da01ac56303fe 0x18042f18263019a)) (q (w 0xfd201cc0150036 0xd5c1f984bf0a4e 0xe4005823f0ad6 0x403280050036) (w 0x2e1038005802a 0x108c4ab80290aa9 0x403285e3091a 0x13d2014c005002a))))) (q (q (q (q (w 0xa402180a1011a 0x54032840d0172 0x592005c00b000a 0x11940958651087e) (w 0x178c135833f0612 0x400d88dd00ca 0x1400a800b0c02 0x1a623780d68053)) (q (w 0xa5c20c80ed09a1 0x36c0b28b2b089e 0x19441b6812b0742 0x7dc03480650c92) (w 0x6c46e89230172 0xe443880210bc6 0xc448a860111d2 0x235c00a80010016))) (q (q (w 0xd2034c0050f86 0x15142c1832d0366 0xacc27a89790b16 0x228c30b8069095a) (w 0x2e433f84ff0052 0x245423788710042 0x6c46e89230816 0x5c00080310086)) (q (w 0x180447485e30072 0x5e00280150016 0xe400b80250539 0xd5a00bc0050016) (w 0x5c11f82f10172 0x14005801b11ba 0x1603280150002 0x17940e783b90971)))) (q (q (q (w 0x1d0c28a8b328017 0x179401989871302 0x261c4c0800a802b 0x14b42f282db0602) (w 0xaac44781dd0976 0xa4423c850f002a 0x2e13a8365000a 0x13b200bc0f90225)) (q (w 0x2c2b285eb0c16 0x2e00280ef0522 0x2c00dc21d111d 0x8e439f807e8017) (w 0x2e002800b004b 0x9c1ba801709f9 0xf9c029855f0676 0x1944002854507d2))) (q (q (w 0x5e00085dd0c96 0xa92013c2150215 0x1d8a014c1d501b2 0x544c080290556) (w 0x3bc18c89870a1e 0x14012800b0bba 0x143c15580148017 0x3bc13a83b70063)) (q (w 0x145c2a980f0806b 0x8a4044403981c2 0x143c43f80390602 0x223c40d84bd0d0e) (w 0x1401a8031110a 0xaac517403581de 0x1a616b80659362 0x3441e780290a1d)))))) (q (q (q (q (q (w 0x1a42748a8d093e 0xc6402783ab1366 0x179401a800108a6 0x2c08d800501de) (w 0x1544f1400b8686 0xa60a98159023e 0x120201ac00b040d 0x15bc581404f8552)) (q (w 0x23a449180558462 0x1448585d70976 0x20cc027860b0cee 0x2c494800b111a) (w 0x13c4464069806a 0x58a027c00b1066 0x1a2c118856f0162 0x5bc21589230292))) (q (q (w 0x82413283450b9a 0x11dc08d85e50976 0x228c16d80051216 0x1542058611092a) (w 0x13c47489230d16 0x12ec419803500d2 0x2c48589290bae 0x1a0445d404f800a)) (q (w 0x248a034c00b009e 0x1448584bb0452 0x120441988e900e3 0x27d4347800f00d2) (w 0x2c494804f1176 0x1a602981d6809f 0x24ca039c3ab16b1 0x127c2744079881a)))) (q (q (q (w 0x20cc03c816880ff 0x2c446804f006a 0xd606487588017 0xfa018c03101dd) (w 0x3bc00280310766 0x13e01c850e807f 0x1df44ac896310fd 0x132402783010252)) (q (w 0x3bc0028031110a 0x9401f86730bd6 0xeda012c01b000a 0x221a018c2750556) (w 0xaac43f87c507ee 0x12543be840112b2 0xc426483010f7e 0x68c0cd81a5002a))) (q (q (w 0x1404486850912 0x942878157002b 0x206a018c0ef0016 0x143c00a80310e7e) (w 0x6c077800b004a 0xf4c2af8286802b 0x14bc04a8a49023a 0x123c1f183850102)) (q (w 0xba00dc005065e 0xc7c32640258ad6 0x15ac00085dd09c6 0x42ee83508063) (w 0xfc1d58064807f 0x13e2b583190672 0x99422c84cf0199 0x1302032c38f0bba))))) (q (q (q (q (w 0x133c1c4852f060e 0x1e61ab811b0002 0x2361ab837d0119 0x133c32682bb0065) (w 0x2561ab80010bba 0x54077804f0685 0x13e49180158016 0x126a050c015040d)) (q (w 0x3462f2831701aa 0x4942c4895b1415 0x126450487770242 0x15bc1238a250622) (w 0x344264804f0cea 0xb8c12e833311d2 0x1dc19381b51146 0x24a42eb80a11066))) (q (q (w 0x1448588d70f86 0x5444685f30172 0xce446e879a809f 0x81c06bc56b0002) (w 0x5400580b9009e 0xd342098800809f 0x13042578531090e 0x2c244811b002a)) (q (w 0xe4c2bd40d9809e 0x23a400d8545122a 0x1144546835910ee 0x175c08d83c707a6) (w 0xb8c0d185e50912 0x13c49181b50ade 0x242c06884c90016 0xc9c4518611000a)))) (q (q (q (w 0x5449480a100ee 0x16641a684a28037 0x14c40b684010826 0x122400a892301b2) (w 0x7a206cc04f0016 0x15341c581d90376 0xebc2cc858302f6 0x2b0405a80c1075a)) (q (w 0x11ac0048409025a 0x2454021841b0bea 0x46c3e184f9065e 0x1cc4446825d048e) (w 0x1aec3c186e70eee 0x18e43bf86df0efa 0x1448585d70992 0x248c47486110ade))) (q (q (w 0x10e00a800b009e 0x7bc0f8838b0259 0x83420d85f500b2 0x6e405a8915041e) (w 0xe142a28467091e 0x36452483eb07ce 0x1aec36f801b0086 0x1e0c3be877f0dda)) (q (w 0x132430886390eee 0x228c171856f048e 0xc9c0da81a301a2 0x2842f2883300ee) (w 0x248c44687c30912 0x24a42eb800b009e 0x5a400280151216 0x234400401b802a))))))))) (q (q (q (q (q (q (q (q (w 0xfe40c885308087 0x12bc260835f08ba 0x408d84cf0712 0x1fb40218357007e) (w 0x35c03288bb13ea 0x6c1ab803f0142 0x2c00a804f0236 0x5658888d48017)) (q (w 0x954433800d0b1d 0xd94300814d04a6 0x160c2fd828c8037 0x13c4304885b05b6) (w 0x108407280c70162 0x1db44a28a9d0dbe 0x20641a581970ece 0x11e4437856f0d0a))) (q (q (w 0x27c00d40438976 0xd9407581970466 0x135c02a818c8037 0x182c1b484bb10de) (w 0x21cc339800b1032 0x13e431800510d2 0x14e40118035022d 0x27a01ac0fb091e)) (q (w 0x88c13687590a56 0x95427e8867001a 0x8cc0cb860104a6 0x3d421e400d831a) (w 0xc140068377065a 0x217c265823310b6 0x4243b2895b0f42 0x218c4b18767128a)))) (q (q (q (w 0x182c00288690bd6 0x65c01a886b0ce6 0x186452289a8801b 0xcf4130858910b6) (w 0x91c2308a250ade 0x42401a886b001a 0x251436f804f10de 0x1d943b3876d0e62)) (q (w 0x19cc305896308fa 0x1e84439881910c6 0xda4300886910be 0x540cb800b000a) (w 0xad400d400d8bd6 0x6e3398005042e 0x1f142b787a30ecd 0xad42f588251062))) (q (q (w 0x1400d82fd042e 0x141b4800d0ada 0x22a006c0150016 0x172424984690a8e) (w 0x13f443382cd0446 0x14119837704aa 0x2c1a581970c02 0x1542d383fe8037)) (q (w 0x12ec343801b0086 0x21cc40c886310de 0x141b4860110d2 0x10e0058015001a) (w 0x12ec15a872f05ed 0x1a1c17e821708f2 0x11e4001404f8042 0x13c48688eb124a))))) (q (q (q (q (w 0x141b480430036 0x10e00a800b001a 0x216c23e8a5f030d 0x21cc431886f006a) (w 0x207201ac00510d2 0xad441288310426 0xa02ac021042e 0x2434475892508fa)) (q (w 0x6740c6803500aa 0x65c00680430912 0x360058015000a 0x1df435d8633044d) (w 0x85c06184c90252 0x132c42d403585f6 0x59c021c30105de 0x21a443984790c16))) (q (q (w 0x85a032c5eb000a 0x208c3be895904e6 0x15b433d85eb000a 0x10c296406580ca) (w 0x21cc43184c908fa 0x88a021c00510d2 0x53425884fd08ce 0xd9400282170992)) (q (w 0xd203bc2ff0346 0x182c03b80550bf6 0x10c2f580050ce6 0xda403280430ada) (w 0x3400a800b000a 0x20c234808a806b 0x44c0f080510a8e 0x14e414987590b92)))) (q (q (q (w 0x5f44f480b103ce 0x16a452f814b01f6 0x1844177868500de 0x1804265885b10de) (w 0x21a423e84c90696 0x21ba021c863000a 0x53c18086870452 0x206426488630086)) (q (w 0x10e002886910e6 0x2bc12a848b09f9 0x30c03684890346 0xbfc0108005042e) (w 0x154027814e80ab 0x10c2b68043000a 0xda4005800d006a 0x361ed8015000a))) (q (q (w 0x37c28a82bf0ee5 0xa0c1408987019e 0x28dc13185e5062e 0x4fa01ac00d0016) (w 0x3545358317007a 0x342f2800b006a 0x22b42f682128087 0x86c18b8179116a)) (q (w 0x10c167809b007a 0x35453583170472 0x342f2800b006a 0xaec45e4043800a) (w 0xc5c0198043009f 0x179401a80d514d6 0x14b201ac00b001a 0xc0410884c90722)))))) (q (q (q (q (q (w 0x10e1318517000a 0x10c02ac1eb0fdd 0x28c5354043946e 0x1794019874300cb) (w 0x1bc0ea86d880df 0x77c04985e50066 0x18041a582971426 0xe4417b406f84c6)) (q (w 0x15bc2648381012e 0x122404d81a50d0a 0x1428b830100de 0x28dc2e8804304c6) (w 0x154005800d006a 0x1e1c1b6857c8087 0x18040028503073e 0xe7c170830b04ea))) (q (q (w 0x9d430080050a06 0x11e40b3405584c6 0x182c14580390602 0xb3a037c0550bd6) (w 0x11b447280fb055e 0x25644b1806f0a5a 0xc0426486350efa 0xe418586730c16)) (q (w 0x17ac02a85d30516 0x11f4001809a80df 0xa2c01c800511d6 0x17b4258400380aa) (w 0x290c3ab860908da 0x2240ef80f30d0a 0xd2c4c68a13052e 0xc18084c900de)))) (q (q (q (w 0xa2c002803900aa 0xc2c13185e50c02 0xc040e782808007 0x22b423e852d05b6) (w 0x98c2f280a50992 0xe600280030472 0x1401c80a51179 0xcc04e40398006)) (q (w 0x110418d40338bca 0x98c2f280f31302 0x11e422d806c80ab 0x181c2c6844880db) (w 0x174c0d087670576 0x132403682630066 0x2392036c0050472 0x11f423687390572))) (q (q (w 0x1a14058806d00df 0x22459789b90132 0xc2c2f281cf0a6a 0x2cba03bc0050472) (w 0xaec0588761039a 0xcc18585e500da 0x224342806f04c6 0xc2c03b830100aa)) (q (w 0xe400280030472 0x10c0018033009e 0x2c0068263006a 0x4542a380268007) (w 0x2b4053829907fa 0x14c23287790156 0x14003826f0026 0x137416b802f0c02))))) (q (q (q (q (w 0x21a2006c31f0536 0xcfc0b74013842e 0x1804002826b0bf6 0x21aa013c0010bba) (w 0x23241f6851d002e 0x12b40e8886f10c6 0x2c240484033877a 0x5c2a2849300a6)) (q (w 0xd60e885dd000a 0xd40e581d30459 0x3416b84dd0066 0xdec018831f077a) (w 0xc0028369032e 0xea2019c00b002a 0x12b41da871107da 0x15c438580870082))) (q (q (w 0x29642cd859d0b0a 0x91c00e840b14ae 0x2064437886310b6 0x256c000885f0f42) (w 0x1b7c3b7871b0eca 0x19ec23c86070eda 0x195c09740398bd6 0x184256803b0852)) (q (w 0x16142b285710ca2 0xddc120859b0b3a 0xb9452b8a590286 0x102c00e825b0c2e) (w 0x20843cc8831103a 0x1b7c01c82b5147a 0x1bec4ad89430e82 0x1d943b3876f0eda)))) (q (q (q (w 0xcc00984790c0e 0x9c1bd867b0bd6 0x1774018831f032e 0x41c00283690002) (w 0x4e001800b002a 0x17ec19f830902dd 0x1774300800504d6 0x7402340278002)) (q (w 0x1a4425e84790bd6 0x2c342a48366803b 0x14e40e984f90eb2 0x1d0407d80170a36) (w 0x102c1f6876f10d6 0x21bc431847907fe 0x94300800510d2 0xde4338831d03a2))) (q (q (w 0xef425680e70bd6 0xe600282168067 0x9bc0dc82a71599 0x10641c984650a8a) (w 0x1be44a18437086a 0x30c30387710ece 0x12b4019803908f2 0x941de86710bd6)) (q (w 0x18040e8837901ce 0x2ae2019c0270bba 0x14642c184f90592 0x102c00e845305ba) (w 0x11e425e82470d22 0x2064437886310b6 0x4434885f0f42 0x6fc0e3801e8073))))))) (q (q (q (q (q (q (w 0x8ac13c824b016a 0x256c37c894302be 0x1d9c12d801d0df6 0x20c440e87650ee2) (w 0xad430388210f32 0x85c23c84bd0186 0x7617d80210cf6 0x102c1ff869112f9)) (q (w 0x12f415a88251062 0x146427c821708f2 0xe4010801d08a6 0x574330401d8002) (w 0x1614529886b0c32 0x26f4203833d0546 0x131c25b86490aca 0x217c00085dd095a))) (q (q (w 0x1a200fca570f42 0x3ec24785390046 0x5541064039800a 0x125c2c28405028e) (w 0x15944de84070b3a 0xee12387a110be 0xe2c0d585570415 0x10bc23282590b6e)) (q (w 0xe4c2a281b90022 0x21ac20d80090866 0x133c464854f0072 0x7c05a803b0c92) (w 0x1bb44a186b30dbe 0x1db437d873112b6 0x258c3b287710ece 0x18042f586790c2e)))) (q (q (q (w 0x1e8401f80010bba 0x11f41cd8819048e 0xbac002886910c6 0x121c0ca88c88023) (w 0x442d801105ba 0x742b5803f0346 0x4600280270066 0x1240e484c70055)) (q (w 0x6fc0e381ed067a 0x57c52b82a701fa 0x1be436b89430dbe 0x1d9c3b686fb12b6) (w 0x19e430387650ee2 0x1e64412883108fa 0x30c17d80211042 0xdac15a861704b6))) (q (q (w 0x7e1b28107042e 0xb742438195056d 0x15ac01f8011003e 0x4c0138033003a) (w 0x141b480030002 0x461ed800b002a 0x2cbc14780f313f5 0x560ef823a8027)) (q (w 0x1141928505146d 0x26044fd401d8bba 0xe74249401f8502 0x28dc597801313f6) (w 0x4402280010a52 0x2c30080030bba 0x1124303402b800a 0x77c3b38289007a))))) (q (q (q (q (w 0x32c21b8a431286 0x224348802b0162 0x11e425e8a370616 0x14a420c82630c02) (w 0x11411c85d30002 0x4400e80050bba 0x28da00ec00b0006 0x4400185dd008a)) (q (w 0x54389402b8016 0x561318601165e 0x78414b817306c1 0x27ec13e81ad01e6) (w 0x180400280a5002a 0x1e200ac263003e 0x1c4c2178539021e 0x14a40028b2f1372))) (q (q (w 0x1774022858d0002 0x151c29284c08067 0x14fc0d680130c92 0x7c30089fb04fa) (w 0x177413180010a52 0x254066401386ae 0x14c00985450066 0xc3c00a8357007e)) (q (w 0x74015830b003e 0x4402282630a52 0x1400185dd0002 0x5da001c00b0c02) (w 0xc474401181ee 0x7600183be802b 0x90405f856701d1 0xdfc25980c30152)))) (q (q (q (w 0x248c26b840b031a 0x23a423b88d70f86 0x1d3448a80fb03ce 0x1dfc36f877d0d76) (w 0x1bec11587810e82 0x1ddc4ad8a5904b6 0xda448584bb0d92 0x21c401082e9000a)) (q (w 0x132c45189290cee 0x7e001801d0016 0x156409380c301d1 0x196c4f989bb010a) (w 0x10a400f832d087a 0x256c35d822b14b2 0x1b243bb877d0df6 0x841b487c30cee))) (q (q (w 0x1448584770976 0xba4308825b11d2 0x7400584cb1146 0x7e001892910e2) (w 0x1d4c20f8561074d 0x12d40a581e5037a 0x643458ae30d4e 0x6c09589230186)) (q (w 0x1844174801f0696 0x1f0c30084cb1146 0x21c4005883311ae 0x242c23b89290976) (w 0x7400188e9000a 0x6e00188330312 0x27c27e852b0445 0xc300812b06ee)))))) (q (q (q (q (q (w 0x2c0c682330346 0x564295811c803f 0x1ea015c1a3011e 0x77c0e581fd0512) (w 0xac069851311fa 0x7c21e834700be 0x1804119818d0912 0x8a00fc00b0006)) (q (w 0x42011c0fb091e 0xdfc0ca84fd026e 0x245459086710cea 0x180409580070046) (w 0x248c0d180051216 0x2c26588a30c22 0x48c49e40118006 0x57c16284fb006e))) (q (q (w 0x1bec4ad86f90456 0x19d41a987770f06 0xcb421e834b010a 0x7c06184c90022) (w 0x248c12d861105d2 0x1f0c00e84cb1146 0x2c419890b11ae 0x21c4010800506d2)) (q (w 0x6c00188e91252 0x4600188330312 0x12ec491868b09e5 0x23a449480051216) (w 0xc43888330022 0x292c0b086608037 0x1cc44ad805d0c32 0x101420785890b0a)))) (q (q (q (w 0x262454c84990eee 0x11ac305867515a2 0x54200fc2470ade 0x200409c84e100ce) (w 0x2bc0ce841500fa 0x248c00f81950912 0x6401180d3122a 0x1f0c300812b000e)) (q (w 0x141b4890b11ae 0x20cc0e088e90042 0xfc40d1800b05fa 0xc43889290022) (w 0x57c02e40198036 0x162406286fb12b6 0x1e4c4c48777080a 0x19d45688a99143e))) (q (q (w 0x96c491856f048e 0xd2c45180850c16 0x64196833f087a 0x141b4890b0f86) (w 0x20cc0e088e90042 0x24a400882fd0016 0x160200cc00310e2 0x15bc33a894d1642)) (q (w 0x13240a7860b1246 0x242c1f880190186 0x20cc0e088e9000a 0x21c400882fd0016) (w 0xa7400d80031252 0x147401a40118006 0x65c5ac84dd001a 0xef418e80030016))))) (q (q (q (q (w 0x5c2498222801b 0xb40e9837509fa 0xbc0e885dd000a 0xca200bc00b063a) (w 0x95403f83c900c6 0x23f4189846500ea 0x74265800d002e 0x1804002831d077a)) (q (w 0x440e880030016 0x3600188330312 0x20cc00680250311 0x12a006c0110006) (w 0x2b64014401780e6 0x1d7437d86f90dda 0x19442b2859d0ea2 0xc7c12d80010bba))) (q (q (w 0x4541f48b1e8033 0xddc003807d0272 0xc30080050256 0x2c013800d0bba) (w 0x1e0cb8011063e 0x14e4089805100d1 0x10f42c5891501f6 0x19142568007065a)) (q (w 0x6426e82d716b2 0xdec30b88e90816 0x65c18f80170ce2 0x7401388a30a16) (w 0x20cc0e08923048e 0x141b4800d0016 0x1e008800310e2 0x77c55e8289085d)))) (q (q (q (w 0x324069851311fa 0x102c00c82d7000e 0xdec338861711d2 0xda418f8197002e) (w 0x70400085dd000a 0x20cc491824710e2 0x74013850b1146 0xc006800b0022)) (q (w 0x3a40ed86c2800f 0x15a402b812105ce 0x51c106820b058e 0x10d40fa85b10732) (w 0x3f44d380b5086e 0x11dc37d894b0dd6 0x5437786f70dea 0x1c06184bd054e))) (q (q (w 0x9c451850b04b6 0x1f0c4918247003a 0x141b4890b11ae 0x20cc00681c10022) (w 0xa7400188710016 0xc414e40078006 0x2401c8914802b 0xfc0d184ad0942)) (q (w 0xa9c37b894b0ad6 0x129c3f680271146 0x23a400a890b0186 0x141b48011000e) (w 0x2c419800d0382 0x16a004c00310e2 0x125c02c806b066e 0x159446e86e9048a)))))))) (q (q (q (q (q (w 0x1bec37580090c92 0x96c15386ef0dea 0x15ac01388a3046e 0x42ee88d70f86) (w 0x30c17d82470382 0x129c3f6890b10e2 0x141b48923002a 0x44003800b1066)) (q (w 0x2002004c003001a 0xd5420a84af0712 0x2e41ab8237007e 0x3400380150012) (w 0x180400280110002 0x21da000c00b0006 0xc5c36c8a6b019e 0x259411840078bca))) (q (q (w 0x1c28b89231512 0x2c00082631066 0x1202004c00311d2 0x27d4007868f00e2) (w 0x20cc47480091176 0x2600189290002 0xc0c4d4806503e5 0x17940018601067e)) (q (w 0x1b340ea80010016 0x57a006c0010bca 0x1e242078a530df6 0x12d43bb85a9072a) (w 0x2a742d78a991536 0x19d4568872b083a 0x11fc491856f048e 0x235c3e187ed0176)))) (q (q (q (w 0x132447485d71066 0x1c18080051216 0x400582630a2e 0x24a4305800d1146) (w 0x123c48a400f8006 0x266427c86190102 0x161437d895b02b6 0x1ddc20084050b12)) (q (w 0x19d45688a991536 0xdb4491856f048e 0x9340958085065a 0x3c18583130346) (w 0x235c3e186010c16 0x1448585d71066 0x1c18088e90012 0x400582630a2e))) (q (q (w 0xc00688a31252 0x5542c3855a801f 0x7a40a385b10376 0x2f450780b301fa) (w 0x2ec23f804d028a 0x1b9c36b8777048e 0x18e43be86bb0f06 0xc042eb84c90ade)) (q (w 0xc2c09540118c22 0x95c04280110fda 0x20040c983d7015e 0x105449181d903c2) (w 0xd2c0ca84891426 0x145c00688a3001e 0x235c3e18601000e 0x98c41980051216))))) (q (q (q (w 0x24494800b0002 0x1e0a003c00311d2 0x28940d6852308aa 0x2cbc45181b910ee) (w 0x179406a8199061a 0x91c494868d0bae 0x20cc00489230902 0x27d43f68263049a)) (q (w 0x1448580071176 0x26001800b0002 0x15418d835503e5 0x1204185824d0012) (w 0x2e445d89f50fda 0x41318003000e 0x80c10c40078016 0x98c30080b68013))) (w 0x22ec4fa87ed0616 0xc2f28007008a 0x6c00b0002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,121),(2,213),(3,252),(4,579412160188480116289300619309),(5,182),(6,190),(9,76471310414198525528096864),(31,140754468577376),(34,1139544859096834229),(41,116561924366468),(92,12885942392),(194,2292152471272627305893066048929821),(294,846776247694598264),(367,9334876744149534933020),(389,100617461899397),(427,141304223744096),(429,105015642808446),(561,815240603264786552),(576,99513855737880),(956,139103993102500),(1274,532505),(1431,1098978926540390548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x90c47481851245 0x1fb416f82f51066 0x22ec4fa848104ea 0x2c2f28007008a) (w 0xc00080051216 0x118a007c00d065a 0x4c59787790012 0x3c1ab803f00a6)) (q (w 0x934187800d06b6 0x27d43f684810616 0x1c02280b91176 0xc00085e504c6) (w 0x50016 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h84 h100 h116 h120 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1072 u69 69),Z2011,(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1336 u92 92),Z2239,Z3273⟩,⟨⟨Z538,Z4129,Z538,Z538⟩,Z1520,Z2392,Z3610⟩,⟨Z772,(R Z1658 u92 92),(R Z2803 u120 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3985 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1127,(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z392 1),(R Z4061 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u28 Z1396 28),(R u101 Z2311 101),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z602,Z4152,Z602,Z602⟩,Z1543,Z2460,Z3665⟩,⟨Z802,(R u114 Z1758 114),(R u57 Z2915 57),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2148,Z3193⟩,⟨⟨Z458,(R Z4079 u100 100),Z458,Z458⟩,Z1447,Z2344,Z3372⟩,⟨Z668,Z1581,(R u116 (R u114 Z2582 114) 116),Z3762⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z288,Z4021,Z288,Z288⟩,(R u57 Z1254 57),Z2220,Z3236⟩,⟨⟨Z485,(R Z4103 u100 100),Z485,Z485⟩,Z1503,Z2370,Z3508⟩,⟨(R u7 Z722 7),Z1603,(R u101 Z2746 101),Z3854⟩,⟨(R u115 Z961 115),(R u101 Z1932 101),(R u121 Z2979 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3971,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1083,Z2026,Z3105⟩,⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1340 u92 92),Z2243,Z3277⟩,⟨⟨Z568,(R Z4136 u120 120),Z568,Z568⟩,Z1530,Z2411,Z3618⟩,⟨Z783,(R u37 (R u1 Z1677 1) 37),Z2815,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3989 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z424 65),Z4065,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1402 28),(R u101 Z2322 101),Z3319⟩,⟨⟨Z628,(R Z4165 u124 124),Z628,Z628⟩,Z1550,Z2464,Z3708⟩,⟨(R u1 Z817 1),(R Z1791 u51 51),(R u57 Z2921 57),Z3909⟩⟩,⟨⟨⟨Z157,Z4007,Z157,Z157⟩,Z1197,Z2165,Z3205⟩,⟨⟨Z467,Z4086,Z467,Z467⟩,Z1473,Z2348,Z3386⟩,⟨Z685,Z1585,(R u116 (R u115 Z2630 115) 116),Z3809⟩,⟨Z895,(R u101 Z1892 101),(R u121 Z2941 121),Z3936⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,(R u121 Z1271 121),Z2224,Z3260⟩,⟨⟨Z490,(R (R Z4111 u100 100) u124 124),Z490,Z490⟩,Z1507,Z2374,Z3530⟩,⟨(R u71 Z739 71),(R u28 Z1618 28),Z2757,Z3860⟩,⟨(R Z993 u52 52),(R u101 Z1938 101),Z2999,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1103,Z2031,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z365 71),Z4049,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1384,Z2262,Z3281⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,Z1534,Z2430,Z3645⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),(R Z2856 u120 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3995 u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),Z2117,Z3179⟩,⟨⟨Z440,Z4069,Z440,Z440⟩,(R u28 Z1407 28),Z2332,Z3328⟩,⟨(R Z646 u69 69),Z1560,Z2485,Z3716⟩,⟨(R u65 Z843 65),(R Z1839 u52 52),(R u57 Z2926 57),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z178,(R Z4013 u120 120),Z178,Z178⟩,Z1201,Z2169,Z3209⟩,⟨⟨Z476,Z4090,Z476,Z476⟩,Z1495,Z2359,Z3439⟩,⟨Z700,Z1590,(R u37 Z2703 37),Z3826⟩,⟨(R u114 Z908 114),(R u101 Z1899 101),(R u57 Z2947 57),Z3941⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4031 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1279 121),Z2229,Z3264⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,Z1512,Z2378,Z3564⟩,⟨(R u71 Z746 71),Z1642,Z2769,Z3864⟩,⟨Z1032,(R u37 (R u7 Z1962 7) 37),(R u57 Z3011 57),Z3959⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3981 u84 84),Z35,Z35⟩,Z1121,Z2064,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z369 71),Z4054,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1391 u92 92),(R u37 Z2278 37),Z3293⟩,⟨⟨(R Z596 u92 92),Z4146,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1539,Z2435,Z3654⟩,⟨Z797,Z1727,(R Z2882 u52 52),(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3999,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2141,Z3183⟩,⟨⟨Z452,(R Z4075 u120 120),Z452,Z452⟩,(R u28 Z1411 28),Z2340,Z3334⟩,⟨(R Z651 u69 69),Z1571,(R (R Z2511 u50 50) u51 51),Z3722⟩,⟨Z864,(R u37 Z1873 37),(R u121 Z2930 121),Z3923⟩⟩,⟨⟨⟨Z264,Z4017,Z264,Z264⟩,Z1235,Z2193,Z3232⟩,⟨⟨Z480,(R Z4098 u124 124),Z480,Z480⟩,Z1499,Z2366,Z3469⟩,⟨Z704,Z1595,(R u37 Z2716 37),Z3830⟩,⟨Z917,(R u37 Z1907 37),(R u57 Z2953 57),Z3945⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4035,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1313,Z2235,Z3269⟩,⟨⟨Z526,(R Z4125 u120 120),Z526,Z526⟩,Z1516,Z2382,Z3570⟩,⟨Z758,(R Z1654 u92 92),(R u114 Z2796 114),Z3874⟩,⟨Z1051,(R u101 (R u71 Z1988 71) 101),(R u121 (R u115 Z3036 115) 121),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3968 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1073 u69 69),Z2022,(R u121 Z3041 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1337 u92 92),Z2240,Z3274⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,Z1527,Z2394,Z3613⟩,⟨Z773,Z1659,Z2806,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3986 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R u121 Z2093 121),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z415 65),(R Z4062 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1398 28),(R u101 Z2316 101),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z605,(R (R Z4162 u120 120) u124 124),Z605,Z605⟩,Z1544,Z2461,Z3670⟩,⟨Z803,(R Z1760 u100 100),(R u57 Z2917 57),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2150,Z3194⟩,⟨⟨Z459,(R Z4080 u100 100),Z459,Z459⟩,Z1469,Z2345,Z3382⟩,⟨Z671,Z1582,(R u116 (R u114 Z2583 114) 116),Z3763⟩,⟨Z876,(R u101 Z1889 101),(R u121 Z2937 121),(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z4022 u100 100),Z289,Z289⟩,(R u121 Z1265 121),Z2221,Z3252⟩,⟨⟨Z486,(R Z4105 u100 100),Z486,Z486⟩,Z1504,Z2371,Z3509⟩,⟨(R u7 Z723 7),Z1604,(R Z2748 u113 113),Z3855⟩,⟨(R Z964 u84 84),(R u101 Z1933 101),(R u121 (R u114 Z2980 114) 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1097,Z2028,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z343 7),(R Z4046 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,Z2250,Z3278⟩,⟨⟨Z573,(R Z4137 u124 124),Z573,Z573⟩,Z1531,Z2414,Z3619⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R Z2829 u51 51),Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1145 7),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z428 65),Z4066,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u28 Z1403 28),Z2325,Z3321⟩,⟨⟨Z629,(R Z4166 u124 124),Z629,Z629⟩,Z1551,Z2473,Z3710⟩,⟨(R u1 Z830 1),(R Z1813 u100 100),(R u57 Z2922 57),Z3910⟩⟩,⟨⟨⟨Z160,Z4008,Z160,Z160⟩,Z1198,Z2166,Z3206⟩,⟨⟨Z469,Z4087,Z469,Z469⟩,Z1475,Z2349,Z3390⟩,⟨Z696,Z1586,(R u115 Z2639 115),Z3820⟩,⟨(R u114 Z897 114),(R u101 Z1895 101),(R u121 Z2944 121),Z3938⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4026,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1274 121),Z2225,Z3261⟩,⟨⟨Z491,(R Z4112 u100 100),Z491,Z491⟩,Z1508,Z2375,Z3531⟩,⟨(R u71 Z740 71),Z1630,Z2762,Z3861⟩,⟨Z1023,(R u101 Z1939 101),(R u57 Z3000 57),(R Z3956 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,Z2052,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z366 71),Z4050,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1388 u92 92),(R (R Z2270 u100 100) u124 124),Z3282⟩,⟨⟨(R Z593 u92 92),(R Z4143 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1536,Z2432,Z3647⟩,⟨Z794,Z1712,Z2869,Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3996 u84 84) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),Z2138,Z3180⟩,⟨⟨Z444,Z4070,Z444,Z444⟩,(R u28 Z1408 28),Z2333,Z3330⟩,⟨(R Z647 u69 69),Z1566,Z2486,Z3718⟩,⟨(R u65 Z845 65),(R Z1842 u52 52),(R u57 Z2927 57),Z3919⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4014 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1210,Z2170,Z3210⟩,⟨⟨Z477,(R Z4095 u120 120),Z477,Z477⟩,Z1496,Z2361,Z3443⟩,⟨Z701,Z1591,(R u37 Z2710 37),Z3827⟩,⟨(R u114 Z909 114),(R u101 Z1901 101),(R u57 Z2949 57),Z3942⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4032,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1280 121),Z2231,Z3265⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,Z1513,Z2379,Z3566⟩,⟨(R u71 Z748 71),Z1648,Z2773,Z3866⟩,⟨Z1038,(R u37 (R u7 Z1971 7) 37),(R u57 Z3012 57),(R Z3960 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3982 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1122,(R u57 Z2067 57),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1392 u92 92),Z2299,Z3294⟩,⟨⟨(R Z597 u92 92),(R Z4149 u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1540,Z2456,Z3656⟩,⟨Z798,(R Z1735 u50 50),(R Z2884 u52 52),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),Z2142,Z3184⟩,⟨⟨Z453,(R Z4076 u124 124),Z453,Z453⟩,(R u28 Z1412 28),Z2341,Z3337⟩,⟨Z652,Z1572,(R u116 (R u114 Z2578 114) 116),Z3733⟩,⟨Z865,(R u37 Z1875 37),(R u121 Z2931 121),Z3924⟩⟩,⟨⟨⟨Z267,Z4018,Z267,Z267⟩,(R u57 Z1242 57),Z2195,Z3233⟩,⟨⟨Z481,Z4099,Z481,Z481⟩,Z1500,Z2367,Z3472⟩,⟨(R u7 Z713 7),Z1597,Z2722,Z3831⟩,⟨Z918,(R u37 Z1910 37),(R u57 Z2956 57),Z3946⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4036,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1319,Z2236,Z3270⟩,⟨⟨Z529,(R Z4126 u124 124),Z529,Z529⟩,Z1517,Z2383,Z3589⟩,⟨Z759,(R Z1655 u92 92),(R u114 Z2797 114),Z3875⟩,⟨Z1054,(R u101 (R u71 Z1997 71) 101),(R u121 Z3037 121),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1075 u69 69),Z2023,(R u28 Z3065 28)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,(R Z1338 u92 92),Z2241,Z3275⟩,⟨⟨Z545,Z4132,Z545,Z545⟩,Z1528,Z2401,Z3614⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),Z2808,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3987 u84 84) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z418 65),Z4063,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 Z1399 28),(R u101 Z2317 101),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z609,(R Z4163 u120 120),Z609,Z609⟩,Z1545,Z2462,Z3675⟩,⟨Z804,Z1765,(R u57 Z2918 57),Z3906⟩⟩,⟨⟨⟨Z141,(R Z4005 u100 100),Z141,Z141⟩,Z1194,Z2161,Z3198⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,Z1470,Z2346,Z3384⟩,⟨Z675,Z1583,(R u114 (R Z2592 u113 113) 114),Z3774⟩,⟨Z878,(R u101 Z1890 101),(R u121 Z2938 121),(R Z3934 u124 124)⟩⟩,⟨⟨⟨Z290,Z4023,Z290,Z290⟩,(R u121 Z1268 121),Z2222,Z3258⟩,⟨⟨Z487,(R Z4106 u100 100),Z487,Z487⟩,Z1505,Z2372,Z3514⟩,⟨(R u71 Z733 71),Z1606,Z2753,Z3858⟩,⟨(R u28 Z981 28),(R u101 Z1934 101),(R u121 (R u114 Z2981 114) 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2029,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z344 7),(R Z4047 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1347 28),Z2253,Z3279⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,Z1532,Z2418,Z3620⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R u115 Z2843 115),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3991 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1148 7),(R u121 Z2109 121),Z3155⟩,⟨⟨(R u65 Z431 65),(R Z4067 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u28 Z1404 28),Z2329,Z3322⟩,⟨⟨Z631,Z4167,Z631,Z631⟩,Z1553,Z2482,Z3712⟩,⟨Z833,Z1819,(R u57 Z2924 57),Z3913⟩⟩,⟨⟨⟨Z161,Z4009,Z161,Z161⟩,Z1199,Z2167,Z3207⟩,⟨⟨Z470,Z4088,Z470,Z470⟩,Z1487,Z2356,Z3412⟩,⟨Z697,Z1588,(R u115 (R Z2646 u113 113) 115),Z3823⟩,⟨(R u114 Z899 114),(R u101 Z1896 101),(R u121 (R Z2945 u113 113) 121),Z3939⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4027,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1276 121),Z2226,Z3262⟩,⟨⟨Z493,(R Z4113 u100 100),Z493,Z493⟩,Z1509,Z2376,Z3534⟩,⟨(R u71 Z742 71),Z1636,Z2767,Z3862⟩,⟨Z1025,(R u101 Z1941 101),(R u57 Z3002 57),(R Z3957 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3979,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1108,(R (R Z2058 u100 100) u120 120),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z367 71),Z4052,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1389 u92 92),(R (R Z2275 u100 100) u124 124),Z3283⟩,⟨⟨Z594,(R Z4144 u124 124),Z594,Z594⟩,Z1537,Z2433,Z3651⟩,⟨Z795,Z1723,(R Z2880 u52 52),Z3897⟩⟩,⟨⟨⟨Z87,(R Z3997 u84 84),Z87,Z87⟩,(R u71 Z1165 71),Z2139,Z3181⟩,⟨⟨Z447,Z4071,Z447,Z447⟩,(R u28 Z1409 28),Z2335,Z3331⟩,⟨(R Z649 u69 69),Z1568,Z2487,Z3719⟩,⟨(R u65 Z849 65),(R Z1843 u52 52),(R u57 Z2928 57),Z3920⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,Z1222,Z2187,Z3211⟩,⟨⟨Z478,(R Z4096 u120 120),Z478,Z478⟩,Z1497,Z2362,Z3449⟩,⟨Z702,Z1592,(R u37 Z2712 37),Z3828⟩,⟨(R u114 Z910 114),(R u101 (R Z1904 u69 69) 101),(R u57 Z2950 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4033,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1288,Z2233,Z3266⟩,⟨⟨Z523,Z4117,Z523,Z523⟩,Z1514,Z2380,Z3568⟩,⟨(R u71 Z751 71),Z1652,(R u114 Z2784 114),Z3868⟩,⟨Z1041,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3983 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1123,(R u57 Z2070 57),(R u121 Z3136 121)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,Z1393,(R u101 Z2304 101),Z3300⟩,⟨⟨(R Z598 u92 92),(R Z4150 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1541,Z2458,Z3658⟩,⟨Z800,(R u114 Z1755 114),(R Z2885 u52 52),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4001,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),Z2143,Z3187⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,(R u28 Z1413 28),Z2342,Z3339⟩,⟨Z657,Z1574,(R u116 (R u114 Z2579 114) 116),Z3758⟩,⟨Z866,(R u37 Z1879 37),(R u121 Z2933 121),Z3925⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4019,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1248 57),Z2218,Z3234⟩,⟨⟨Z482,Z4100,Z482,Z482⟩,Z1501,Z2368,Z3483⟩,⟨(R u7 Z714 7),Z1598,(R u101 Z2740 101),Z3832⟩,⟨Z954,(R u37 Z1913 37),(R u121 (R u114 Z2977 114) 121),Z3947⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4037,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1331,Z2237,Z3271⟩,⟨⟨Z531,(R Z4127 u124 124),Z531,Z531⟩,Z1518,Z2385,Z3594⟩,⟨Z762,Z1656,(R u114 Z2798 114),Z3876⟩,⟨Z1056,(R u101 (R u71 Z1999 71) 101),(R u121 Z3038 121),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2025,(R Z3073 u52 52)⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1339,Z2242,Z3276⟩,⟨⟨Z546,Z4133,Z546,Z546⟩,Z1529,Z2409,Z3615⟩,⟨Z779,(R u37 (R u1 Z1672 1) 37),Z2810,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3988 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z422 65),Z4064,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u28 Z1401 28),(R u101 Z2320 101),Z3317⟩,⟨⟨(R Z621 u5 5),(R Z4164 u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1547,Z2463,Z3707⟩,⟨Z811,(R Z1788 u51 51),(R u57 Z2919 57),Z3908⟩⟩,⟨⟨⟨Z154,Z4006,Z154,Z154⟩,Z1195,Z2164,Z3199⟩,⟨⟨Z462,Z4084,Z462,Z462⟩,Z1472,Z2347,Z3385⟩,⟨Z678,Z1584,(R u116 (R u115 Z2627 115) 116),Z3801⟩,⟨Z881,(R u101 Z1891 101),(R u121 Z2940 121),Z3935⟩⟩,⟨⟨⟨Z291,Z4024,Z291,Z291⟩,(R u121 Z1270 121),Z2223,Z3259⟩,⟨⟨Z488,(R (R Z4110 u100 100) u120 120),Z488,Z488⟩,Z1506,Z2373,Z3515⟩,⟨(R u71 Z736 71),(R u28 Z1607 28),Z2755,Z3859⟩,⟨(R u28 Z984 28),(R u101 Z1936 101),(R u121 Z2982 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,Z2030,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z361 71),Z4048,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1381,Z2256,Z3280⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,Z1533,Z2427,Z3633⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u115 Z2850 115),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1149 7),Z2112,Z3158⟩,⟨⟨Z436,Z4068,Z436,Z436⟩,(R u28 Z1405 28),Z2330,Z3327⟩,⟨Z635,Z1557,Z2484,Z3713⟩,⟨(R u65 Z840 65),Z1822,(R u57 Z2925 57),Z3914⟩⟩,⟨⟨⟨Z164,Z4010,Z164,Z164⟩,Z1200,Z2168,Z3208⟩,⟨⟨Z472,Z4089,Z472,Z472⟩,Z1494,Z2358,Z3425⟩,⟨Z699,Z1589,Z2700,Z3825⟩,⟨Z907,(R u101 Z1898 101),Z2946,(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4030 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1277 121),Z2228,Z3263⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1510,Z2377,Z3563⟩,⟨(R u71 Z745 71),Z1641,Z2768,Z3863⟩,⟨Z1028,Z1957,(R u57 Z3003 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3980 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1111,(R (R Z2060 u100 100) u120 120),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z368 71),(R Z4053 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1390 u92 92),Z2276,Z3284⟩,⟨⟨(R Z595 u92 92),Z4145,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1538,Z2434,Z3652⟩,⟨Z796,Z1725,(R Z2881 u52 52),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3998 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),Z2140,Z3182⟩,⟨⟨Z450,Z4072,Z450,Z450⟩,(R u28 Z1410 28),Z2336,Z3333⟩,⟨(R Z650 u69 69),Z1569,(R u57 Z2506 57),Z3721⟩,⟨(R Z859 u113 113),(R Z1844 u52 52),(R u57 Z2929 57),Z3922⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,(R (R Z1231 u84 84) u120 120),Z2191,Z3231⟩,⟨⟨Z479,(R Z4097 u124 124),Z479,Z479⟩,Z1498,Z2365,Z3458⟩,⟨Z703,Z1594,(R u37 Z2714 37),Z3829⟩,⟨(R Z911 u84 84),Z1905,(R u57 Z2952 57),Z3944⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4034,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1302 28),Z2234,Z3267⟩,⟨⟨Z525,(R Z4124 u120 120),Z525,Z525⟩,Z1515,Z2381,Z3569⟩,⟨Z754,(R Z1653 u92 92),(R u114 Z2786 114),Z3873⟩,⟨Z1050,(R u37 (R u7 Z1974 7) 37),(R Z3024 u51 51),Z3962⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3984 u84 84),Z61,Z61⟩,Z1126,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,(R u28 Z1395 28),(R u101 Z2307 101),Z3306⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1542,Z2459,Z3663⟩,⟨Z801,(R u114 Z1757 114),(R u57 Z2914 57),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4002,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),Z2144,Z3188⟩,⟨⟨Z456,Z4078,Z456,Z456⟩,(R u28 Z1414 28),Z2343,Z3351⟩,⟨Z664,Z1580,(R u116 (R u114 Z2580 114) 116),Z3759⟩,⟨Z869,(R u37 Z1880 37),(R u121 Z2934 121),Z3926⟩⟩,⟨⟨⟨Z287,Z4020,Z287,Z287⟩,(R u57 Z1253 57),Z2219,Z3235⟩,⟨⟨Z483,Z4102,Z483,Z483⟩,Z1502,Z2369,Z3486⟩,⟨(R u7 Z720 7),Z1600,(R u101 Z2742 101),Z3833⟩,⟨(R u115 Z958 115),Z1931,(R u121 Z2978 121),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4038 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1335 u92 92),Z2238,Z3272⟩,⟨⟨Z535,Z4128,Z535,Z535⟩,Z1519,Z2388,Z3596⟩,⟨Z771,(R Z1657 u92 92),Z2799,Z3877⟩,⟨(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 (R u115 Z3039 115) 121),Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
