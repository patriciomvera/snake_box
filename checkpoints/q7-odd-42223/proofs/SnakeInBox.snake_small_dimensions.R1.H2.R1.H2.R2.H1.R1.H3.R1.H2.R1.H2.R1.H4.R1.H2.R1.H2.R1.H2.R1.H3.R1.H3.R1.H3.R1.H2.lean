import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s1936020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13503521126143666798638) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 3490135) (lf 123705863954589) (lf 123705863954589)) (lf 101717107859607) (lf 51132995625029)) (node (node (lf 1155085) (lf 2007221) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 85772107743256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9224227824150620029082) (lf 123709622395033)) (node (node (lf 46732801122309) (lf 9408965512754617893054) (lf 46732801122309) (lf 46732801122309)) (node (lf 1053944579064422562) (lf 105565196386356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208975238779502624) (lf 6913040483)) (node (node (lf 7969822190145161560200) (lf 3211559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030833321) (lf 1835215) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 66527500738633))) (node (node (node (lf 4630585349) (lf 16175194345) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (lf 35737953558569) (lf 9003002018649834406036)) (node (node (lf 1433745) (lf 17114783959) (lf 1433745) (lf 1433745)) (node (lf 127004935774371) (lf 92369446043676) (lf 127004935774371) (lf 127004935774371)) (lf 106115557187757) (lf 16846135515)) (node (node (lf 117110136283269) (lf 3195139) (lf 117110136283269) (lf 117110136283269)) (node (lf 130304007577765) (lf 109963377180726) (lf 130304007577765) (lf 130304007577765)) (lf 1613893) (lf 107598678076773038304280644)) (node (node (lf 981886983952629915) (lf 3375413) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959840787) (lf 15436873830) (lf 3959840787) (lf 3959840787)) (lf 6241787981) (lf 136904835899593))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 55528357404707) (lf 3252619) (lf 55528357404707) (lf 55528357404707)) (lf 106115288719541) (lf 8191327264458147414166)) (node (node (lf 11879456905) (lf 2056315) (lf 11879456905) (lf 11879456905)) (node (lf 101716168335525) (lf 17046929436) (lf 101716168335525) (lf 101716168335525)) (lf 35738356244535) (lf 15101305045)) (node (node (lf 100615985504407) (lf 3293449) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 131953878499386) (lf 7449600047) (lf 7449600047)) (lf 8412670172896167502018) (lf 61029808136231)) (node (node (lf 121506572181645) (lf 3350935) (lf 121506572181645) (lf 121506572181645)) (lf 93091568025198314593337364) (lf 8707854109071898083468) (lf 15772442795))) (node (node (node (lf 79790579942186610048679940) (lf 1859763) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 12080701492) (lf 125905424130211) (lf 125905424130211)) (lf 9150449853405433594024) (lf 123709622509781)) (node (node (lf 1220629) (lf 2007277) (lf 1220629) (lf 1220629)) (node (lf 8560118009301034107016) (lf 17047027752) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 123710025162911)) (node (node (lf 84628054252200188107194376) (lf 3473689) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446959) (lf 1835075) (lf 62126769446959) (lf 62126769446959)) (lf 44535120437257) (lf 9076843046387410583718)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (lf 6936804533563976614036) (lf 132506252353737) (lf 15906726061)))) (node (node (node (node (lf 1335429) (lf 140203773485287) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 3244381) (lf 106113677893785) (lf 106113677893785)) (lf 135802505322663) (lf 102762974726248130400632852)) (node (node (lf 95117487743109) (lf 2023543) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239724216359) (lf 102264782405656) (lf 30239724216359) (lf 30239724216359)) (lf 35738222026805) (lf 9150562459341049888920)) (node (node (lf 99516339626131) (lf 2089153) (lf 99516339626131) (lf 99516339626131)) (node (lf 90671650296583557193433100) (lf 13893009460) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12953575609) (lf 6913024035)) (node (node (lf 10404368998033204142098) (lf 3375401) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132503030800529) (lf 16644694136) (lf 132503030800529) (lf 132503030800529)) (lf 876621) (lf 66528037642281))) (node (node (node (lf 4630814725) (lf 974965) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (lf 66524279136297) (lf 1761367)) (node (node (lf 1695903) (lf 16577650871) (lf 1695903) (lf 1695903)) (node (lf 100617059360931) (lf 102265050841116) (lf 100617059360931) (lf 100617059360931)) (lf 103916399599773) (lf 14698569883)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486540) (lf 15033876534) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 55531042021381) (lf 107598678076771388835266596)) (node (node (lf 18143888187405) (lf 3506485) (lf 18143888187405) (lf 18143888187405)) (node (lf 12148170899) (lf 131956697071716) (lf 12148170899) (lf 12148170899)) (lf 7315497029) (lf 136904835670185))) (node (node (node (lf 1122439) (lf 2056437) (lf 1122439) (lf 1122439)) (node (lf 55528357437477) (lf 3449251) (lf 55528357437477) (lf 55528357437477)) (lf 106115288719529) (lf 9076798001593970114710)) (node (node (lf 14027202705) (lf 2056427) (lf 14027202705) (lf 14027202705)) (node (lf 128104984289447) (lf 102265856147496) (lf 128104984289447) (lf 128104984289447)) (lf 35738356211743) (lf 15101304989)) (node (node (lf 6715326495144419672198) (lf 3162383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 13087801408) (lf 12819243183) (lf 12819243183)) (lf 8412670172895966150788) (lf 131407277777123)) (node (node (lf 8117414155484147122316) (lf 3473729) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916265447603) (lf 909391) (lf 62129722712109))) (node (node (node (lf 92918464454789) (lf 8121131109) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517413531813) (lf 12886007872) (lf 99517413531813) (lf 99517413531813)) (lf 34638710399027) (lf 123709622509769)) (node (node (lf 29139004465171) (lf 1941693) (lf 29139004465171) (lf 29139004465171)) (node (lf 58827831877675) (lf 13087637548) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 8265145767599913156766)) (node (node (lf 119307817394327) (lf 3277083) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446957) (lf 16107044931) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877768) (lf 62129454243941)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (lf 9002857884217955877012) (lf 6107603027) (lf 16175177933)))) (node (node (node (node (lf 1335443) (lf 9372026984762097385646) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 3277151) (lf 123705863905425) (lf 123705863905425)) (lf 9076626847213796245654) (lf 121510599237843)) (node (node (lf 112710479093893) (lf 7986798679) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540137507) (lf 109961363914776) (lf 56628540137507) (lf 56628540137507)) (lf 33539064504349) (lf 6376104027)) (node (node (lf 99516339658901) (lf 2040033) (lf 99516339658901) (lf 99516339658901)) (node (lf 90673421238059478307602444) (lf 125356405981236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7121298999747529801888) (lf 15772475619)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (lf 1794253) (lf 128108608659657))) (node (node (node (lf 13221568645) (lf 958515) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 3309935) (lf 15235080355) (lf 15235080355)) (lf 66524816023605) (lf 103367511432038939215052822)) (node (node (lf 2214731785) (lf 13872496543863466164280) (lf 2214731785) (lf 2214731785)) (node (lf 8486285992611741450374) (lf 13892812828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953559221) (lf 51132995575837)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 9003074085041039229124)) (node (node (lf 85837127537679366701088780) (lf 3473719) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12550824099) (lf 17047535718) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 1925227))) (node (node (node (lf 1122313) (lf 2056439) (lf 1122313) (lf 1122313)) (node (lf 29140078338053) (lf 3187075) (lf 29140078338053) (lf 29140078338053)) (lf 136901614297241) (lf 48934106603545)) (node (node (lf 1812127763) (lf 17114816731) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160357) (lf 13892911144) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 14832738461)) (node (node (lf 18143619768341) (lf 3293455) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 15033958464) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 131407143526599)) (node (node (lf 4228128799) (lf 3227973) (lf 4228128799) (lf 4228128799)) (lf 103915996995733) (lf 1712209) (lf 62129722466349))) (node (node (node (lf 110512261111941) (lf 7852564533) (lf 110512261111941) (lf 110512261111941)) (node (lf 125906229469349) (lf 14362402902) (lf 125906229469349) (lf 125906229469349)) (lf 94905178124558541550665770) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 1126034063100707004) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 15033794604) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260921) (lf 15101321433)) (node (node (lf 101715094446217) (lf 3178785) (lf 101715094446217) (lf 101715094446217)) (node (lf 91882494582086001678942224) (lf 2080963) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 66528037642343)) (node (node (lf 1318945) (lf 3375445) (lf 1318945) (lf 1318945)) (lf 93694038668630720082395158) (lf 14430150867) (lf 15906676909)))) (node (node (node (node (lf 1089541) (lf 13577312605488510795824) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (lf 35737953558581) (lf 121510599237829)) (node (node (lf 385041) (lf 16712130791) (lf 385041) (lf 385041)) (node (lf 88859811120682653817520134) (lf 126454038577176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 35738221912093) (lf 6376087579)) (node (node (lf 117110136316053) (lf 1843393) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915460059301) (lf 17047126068) (lf 103915460059301) (lf 103915460059301)) (lf 1614019) (lf 1876069)) (node (node (lf 102815008776339) (lf 3440941) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 1925339) (lf 136904835915945))) (node (node (node (lf 11074183301) (lf 974899) (lf 11074183301) (lf 11074183301)) (node (lf 24741763391523) (lf 3457393) (lf 24741763391523) (lf 24741763391523)) (lf 35737953443865) (lf 122609976631447)) (node (node (lf 5436088337) (lf 13872496542763149099064) (lf 5436088337) (lf 5436088337)) (node (lf 89464347826477860678582308) (lf 125354795368476) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12685058221) (lf 123709890977949)) (node (node (lf 84023517546408279781031942) (lf 3547567) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 125907571875973) (lf 9003074083391570215076)) (node (node (lf 88521223397525) (lf 3244349) (lf 88521223397525) (lf 88521223397525)) (lf 31339638464533) (lf 13758931085) (lf 15906726115))) (node (node (node (lf 22541666230281) (lf 2056419) (lf 22541666230281) (lf 22541666230281)) (node (lf 88253503491431971867082756) (lf 10201653272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 136901614280873) (lf 66526426865737)) (node (node (lf 10403111059) (lf 2056429) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372703) (lf 1576312102422429726)) (node (node (lf 84626873552489231146975240) (lf 3277079) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450033) (lf 17047224384) (lf 1450033) (lf 1450033)) (lf 8486430125394151096454) (lf 135805189808295)) (node (node (lf 6375596055) (lf 3342663) (lf 6375596055) (lf 6375596055)) (lf 134702591025317) (lf 123709085556937) (lf 16175177963))) (node (node (node (lf 110512261243017) (lf 16712114389) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905692565637) (lf 16107233392) (lf 125905692565637) (lf 125905692565637)) (lf 94905178124557991190806554) (lf 123709622493337)) (node (node (lf 46732801155093) (lf 17114718431) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167055019) (lf 136350985551916) (lf 129205167055019) (lf 129205167055019)) (lf 35738221944865) (lf 15101304993)) (node (node (lf 7969714099905612644488) (lf 3457315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783081) (lf 131954818023496) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 66527500754985)) (node (node (lf 35736342732817) (lf 3490133) (lf 35736342732817) (lf 35736342732817)) (lf 93696104730989123407757334) (lf 14430134419) (lf 1957999))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13503516619794991923246) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910169) (lf 3539287) (lf 106113677910169) (lf 106113677910169)) (lf 105015642841255) (lf 46734814781461)) (node (node (lf 24740957888517) (lf 16443547861) (lf 24740957888517) (lf 24740957888517)) (node (lf 1368103) (lf 92369177608216) (lf 1368103) (lf 1368103)) (lf 9224227824150619963546) (lf 136904298930329)) (node (node (lf 86321931657363) (lf 2089209) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417261) (lf 12080144436) (lf 1417261) (lf 1417261)) (lf 11806208975238511067168) (lf 7181475939)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 15301640271) (lf 106114751766673) (lf 106114751766673)) (lf 8560262142083443753096) (lf 66527500738601))) (node (node (node (lf 2483134469) (lf 16175194321) (lf 2483134469) (lf 2483134469)) (node (lf 6644097059) (lf 3359079) (lf 6644097059) (lf 6644097059)) (lf 35737953558553) (lf 9002984002601856041108)) (node (node (lf 1302663) (lf 17114783927) (lf 1302663) (lf 1302663)) (node (lf 100617059377319) (lf 94568469331996) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665325) (lf 14832853147)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 130303739076749) (lf 13893025846) (lf 130303739076749) (lf 130303739076749)) (lf 55531042054213) (lf 107598678076773038304280612)) (node (node (lf 981886983952621714) (lf 3391797) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12282405043) (lf 16107962480) (lf 12282405043) (lf 12282405043)) (lf 7315529805) (lf 136904835899561))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 3375481) (lf 55528894275619) (lf 55528894275619)) (lf 101717107974313) (lf 9076798002144061571222)) (node (node (lf 14026940553) (lf 8255266875) (lf 14026940553) (lf 14026940553)) (node (lf 92919941079177) (lf 94569274638376) (lf 92919941079177) (lf 92919941079177)) (lf 35738356244527) (lf 123709890928797)) (node (node (lf 118209782161559) (lf 3178765) (lf 118209782161559) (lf 118209782161559)) (node (lf 91277957943850287122169894) (lf 136351925076026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7822338331541218279556) (lf 108203214782563847118798918)) (node (node (lf 6936696433977169445004) (lf 3375425) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 93091568007182266614972436) (lf 663631) (lf 9224444023324234498218))) (node (node (node (lf 79791760533807327459983364) (lf 1728691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 12214919222) (lf 99517413499043) (lf 99517413499043)) (lf 9150449853405433495704) (lf 119311441764553)) (node (node (lf 15944596496403) (lf 2007261) (lf 15944596496403) (lf 15944596496403)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 140202699612375)) (node (node (lf 84122774184073) (lf 3490073) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416605737) (lf 1835203) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877828) (lf 9076870068535266164902)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (lf 9002857885867424759972) (lf 123709085524113) (lf 16175177957)))) (node (node (node (node (lf 1597573) (lf 140203773452463) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 3277149) (lf 123705863938201) (lf 123705863938201)) (lf 7010591510958326464662) (lf 102762974708232082422267924)) (node (node (lf 95118293082253) (lf 8121147495) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628003282983) (lf 105563317338136) (lf 56628003282983) (lf 56628003282983)) (lf 35738222026797) (lf 9150593986187843141784)) (node (node (lf 117108525670547) (lf 17114734817) (lf 117108525670547) (lf 117108525670547)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12953575601) (lf 15504023779)) (node (node (lf 10404369013426501148690) (lf 3408169) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8855301943827497320592) (lf 2080847) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 876635) (lf 62129453998121))) (node (node (node (lf 9463472261) (lf 1007733) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 3244397) (lf 11476967587) (lf 11476967587)) (lf 66524279136281) (lf 103367511432038939215151174)) (node (node (lf 927837191354318982) (lf 9372063017957162926262) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127005875298467) (lf 105563585773596) (lf 127005875298467) (lf 127005875298467)) (lf 12685107373) (lf 9224371956933029675162)) (node (node (lf 30238247673875) (lf 3293443) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709974640019669132) (lf 125356540198966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 97926090784102505085681668) (lf 107598678076773038304034852)) (node (node (lf 33537319477269) (lf 3522869) (lf 33537319477269) (lf 33537319477269)) (node (lf 12550856883) (lf 136354743648356) (lf 12550856883) (lf 12550856883)) (lf 7315628109) (lf 9150666052579048063144))) (node (node (node (lf 1237127) (lf 2007267) (lf 1237127) (lf 1237127)) (node (lf 29139809902597) (lf 3473785) (lf 29139809902597) (lf 29139809902597)) (lf 106115288719513) (lf 1777753)) (node (node (lf 7674638256168252833928) (lf 2056411) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716168335497) (lf 105564391079976) (lf 101716168335497) (lf 101716168335497)) (lf 34638576148527) (lf 14832804045)) (node (node (lf 7895918115861830975622) (lf 3211535) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 128108608643271)) (node (node (lf 8117414157133615890572) (lf 3522881) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101716973740197) (lf 1695943) (lf 59930565189677))) (node (node (node (lf 110510650499205) (lf 8121131093) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119098552453) (lf 1597575) (lf 95119098552453) (lf 95119098552453)) (lf 34638710399019) (lf 136904298930391)) (node (node (lf 46731190509587) (lf 1810621) (lf 46731190509587) (lf 46731190509587)) (node (lf 10994736874783114616866) (lf 109962706092076) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588751483038) (lf 9371954918371161129118)) (node (node (lf 119307280507017) (lf 3326235) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416572945) (lf 16107724912) (lf 35737416572945) (lf 35737416572945)) (lf 99135754527527676485861384) (lf 66527500755045)) (node (node (lf 12819095703) (lf 3178833) (lf 12819095703) (lf 12819095703)) (lf 9002857885867424645268) (lf 5704933395) (lf 16175177901)))) (node (node (node (node (lf 1597587) (lf 1974385) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 3318163) (lf 123708011454617) (lf 123708011454617)) (lf 9076653869361651826838) (lf 119311307530437)) (node (node (lf 112711552966797) (lf 7986798647) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540203047) (lf 117657945423896) (lf 56628540203047) (lf 56628540203047)) (lf 33539064438813) (lf 6241869851)) (node (node (lf 117108525703317) (lf 2040001) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390292645) (lf 126455917625396) (lf 97318390292645) (lf 97318390292645)) (lf 565315) (lf 15504007331)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959857203) (lf 131955623329876) (lf 3959857203) (lf 3959857203)) (lf 1925325) (lf 128108608659625))) (node (node (node (lf 10000375941) (lf 1007735) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 3342703) (lf 15235113123) (lf 15235113123)) (lf 31339638497305) (lf 122610110882003)) (node (node (lf 3288473609) (lf 13872496543863466033208) (lf 3288473609) (lf 3288473609)) (node (lf 8486322021408760414342) (lf 116558702215196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12953559213) (lf 1567303803656044572)) (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 17047142454) (lf 3288719399) (lf 3288719399)) (lf 112713432342661) (lf 9003074085041039229092)) (node (node (lf 85837127663781805736280084) (lf 3522871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12550824083) (lf 136355548954736) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 7449976939))) (node (node (node (lf 22541666164741) (lf 2023651) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 106115288703145) (lf 66526426882121)) (node (node (lf 82814444134824463330082835) (lf 17114816699) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 8265136760400524181660)) (node (node (lf 18143619768329) (lf 3326223) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 131407143526567)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (lf 103916265447589) (lf 62127843418185) (lf 59930162339885))) (node (node (node (lf 92919001391241) (lf 7852433461) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905424130181) (lf 1835015) (lf 125905424130181) (lf 125905424130181)) (lf 94905178124558541550665754) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 17114816735) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 125355869110316) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260913) (lf 15101321425)) (node (node (lf 119309428007061) (lf 3211553) (lf 119309428007061) (lf 119309428007061)) (node (lf 97318524526761) (lf 15034024008) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 62129454243913)) (node (node (lf 35736342749213) (lf 3391829) (lf 35736342749213) (lf 35736342749213)) (lf 93696104730989123407855654) (lf 14698586323) (lf 130307497500845)))) (node (node (node (node (lf 872488965) (lf 13577312605488242360368) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (lf 31339772813353) (lf 121510330671253)) (node (node (lf 9961593105864873607174) (lf 16712130775) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 88859811120685952352403462) (lf 131951596797976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 33538661785629) (lf 6107586587)) (node (node (lf 99516339626117) (lf 1144050660901912768) (lf 99516339626117) (lf 99516339626117)) (node (lf 95119232770189) (lf 102266795671606) (lf 95119232770189) (lf 95119232770189)) (lf 1630403) (lf 57731139264581)) (node (node (lf 120409073901723) (lf 3522861) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405347) (lf 136353804124246) (lf 3691405347) (lf 3691405347)) (lf 1053962173398220994) (lf 128108608430249))) (node (node (node (lf 13221666949) (lf 1007715) (lf 13221666949) (lf 13221666949)) (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (lf 66524816023593) (lf 135804653068487)) (node (node (lf 9731940489) (lf 16712016089) (lf 9731940489) (lf 9731940489)) (node (lf 89464347826474012186542088) (lf 126454307012636) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12685058205) (lf 14832853205)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 15033909306) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 9003074085041038983332)) (node (node (lf 121506840682651) (lf 3277117) (lf 121506840682651) (lf 121506840682651)) (lf 33538661720085) (lf 15906611405) (lf 15906726059))) (node (node (node (lf 40133852274697) (lf 2056403) (lf 40133852274697) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 10470088732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 136901614280857) (lf 48933972287513)) (node (node (lf 14161207443) (lf 2056413) (lf 14161207443) (lf 14161207443)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117047) (lf 123710025195735)) (node (node (lf 84628054252200188107210772) (lf 3375385) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416622125) (lf 14227767363) (lf 35737416622125) (lf 35737416622125)) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 6375858207) (lf 3408201) (lf 6375858207) (lf 6375858207)) (lf 134702591025301) (lf 114912724066449) (lf 132507057873069))) (node (node (node (lf 6198790635083801870468) (lf 16712114357) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229436549) (lf 16644104312) (lf 125906229436549) (lf 125906229436549)) (lf 105016045559979) (lf 136903762026697)) (node (node (lf 29139004465157) (lf 17114718399) (lf 29139004465157) (lf 29139004465157)) (node (lf 129205167022243) (lf 17047060524) (lf 129205167022243) (lf 129205167022243)) (lf 96716463925156082222497824) (lf 15101272225)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030849705) (lf 17047289928) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 66528037642341)) (node (node (lf 35736342700049) (lf 3359063) (lf 35736342700049) (lf 35736342700049)) (lf 105015777091751) (lf 14698569875) (lf 62129856929895))))) (node (node (node (node (node (lf 1106053) (lf 132507192090855) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 3359067) (lf 123705863954585) (lf 123705863954585)) (lf 100617327796375) (lf 102762974726248130400632900)) (node (node (lf 9887797112474236461060) (lf 16443547829) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 30239321546787) (lf 98966247473176) (lf 30239321546787) (lf 30239321546787)) (lf 9224218816401005428890) (lf 136903761928345)) (node (node (lf 99516071190675) (lf 2089201) (lf 99516071190675) (lf 99516071190675)) (node (lf 59926403964965) (lf 13087703092) (lf 59926403964965) (lf 59926403964965)) (lf 11806208974138999439392) (lf 6778806307)) (node (node (lf 50031738724379) (lf 3309863) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030833297) (lf 16107044943) (lf 132503030833297) (lf 132503030833297)) (lf 630851) (lf 57731139051561))) (node (node (node (lf 4630618117) (lf 16175194289) (lf 4630618117) (lf 4630618117)) (node (lf 6644129827) (lf 3408231) (lf 6644129827) (lf 6644129827)) (lf 66524816023607) (lf 9003002017000365523092)) (node (node (lf 1433735) (lf 16577781975) (lf 1433735) (lf 1433735)) (node (lf 127005338443943) (lf 98966515908636) (lf 127005338443943) (lf 127005338443943)) (lf 103916399665309) (lf 14967070931)) (node (node (lf 7822122132367603810436) (lf 3227907) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6936768500368374268044) (lf 116560447045686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 46734143692805) (lf 107598382910851810972958756)) (node (node (lf 1286173) (lf 3424565) (lf 1286173) (lf 1286173)) (node (lf 12550840499) (lf 16644833400) (lf 12550840499) (lf 12550840499)) (lf 5436448781) (lf 128108474212521))) (node (node (node (lf 319495) (lf 111830139851395718072385586) (lf 319495) (lf 319495)) (node (lf 29140078370853) (lf 3408249) (lf 29140078370853) (lf 29140078370853)) (lf 101717107974297) (lf 9076770979996205891734)) (node (node (lf 11879587985) (lf 8255135803) (lf 11879587985) (lf 11879587985)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (lf 35738356244511) (lf 15101305037)) (node (node (lf 118209782145171) (lf 3195149) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 17047175226) (lf 11879702699) (lf 11879702699)) (lf 8412634141899923931268) (lf 108203214782563847118798886)) (node (node (lf 8117414157133615939732) (lf 3408193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 93091568025196665124454420) (lf 647239) (lf 1941613))) (node (node (node (lf 79791760605864921497911300) (lf 9224480056518695862450) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 12483354682) (lf 125905692565667) (lf 125905692565667)) (lf 9150449853405299277976) (lf 136903762043093)) (node (node (lf 29138736029715) (lf 2007229) (lf 29138736029715) (lf 29138736029715)) (node (lf 32438747504683) (lf 102266124582956) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866527) (lf 140202699612319)) (node (node (lf 101715094462613) (lf 3522841) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695672361) (lf 15301640259) (lf 62125695672361) (lf 62125695672361)) (lf 99135164195684672269221896) (lf 9076870067985174806694)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (lf 9002857885867424759956) (lf 1728595) (lf 132507057823949)))) (node (node (node (node (lf 1204359) (lf 8855513644349823500462) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 3211615) (lf 123705863938193) (lf 123705863938193)) (lf 9076653869361651925158) (lf 102762974726246480931749908)) (node (node (lf 112710479126669) (lf 8121147479) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628540153895) (lf 10201096216) (lf 56628540153895) (lf 56628540153895)) (lf 35738222026781) (lf 9150593986187708924056)) (node (node (lf 117110136283283) (lf 17114603713) (lf 117110136283283) (lf 117110136283283)) (node (lf 90673421184014633310388236) (lf 117659824472116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 12953575585) (lf 15772459235)) (node (node (lf 87421711769747) (lf 3424553) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827497287824) (lf 2080975) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175328519692063703106) (lf 66527500509225))) (node (node (node (lf 10000343173) (lf 958563) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 3244399) (lf 15235063971) (lf 15235063971)) (lf 35737953542185) (lf 103367511432038939215151126)) (node (node (lf 1187857) (lf 2039929) (lf 1187857) (lf 1187857)) (node (lf 127005875364007) (lf 13087506460) (lf 127005875364007) (lf 127005875364007)) (lf 12685107357) (lf 1810525)) (node (node (lf 47830433718291) (lf 3326211) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707709976289488437388) (lf 126456051843126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 97926681079912863791333380) (lf 130307766132933)) (node (node (lf 51131384602653) (lf 3359031) (lf 51131384602653) (lf 51131384602653)) (node (lf 12282388643) (lf 17047519332) (lf 12282388643) (lf 12282388643)) (lf 6241755149) (lf 9150666052579047833768))) (node (node (node (lf 1368199) (lf 2007251) (lf 1368199) (lf 1368199)) (node (lf 55528894308389) (lf 3506553) (lf 55528894308389) (lf 55528894308389)) (lf 101717107875993) (lf 48934106603593)) (node (node (lf 1204243) (lf 2056379) (lf 1204243) (lf 1204243)) (node (lf 128105521160359) (lf 13087604776) (lf 128105521160359) (lf 128105521160359)) (lf 34638576148511) (lf 121510330736797)) (node (node (lf 7896026205551422750854) (lf 3244303) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11745452199) (lf 13893107776) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 128108608643239)) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (lf 101716973740181) (lf 1827023) (lf 62129722662989))) (node (node (node (lf 92919001325701) (lf 8121131061) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905692598437) (lf 1695879) (lf 125905692598437) (lf 125905692598437)) (lf 67624193466427) (lf 123709622509721)) (node (node (lf 46732801122323) (lf 16443613373) (lf 46732801122323) (lf 46732801122323)) (node (lf 10994736881380318609451) (lf 13892943916) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9371810785588483047582) (lf 123710025212113)) (node (node (lf 119309428007063) (lf 3490077) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446953) (lf 16644595832) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125765) (lf 57731273498697)) (node (node (lf 14966579351) (lf 3211601) (lf 14966579351) (lf 14966579351)) (lf 1499191) (lf 6107619411) (lf 132507057627309)))) (node (node (node (node (lf 1597603) (lf 62129856946257) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 3342687) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9076653868811560468630) (lf 119311307530389)) (node (node (lf 918820095555379332) (lf 7986667575) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 88858040197222780681601030) (lf 15033630744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738221977645) (lf 6376087635)) (node (node (lf 99516071190661) (lf 1974497) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915728511147) (lf 131953475846196) (lf 103915728511147) (lf 103915728511147)) (lf 581699) (lf 15772442787)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187619) (lf 17047388244) (lf 3557187619) (lf 3557187619)) (lf 1794243) (lf 132506789404873))) (node (node (node (lf 11074117765) (lf 974947) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 3408241) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 66524279119913) (lf 122610110881943)) (node (node (lf 5435957257) (lf 113643491687329514818043960) (lf 5435957257) (lf 5435957257)) (node (lf 8486322024707295297670) (lf 117658213859356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953559197) (lf 123709890978005)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 8707908163813707907236)) (node (node (lf 85837127663781805736280076) (lf 3359035) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1482805) (lf 17047617648) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 7449960547))) (node (node (node (lf 40133852209157) (lf 2023635) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528357404677) (lf 3416479) (lf 55528357404677) (lf 55528357404677)) (lf 106115288703129) (lf 48934106505241)) (node (node (lf 10134659219) (lf 16846250171) (lf 10134659219) (lf 10134659219)) (node (lf 128105521225897) (lf 117659019165736) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117051) (lf 1826911)) (node (node (lf 18143619751945) (lf 3358995) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 127008828350631)) (node (node (lf 4228112411) (lf 3211591) (lf 4228112411) (lf 4228112411)) (lf 103916265447573) (lf 12396576851988690042896) (lf 13429734148749316948012))) (node (node (node (lf 110511187435657) (lf 2040053) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517413499013) (lf 1835143) (lf 99517413499013) (lf 99517413499013)) (lf 94905178124558541550600218) (lf 123709622493385)) (node (node (lf 29138736029701) (lf 17114783983) (lf 29138736029701) (lf 29138736029701)) (node (lf 129205167038635) (lf 126455380754476) (lf 129205167038635) (lf 129205167038635)) (lf 35738356260897) (lf 15101321377)) (node (node (lf 119309428072601) (lf 3359011) (lf 119309428072601) (lf 119309428072601)) (node (lf 106114751783085) (lf 125357748158536) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 62129454243881)) (node (node (lf 35736342749209) (lf 3424597) (lf 35736342749209) (lf 35736342749209)) (lf 93696104730989123407855638) (lf 14295916691) (lf 15906480301)))) (node (node (node (node (lf 1409359877) (lf 13577312604388730732592) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (lf 31339772813337) (lf 9003002018649834406084)) (node (node (lf 1187975) (lf 16712130743) (lf 1187975) (lf 1187975)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 11658630518499585654812) (lf 104576584825608357357961242)) (node (node (lf 117108525670533) (lf 3162371) (lf 117108525670533) (lf 117108525670533)) (node (lf 130303739125925) (lf 105565330604086) (lf 130303739125925) (lf 130303739125925)) (lf 1728707) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3440943) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405331) (lf 17047404630) (lf 3691405331) (lf 3691405331)) (lf 1679437) (lf 132506789388489))) (node (node (node (lf 13221798021) (lf 1007699) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969251) (lf 3359091) (lf 55528088969251) (lf 55528088969251)) (lf 66524816023577) (lf 135804116066455)) (node (node (lf 10805715085) (lf 16711884985) (lf 10805715085) (lf 10805715085)) (node (lf 89464347826477860678582280) (lf 131951865233436) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12684992669) (lf 121510733455517)) (node (node (lf 100615582834835) (lf 3178761) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (lf 117111747289221) (lf 1892455)) (node (node (lf 121506572230805) (lf 3244351) (lf 121506572230805) (lf 121506572230805)) (lf 93089501971846011145191444) (lf 14832738445) (lf 16846282987))) (node (node (node (lf 40134926016521) (lf 2056371) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119098552483) (lf 11275395112) (lf 95119098552483) (lf 95119098552483)) (lf 106115288604825) (lf 66526426865689)) (node (node (lf 14161240211) (lf 2056381) (lf 14161240211) (lf 14161240211)) (node (lf 8560118005452542083208) (lf 131952670539816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 123710025195679)) (node (node (lf 84628054252196339615170568) (lf 3408153) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737416622121) (lf 14362001475) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 10805829787) (lf 3457353) (lf 10805829787) (lf 10805829787)) (lf 103915996881045) (lf 123709085556881) (lf 15906726117))) (node (node (node (lf 7379382255801213173892) (lf 2007269) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412490009117514285188) (lf 2080775) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7010609527555859234970) (lf 119311307448473)) (node (node (lf 46731190509573) (lf 17114587327) (lf 46731190509573) (lf 46731190509573)) (node (lf 1053937981860438178) (lf 100067638165556) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238779568176) (lf 8302034753247350751392)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 14362001487) (lf 106114751766697) (lf 106114751766697)) (lf 8560226109437932765320) (lf 62129454227529)) (node (node (lf 10625473221738958618640) (lf 3408215) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015777091735) (lf 8043744303020015894674) (lf 62129856929839))))) (node (node (node (node (node (lf 1204357) (lf 140203907735783) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 3178845) (lf 88521223381137) (lf 88521223381137)) (lf 105015642742935) (lf 102762089264516544363790356)) (node (node (lf 9887797121270329483268) (lf 16443416757) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 56627600613411) (lf 100065759117336) (lf 56627600613411) (lf 56627600613411)) (lf 1548349) (lf 9150593986187843240088)) (node (node (lf 117108257235091) (lf 2089185) (lf 117108257235091) (lf 117108257235091)) (node (lf 59926672416781) (lf 109963242962996) (lf 59926672416781) (lf 59926672416781)) (lf 12953575613) (lf 7181492323)) (node (node (lf 50031738707987) (lf 3326247) (lf 50031738707987) (lf 50031738707987)) (node (lf 106114751733905) (lf 16107823216) (lf 106114751733905) (lf 106114751733905)) (lf 745549) (lf 66528037642313))) (node (node (node (lf 2483200005) (lf 16175177961) (lf 2483200005) (lf 2483200005)) (node (lf 87650737709102135901454371) (lf 3457383) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 31339772715033) (lf 9003002018649834291348)) (node (node (lf 1433759) (lf 16577781943) (lf 1433759) (lf 1433759)) (node (lf 127005875314855) (lf 100066027552796) (lf 127005875314855) (lf 127005875314855)) (lf 12685107381) (lf 14967070875)) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 107598678058756990325784612)) (node (node (lf 18143888236565) (lf 3473717) (lf 18143888236565) (lf 18143888236565)) (node (lf 12148170915) (lf 2080992) (lf 12148170915) (lf 12148170915)) (lf 6241755205) (lf 132506789159081))) (node (node (node (lf 581639) (lf 2023669) (lf 581639) (lf 581639)) (node (lf 24741763391493) (lf 3424633) (lf 24741763391493) (lf 24741763391493)) (lf 136901614297269) (lf 9076798002144061472918)) (node (node (lf 14027071633) (lf 2089211) (lf 14027071633) (lf 14027071633)) (node (lf 101716705222823) (lf 100066832859176) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211759) (lf 123709890863261)) (node (node (lf 118209782210711) (lf 3326221) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 12885450816) (lf 11879702695) (lf 11879702695)) (lf 8412670170696942895236) (lf 108203214755541699262988326)) (node (node (lf 8117414157133615939724) (lf 3440961) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93091568025198314593222676) (lf 778319) (lf 62129722712165))) (node (node (node (lf 84122371432581) (lf 2007157) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436579) (lf 12885426183) (lf 125906229436579) (lf 125906229436579)) (lf 1531963) (lf 119311441764505)) (node (node (lf 46730922074131) (lf 1941725) (lf 46730922074131) (lf 46730922074131)) (node (lf 32438613270563) (lf 105564659515436) (lf 32438613270563) (lf 32438613270563)) (lf 140200551833775) (lf 140202699579551)) (node (node (lf 119307280507029) (lf 3195163) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416605713) (lf 15302418532) (lf 35737416605713) (lf 35737416605713)) (lf 99135754527523827993837576) (lf 1908841)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (lf 9002839869819446395028) (lf 5839167571) (lf 132507057823917)))) (node (node (node (node (lf 1335431) (lf 9372026984762365821102) (lf 1335431) (lf 1335431)) (node (lf 106113677861009) (lf 3244383) (lf 106113677861009) (lf 106113677861009)) (lf 9076653869361651925142) (lf 102762974726248130400518164)) (node (node (lf 95118293049477) (lf 8121147447) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239724199971) (lf 13087473688) (lf 30239724199971) (lf 30239724199971)) (lf 33539064504365) (lf 1794139)) (node (node (lf 86321931657349) (lf 2040049) (lf 86321931657349) (lf 86321931657349)) (node (lf 90673421238059478307651596) (lf 15033860148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12953460897) (lf 15369789603)) (node (node (lf 102815008792731) (lf 3457321) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466419) (lf 15034122324) (lf 1466419) (lf 1466419)) (lf 1679555) (lf 132506789404901))) (node (node (node (lf 11074084997) (lf 958547) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 3285391) (lf 11476983971) (lf 11476983971)) (lf 35737953542169) (lf 103367511405016791359471638)) (node (node (lf 1140957193) (lf 13872496543863466164312) (lf 1140957193) (lf 1140957193)) (node (lf 6715398561535624495238) (lf 109961632350236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557138589) (lf 51133398294557)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 85835946946058649289785356) (lf 3408183) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12282388627) (lf 136354877866086) (lf 12282388627) (lf 12282388627)) (lf 7315496973) (lf 9150666052578913616040))) (node (node (node (lf 1630343) (lf 2007219) (lf 1630343) (lf 1630343)) (node (lf 55528088969221) (lf 3539321) (lf 55528088969221) (lf 55528088969221)) (lf 136901614297257) (lf 66526426882133)) (node (node (lf 1543675923) (lf 17114816747) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289445) (lf 109962437656616) (lf 128104984289445) (lf 128104984289445)) (lf 11732412989545260630046) (lf 14832803997)) (node (node (lf 1253401) (lf 3260687) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 2214846487) (lf 3178821) (lf 2214846487) (lf 2214846487)) (lf 103915996995749) (lf 1958095) (lf 62129722662957))) (node (node (node (lf 110511187370117) (lf 7852564565) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517145063557) (lf 14362001415) (lf 99517145063557) (lf 99517145063557)) (lf 94902964506261946789871642) (lf 136903762043081)) (node (node (lf 15944596496389) (lf 15906611389) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816082665643) (lf 117659287601196) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 123710025212065)) (node (node (lf 101715631349909) (lf 3522845) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446929) (lf 2080835) (lf 62126769446929) (lf 62126769446929)) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 14966841503) (lf 3244369) (lf 14966841503) (lf 14966841503)) (lf 34638307581975) (lf 5839151123) (lf 15906676941)))) (node (node (node (node (lf 873787397950718084) (lf 13577312605488510992432) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671624741008) (lf 3514795) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1515577) (lf 121510330785989)) (node (node (lf 918828891648401540) (lf 17114800375) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 88859811084653856798556166) (lf 125354526933016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738221977629) (lf 8255168603)) (node (node (lf 117108257235077) (lf 1974465) (lf 117108257235077) (lf 117108257235077)) (node (lf 130304007577771) (lf 136351522422836) (lf 130304007577771) (lf 130304007577771)) (lf 680003) (lf 8634112179769926238370)) (node (node (lf 120409073885339) (lf 3391789) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187603) (lf 15034138710) (lf 3557187603) (lf 3557187603)) (lf 1925315) (lf 132506789404841))) (node (node (node (lf 13221601413) (lf 974931) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 3441009) (lf 1351717) (lf 1351717)) (lf 66524279119897) (lf 119311441649815)) (node (node (lf 3288604689) (lf 13872496543862660726840) (lf 3288604689) (lf 3288604689)) (node (lf 1384489) (lf 15033663516) (lf 1384489) (lf 1384489)) (lf 103915996946589) (lf 15101305051)) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449485359) (lf 13087752250) (lf 7449485359) (lf 7449485359)) (lf 117111478853765) (lf 9003056068993060733092)) (node (node (lf 85837127663781805736230924) (lf 3391803) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33538930286613) (lf 17047683192) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 16040960235))) (node (node (node (lf 40134925950981) (lf 2023603) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528894275589) (lf 3383707) (lf 55528894275589) (lf 55528894275589)) (lf 101716973658265) (lf 66526426882073)) (node (node (lf 10403094675) (lf 16846119099) (lf 10403094675) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 15033761832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 12913148743045081579550)) (node (node (lf 48930482233353) (lf 3211543) (lf 48930482233353) (lf 48930482233353)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 4228112407) (lf 3227975) (lf 4228112407) (lf 4228112407)) (lf 101716973625493) (lf 12396716465226540220432) (lf 13429720636300764741676))) (node (node (node (lf 110512261177481) (lf 16712114405) (lf 110512261177481) (lf 110512261177481)) (node (lf 125906229502117) (lf 15301927012) (lf 125906229502117) (lf 125906229502117)) (lf 94905178115550791936065562) (lf 136904298930389)) (node (node (lf 46730922074117) (lf 17114783935) (lf 46730922074117) (lf 46730922074117)) (node (lf 102816082649251) (lf 131952938975276) (lf 102816082649251) (lf 102816082649251)) (lf 35738356162593) (lf 15101305049)) (node (node (lf 6789122479188201341064) (lf 3391779) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849709) (lf 126457259802696) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 35736342732825) (lf 3473749) (lf 35736342732825) (lf 35736342732825)) (lf 93696104703966975552176150) (lf 14698602707) (lf 8855504637150434525356)))) (node (node (node (node (lf 2483101701) (lf 16175194349) (lf 2483101701) (lf 2483101701)) (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (lf 66524279136309) (lf 8117540287063797563540)) (node (node (lf 1302673) (lf 17114783975) (lf 1302673) (lf 1302673)) (node (lf 100616656707747) (lf 17046896664) (lf 100616656707747) (lf 100616656707747)) (lf 11658617006051033448476) (lf 14967087323)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 130303739125901) (lf 13087719478) (lf 130303739125901) (lf 130303739125901)) (lf 1859779) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840803) (lf 15302656100) (lf 3959840803) (lf 3959840803)) (lf 5436448837) (lf 132506789388457))) (node (node (node (lf 7231862348606289805445) (lf 811091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338083) (lf 3391859) (lf 29140078338083) (lf 29140078338083)) (lf 66524279021593) (lf 9076798002144061571270)) (node (node (lf 10805715081) (lf 9187586568371679461560) (lf 10805715081) (lf 10805715081)) (node (lf 89464347826477860678565896) (lf 136349911810076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1564735) (lf 14832853149)) (node (node (lf 118207768879251) (lf 3227913) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 125908377182341) (lf 61029808365607)) (node (node (lf 121508719763613) (lf 3277119) (lf 121508719763613) (lf 121508719763613)) (lf 93091568025198314593337380) (lf 15906480269) (lf 16040943787))) (node (node (node (lf 40134926082057) (lf 1859795) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517145063587) (lf 11543830572) (lf 99517145063587) (lf 99517145063587)) (lf 136901614182553) (lf 66526426767385)) (node (node (lf 7748434236364146507923) (lf 16846266557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 140202833862871)) (node (node (lf 84628054252200188107210760) (lf 3424537) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695688745) (lf 14362894422) (lf 62125695688745) (lf 62125695688745)) (lf 57729796874309) (lf 8781695141208057757862)) (node (node (lf 10805829783) (lf 3490121) (lf 10805829783) (lf 10805829783)) (lf 134702322458773) (lf 132505178579089) (lf 130307900350637))) (node (node (node (lf 7379454313395251101828) (lf 2007253) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526037914533249156) (lf 2080903) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9224227824150620029098) (lf 136903762026649)) (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11806208975238779568160) (lf 1859683)) (node (node (lf 7969822190145161576584) (lf 3162407) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318390276241) (lf 1835087) (lf 97318390276241) (lf 97318390276241)) (lf 8560262138234951729288) (lf 62129454227497)) (node (node (lf 88521357631641) (lf 3473751) (lf 88521357631641) (lf 88521357631641)) (lf 135802505339063) (lf 1744981) (lf 62129856897071))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cba5dcc36909f9 0x18725ddcb2b0ef6 0x1dc45974bbd8a6a 0x194c5b94bbf965a) (w 0x1ffc3a24bc1972e 0x1b442cd4bc38526 0x20bc3074bc58d7e 0x41400b46078c0e)) (q (w 0x115c1f183e504de 0x165e2cb80168c1f 0x2f1e3cb82a705bd 0x2f2612f826f002d) (w 0x1e0c5bb82a7159d 0x8040554b778ed6 0x29444cf4201841a 0x29544d1499f9292))) (q (q (w 0x29125e6ca451797 0x24cc4d24bcf94aa 0x249452089e4934b 0x27ca5e8c0030b1a) (w 0x1b2c2cd4bd394aa 0x24e44e54bd58d76 0x2f661c883c097af 0x28725edc5f70c91)) (q (w 0x2f7e4d38bdd9476 0x2f8600189271249 0x26c4908a531295 0x29244e34be38006) (w 0x13fc5f3ca4717cb 0x2fae09e8bc897d3 0x2fb6003801104f9 0x270c5f7ca571359)))) (q (q (q (w 0xa3427d83f317e3 0x2fce449842106c6 0x290a511ca571445 0x2fac16b4bf597de) (w 0xc025f5c3a30822 0x2fde19683290456 0xefa5fcc93713f1 0x14843054bfb849a)) (q (w 0x2ffe49c8a4e97fb 0xefa600c253077d 0x24bc4a94c03848a 0x22c196492f8136) (w 0x301625283e892a7 0x24f2603c11f07d1 0x26c032894914a2 0x302651e884480cb))) (q (q (w 0x1882605c2110155 0x26a2606c1070bea 0x29544ae4c0f97f2 0x17c431f495d9346) (w 0x304e49c89aa9823 0x1cc260ac5f310c9 0x305e46c859b0a76 0x1d8c3888357101d)) (q (w 0xe8c153840d0ec2 0x306e36788f09833 0x216446488cb182d 0x30761d78016982f) (w 0x307e0868121002d 0x3086133827b002d 0x522611c1f70a09 0x5a612c1e501b2))))) (q (q (q (q (w 0x290a613c3a9074e 0x1e4c3ae4c299446 0x309c4324c2b8e16 0x1c3439c853f0c2e) (w 0x29245234c2d97aa 0x30c64668864985f 0x2f22619c3a3081d 0x30d61f183e5021a)) (q (w 0x26ca61bc18308e5 0x23741f149b39272 0xea408683e49873 0x30f62f886449877) (w 0x116c33fc67f117d 0x31063608620987f 0x184e42f86130e6d 0x103420881eb0295))) (q (q (w 0x252c52989e29887 0x256a622c09b0b1a 0x311e0ad89ad14ae 0x7a40cf4c4987ea) (w 0x313638a88649897 0x2fca4c4cbef1311 0x9c416e4bf38982 0x2a52627c7a508ae)) (q (w 0x28bc4c94c51920e 0x314e4838b509327 0x299659b8a65002d 0x37a50dca491435) (w 0x41c00b4b378bea 0x315e3b888b098ab 0x21ac62cc64f1165 0x179c437884498b7)))) (q (q (q (w 0x317e5e98a4498bb 0x14c439c4c618c16 0x19f4083817c98c7 0x319e5e589c498cb) (w 0x1e8445f4c69877a 0x2666524899898d7 0xea4636c10507c9 0x2cde0868b3698df)) (q (w 0x259a638ca55132d 0x2ffc458496794a6 0x2f9c28149cb9396 0x31ce3bd88b117ff) (w 0x31ca63ac8a10c85 0x4146104c7790d2 0x182a63cc3e307ca 0x31f63278c7b8bce))) (q (q (w 0x217c3878c550c45 0x16c42a44c559106 0x18822d8c5810afe 0xe9c1f14c7f8be6) (w 0x320e12f83e29903 0x2862307c4570c1e 0xde40554c8594aa 0x14d462a873686f3)) (q (w 0x2f3e5e78a18990f 0x322644084b10c1d 0x269a4b7c93912dd 0x135c2054c8b926a) (w 0x323e0f080aa991b 0x215c2094c918692 0x323664684d70827 0x28ec4fb4c938546)))))) (q (q (q (q (q (w 0x134c0554c95943a 0x325e5ef872689a7 0x146c2bf4c998786 0x327600b8c9b8a32) (w 0x327e380876b0e4d 0x21b41c8841f0785 0xa7c1d684109943 0x220c29a87369947)) (q (w 0x1d5e3ab8900994b 0x29124e5c9cb0a09 0x220c6434c7198e2 0x41c2fa8622990f) (w 0x220c6438261002e 0x1412653c67d0a6a 0x22943224ca997ce 0x130427d4cab8aaa))) (q (q (w 0x32be52288ae995b 0x22c4658c9351495 0x21cc5c84a1d943a 0x21dc45f4cb390e2) (w 0x32de25c83e2996b 0xa9c16e4cb99102 0x228c274840e9977 0x32fe3f18732997b)) (q (w 0x33062828c67078d 0x32de4408263196d 0x9dc661c7f10e65 0x331e13183e8998b) (w 0x2f346504cc98972 0x1c2c3984ccb9162 0x333e5e688b0999b 0x332e436888f1995)))) (q (q (q (w 0x2aa668c26105b9 0x21bc5884cd3869e 0xb7a659ccb31616 0x303c3054cd586f6) (w 0x336615180aa99af 0x336e16f822905c1 0x2b0266eca1d193d 0x329a66fcab7120e)) (q (w 0x232c2cd4ca78f4a 0x26644fa4ce19192 0xf8c0848bc89333 0x217c31049f587ca) (w 0x3396270840e99c7 0x334a673c3730155 0x334e240848503c2 0x13442694ce983ba))) (q (q (w 0x134e5e688b289a3 0x1b3c43f85f10c41 0x1202676c11319d7 0x1212677c4bf119a) (w 0xeb460e4cf185e2 0x138c27280aa983b 0x33d66098ca099e7 0x22ca665c41f1995)) (q (w 0x223c2128cf79952 0x33ee13883e699f3 0x3304282883118d1 0x25b649b896c98d3) (w 0x1202660c4dd08fd 0x22044fa4cfd8946 0x9c41f449f58976 0x278e4f1858c99ff))))) (q (q (q (q (w 0x103a680c5550c91 0x21644784d039152 0x341e29a87309a0b 0x1202660c2ef1981) (w 0x2ac684c18f09be 0x10946564d0b9982 0xd541a582de995b 0x343e3c688b89a1b)) (q (w 0x2f7e3938bdf077d 0x213c424808b1a15 0x22e43c08bac9a23 0x159c05a85629a27) (w 0x345e2f3862c9a2b 0x34660f486a70dd5 0x1ece3d987b50e41 0x346e05980b10a05))) (q (q (w 0x347624086a71201 0x347e2ad879b0aad 0x1c8a690ca531241 0xefa691c8690e02) (w 0x21b4692c3930912 0x50c2aa86449a4f 0x211430087209a53 0x247c4f0858c8c03)) (q (w 0x2acc2aa8c109a57 0x192c32f865d155e 0x2acc32c8aae9a5b 0x190c32385f10aaa) (w 0x192c6968a810286 0x2ad455386df1172 0x222c446888f1576 0x1872696cac11112)))) (q (q (q (w 0x34b44584d2f8a5e 0x2f546974d2d956e 0x34c6153875c9a5f 0xa9c55c87831541) (w 0x15543ad87630e16 0x2aec55a8aa7100e 0x222c446888f1582 0x188a699c7671112)) (q (w 0xa9c3b04d35822e 0x1c343984d378aaa 0x34ee48a8ab69a73 0x21921bdc37b0155) (w 0x98439947bd8f7a 0x1dc469d8abc9a7b 0x17cc30e4d3f9576 0x242e4858ac09a83))) (q (q (w 0x14d465382730e6d 0x2ae4550870b1106 0x34ec55e877b0f12 0x195c3278a811566) (w 0x34fc3b38aad14b6 0x18743768578994f 0x17c460888830a6a 0x1b842fc863e8ddb)) (q (w 0x178c29c80ab002e 0x2a0403c85810afe 0xa943768ab30cba 0x2a8438587610542) (w 0x296c3bd87891572 0x192c3b38ab1155a 0x18fa376c8a50aaa 0x2a8269dc6db0bee))))))) (q (q (q (q (q (q (w 0x19743c18a8100f2 0x14bc2988ab31572 0x2014388875a9a87 0x160469d8d430b36) (w 0x1bb455e85e10af2 0x329c55a8555114a 0x2ac4556864b1a7e 0x22ca376cab70ece)) (q (w 0x222c4594ca79112 0x223c4594d3f9576 0x1d841538aa71a87 0x2ae4550870b194e) (w 0x1d9c55e877b0f12 0x34cc4594ca79a5a 0x34b43768ca71a67 0x329e69686ed1a7e))) (q (q (w 0x34ce69686ed1a65 0x155455a888d1165 0x34cc55e87711576 0x1bb669686ed194e) (w 0x220c139853f0e6d 0x1e1c4858abc994f 0x34b455b86ed155e 0x232c29d859a8ddb)) (q (w 0x2194485c61d1192 0x34b638588a50be2 0x2a045578791190d 0x34b455a86570ca6) (w 0x2ae44338ab10c96 0x309c4358ab310d2 0x21b45528a5b155a 0x1cdc29a8aae984f)))) (q (q (q (w 0x309c45b87670f0e 0x20a448a86c1157a 0x1c2c4358ab310ce 0x2adc37688691572) (w 0x14d43c88736984f 0x1b0455b4c878e16 0x22dc32586211a5b 0x20a429a8aaf0f1a)) (q (w 0x17d41388aa110ce 0x2ae45568c21021a 0x21b45528a5b10d2 0x34ce376886b1566) (w 0x4346998d2d0c49 0x296c6138c210bea 0x21b45528867155a 0x21a455c886b1566))) (q (q (w 0x17cc3124c278dda 0x1fbc2cd8bd51a67 0x9ec09087390fba 0x2ab43858c270a7e) (w 0x21b455288671562 0x21ac55988691572 0x192c45b4c278dda 0x2f543b885f30c3a)) (q (w 0x1f743f78abd0b36 0x20a45588aad0fc6 0x2acc4348ab910ce 0x309c55d86ed10d6) (w 0x30b460f86249a7f 0x214c42c885f0e1e 0x2ab452d8d3f0e72 0x21b455288671562))))) (q (q (q (q (w 0x21ac55988691572 0x4645404ab18dda 0x219c325865f0c42 0x21ac559886d154a) (w 0x2a042f88ab49503 0x1ddc41488b70ca6 0x309c55d8535155e 0x21ac55988691572)) (q (w 0x34b45594a818dda 0x2ac454086ed10d6 0x219c54086249563 0x2ac4610810d0bea) (w 0x296c4348ab9155a 0x21ac559886d154a 0x21ac5598d2d0dda 0x216c48546ed8dda))) (q (q (w 0x9e413280169217 0x2a0606280aa94b7 0x26fa552c27305b9 0x26c267894f145e) (w 0x7f402f85d4937f 0x252448f897113d6 0xae415f833d0136 0x1a8c0cf4aad8172)) (q (w 0x295c4fd4ab181ae 0x21cc07c83c69567 0x309e35d8d32983f 0xae2616cbcd077d) (w 0xfaa696c76f051a 0xb621f0c3e1109e 0x2f341e043eb8f26 0x224c14683f2979b)))) (q (q (q (w 0x15543c887609a67 0x22e269fc70b114a 0x197c45bc8b71052 0x351e0a184109a8b) (w 0x2ccc58c8a9f0746 0x10a421a843f1a93 0xb460e4d4b882e 0x50c208817b02fe)) (q (w 0x302e1028c0a983b 0x1cdc2db80310a85 0x35226a6c2dd0e66 0x105c212843d0862) (w 0x329c1398d4c9a93 0x1c2c3c98d3c9a9b 0x130420a8b329a7b 0x353e1b184fd097e))) (q (q (w 0xcaa6a8c3931805 0x35426a9c4ab05ea 0x3040554d51891e 0x2f2416e82d90692) (w 0x13ec5f2895e9aab 0x103409484bf02b6 0x14e439b4be58822 0x2a7c2228b329aaf)) (q (w 0x141427e81f70982 0x22dc5238933138e 0x356e50b89629ab3 0x357e0ad8d5d949a) (w 0x35740ae4d61916e 0x357602f865f1a8a 0x2bec12487cf0619 0x68a6b1c0810126)))))) (q (q (q (q (q (w 0x1ccc5d64d6583ca 0x35a63b387831acf 0x2ed41b18d631759 0x16e448a8afb0e72) (w 0x71c5d389970126 0x358452281f11262 0x47c5ca865d116e 0x18726b1cd6901c2)) (q (w 0x7dc2978d610c96 0xb8c6b18ac1024a 0x35745bd8009046a 0x358e0708a9f1ad2) (w 0x2e540fb865d1ac1 0x5c08d81211582 0x2d645db8d691ac6 0x1104200844715c2))) (q (q (w 0x105c0708a7f0886 0xf540b28a9f0252 0x21641ed83cd07ae 0x2dc45c68ce110b6) (w 0x232c4668d6511b6 0x8bc18043cd81aa 0x2bec20a8327069a 0x13fc1ac8363097e)) (q (w 0x13bc24684631ab2 0x22b415b885d10a2 0x22dc5238933138e 0x105c42488591ad2) (w 0x10064668b451192 0x212429786630c39 0x24645d34d6390b6 0x10046b6cb591ad7)))) (q (q (q (w 0x35a46b08129029e 0x100620b884910b2 0x132e14484cb07e5 0x2bec6b4c0930659) (w 0x13fc281848b06b2 0x35c64888ba69adf 0x1dec6b34d73976e 0x359e42c88490ece)) (q (w 0x122c171832b15f5 0x210c0c1847308f2 0x14842dc860b038e 0x163449489e69aeb) (w 0x1acc3e38a0b1253 0x17a441f86070e42 0x2ac197809a93cf 0x248c04686e11296))) (q (q (w 0x19a449085c10dfa 0x14a45bd80030bb2 0x17ac5ce89e70a46 0x2dbc53e8b8b0bce) (w 0x6942ce8b8d14fe 0x122c27e432f974e 0x2bec6bcc3691aef 0x2dec2ec85c10126)) (q (w 0x2eb4197860b0a46 0x28644e38d750e72 0x24c449989b513e6 0x290c5228a471276) (w 0x21ac32e8d671172 0x24544888bb5176e 0x7c40fa81fb174e 0x2f1467088c110b2))))) (q (q (q (q (w 0x21245b888c9171a 0x359e12382be865f 0x5c10c832f1ad9 0x4440848b95153e) (w 0xf541eb811f0236 0x2dc4070841714fe 0x2d1442e83e31af7 0x22e26bec849119a)) (q (w 0x10326bfc86d179a 0x50c6554d81853e 0x222c4478bb11666 0x14cc01985c09b07) (w 0x216c4248d2e9b0b 0x2dc45c68ce11192 0x2f3462d4d2f918e 0x21b448c8b590862))) (q (q (w 0x1ce45d64d87911a 0x1cc45d6471d8e3a 0x1c6c3b385211b13 0x27e442288b518fa) (w 0x24c449b8a3d148a 0x26844d189a91276 0x230442c88490782 0x179c327888d10e6)) (q (w 0x104409e80168e37 0x1cc413082c504e6 0x216442888490e72 0x7c467b49a190ba) (w 0x72c57d83691b17 0x237c2df87f5176a 0x2e345e28ce10fd2 0x237e4638b711192)))) (q (q (q (w 0x94c5d6879f0e65 0x300c1df8ae1046e 0x2eb26c6c8591092 0x24c39c8afb04a6) (w 0xefc0e582370b72 0x2a7c4d1820b1b1f 0x1c6c52280f91262 0x13bc2188c5b1236)) (q (w 0x22b443988591092 0x268c6c74d91911a 0x291454f89310412 0x212438d88b301f2) (w 0x193c446887310b2 0x12fc1ac85108e37 0x26d44cb84730622 0x290c522893b1262))) (q (q (w 0x94c3bd87cf115e 0x60c4d08afb175a 0x71404085b90126 0x2ccc54f82090396) (w 0x10d420f843715c2 0x36445ac871b082e 0x29fc5b888c1176a 0x193c44688730726)) (q (w 0x60c17184768a23 0x1c6e04981c90656 0xefc6c6823715f6 0x24ec49889b51346) (w 0x10c44598a43148a 0x2304288891716b2 0xe4c5b88b8d19c2 0x21cc46688c7168a)))))))) (q (q (q (q (q (q (q (w 0x237446c864f111a 0x134c1e1451191b6 0x2a7c11b843701f2 0x72c2878209065a) (w 0x123c5ac8afb0126 0x2e3467085110912 0x231c5a2839316e2 0x193c4468873119a)) (q (w 0x134e46d88dd11b2 0x31f411b85210e39 0x268c4f988450786 0x291449d8931147a) (w 0x216442488b31486 0x193c44688731182 0x2340e3450f8bce 0x7ac26b8d650156))) (q (q (w 0x2d6420684110412 0x40c00b8431053e 0x2b845998a9f021e 0x105c21a841f086e) (w 0x214426980e10a1e 0x338453f88cb10ba 0x2d141c98b71171a 0x237446c88cd118e)) (q (w 0x361c5d3420991b6 0x824560849101fe 0x23344638b450726 0x134e5e688b28413) (w 0x190c32486710ab1 0x103c15384d90dd6 0x2d640a189190822 0x10c45708b33153e)))) (q (q (q (w 0x105c21a841f086e 0x232c42e885b10a2 0x231c5c68a7f16e2 0x144629887308a1f) (w 0x1d9c3bd871d975a 0x24544588bb51343 0x134c32c8ba716f6 0x2e3467088591092)) (q (w 0x24c452288d916e2 0x2e7428783c11346 0x3fc43983930412 0x23344638b450922) (w 0x2a7c6c18b7a979b 0x361e325865d0cb2 0x24545d6877b1769 0x1d9c2908ba70e62))) (q (q (w 0x20dc6c38d7f0c16 0x26a449b89f9179a 0x212446c850f0782 0x21cc1c9885b10b2) (w 0x2d142488209173a 0x2f3607f88cd118e 0x19646c7c7771169 0x2f345604d919116)) (q (w 0x35aa5e6c8c71632 0x291445c4d93918e 0x349c6cac9a31262 0x212439982371b2f) (w 0x21cc4668b4510b2 0x231c1048b9d0a1e 0x366e64b8d269b33 0x1d744128373101d))))) (q (q (q (q (w 0x12f404982a7065a 0x94c1268afb15c2 0x2eb42918d9b046e 0x216442888d91b32) (w 0x21cc67088cd168a 0x2e341048b9d0a1e 0x19644638b711192 0x367607c860a9b33)) (q (w 0x24dc22689f9153e 0x349c0a289a90822 0x9cc11b8521002e 0x1ccc39882a704c2) (w 0x1e345d68ae10fde 0x21444248d990f02 0x2d1453f885d10b2 0x2dc45c68ce1119a))) (q (q (w 0x8245ce850f10e6 0x72a4fcc659118e 0x2bec0f884bd0126 0x268c4e38d510a0a) (w 0x291c07089311266 0xdb46878d7f148a 0x1e3c3c98bb515c2 0x36663b384890726)) (q (w 0x35fc10080e10395 0x1e5c196891b06e6 0x2bec57084bd0126 0x366c11b8253049a) (w 0x23646cc8bad0a46 0x2d6424489f90ece 0x20dc4478b331b26 0xe4c6708a7f106a)))) (q (q (q (w 0x22b443988cd168a 0x2f141048b9d0a1e 0x19645b888c9171a 0x1c6a4fcc8c716f6) (w 0x1e4c399471b897a 0x94c5708bad1b33 0x237c38d8afb1806 0x34941e0823701c2)) (q (w 0x24ec49889b51346 0x21644248a43148a 0x2f141c98ce11182 0x12245b888c9171a) (w 0x22cc46688c7168a 0x148c6c448df8a1e 0x362642c88490a42 0x1d843ad8355101d))) (q (q (w 0x21446c485630a96 0x231c5c688c910b2 0x21cc46f8d6c9b13 0x2f344fc8209173a) (w 0x231c5bd86591632 0x50c226840e91bf 0x12fc2608b3313f3 0x2b845da836909fa)) (q (w 0x2a7c57d8c031b1a 0x8dc07080f90e36 0x2d642448d250782 0x268c4e388d91b26) (w 0x24ec4988933136a 0x36445218a45148e 0x21445bd88df1762 0xe4c67088c110ba)))))) (q (q (q (q (q (w 0x143c43988cd168a 0x2f1458c8209173a 0x2dc44648b8d179a 0x1e94399471b918e) (w 0x94c5708bad11bf 0x21644248c031b1b 0xd646c54d9f846e 0x12f4049832d0396)) (q (w 0x19c46c18d9f15f6 0x8dc07080f9153e 0x338442d8d250782 0x2e7428788730726) (w 0x23245c68bc50412 0x231c5a2848916e2 0x7c40e34d8b919a 0xd6423b85050306))) (q (q (w 0x24c195832d05c6 0x9146c64d9f897a 0x212411b8d9f15f6 0xe4c67088c110b2) (w 0x2dc44648b8d178a 0x23344638b450912 0x216442488de9b1b 0x2ec469b8b3291bf)) (q (w 0x2164428888b111e 0x2ec26cfc8b31a6f 0x1e6c45a8da19116 0x1c726cfcd9f0ece) (w 0x2b8445b87670f06 0x268c4988a451b3e 0x338442c88491b16 0x8245ce850f10e6)))) (q (q (q (w 0x2dc45c68bcd1632 0x365a38ec71b118e 0x2eb457d877b04a6 0x1fa43f787f5176a) (w 0x33844668b450e3a 0x143c4398b71171a 0x231c58c8209173a 0x271c6c68d248e3b)) (q (w 0x24c449989b51346 0x290c5228a471276 0x362e46688c7168a 0x2ed46c589a11161) (w 0x361c5d388d9122a 0x216c42c88490e3a 0x2e74287887319c2 0x2e345e68b190412))) (q (q (w 0x82638d88c716e2 0x2b84049837d0659 0x8dc129824d15f6 0x1c6e6318bac86fb) (w 0x231c1048d9316b1 0x1c7602f81608413 0x8246b949a18cb6 0x12fc2064209918e)) (q (w 0x318e0a1840e979b 0x181a6c5c36d1769 0x148c63d4d8d8a46 0x367e4898bb69b2f) (w 0x1c9c6d1c83f0c15 0x359606c8d649b4b 0x1caa6d3c051057d 0x22fa6d4c5230efa))))) (q (q (q (q (w 0x50c3224dab8d0a 0x36be2de832c9b5b 0x262a6d8c7010e41 0x28ec4b04db3990a) (w 0x231c6b84961931e 0x27cc50c8da49b6b 0x20dc4574db790de 0x105c45b4db98c16)) (q (w 0x217442483e31b77 0x36fe48a8ba69b7b 0x231c38c87af8f5e 0x156434686449b83) (w 0x216c4288797122a 0x231c5c68a7f16e2 0x371617184709b87 0x2bec4f38327091a))) (q (q (w 0x4a46e18bb50f9e 0x24ec26089ad07ea 0xb545218b591666 0x183c20b84530886) (w 0x217442483e31b72 0x2d1453f8b6f1716 0x2e34670859d119a 0x370410485ff16e2)) (q (w 0x2edc63e8b9d136e 0x181c30087c5118e 0x182c41f88371086 0x28fc46080e113e6) (w 0x279e50c886f0ece 0x9046dcc7cb17a1 0x279c25c8afb04aa 0x210c2f485eb0c02)))) (q (q (q (w 0x182c3038837107e 0x27cc50c8a3f1b6e 0x2dbc53e8b8b1182 0x2dc45c68ce10b3a) (w 0x1d9c4378209118e 0x21bc45749e781c2 0xa9c6a488b69b87 0x22345d88b33173a)) (q (w 0x2d646e1888b111e 0x82446388510962 0x24c45228dbd0ece 0x2edc3b3820913ce) (w 0x22d24f3cdc1118e 0x2914599842b111e 0x3544988a9f0822 0x2f241628db70c1e))) (q (q (w 0x279c11b83d707ba 0x214442480e11b82 0x82453f8b7110ba 0x231c5db876710de) (w 0xfa416887ae93cf 0x82442e884907ca 0xb464f388c70e32 0x13043d7c1f709fd)) (q (w 0x110c22b8b33153e 0x36f66ac836315c2 0x12c45ac84870ece 0x12e457d84bb1582) (w 0x37065238933138e 0x249c6e3c9e50b19 0xc30289250d5e 0x3ac41f87030e0a))))))) (q (q (q (q (q (q (w 0x21bc6db872701fa 0x2cca6e4ca1913e6 0x110c45a8dcb911e 0x2b8420b8dc11b9b) (w 0x372411b824907ce 0x29f45c5885d1092 0x16744668b4516de 0x21bc5b88b8d19c2)) (q (w 0x2bec25d8ac10ece 0x370646382090972 0xf9c57084171b99 0x217442482370492) (w 0xf9c20b8dbc9b9b 0x23345a2885d1092 0x12c45ac84870ece 0x12e457d84bb1582))) (q (q (w 0x370449889c50412 0x19642ae89e705a2 0x148c4638db5176e 0x2e746a38a9e9b7b) (w 0x223402f82831666 0x22d415f82b9111e 0x2174428843b06c6 0x19643b388b69b9f)) (q (w 0x2a7c5f58b329ba3 0xb146e8843d084a 0x373c57082d3059e 0x29146e68dbd07a6) (w 0x2bec6e089311316 0xb4425884b916b2 0x36d45db865913ce 0x29fc5b888510ece)))) (q (q (q (w 0x21bc2ae8209118e 0x79c0d042c58a46 0x2f2409e840f01be 0x232c42d885107ba) (w 0x2dc430789f5119a 0x217442488c714fe 0x2e741508d48859f 0x222c44680171762)) (q (w 0xf9c6e18115020a 0x109454f8b33059e 0x21744288849087a 0x8244638a7f16e2) (w 0x222c45742d1882e 0x2ccc20882a71762 0x2a7c5e4842b01aa 0x12c464483e507c6))) (q (q (w 0x214442482d116b2 0x82420b865910de 0x231c42e8b7114fe 0x17ac6dc860085a3) (w 0x20dc41f88430bd2 0x182c30382550482 0x32e40708afb0483 0x28646e4823707ce)) (q (w 0x24ec4988a3d13e6 0x2b041688a43148a 0x2174424841713ea 0x2dbc53e8b8b1182) (w 0x2e34670859d14fe 0x21bc10488c716e2 0x3722168c6590a46 0x28f44f98a190482))))) (q (q (q (q (w 0x290c522893b1262 0x51c6aa424190de 0xa9c208840d028a 0x22345d88b33173a) (w 0x90445a8d91111e 0x32e456080e115f6 0x214442489f507ce 0x29f45c588c110ba)) (q (w 0x33842ce8a7f16de 0x8244638b71171a 0x1964162852310de 0x12343d742d385a2) (w 0x2b041978d6e87a7 0x18043e2832f87a6 0x182c303821b107e 0x230407083d51b6e))) (q (q (w 0x2e3467088cd168a 0x21bc10488c716e2 0x9023d7ca1913e6 0x12e45608afb01e6) (w 0xfcc3d783e90976 0x24cc4d68a3d138e 0x2914523893b1262 0x223c26088b51486)) (q (w 0x2d645998a9f0732 0xb4c229844308ae 0x2e2c460885d1092 0x23345a28b6f14fa) (w 0x2dc45c68ce10b3a 0x148c4378209118e 0x1042120c2d10cb2 0xa9c22182d3828a)))) (q (q (q (w 0x22345d88b33173a 0x214445a8d91111e 0x2ed23d7c65910ba 0x279e3e7898b9b7e) (w 0x29144988a190e56 0x9a45e48afb0f5e 0x29fc1688241046e 0x21bc10488c716e2)) (q (w 0x152c3ad42418a46 0x17446c485631046 0xb14291885910a2 0x1ebe4638dbe85a3) (w 0x9d404985470b81 0x1ebc5da87cf15f6 0x2ec43e28bc505a2 0x372464f872b1582))) (q (q (w 0x29f45c588c9046e 0x2e34670859d16de 0x8242ff88c716e2 0x286429187190aba) (w 0x24d44ee8a451262 0x21bc44788b51496 0x1f1c4c542d18cb2 0x249449389e50b1a)) (q (w 0x17a42f586010006 0x181c11e824f107e 0xfa40708db70c16 0x230442e884911ba) (w 0x16745b78a7d1716 0x8245b88b8d19c2 0x24ec51e88c715c2 0x24c450c89f31486)))))) (q (q (q (q (q (w 0xb4443788b5148a 0x23345a28399111e 0x231c12086590a46 0x2a7c0798ac085a3) (w 0xf9c1f484450976 0x231c42e884901c2 0x325430546018412 0x22d441a88370e4e)) (q (w 0x21bc6db8931148a 0xa0c2a587609047 0x2ec402f82bb0ace 0x8dc2228c9f153e) (w 0x2124070860107ca 0x82442e885910a2 0x90457082c50a46 0x286446e82d11666))) (q (q (w 0x27744c78a451262 0x1c646898a4b126a 0x2496463865910de 0x255c0b081f50271) (w 0x2a7c491805f1aba 0x1104222892116b2 0x93c2f583e30006 0x182c63e8237047a)) (q (w 0x27cc4b189251b6e 0x29145268931126e 0xb4459988dd1a26 0x2dbc53e885d1092) (w 0x148c43787190412 0x231c1208ae10cb2 0x18bc2a68bb085a3 0x4a444685e70ec2)))) (q (q (q (w 0x352c2088b9d0aae 0x5c498822913fa 0x38401c81051b6e 0x12c41f183e5046e) (w 0x10ec5998a9f16b2 0xb4420b8429087e 0x212432c824115c2 0x2dc442e885910a2)) (q (w 0x8244638b8d14fe 0x35cc16285230aba 0x243c5da4241918e 0x9043c0877d176e) (w 0x262415e4241918e 0xe64260828d1a66 0x21744248c78858b 0x1df63c7873285a3))) (q (q (w 0x2bec02f8363057d 0xb4411b8277153e 0x2dc442e884907c6 0x35d4560492394fe) (w 0x10540f881f7097e 0xfa430083cd02c2 0xaf411b82830e72 0x21644288849057e)) (q (w 0x23345a288c110ba 0x2dc45c68ce10fde 0x290c49d89b511b6 0x258c522893113e6) (w 0x248c2318a4d126e 0x343c5258935131e 0x23743c6865910d6 0x22b41048241175a))))) (q (q (q (q (w 0x2a7c02f84ef056e 0x16e439c4925918e 0xd8c57d8277065a 0x249e42c884906b2) (w 0x44449bc27707d1 0x12342458ac115f6 0x111459984c109fa 0x263c4918927124a)) (q (w 0x292c4998935138e 0x21243c68d0f148e 0x8244668b4510ba 0x33841208bad0fde) (w 0x23744638b71171a 0x35e2491c65910d6 0x24cc2608afb138e 0x2ed45238b33065a))) (q (q (w 0x37442dc844305aa 0x1ccc39c83e30f3e 0x21244918ae104e2 0x23345a2885d10b2) (w 0x9045d687ef0412 0x231c5b88b8d19c2 0xb564638d6d11ba 0x35ca491ca491319)) (q (w 0x2d6216ac8c705aa 0x2b8421c843f1b3e 0xf8c1688271153e 0x2eb446e82d5082e) (w 0x2dc442e88490482 0x90610488c714fe 0x1822168c0d507c9 0x22342f388b518be)))) (q (q (q (w 0x1fe46988b3285ab 0xda427e88170982 0x249642c88510916 0x110c59984c1065d) (w 0xfa41f18a9f01c2 0x12e43fa82690c1e 0x1c143cd892515f6 0x212469187231762)) (q (w 0x23345a28a7f10ba 0x8245b88b8d19c2 0x2d64435824116f6 0x35ba197c8c71b26) (w 0x13041e98ac11afa 0xf8c54f84431666 0x12e4134860f07d2 0xcbc3e287cf15f6))) (q (q (w 0x24cc50c89c7146e 0x22dc5228a471262 0x2d1453f885d1092 0x2dc45c68ce1119a) (w 0x231c6c98b590412 0x22da197c8c71316 0x34dc5ce49259952 0xa9c2064963911a)) (q (w 0xcbc3bd898a93cb 0xd24275432f918e 0xb5c5f5c1411793 0x5c14f8411081a) (w 0x1e41f38105022a 0x10f45998a9f059e 0x21444248417084a 0x29fc5b888cd10ba))))))))) (q (q (q (q (q (q (q (q (w 0x2d641208b7b0412 0x1032167c8c71b26 0x214414f841117d6 0x2fae46688c710ba) (w 0x22d263cc34505fd 0x26b43b5893b1486 0xa0c15083f31762 0x13044478c79046a)) (q (w 0x21645f58b330732 0x23345a288c910ba 0x22d2644c8c716b2 0xe6426083f317ea) (w 0x1d9c5d88b331126 0xb8414182a1053e 0x45400b8c8905ae 0x115c25c83e7020a))) (q (q (w 0x217442480790c1e 0x23345a28a7f16e2 0x2d641208b7b0412 0x8dc43588c71b26) (w 0x22ca5fac2cf065e 0x32264d6893b1486 0xe64260888f07e6 0x2ccc2218c389953)) (q (w 0x217442482831952 0x2d6410488cd168a 0xcbc11b886b1b26 0x49261cc8c7059e) (w 0xf9c16b80d500e2 0x2124221841113ea 0x29fc5b8885d10a2 0x9045bd82090bfe)))) (q (q (q (w 0x271c1e94d31918e 0x2d14260895f1266 0x231c6c98b59119a 0xa4c1b780649a6f) (w 0x1e6c5da8bb118e6 0x14400f82db0f4e 0x34dc0ad8161025e 0x29f45c581f701e6)) (q (w 0x223c2608a9f056e 0x30e46988b331952 0xb3c197823717ea 0x2dec6c98b5910d6) (w 0x231c4668b450482 0x34de3fa8d689953 0x26d4238848b15f6 0x1dec45a8a431276))) (q (q (w 0x8d417187af176a 0xfa4084811b002e 0x223c6548ac10976 0x34c459983990982) (w 0x217442c88491872 0x23345a28a7f1182 0x8245b88b8d19c2 0x21ac4638d9316b2)) (q (w 0x2fd4167832f046e 0x35f43fa8c789873 0x2ed400b8c73046a 0x1ebc16381090236) (w 0x212425d89f507d2 0x29fc464885d10b2 0x8245b88b8d19c2 0xb3c197823710d6))))) (q (q (q (q (w 0x2d642608c3906b2 0x23344638b451b26 0x7dc67b47af911e 0x223c3d78ac1091a) (w 0x364c5ac88cd168a 0x2fd454f82cf10d6 0x1ebe61c8359118e 0x2f94164896319ed)) (q (w 0xf8c560848703ee 0x2ccc221860113ea 0x2a7c61c83590f5e 0x2124197823717ea) (w 0x29fc5b8885d10a2 0x2d641208b7b0412 0xb3c43588c71b26 0x1fbc13888de859f))) (q (q (w 0x2a7c46e860e865f 0x217442482cf0cba 0x2dec1978bad14fe 0x2e3467082090482) (w 0x1402167c8c716e2 0xb3c6b9432f97ae 0x362c49242cf918e 0x1e0c300cba7122a)) (q (w 0x2d142468db5176e 0xb3c5708439119a 0x19446c98b5903ee 0x231c1048105153e) (w 0x1e844928bb68c1f 0x14c449387310ece 0x19443078bad0fde 0x41454f843903ee)))) (q (q (q (w 0x2e3467088591092 0x9045bd820916e2 0x2d1424682cf15c2 0x231c6c98b59119a) (w 0x18bc0948d4e8c1f 0xafc028857b0a96 0x24d44fd89c7131e 0x1764340893b1266)) (q (w 0x2e9c5218a471496 0x193c41188b50a42 0x21443c1843b111a 0x2e742f3848d10ba) (w 0x2bec6b9836310de 0x5c5d682630452 0xe43078c21024a 0x23345a28a7f01c2))) (q (q (w 0x17fc5b88b8d19c2 0x2d641208b7b0412 0x8dc1678ae11b26 0x17664638b9d1582) (w 0x7dc07986511891 0xe6426088950266 0x111c22d8b33153e 0x7dc300460f882e)) (q (w 0x2f42300c7830c9e 0xa1409a8703030a 0xfcc1fa8c5d08e6 0x111459983990982) (w 0x37242948601153e 0x24c44d689b5147a 0x22d45218a451276 0x2e2c460886f0f06)))))) (q (q (q (q (q (w 0x33842ce8b6f14fa 0xb3c5708b71171a 0x193c4468417091a 0x364c5ac860f176e) (w 0x231c4668b450412 0x1cc43b38d58826b 0x18063f78531124e 0x2edc3278135175a)) (q (w 0x17641f284170c1e 0x217442c8849173a 0x8245b88b8d19c2 0xb3c570824116f6) (w 0x2d14560848d046e 0x231c6c98b59119a 0x21644248600826b 0x8245b88b8d19c2))) (q (q (w 0x2d14246824116f6 0x364c5ac843b119a 0x176646382cf15c2 0x10ec246836d1ab1) (w 0x27ac52889488c03 0x18044c5460f8136 0x8242ec8bad0f06 0x364c5ac88cd168a)) (q (w 0x176646382cf15c2 0xa0c300c40d1665 0x13f415c84bf0982 0x263c48a8bb506da) (w 0x292c4998935138e 0x21445d388b7148e 0x23345a2848d046e 0x2b846c98b590876)))) (q (q (q (w 0x21742ec88c7059e 0x2eb43f785108f43 0x216442487670f06 0x2dec5b88b8d19c2) (w 0x231c1678ae10482 0x2ccc2228c1c8a23 0xae40f884c10506 0x271c4c7850509fa)) (q (w 0x291c5258933126a 0x24545da88b106da 0x19746c38ba7153e 0x10ec28887a10c96) (w 0x29fc42d885110d6 0xb3c570820916e2 0x23345a2848d046e 0x1e864638d9316b2))) (q (q (w 0x35ca3d7c935131d 0x231c56081350f42 0x61c069413591ba 0xc14d858d0256) (w 0x247c48e897f13c2 0x210438080851286 0xba40578025107e 0x1cac15f82b905ca)) (q (w 0x263418583110e46 0x24cc4aa89971432 0x27144e3893b1262 0x963e7877f1386) (w 0x214425f84c10c01 0x10e427e418790ba 0x21241f28111153e 0x2b8410484bb10ba))))) (q (q (q (q (w 0x231c6c98b59059e 0x1804012898a8c03 0x2bec2458363030e 0x98c114843910de) (w 0x5c54f8bad0432 0x424088811b1842 0x217442483e501c2 0x29fc5b78a7d1716)) (q (w 0x33842ce88cd168a 0x364c5ac8b71171a 0x8dc46382cf15c2 0x82409a84bb034a) (w 0x2edc32e8dba804b 0x14c439889110ece 0x338442c88490fde 0x9045bd8b71171a))) (q (q (w 0x7220c3c025118e 0x1c8c0408841186e 0x21bc3bf87cf0622 0x24545da8187175a) (w 0x23345a288c1174e 0x2f1411b82cf15c2 0x231c5b888c9171a 0x941eb81350976)) (q (w 0x270c49d89b50412 0x27144988a19132e 0x18064e38933148e 0x21ac288888f1161) (w 0x116c2228bb71666 0x9420b8209118e 0xca45e484148f43 0x11d41cc82e31666)))) (q (q (q (w 0x60c0ee8d6508e6 0x1fd404981c90396 0x2174428860115f6 0x23345a288cb1182) (w 0x2e345e28d9319c2 0x4d425d8b711192 0x26d4104802507ae 0x1e8454f89c31276)) (q (w 0x231c4e38933148e 0x1d6c2aa8b9c88eb 0xe641f98355112a 0x111c59982b3055e) (w 0xae43b38511176e 0x214423a82830452 0x23345a28a7f10b2 0x2b841208b7b0412))) (q (q (w 0x105c11b88c7059e 0x270c49d89ad004a 0xace4e38933131a 0x2edc288865d1249) (w 0xacc2608b33088e 0x364c5ac88cd168a 0x2a7c01284170412 0x271c4998a470f42)) (q (w 0x1f3c18842b3918e 0x61c57d8bb5175a 0x2e9c0408093122a 0x2a7c15981f10396) (w 0x24cc4cb8a470f42 0x33844e289c71262 0x23245c68bc5046e 0x4d425d88c716e2))))))) (q (q (q (q (q (q (w 0x206104802507ae 0x22dc0c3ccb1131d 0x1d9c159c65d0572 0x11143988bb7153e) (w 0x8a4599827d088e 0x13f46a784c10506 0x24c0488d6515f6 0x72c0e285bf0b72)) (q (w 0x217442c88511092 0x33844668b451196 0xb3c5708d9316b2 0x23245c68bc5046e) (w 0x4d425d88c716e2 0x82401283d7082e 0x7c428240918102 0x364c5ac80810122))) (q (q (w 0x2060128417118e 0x2a7c14185110565 0x111c2228415176e 0x214425f84c11666) (w 0x8dc1678ae110ba 0x24c0e48d65082e 0x2d14040848b15f6 0xf5c6708d9316b2)) (q (w 0x2f1410484bb004a 0x231c5b888c9171a 0x24646688cb026a 0xace288865d1171) (w 0x85c05080c517ed 0x2a7c1598bb71222 0x271c4998a470f42 0x6340f880910a06)))) (q (q (q (w 0x5c0e481cb10de 0x98c13a8093175a 0x122c57d87f504ee 0x23345a28a7f0102) (w 0x2f146c98b5919c2 0x231c5b888c9171a 0xf5c20b81350976 0x262a012c209004a)) (q (w 0x2d64012808186da 0x231c1678ae11b26 0x364c0408b58804b 0x20646382cf15c2) (w 0x130452789b31a65 0x2ccc5d888b10732 0x11140b28cab1b0e 0x19743278a9f173a))) (q (q (w 0x24621d886b0c96 0x23345a28d7b1add 0x2d645b88b8d19c2 0xfa41f188c71b26) (w 0x82442e8849004a 0x636049832a826b 0x63457d82490e35 0x1054141822f0572)) (q (w 0x263c1e68135097e 0x24d400b8463138e 0x424088811b1266 0x22dc5608a471496) (w 0xfa404080910bb2 0x212446c88dd07c6 0x217442d885910a2 0x33844668b4514fe))))) (q (q (q (q (w 0x2dec1048b71171a 0x10ec45680250482 0xb3c5708d9316b2 0x231c6b98511118e) (w 0x2eb43f48730804b 0x1d9c3c38781176a 0x2e3467088591092 0x2eb2040c8c716e2)) (q (w 0x33843c080810a76 0x945ca8b71171a 0x47c1f24081918e 0x21b461688b48123) (w 0x2b8421a88b4826b 0x2e74208888d053e 0x2174428866702ce 0x45c083801710da))) (q (q (w 0x37120c6ca7f16e2 0xa7c2068235097e 0x107c11b8ae11666 0x268c1e083c5086a) (w 0x291449d8931136a 0x217442c88511486 0x82643683931182 0x945ca867d1a5d)) (q (w 0x4641f24241918e 0x18742908d9a8567 0x343c458864b106a 0x24c4522885b1092) (w 0x10b41268d251346 0x82400b42cf90da 0x38408b8107031a 0x216c424861d0c4a)))) (q (q (q (w 0x30d20c6ca7f16e2 0xf1642e884908a6 0x2d621e6c94b0135 0x34bc5bd4475885e) (w 0x2492288c64b0cbe 0x25922ecc369087a 0x293c0b086019272 0x1e860868c208e37)) (q (w 0x2a7c24884371afd 0x38408581071582 0x10d46bf48c18726 0x98457d8ae1091e) (w 0xe4c460801714b6 0x3845db87a11632 0x189432588bb0072 0x14ec48587390ece))) (q (q (w 0x216c42c8849182e 0x33844668b4514fe 0x2dc40128b9517aa 0x23644638b8d1192) (w 0x2dec6b18b9c8f43 0x35fc2698081111a 0x945ca8bd519c2 0xe4c5c688c916e2)) (q (w 0x2eb443888cd168a 0x2dea45dc8c70f42 0x2a7c120818d0102 0x105c20f84371666) (w 0x192c4668b451176 0x23245b88bd50c3a 0x945ca885b171a 0xf0a0c6c849118e)))))) (q (q (q (q (q (w 0x10dc3bd82419b2a 0xdf448b8a9f176a 0x12245608b590226 0x2364670818d0922) (w 0x2d141c980e111ba 0x1e845d68871119a 0x2dc45ea861d0c96 0x2e5442d8b8d1192)) (q (w 0x63642488c7004a 0x6345db8677174d 0x2f5442d88490c3a 0x23245b88025172a) (w 0x2bea0c6c8c7171a 0x8dc1298beb065a 0x2b846cd8b33089a 0x22c41678835111e))) (q (q (w 0x24c448c8a4516b2 0x12441e089a3174e 0x44c0838ac1002e 0x23644648bd514fe) (w 0x2d141c980e111ba 0x1e845d68871119a 0x2042dc853d0a42 0x14bc5bd8db5176e)) (q (w 0x2dc45c68ce1031a 0xb3e4638025172a 0x2d644d1837d0785 0x291409184891262) (w 0x197c6a288c11afe 0x237446c82cf153e 0x23345a2839301c2 0x14f43d08bad10e2)))) (q (q (q (w 0x2dec6da8bb70102 0x338458c818d0a5e 0x945ca8b71171a 0x124410442cf918e) (w 0x194c5608017115e 0x2e740898107111a 0x105c21b850f153e 0x36d45db8081059e)) (q (w 0x634297853d16f6 0x2d1453f8b1910e2 0x2dc45c68ce1119a 0x1e845d68025172a) (w 0x2b82040c0e1118e 0x212420b843f186a 0x63653f8b7110ba 0x2e9c6a7891916b1))) (q (q (w 0x3844288d5d0252 0x2bec24983e30452 0x4840868017196e 0x23345a2811f1582) (w 0x22e45238933138e 0x217461a8ae10f06 0x6345b88a7f1092 0x23740408119153e)) (q (w 0x2eb44348025172a 0x2e9a104c8c70f42 0x2dec167cd2f0cea 0x231c0128b950412) (w 0x942888b948413 0x13041e9437d918e 0x2e52249cb591666 0x124a167c025059e))))) (q (q (q (q (w 0x29fc5b883c50886 0x10040fb8d6c878b 0x29244e383c515c2 0xb3c5bd8d13148e) (w 0xdf40c6820907ae 0x1e845d680e110d2 0x237446c88cd168a 0x46454f811f1582)) (q (w 0x2060128b950102 0x35ca0c6ca4912bd 0x267c04d40818102 0xb3e2a687468413) (w 0xf16099889507e9 0x263a200c24d1759 0x210c30444939916 0x14462918db08a1f))) (q (q (w 0x104229ec1f71581 0xe441e148b98506 0x2f8a460c24d1177 0x182246cc12f0256) (w 0x1e42bf48dd907a 0x182c64a872091bf 0x242e2f3864d0a46 0x187e30f884d0c4d)) (q (w 0x189e21b80f902c1 0x221c1f388630c45 0x13fc2608b44923f 0x24c61b18924924f) (w 0x221c311886307d1 0xb0c42383e69267 0x22ca161c40b081e 0xd4c647493597d2)))) (q (q (q (w 0x187a49cc411081e 0x188249dc6c30cea 0x18824a5c5f10cc6 0x21cc6ce495f8d9e) (w 0xe4c24483c092c7 0x25fe3e288f092cb 0x26360b0895d0781 0x1dbc6968db30e45)) (q (w 0x111c619498f8e02 0x9343bf82be932f 0xe9425183e8933f 0x26b622c88be9347) (w 0x5661e0895d02b1 0x26322c6c9e90b19 0x125c5ac498d81e2 0x114c1f049e19582))) (q (q (w 0x187c2f8868a93d3 0x21fc36789f58c4a 0xf04607860893f7 0x28f622c83e09433) (w 0x324a52dc8931665 0x201c3ad4bc58892 0x317c3024bc9913e 0x24fe520893e97ab)) (q (w 0x28da5f2c1290c5d 0x22ba523ca471492 0x2742524c88d0ef6 0x247400149d19482) (w 0x81c0e5491d94a2 0x1dc16f4be98116 0x2fd60c981c497d7 0xc925fbc2f10469)))))))) (q (q (q (q (q (q (w 0x1cca60bc25d05e2 0xbf260ec87d04e6 0x1c2c5e44c218f7e 0x20e441b8a189867) (w 0x30d61538d3e9433 0x1cc2038c0711549 0x1e244584aa58f3a 0xa94405875c986f)) (q (w 0x31262f3862e9873 0x1cd639d884b0e69 0x1cee54c8c351521 0x5fa54ccab31485) (w 0x13a40554c358286 0xe1c1bc4c5d89ce 0xe1e1c88c0286f3 0x31ce026804f0ec5))) (q (q (w 0x322e20f8435158d 0x135e26c84d70155 0x3362647c4351805 0x324e207840d0282) (w 0x32562e785cb0ec5 0x1c9a654c5e70c11 0xae2301c83f0c06 0x22ca658c3c30926)) (q (w 0x2f562f3864f17aa 0x223c3c1824d0269 0x28aa66cc391083e 0x14642a44a2b93a2) (w 0x22344478b268a93 0x1a84351848099c3 0x344e3278b968d43 0x2bca698c3911a65)))) (q (q (q (w 0x217423e4d49849a 0x28bc4a7447d8906 0x217602881788907 0x253e45285550c8d) (w 0x190632088550c8d 0x191e4a48a5112e1 0x26a517c65916e5 0x217415f46478c8e)) (q (w 0x222c3b888ae90bb 0x353e3c48d7e9a97 0x23546aac2f508fd 0x35626b1c3ab1ab3) (w 0x6026b2c3ab0952 0x369c0c04d6f80f2 0x19026bac0e10776 0x10d45414d798286))) (q (q (w 0x228c20a4d7b886e 0x35f6025804d14fe 0x26ac4f9850f0781 0x293c52289cd14aa) (w 0x26ae46a847e8a1f 0x11da4f9c2f108fd 0xddc0554d878312 0x295c6044377870a)) (q (w 0x36261bf80aa9813 0xf0a6c5c78d1169 0x1d5c20a4d939082 0x365642087228eaf) (w 0x32426cdc70f0469 0xb1c2324c91818a 0x26d652b89b49b3b 0x367e5258bdd0e55))))) (q (q (q (q (w 0x369e3c187891751 0xa6d8c06905ad 0x211c39c49219242 0x234c4804db590a6) (w 0x34844ab4db79146 0x120c04d4d218006 0x237a6dcc9590907 0x4cc31648df8aaa)) (q (w 0x15543ad4dbb8bce 0x12c6124dbd914a 0x34662e68d18984b 0x202558c1bd1561) (w 0xd446104081918e 0x156628d85589843 0x156a2abc51b0aad 0x1734374455b8a36))) (q (q (w 0x1c5e28f87168dd3 0x203a408c5cf1021 0x14642a3480f8b9e 0x151628c85448a8f) (w 0x17f22a0c5190a81 0x173437545fd8a3a 0x1bae6898b8e8b9b 0xaba15ac04d0569)) (q (w 0x173c40642af809a 0xac602682b08b9f 0x5320a4c04b0291 0x12c0a5414d8096) (w 0x1f6024807c8297 0x1fa03dc04900f5 0x14642a1407f8092 0x20364438c3a8a87)))) (q (q (q (w 0x309a61dc3a7196d 0x220c6434c2790fe 0x265e44e8996990f 0x30fa65bc4e11b6d) (w 0x10c09c4c3f90f2 0x175e2e185d68273 0x153a2eac5c30ba9 0x11c2a8454f808e)) (q (w 0x154e02385528aa3 0x18a030c04100c1 0x144c29540638082 0x1b662e386d88a57) (w 0x200a36bc5c70dad 0x144c29648038b92 0x20062e488008a5b 0xa5a14cc0450531))) (q (q (w 0x10c09b4297808a 0xa560228294826f 0x2dda14dc0450535 0x21a464f4b778f02) (w 0x313e03c8c4e993f 0x31f2664c3a71991 0xeac6604c7d90d6 0x344e2188d269983)) (q (w 0x364268fc51b1a3d 0x1dac6914d2790d6 0x354e3f08d529a47 0x2f0a61cc89f1871) (w 0x223462d4bc39126 0x29264348a4898b7 0x36a2313c65d0c4d 0x20bc3014d9190de)))))) (q (q (q (q (w 0x20be3288dba8c07 0x16c2032c04100c9 0x122c5f945b19936 0x315628f8c5497e7) (w 0x3472054c0a919d1 0x10fc6ae4c9b91ae 0x34462548d1099d3 0xb52162c4210589)) (q (w 0x21bc48542d58c9e 0x28664148a189217 0x342a287c8730a1d 0x21b42694d0b8756) (w 0x34764378da489a7 0x23626a6c00b1a99 0x113464948d98086 0x30662218c189927))) (q (q (w 0x2ab21dbc3b71ae9 0x240c6b84aad8b86 0x1edc40f880e9abb 0x24b4001481f91f6) (w 0xe4958002925b 0x26a495c94d0135 0x254404d49499292 0x34e4aa80d28137)) (q (w 0x89a4a6c977044d 0x25d4113495192f2 0xd0e4ce8342844f 0x211234eca050d39) (w 0x295c0694845947e 0x89e52b822681a7 0x277234eca570d39 0x28ec51349559476)))) (w 0x25de51d8a3892eb 0x277a4a8ca3b12a1 0x285c5004979942e 0x26de52a89b6933b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14831479491530791632900),(18,2056277),(48,9740061028098951421956),(49,9740205143287027277828),(50,193140408490553001469529890820),(56,70126147051758942621581445),(61,756688309946753156),(62,900803498022609028),(63,900812294115631236),(64,2056341),(72,73752334156245677089636509),(77,14831533541324195233798),(84,619026846056096037843175080070),(105,124824616366432827151122451),(154,2454463747326441678226592547356708),(155,10256632915856673923090),(156,10256777044239291965458),(164,819742003801809042),(165,963857191877664914),(166,963870386419851410),(172,19275023022122803769221660138811850760),(195,3088681),(198,3449113),(256,8301962670360853979270),(260,11252865191024542220294),(275,124825206662251983023669283),(288,2454458795566284518689444972494868),(330,10846928735012546469922),(331,10847144907794660253730),(332,10847144912192706764834),(333,10847144912193109418018),(343,819750800968704162),(344,1035923583082487970),(345,73752334156245677089636505),(346,1035927981531652258),(353,3854113441943309170948760694587529),(354,257522660409556646080314417160),(359,886400735277397600363541504038),(360,73751411801025943633584275),(361,74356870835014338048475283),(362,299616552193167997103419883540),(407,15975173135897138167840),(417,126941269622481847776002086),(443,8892258482369632387206),(444,7600927850414539522182),(445,72845381487569829492818054),(446,137996830187545),(451,762606125262424594248332845097),(475,402930215322636887598932415459718156591125),(482,93694961032856553415655449),(486,14462598659850004201478),(489,96716463925155532466528281),(496,846777897163456660),(501,69823915520289693616095396),(512,1144039653234778149),(521,7010591510958393573526),(570,1144019862294011929),(574,855787295844155546),(577,14794640053176776130566),(585,2531625),(613,767558489845582434514896281641),(616,7600927858112328761478),(617,299617156065637861826647965716),(619,7600927858112060326022),(647,933434598162037659675272847380),(648,881448370804924730888380129353),(661,11953868503918762827780),(662,11953940561512800755716),(670,1144000071621419033),(672,1026937276964864197),(673,954875284611965060),(674,1026932878649892996),(675,1026937276696404100),(676,1026937276964839556),(679,12027664488512367419458),(680,12027736546106405347394),(681,12027736550504854511682),(683,963883583378350214),(684,1035941177416278150),(685,1035945575865442438),(710,15053020595190753755202),(715,1058434982672908420),(728,574473094970082794893887996036),(742,1144037465621479582),(743,1080995317913796782),(746,1513254010118275088),(747,1513271052884082704),(748,2454451367926048846944040179204121),(766,981902380739747986),(768,3547417),(769,107598235323379625314517013),(771,12544200349672429617172),(775,12433456811741953523718),(777,73753035317186206864400548),(783,990910679573102740),(787,84629271867924987473240072),(800,999917878962077846),(803,10662569380665836568582),(831,75264709168100797947773081),(846,124826092304153396034289690),(848,8154447273364238590130),(875,1576312102422495262),(876,192420910940190),(884,1008928926708973726),(885,1008923978503233625),(886,1693439229918904348),(907,1053968771944571042),(909,113944505377854945593819144),(910,693273021061321334668216442900),(922,1062977070777794724),(925,567041524507777975106390261784),(939,42374213577181429352155366463240552598),(958,73753367390112428683182244),(976,2056421),(983,3481897),(985,107598678090285486655184964),(990,74357940993897183231754418),(1024,1648379043718709294),(1025,1648378493627318318),(1030,959370087072440467),(1031,1144046262788374702),(1032,1144046262788341934),(1039,131407545884846),(1041,2454429084098647435464511446089748),(1047,103367511432038389324898329),(1058,125128323867156638994153522),(1070,402930214835841725045671472385083341873188),(1115,1693419987324829752),(1116,9076626847213796114471),(1117,93091568007183366327926804),(1120,762606126775057608292516044820),(1132,1582191373794443236556237485244420),(1134,102763233088753752615854100),(1135,574474001664461016664517189785),(1157,267426484283635823224025587732),(1166,14351864145614343290884),(1167,65289853454972069885542548),(1168,14388757633761762394116),(1169,3449129),(1170,299612924825291730821897912352),(1171,792358398794670467272873009184),(1172,14794766178158820032578),(1173,14610172612439680614406),(1174,14979053444120468045828),(1175,15089787958356128956422),(1176,2454429080168789858892987496734752),(1177,65289853454974268908798100),(1178,2454463750953219159591777213022240),(1179,73752924452054386326478996),(1180,4989982849411836513297456413409414),(1181,8301994210404001357972),(1183,3252489),(1188,14241237730965489582086),(1189,9003002018100078518420),(1190,125127438117155640317345827),(1191,8523395679932774949014),(1192,128451984121095870547787811),(1193,71333560125763489279221905),(1194,3481929),(1198,2531609),(1199,9002984002601855721620),(1200,2433305),(1201,102761941677051505598177305),(1202,93091568047717962198982676),(1203,3219739),(1206,3514653),(1207,3547421),(1210,3481959),(1211,3481969),(1212,3514697),(1215,1126034062026702957),(1220,2548009),(1221,2080880),(1222,19275590939496133135402816917232361480),(1223,2353026940205645760928668862193700),(1225,3285291),(1227,1121500773102297238),(1228,2793773),(1230,3514711),(1231,732894659137843769623208861704),(1232,693272114366956623696335413268),(1233,9002853380617992962196),(1234,3449141),(1237,8670825501939333480618),(1238,75264709168100798149075113),(1241,3547447),(1242,3383611),(1243,3416379),(1247,193137688850243785514731831302),(1253,2454463750953809455401036138545184),(1256,3252549),(1264,1144019868937855029),(1265,14388937808537209897026),(1266,74357461157846844609806505),(1267,139645292421165),(1268,7121289988698977632404),(1273,75564874335441879278395555),(1274,5030641764152748955901420025086100),(1276,74356870862035935812722841),(1277,614085967190660838672169107604),(1292,294657537890781437827324747796),(1293,3449189),(1294,13171520269062503202872),(1297,3383655),(1301,2990405),(1303,1008916275814670421),(1310,9187325324954447413396),(1315,3088753),(1316,13872496541113680330839),(1325,139650191515751),(1330,837758600931737658),(1344,7600855791170697281670),(1356,3088727),(1362,73753367390111328970023108),(1366,27038940039636143405446016948605202390188980142086),(1368,121506639339669),(1369,3383639),(1435,7859128224799693914259),(1467,7379521880032971399269),(1500,96718234826099057001693229),(1501,8855464076159304409142),(1502,73752924596188818204934345),(1503,8855473083358559150134),(1504,1008923977697927257),(1505,108203030288100962167349295),(1506,869295345141883030),(1507,72846303856306410151551112),(1508,9408924972660920434886),(1509,3416373),(1510,9076626847213796245567),(1511,3088741),(1512,2150158270771006118228631549427716),(1513,3416405),(1514,299617157098799662187036573752),(1515,3547457),(1516,93091568025198314727579668),(1517,9076798003793328914582),(1518,3481957),(1519,19275915559573569058084107624626143268),(1520,14647012050793696116740),(1521,1582191371073917402547305542893572),(1522,103368729025234195102449734),(1523,3088705),(1524,66497856833785376866992273),(1525,70125113957525223174881425),(1526,1026915284316102803),(1527,3383607),(1528,2629943),(1529,255035295314320600521351962656),(1530,66497856896837421186056339),(1531,68311208692245968312369315),(1532,3514709),(1533,762606126775075623240781414441),(1534,102765963206874462404886548),(1535,13909137799641399951392),(1536,762606126775075623240781414445),(1537,762606125262424593148619890729),(1538,73751374894025347125452948),(1539,73752334156244027620753565),(1540,124826092412252981700476978),(1541,8301962670360853946502),(1542,9003002018649833939091),(1543,2793781),(1544,9076798002144061595846),(1545,3547445),(1546,75566940623001157109457074),(1547,56826413396899792099238028),(1548,42207978933214922353463958072414609577),(1549,9224471044920522014877),(1550,8707908163813707686021),(1551,93090424327065744601022489),(1552,131403183644834),(1553,96716463916146683407474713),(1554,100065961246871),(1555,120410819035284),(1556,3088743),(1557,9076870067985375895718),(1558,113945538413550667857018916),(1559,3449209),(1560,9076897086833086128306),(1561,9408924972660920459462),(1562,65289927187904618030112904),(1563,113643491687329515421761577),(1564,9408884439714182324393),(1565,101167217877155),(1566,9076770979996407218326),(1567,9187586561773334339737),(1568,9003024536647971258516),(1569,4990002656452465079384603712700550),(1570,2150158270771006118235229424582662),(1571,93997229354213564211183636),(1572,103367511405016791560798230),(1573,1004422574141300882),(1574,75566940623006104307515555),(1575,8449514108801221181593),(1576,17114005528),(1577,17114333248),(1578,567045152502920110435027959940),(1579,113643491687329515422146616),(1580,113643491687329513677168696),(1581,1693419986183954488),(1582,9408767324130752200838),(1583,3088725),(1584,113945538539667402288300052),(1585,74356870862036485904154777),(1586,64382716314343088936083592),(1587,2629941),(1588,160950341060667708600922406932),(1589,75264709168099148881797304),(1590,73751411801025943633600659),(1591,9002857885867424555155),(1592,3088685),(1593,1108016365787996295),(1594,9408839395470833500310),(1595,2454463750047004410226721511833632),(1596,1053944579265757355),(1597,102762974708233182135222292),(1598,12544330953511867547668),(1599,9003002020299303198868),(1600,9002857885867424645283),(1601,73751411801025943633731747),(1602,3416421),(1603,1040457422299799716),(1604,11474419814281224323128),(1605,819747499278802997),(1606,7121271975400382447766),(1607,762607638485752462089067536425),(1608,927846538478362758),(1609,4989982851225225242723798423306374),(1610,1108013067185807526),(1611,93393799678285097522987044),(1612,19275915559573569058066091576647778324),(1613,631423777755086811763161129138),(1614,574469467638996418572978274436),(1615,13134626772667739963428),(1616,11363739315200122454036),(1617,9076626847213192241302),(1618,8560320698775009566884),(1619,8560320698775009304709),(1620,102762974726248130534875156),(1621,8523368657784919367830),(1622,792318197547033696467142705184),(1623,15348236069760230293592),(1624,19275915448145364442792380209073258516),(1625,125358554120309),(1626,9187586561774408368312),(1627,1148548761762881719),(1628,828761849185280164),(1629,70126220762173494038659208),(1630,9408668240540568117398),(1631,9003096603039176081572),(1632,9224218816401341014189),(1633,9003056068993060544676),(1634,9003056068993060610221),(1635,73751411787513495148585108),(1636,1098977826491883668),(1637,4464580470439084851220),(1638,9003074085041173471428),(1639,11400632837986386247736),(1640,70126146975189502417723528),(1641,5071112489035516588560464538108038),(1642,72846340749790159054356616),(1643,93393799606218706318295060),(1644,36573732681995178113146921),(1645,8560118009301034098824),(1646,2454463750953809626560362772365348),(1647,1277980),(1648,117659958976631),(1649,9003033546046450606228),(1650,77078097640791172657332374),(1651,62266210636771150550663302),(1652,36573843294895178585915412),(1653,972895731307487380),(1654,972895731307487385),(1655,846779546229489727),(1656,75564800543957036674867354),(1657,9408767324131020636294),(1658,15975425333627510358036),(1659,2454463750953219159590677432893472),(1660,299616551602750574709354922016),(1661,73752924434039987816964244),(1662,75564874330934981116141722),(1663,73752924452054386326446228),(1664,74357461301979076928020630),(1665,7932955736791659724950),(1666,1099008066685993148),(1667,73753182904656193365123273),(1668,75564800543959785789448349),(1669,5071112489035516611085059946053766),(1670,8818588603513530818696),(1671,113643491678306920319877161),(1672,606652885829453025520542392454),(1673,11363739320698083385380),(1674,99135754527523827993837585),(1675,103367511432038939215175702),(1676,139653010940059),(1677,11806208975238510813193),(1678,7221379649562506678158901750562836),(1679,8597146621931962048646),(1680,10293580449398241935364),(1681,13134626775416653520932),(1682,93091568047717962198982692),(1683,13872496535615048327224),(1684,609136322764451669309830652057),(1685,14352044320389790793794),(1686,732891636823294734149783724068),(1687,138003206545609),(1688,93695551328666912121331753),(1689,93695551328666912121307177),(1690,73752444949314404688797829),(1691,7564011843719496237213),(1692,9003074086690508021956),(1693,9076811514592278274246),(1694,9003074084491282948259),(1695,1040457422434017446),(1696,9003002020299303198916),(1697,13872496542762075095095),(1698,13872496536163998695449),(1699,74356870835014338048475289),(1700,8412489945887474524197),(1701,13872496542763753201752),(1702,4949482416688578001970611363299461),(1703,2454451363089312510281151144075284),(1704,93091568020694714965925929),(1705,1058448728380440716),(1706,75566534551416262752616621),(1707,73753035317191153861034117),(1708,8670825501939333480621),(1709,3514649),(1710,249),(1711,113944505377854945593835540),(1712,299612924825251183030008201236),(1713,8670825501939333521581),(1714,8670825501389309190301),(1715,732891937394506636878170619909),(1716,71334187369106840803901597),(1717,2080961),(1718,2080832),(1719,65289410679062857581273236),(1720,2081017),(1721,2080888),(1723,96716463925155532466683949),(1724,8191327264457341984921),(1725,756688308402593845),(1726,104465887019143),(1727,299612924825269210624536494100),(1728,74355948497810652570919075),(1729,628938829884278187752231477367),(1730,71334740861516989435388037),(1731,427441510614226947383157761527430728876050),(1732,62266210641276949939601542),(1733,930967483902603376592316465193),(1734,102762421323925919114010644),(1735,930967483902603384839660445752),(1736,107598567396306945705582628),(1737,93091568200838700060672020),(1738,107598678076773038303895588),(1739,841834289289466078668469641236),(1740,73753182900152593737392292),(1741,8449410519962276364451),(1742,74960485199096212289282200),(1743,113945538629749841471242276),(1744,139653412757623),(1745,102762974757773327792111636),(1747,1080989263015518249),(1749,75264709168100797142466713),(1750,74356907868128918665355417),(1751,71334777741484990446018724),(1752,55617081717386495296413829),(1753,2924841),(1754,1112518865702125732),(1756,10293634499191645536262),(1758,8781695141208057897161),(1759,2081009),(1763,14610298737421724516418),(1765,139650191532151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1936020,get4 s1936020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1936020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21124a6ca551299 0x27344cd484594aa 0x26464e689909337 0x25124a4ca511291) (w 0x294c490494594a6 0x273652989e29243 0x260a4ebca4113ad 0x284c4a049839482)) (q (w 0xe50980029283 0x251a04dca130135 0x27044b549479382 0x261e4e0898692d7) (w 0x5a496c9c11259 0x146400b451f8a3e 0x163e2c780168a33 0x5a28ec51d002d))) (q (q (w 0x165400b451b8a36 0x270657480168b2b 0x5a4eecacd002d 0x2d9c00b49df96e2) (w 0x28065af801693c7 0x5a502cb05002d 0x2c7c00b4a139692 0x289e5b68016942f)) (q (w 0x5a51cca8f002d 0x2dac00b4a3b96c6 0x4e009859a802f 0x166a005c00b0b35) (w 0x29ac2cd4015802a 0x153e28a854e8b37 0x154a2a8c5150aa1 0x17142a745538a2a)))) (q (q (q (w 0x15462e285508a9f 0x15622a9c5c50aa5 0x172c2ab45598b96 0x156e2e5855a8aaf) (w 0x146a40fc357103d 0x29b42cd451b809e 0x28fe4408cc88b37 0x27022e5c5cb1a3d)) (q (w 0x29744ee49c194be 0x277e53f89de93bb 0x28024f1ca7713c5 0x29845024a0194e2) (w 0x284e5348a12940b 0x289a50bca63142d 0x296451c4a2794f6 0x28ee53a8a3a9473))) (q (q (w 0x20ba00bca79002d 0xe645f9482f912a 0x2a605180a8912b 0x33a2520c6711b05) (w 0x21ac16a4a518f1a 0x294e2548d0a85ab 0x2ab252ac8a71831 0x2c13f4a5783a2)) (q (w 0xc943ed87e7002a 0xdc04a427f8652 0x1f9e28c86248fb7 0x1d8a52cc19d0b29) (w 0x12123afc75f10a6 0x235c2ca8a590766 0x297e1c883f294bb 0x2ae2531c39107e9))))) (q (q (q (q (w 0x1892534caa1049a 0x1212535c84f10c6 0x235c52e8a6d8762 0x63c23e4a5d8d46) (w 0x37a538c4d10156 0xecc2fa813b0332 0x29de44187388277 0x12841ba838314e1)) (q (w 0x29c603480ca86eb 0x138453cc8d308fd 0x29642404a8f8756 0xaac4ef4aad91ae) (w 0x16dc3124acd9b42 0xe5c5f045bb8b76 0xc7401f4ae9872a 0x220c5de431f863e))) (q (q (w 0xecc1d88594960b 0x220c3868864963f 0x190c45285589693 0x197c5b94b5f8c82) (w 0x1b6c3554b63952a 0x2dea5b3c8d7033a 0x1aaa5b5ca9f0cbe 0x195c54a4b6d91ae)) (q (w 0x35640094b71972e 0x26ac00a4bbd8766 0xdfc16b4bf385e2 0x50426e80ab00e6) (w 0x8d44298411081a 0xeac178825d053e 0x23f647e86fc9833 0x1f0a664c84b19c5)))) (q (q (q (w 0x254a671c8090e22 0xb2c0bd49538952 0xa0c1fb812902f2 0x2dfc5398be28597) (w 0x2e7c1218ce996c2 0x212442d86209a17 0x12a404583249a3f 0x79406c814c9ab3)) (q (w 0x2e7c3c18ad69aeb 0x227c404875a9b07 0x123424c8ae49b4b 0x1ccc2db85429b53) (w 0x240c5a24db78e6e 0x2afc4818ac09b77 0x2a8c2458aa89b83 0x241c5db4da99b52))) (q (q (w 0x2d0a6e1cd5d174a 0xa1446c4b439b76 0x540098a269b8b 0x37161448dc49b93) (w 0xfca6e6c5550af5 0xd8c6bb4dcf9b8a 0x4c00a89c09aef 0xea408483e49ba3)) (q (w 0x375642f875a9ba7 0x375e1d3826307c5 0x190432288f91ba9 0x23e63e78d908c83) (w 0x375643980f90781 0x376608d8109144d 0x284a6edc9071749 0x284e00a80130016)))))) (q (q (q (q (q (w 0x54009800b1409 0x377e2f586089bbb 0x2bdc3f4800b1ba1 0x4ac0694aed95da) (w 0x1e2c15f40d38bd6 0x62423c4dd180be 0x120c4ca896905d6 0x2c6e442eb8136)) (q (w 0x37261168864932b 0x37863c285231a39 0x378e49589d70aa1 0x1cca6f2c5230e4d) (w 0x203c15787b70452 0x1c2c69f875b06aa 0xd5440747b78aaa 0xf8a6f3c75b0ec2))) (q (q (w 0x23c26f4c4470746 0xd4c1584deb890e 0x256e559895a9bdb 0x540058013142d) (w 0x7dc55b4b239646 0x37c612487229bdf 0x572584cb091bb9 0x35226eec0430082)) (q (w 0x2d345094d49848a 0x2d3609484149427 0x210c4b14df38506 0x287c6098bf90786) (w 0xefa50fc7271442 0x1f744784a2198ce 0xd413e4df59192 0x2a962988aa49bef)))) (q (q (q (w 0x37e63e387030e45 0x1044621850705a1 0x2772168c3a3081a 0x141e00580150026) (w 0x141a6fdc27507c1 0x148401f450795a2 0x3416682873895a3 0x37e439585271399)) (q (w 0x182c2d3852c9bfb 0x273c49085eb0c12 0x4e26ffc949079a 0x179c2f58e019a42) (w 0x381607c89649c07 0x381e2f486910c11 0x38261b581fb0a05 0x382e3f8887d11e1))) (q (q (w 0x2d4a706cafb175a 0x38344848ae71c16 0x35441e18487049a 0x2c02573c3930782) (w 0x2ed2707cb191212 0x2d5248bc909122e 0x1e2448b8b59120a 0x2b9c5e58a45116e)) (q (w 0x130c27e49179c1e 0x4e40ae435d86ba 0x2564296800100a6 0x37744a48483139e) (w 0x2dfc48a8b848003 0x7d426284fe95cf 0xd745738001170b 0x2fe44e2860b0b4e))))) (q (q (q (q (w 0x20dc446888f1ab6 0x2f2c3c1878d0f12 0x35fc2698a191352 0x21ac1c9848912ca) (w 0x2c3a000c43f0cba 0x2b9e58c8a19920e 0x1640fd8d5b02c1 0x2b9c4b280011352)) (q (w 0x10fc32e886b122e 0x3e45734001804a 0x1eda000cdc30002 0x182a3dbc8a50f22) (w 0x1a7248bc5170a26 0x17a40c286af1c0e 0x6b60d686088d3b 0x1aca573c9211301))) (q (q (w 0x179c63e86090b4e 0x120c5038a110dae 0x1b5e4358e071292 0x383e4948a0b0d65) (w 0x384630485a70c15 0x384e0298029057d 0x17ac09c84c11b9d 0xae26e7c8430bce)) (q (w 0x206c40e833f0e3e 0x1c7c40b4e1586be 0xd7c19e83410572 0x147428f886486bf) (w 0xdb45ff88b69c2f 0x1fc45d44e198f12 0x1f142ea881c9c37 0x121c4a488f113d6)))) (q (q (q (w 0x268470c89250986 0x3774525897706da 0x1e2445b8a4f0c02 0x1f5a70ec65d087e) (w 0x206c52b871f060a 0x1a4c4018477102e 0x28a451886b30b16 0x13d44a4809b140e)) (q (w 0x24a23ebc36d0986 0x1acc50584830ffa 0x26c5188802940f 0x162c34984790676) (w 0x23c43e28817140e 0x7dc3eb84fd090e 0x18243058e111c3a 0x20e441988371116))) (q (q (w 0xdb44358917004a 0x26445eb8a43136a 0x18046ee8a4b12ee 0x10fc3c488b7149e) (w 0x37ac1ae47d78cba 0x282c40b84830f8a 0x20ce1b686b3140e 0x281e25c84bb1545)) (q (w 0x20743e287cf11e2 0x273c440852d0baa 0xc1440b49cf93d6 0xe8460484770e7e) (w 0x86c490829b04b6 0x17c2918dd1057a 0xf344bd8985139e 0x130c27a89490136))))))) (q (q (q (q (q (q (w 0x7dc4da83b50982 0x96a514c36d1c26 0x374440182bd050e 0x273c518805f0a46) (w 0xed44a4809b12f6 0x273a12dce13004a 0xe7c1d0805f123a 0xcec19f8479057a)) (q (w 0x23c43e2881704b6 0x28a46bb84fd090e 0x20cc2c588c50d26 0x2204304860b1c26) (w 0x26d41b68917004a 0x373c528425b83ee 0x252424189cf12b2 0x292c4bb8a4317de))) (q (q (w 0x38740fb86011bba 0x293c4c88e131102 0xdb43c4865d116e 0x25ac0c4497b887e) (w 0x1ff419d858d08f2 0x121c47887c5102e 0x181c4bd84c306ba 0x20f42f485eb1066)) (q (w 0x38740fb825b1086 0xdb44358917004a 0x26445eb8a43136a 0x18046ee8a4b12ee) (w 0x10fc3c488b7149e 0x96e44087d70cba 0x14c2618db91b9d 0x2fbc0ad81611c32)))) (q (q (q (w 0x293c3008ddd1486 0x197421f8789116e 0x87411082b88677 0x11dc0ae80531242) (w 0x259c4ac81890272 0x130c27a83cd0906 0x8860fb8ddd0982 0x11e62d0859f0c0d)) (q (w 0x121c47887c5103a 0x17ac19d822109fa 0x3844421883d0bce 0x22043eb825b0b0e) (w 0xdb44358917004a 0x26445eb8a43136a 0x292c4bb8a4f0c02 0x197421f8789116e))) (q (q (w 0x13140fa8e188443 0x172440d425b887e 0x96c110833b8b86 0xdb445b8a4b12ee) (w 0x88621f865d0f12 0x168648389051745 0x314c5ac47d79316 0x25664848d6a9067)) (q (w 0x25645e982211065 0x1f5c3c488b7148a 0x1c6a110c43f0cba 0x1e2441988b703f6) (w 0x88402c87d712b2 0x46e1843f0cba 0xf841d184628443 0x11041f2471b87d2))))) (q (q (q (q (w 0x1040af496b8746 0xa1c401497b8086 0x17542c285891242 0x252404d89eb1462) (w 0x170c19f8041079a 0x205c6e882bf0572 0x1c6c3e28237103a 0x25a2c2c88111e2)) (q (w 0xc8c2df8035015a 0x72c478871b0b0a 0x26444bb8cdf0976 0xdb412d8a4f1496) (w 0x25643c48833116e 0x197445680250fae 0x140a12dc881087e 0x2e7a2c2c2bf02aa))) (q (q (w 0x96a4e7caf104ee 0x38407980e701ee 0x66e180010442 0x2f841e687fd1b8d) (w 0x46c51c42219242 0x7c15e425b8212 0x314454f4a298572 0x295e7088e0e94a3)) (q (w 0x2cea000c00114a1 0x314e5a28c51920e 0x36e602c81fb02c1 0x371e1d1844107c5) (w 0x314a6e7c23d0e45 0xe4c6ea40018002 0x2bdc3f18af29bd7 0x345e4468d169c1f)))) (q (q (q (w 0x5a70dc7eb1c35 0x2e1c00a800b0026 0x22e25c3c7eb0fea 0x1ce245cc2bb0252) (w 0x241c5c74e1d8a42 0x1752000c001172a 0x207419f8e1f8c1e 0x39c3054e21902e)) (q (w 0x1c7c2c6892d0bd6 0x10323e3c7cd0f8e 0x11061d1844109b6 0x1f344e644db9146) (w 0xfd26fecdf91bfa 0x37cc15e44cd899a 0x388e14d82bc9be7 0x389615f821b0579))) (q (q (w 0x1632713c08f007d 0x20f446188c51c22 0x14c12782be9c53 0x38b638787389c57) (w 0x24aa717cdf302bd 0x37141fa4e3183f6 0xa1415c4dc587e6 0x14c6b342398472)) (q (w 0x38ce6af88b29acf 0x38d6570890715ad 0x1762680c8a51a01 0x17dc4324e3783ee) (w 0x38ee1b48ac29c73 0x38d271ec87d1989 0x3845fe4e358002 0x373e3828dce97fb)))))) (q (q (q (q (q (w 0x14b271fc9eb0ba9 0xea450b452d9c26 0x42408d8a3a9c27 0x2dbc6224e41956e) (w 0xe646994e4394fa 0x391e11d89209c8b 0x2f4c294824f1a39 0x17ac6c34d1d990a)) (q (w 0x4bc2664d879086 0xe6426544cd8732 0x392638187208997 0xcde19f83370571) (w 0xe861d085eb1089 0x30ca725c7031be1 0x2e5c5b98ba10aaa 0x2dcc2aa8b969c9b))) (q (q (w 0x146429880129c9f 0x34ec2bc88050062 0x1554155875b0b02 0x1c2c2f086691a7e) (w 0x29fc5c68b7b173a 0x22244468da11b96 0x394642687309a77 0x308a654c6511951)) (q (w 0x4241f44c2386da 0x194463d4e53896e 0x5142fc8caa98f7 0x2a9c08d8a169cab) (w 0x2a8c6e989c09caf 0x3cc0fb89a09cb3 0xd541574e5b8872 0x212c42f86229cbb)))) (q (q (q (w 0x397e44185350e6e 0x398644381191345 0x398e1cd839d1241 0x9241b287cf131d) (w 0x4c40968be29ccb 0xeb41d78518825b 0x399e17d82348263 0x17b62f685ef17a1)) (q (w 0x17be1d184450821 0xf02725c7cb1c95 0x39a6078849110da 0x39ae02980ef02c1) (w 0xf02736c9751361 0x93450f4e6f999e 0xa0c5e64a1f90de 0x21c4a283cc979b))) (q (q (w 0x6cc0db81d51ce3 0x20fc66b83c283ab 0x10cc1268a1f1082 0x128c1f14a1f90de) (w 0x158a66bc269074a 0x288c4aa8743102a 0x242c63d89f113ee 0x1c0432d88910a9a)) (q (w 0xdea485c52310de 0x8bc17e437b8712 0xecc0c9848092ab 0x27ce1d889f293e3) (w 0x39ce43882570785 0x335a4aac34d12a9 0x319c6f54cd788b2 0x26b26f5c42f09fe))))) (q (q (q (q (w 0x14fc28c49ad8f52 0x32fe3cf8cbe9ceb 0x39de312872f11e1 0x1d8273cc8630c41) (w 0xe9c73a4e7b8e16 0x247e1f3891f0752 0x39d613282790b2d 0x39f621c836d1ba1)) (q (w 0x258615f896102bd 0x18b6316895b02b5 0x29926d4cda91c6d 0x287a71bc10d0242) (w 0x78c3744a1f81f2 0x2fee1c88bfa9cff 0xf02740c7cf102d 0xf42a14e8398ce))) (q (q (w 0x3a1e29b8d349d0b 0x5f2744c6bb0c41 0x3a2e08b86230062 0x1d0a746c71110c9) (w 0x17c430e4e8f907e 0x3a4e2f3862a9d23 0x3a564a489430109 0x32e2742ce850e61)) (q (w 0x16d42a44e9784d2 0x7b406a81489d33 0x298a74dc6450c7e 0x1c3c6db4c47988e) (w 0x229c15584149d3b 0x10944584e9f875a 0x217c4298dac9d43 0x21ec22d8daa9d47)))) (q (q (q (w 0x1dcc2a6856888b7 0x3a9606781369b57 0x3a9e47d835709d5 0xc02754c7990ec5) (w 0x23c19683250f76 0xf416e430184d6 0xe416e4eab8062 0x19ec45f4ead805a)) (q (w 0x148c50f4eaf8f52 0x3ace6ca83be9d63 0x248457480e50781 0x27da75ac3cd1256) (w 0x1e8c65a49f792ea 0x3ade4bb8816996b 0x3ae607380f71241 0x1c8275dce630799))) (q (q (w 0x15543204ebd8dfe 0xe9c1d48a648c83 0xfdc420874694cb 0x280c4ff89b312ea) (w 0x39b43a349ff9126 0x18bc421883f07ee 0x4cc32a854d13fe 0x121c1f146559126)) (q (w 0x27fe290861c9127 0x2f8a501c1ed0291 0x1b62736c289050a 0x199445f4ebf941a) (w 0x3b0e5e788b49d83 0x22c20c8c1910d55 0x341a762c88b0ef2 0x1e3c6194d079106)))))))) (q (q (q (q (q (q (q (w 0x2cc05a881c9867 0xe061c08d689d8f 0x201640287111b79 0x3b26385887d0e61) (w 0x90c5f0478f8f1e 0x3b3607483c09d97 0x90c12b8ae91242 0x2d0648a8b409d9f)) (q (w 0x3842908c97078d 0x14aa64bc6210c3a 0x3b4639387230b52 0x3b4e0c081df02f9) (w 0x3b56226814102fd 0x22ca76bc0b3137d 0x2f2c61783c11072 0x32ea4e2c9c5138e))) (q (q (w 0x2f3c3914cbb889a 0x3b6e0c382be9db3 0x14840708d930e4d 0xae40c388b49b27) (w 0x22a43338c3c9dbb 0x216c3124edf8286 0xae419882ec9dc3 0x37e41428705129a)) (q (w 0x26ec6428be11326 0x3b40808a451372 0x336465088b5093a 0x304c3bd888f0722) (w 0x3b6445a42ed9322 0x182a198c8391082 0x127638f87c70bd2 0x182c3e3c83f0e41)))) (q (q (q (w 0x221c25b8c06929b 0x38dc29b89329327 0x48a66cc3a714ca 0x31b26fcc0130016) (w 0x3202636c3a908aa 0x38e2640c88504ce 0x8d271bc8d11142 0x1d8a76cc34f06a6)) (q (w 0x1d8e452879b0aaa 0x102a540c1dd1501 0x10b427e440b8826 0xe9467e441386da) (w 0xf9425384ea99fb 0x7ac1a4887b01aa 0xe8c153840d0822 0x15d62ba85569dc7))) (q (q (w 0xb7c2ba890f14a9 0x4f416889031dc6 0x1e6445f8c95028a 0xa9c1d184110096) (w 0x97c42c8e1685a3 0x155c65d876104de 0x22fc621845b02d6 0xe8c208804b0f32)) (q (w 0x1a45e3416b854e 0x29540558e1706f6 0x23ec1ab88590e26 0x5ac31b8ea90ec2) (w 0x103402581eb05a2 0xa9c64a83a30822 0x2aa0b5c799117e 0x385c0f5835700d2))))) (q (q (q (q (w 0x21843898411081a 0x3254754876110b2 0xb4602482a70f32 0x2e3c5878def1bd5) (w 0xcac2438a9516a2 0x2094407838b0f7e 0x1a401582d909ae 0x207c47d8357005e)) (q (w 0x12fc3ae851b1b76 0x102c43083ad0756 0x12416886370822 0x19940b582a7192a) (w 0x1e6445f866b0ce6 0x98428d87608057 0x104222dc70b04e6 0x3aa43ae863710c2))) (q (q (w 0x203a335c2a70f32 0x2184388840d11f6 0x9ac04f838a903f 0xeac285851b1d4e) (w 0x10442058a55875a 0xa9c40f87610c6e 0xb7416f8d0d104a 0x22fc33582a70056)) (q (w 0xebc169402b8f32 0xae153802b05a7 0x36c40f87bd101d 0x10341ab88fb0822) (w 0x36e153890f075e 0xb7c14083491b11 0x1d742ba870b05ba 0x10340f580db1d52)))) (q (q (q (w 0x3400883af0822 0x22fc1538c95000e 0x36e015816b0f32 0x155c43086851885) (w 0x1e64754875d18e6 0x209416f416b854e 0x1e643a8881f05a2 0x209452a4281854e)) (q (w 0x1a1416e82df1886 0x1d8402785570aea 0x5ac15383570502 0xe2a140c799117e) (w 0x9ac412809f1226 0xb7416f8d0d0296 0x146c2ab85750d0a 0x21841d6804b0ec2))) (q (q (w 0x5ac140840d0816 0x1e6445f802b01b6 0xb72015c875054e 0x3ac206dc2d90182) (w 0x146a0b5c65b0f0a 0xb40bf4281875a 0x1fc0bf402d82f6 0xeb4155841085a3)) (q (w 0x18de3308c408aeb 0x3d607a805502c1 0x19ae089867d0c3d 0x1d463ae85730ec9) (w 0xb820f2c1e50295 0x129c1f147bd80ee 0x1c043b48744903f 0x22fe1d489de904b)))))) (q (q (q (q (q (w 0x2c62489c8791d5d 0x1da4391447588ea 0xd3c17e47698e02 0x2d642118b3294ab) (w 0x18740868518978f 0x12bc4b54c418c42 0x25ae4818bb4895f 0x28f2621c0b500c9)) (q (w 0x129c2404c7384de 0x2ae264ac8cd074a 0x310a4f1c9e30212 0x1da45cf4c438042) (w 0xf92686c23704e2 0x16643694d89894a 0x31ce08d8c729b77 0x277a641c3a71905))) (q (q (w 0x20346f5c25f04de 0x79606c81e49d4f 0x1892754c2a70821 0x329c08e8eaf90be) (w 0x36061d68d809d63 0x3b8e16c802f05bd 0x3b9615184e70819 0x3b9e16c80db0715)) (q (w 0x3ba6025804d0821 0x188c31085b50a89 0x1b3435e800a9dd7 0x329c29f8eb10e1a) (w 0x97c137851c9d63 0x3bb443183e69ddb 0x21bc2884eef8bea 0x3bc62fe88648a23)))) (q (q (q (w 0x278a6ddc5931b75 0x10324f1cab90236 0xb3a779c41103d6 0x722167c76d0e02) (w 0x3b0277ac4a90326 0x5143244ec190f2 0x226c7604ef78bf2 0x3be64818bc69d83)) (q (w 0x21c412987cf0ed1 0x3bee431863e8ed3 0x188401d80d50a3d 0x13742064efd8c3a) (w 0xb7277fc3ab0546 0x155a03ec0db00fa 0x90c24e4557809e 0x39ee3c98e7a893b))) (q (q (w 0x1c3435d86cb0015 0x3c0629f87391a0a 0x34e2781c11d13f5 0x1cc269cc5350f4a) (w 0x1e9403847318f4a 0x3c1645481e480e3 0x39ea6d8c26b1b61 0x18ba783c2a7114e)) (q (w 0x15345598a231d1e 0x29542424e8f8ee6 0x440038599155a 0xf1a0cec19d0766) (w 0x17321dec3bd1062 0x67a1e3c1ef0d4a 0x120406585c10376 0xbc18c8313063a))))) (q (q (q (q (w 0x2260448007007a 0x277a0ddc4391845 0xc4e5c680150026 0x257a18cc8971ae1) (w 0xbd424245cd8226 0x536769814c912f 0x4544afc26f07cd 0xb841a382b494ab)) (q (w 0x1d1c4fb860a868f 0x179c2a6864d0a46 0xefa4fbc70110de 0x82c4f044938926) (w 0x1ab430242138426 0x1640298eba93c3 0x308e1b682b8955b 0x12c45ac4ebb8eea))) (q (q (w 0x121c24a8e0c9e13 0x2e3400583129c1b 0x23c0c989de8627 0x3c2e25481cb038a) (w 0x156a2acc04f0ab1 0x13c2e5455b809e 0x1f6e2dc87da8b97 0x4ea532c3a514c9)) (q (w 0x2e244ca413b820e 0x2e2643d8de8932b 0x338a6d2c7111b49 0x386c7074ce3919e) (w 0x20ce4ac88329bd3 0x96a5c3c7e1170d 0x21f46fa425b8222 0x335e43d8cd69beb)))) (q (q (q (w 0x20123c7c7e30f1d 0x22a477b48058f2a 0xb4e45482d29c1f 0x372a054c09f0151) (w 0x2e1c5764acd959a 0x2d9e2fc8b6695db 0x2a9268bc64f1a2d 0xea472947e58fca)) (q (w 0x386e1d88e66954b 0x26b265fc87d197d 0x1c2c3be49ad90f6 0x36b64548dac8efb) (w 0x3b92015c44f0055 0x21fc31b444f9146 0x14463b685108c6f 0x36c269cc8831a71))) (q (q (w 0x235c0ce4db186fe 0x34e1ce80d2833b 0x36e2702c8731c09 0x21f46824db98872) (w 0x394e1c98e689a0b 0x2fea460c41b1181 0x1fb41c04bfb90e2 0x399e4478ea08703)) (q (w 0x116a734c8831d61 0x19c4694445b8f26 0x1c60388d4c9a53 0x2f5249ccee91271) (w 0xec45f94bd590d6 0x30662268c1897e7 0x3862000c2b70001 0x2e2c7214d4d8876))))))) (q (q (q (q (q (q (w 0x380e0218e029c33 0x247a485c7731215 0x145c2f6491f9106 0xc0600483008bdb) (w 0x3a72320c89f0c81 0x21b44e24e438012 0x31064438c40938b 0x3bf266cc3a519b1)) (q (w 0x20c41984e9d90be 0x20c643e8f008663 0x38a234ec8c50d39 0x21f473b4e299056) (w 0x4b6021812c9cef 0x311a736c0451cd9 0x21bc4a6441d883a 0x2ab60208aac929b))) (q (q (w 0xd7a623c86f1bf9 0x20f46c3435f8efe 0x37f63bf8e149b0f 0x37126d4c1a51b51) (w 0x17241104427884e 0x1b5e2e386d68443 0x37fa6e2c33b1c41 0x1c5470d4dff922e)) (q (w 0xae453802a9c2b 0x67231bc5f10c6d 0x39c069419d801a 0x38162178e0481a7) (w 0x230270dc4371ca5 0x106c5fd48c190e2 0x34a64548d2897f7 0x30625eac88d17a9)))) (q (q (q (w 0x145c7014c19801e 0x388643e8e429c07 0x361a721c84b1d39 0xc0c6d44d878bd2) (w 0x37160228dc49b53 0x117622e807302ed 0x2db2728c85f1ca1 0x1c0a44b6d832e)) (q (w 0x304474d81ed1dd6 0x9745fb41498be2 0x36420f6c3b10e26 0x191c0fe4bf79b66) (w 0x1c047618df08c8f 0x8ec5f04d9190d2 0x4446c44e538496 0x8d41a784ea9b13))) (q (q (w 0x26aa74ecef3081a 0x65c24049ab8f76 0xbbc1924ea191ae 0x29b646a8a6c9d63) (w 0x384a518c09b1461 0x23c1964e13874e 0x3b960cb81c69d87 0x3bde29186591299)) (q (w 0xc9277ec2fb14d9 0xe9c72b4f01869e 0x29e2786c3e107c6 0x260414d44d589aa) (w 0x35140c38dd094f3 0x39c6ef41878f12 0x347607b8d1c81cf 0x18226aac3a51aa9))))) (q (q (q (q (w 0x12741e14dd181f2 0x33c224ec0f91ce6 0x12a40cb88d7163e 0x1fc446588f099e3) (w 0x3ec5744ddf897a 0x72405e80969ce7 0xe742134f0f838a 0xafc142805917c2)) (q (w 0x31a2142ce2b0572 0x2dca634c0f103ee 0xdd42764f119a0e 0x1fcc00a4f138692) (w 0x264e13189928fe7 0x9fe19487ed04fd 0x3c563fa87e10029 0x12a446686cf11e2))) (q (q (w 0x3c5e007800919e2 0x29b476c81e70155 0x356404980150e2a 0x12a41d8825d182e) (w 0xbc4007800919e2 0xd5c19187c29ab3 0x79c52984ed1db2 0x33cc38a8a6d11aa)) (q (w 0x24c045801509a2 0x2467884a90762 0xf1238ac2f1001e 0x1f7c3f94a6d8722) (w 0x2b5c1b68ba28fe7 0xddc6ac827e9e33 0x1c54007800919e2 0x12a423f848503ce)))) (q (q (q (w 0xcaa13fc3b105e2 0x3c5a3f9c2650fe6 0x332c5634d5990fe 0x327a78bcadf158a) (w 0xdfc6734f1b979e 0x30b260bc00f182e 0x7b2616ce670722 0x1c545f941ed8542)) (q (w 0x2467884a90126 0x10d45804715801e 0x3c541944bf38876 0xbc438a837519cf) (w 0x12a4007800919e2 0x17046c981ca9e3b 0x3c745ac4d938da2 0x1c5478a832a9e3f))) (q (q (w 0x3c0048cf105e2 0x9745704f218952 0x34ac71f4f239e42 0x73c7364d2b8a46) (w 0x2ec271fc10101da 0x290469488b11e36 0x151c411864f173a 0x213407081270a42)) (q (w 0x1b4447881cb0b82 0x49e65980090022 0x148c49089ed0ba9 0x21041cb87270a52) (w 0x3c960e580e10786 0x1f3479286c91235 0x32144bb88171036 0x293c5228a4b1826)))))) (q (q (q (q (q (w 0x10ec3c48813115a 0x2dea792ca7d16de 0x2e7432586591b9a 0x10ec3c48c5b116e) (w 0x3b46908ea49e4f 0x3c947934d218202 0x543e187f91022 0x30406481270a92)) (q (w 0x79c1c68f13015a 0x11fc2428c910692 0xec410c88cd1632 0x8b411b8f1d1026) (w 0x98c659832104ba 0x1c543f983591e42 0x3c0048cf105e2 0x10ec3c48d590952))) (q (q (w 0x35645ca8f1f1e46 0xbc438a87f3175a 0x12a4007800919e2 0x33c4178871519ce) (w 0x49e254800f0012 0x364c00a88fb0f85 0x23f2190c77b10d2 0x2c3c58686c90cda)) (q (w 0x2a140e981cf1a2e 0x26ec14482850906 0x2c2c24f8afd1372 0x304c0d283211606) (w 0x2f5c27e85031366 0xafc02082b9097e 0x74e3bd833b1322 0x2bf46718d930029)))) (q (q (q (w 0x21a4445888f165a 0x26744bb81d2850b 0xa144588a4d1496 0x74e609877b10d2) (w 0x19741e183b7150d 0x2c9457e88390c96 0x291473388b1116e 0x264427e81d3190a)) (q (w 0x21a425f8bd71826 0x1b2447e41d38ef6 0x399c45b864b1652 0x1dec43481d3149e) (w 0xa16325818083a7 0x3e45278a8b05da 0x223c66588b101c2 0x299c5a38b1d1602))) (q (q (w 0x6945f981d3169e 0x298a0e9c77b10d2 0x2fbc176c1770252 0x38407c8a431506) (w 0x3c5c218888f1cce 0x2b145698acb158e 0x304064846103a6 0x8b413183591922)) (q (w 0x3c541958329046e 0xc0c23388690ef6 0x22b46ac800919e2 0x305c25f8a8f09aa) (w 0x33cc056871509ca 0xbc425488d308fe 0x74e00781270762 0x297c2818e3f1995))))) (q (q (q (q (w 0x2fbc5eb8b1114c6 0x290c527823704c6 0x21ac4478e670656 0x3c543c4836d0876) (w 0x2d945a98b911656 0x2b40e98ad91706 0x12fc2728cf3182e 0x234c26a8a8f08fe)) (q (w 0x1c543f983b1024e 0x3c0048cf105e2 0xcaa093cd590952 0x23345c3827f04c6) (w 0xbc438a87f31752 0x12a4007800919e2 0x2fbc1768a9a83a7 0x332c52180e101f2))) (q (q (w 0x2cbc230888f1cce 0x2fcc5aa8b15115a 0x2a3c5da42ed95ba 0xe346d380c105da) (w 0x32441a48add1726 0x233423f827f097e 0x2467887f30762 0x98c11b88691ab2)) (q (w 0xca41ba832b04ba 0xbc400787150952 0x33c478a812703a6 0x34c2093c00f0012) (w 0x2cc45d78d2d1312 0x2e92176ca8f19c6 0x11446a3432190ea 0x19bc6e643b7913a)))) (q (q (q (w 0x2a7c0b58b7a88c3 0x2e7c58c8ae1172a 0x21942fe83b708c2 0x13b448d8811113a) (w 0x543e1832111f6 0x4436486d10a92 0x35640048cf10fe6 0x79c131822d0452)) (q (w 0xe3406480c1090a 0x9741d8847f0692 0xca41ba88cd0656 0x12a4178800f0e2a) (w 0x1d742b78764893f 0x32c42a3828d175e 0x2cc400a83910b82 0x2454788fb05da))) (q (q (w 0x1dfc5db8bab097e 0x2eac58b8adf085a 0x72c423887501c2 0x8a411b849f11e2) (w 0x98c6598359045a 0x35640048cf10fe6 0xd241c680c91922 0xcac12e83b108fe)) (q (w 0x1c541948375119a 0xbb625482f1001e 0x118454d816b16f1 0x219440885fd076e) (w 0x152400a889d0f86 0x23c448186d109da 0x2e4c58a8add10ea 0x1fcc0088bb303a6))))))))) (q (q (q (q (q (q (q (q (w 0x49c6ac800919e2 0x79c131822d0452 0xe3406480c1090a 0xec4466847f0692) (w 0x3c1ba832b04ba 0xbc438a84a90652 0x2a2c0b58b4a83a7 0x20442fe83b708c2)) (q (w 0x5444e87c310ca 0x240c36884ed0a92 0x2d4c5a7887511e2 0xbb45ab8b011596) (w 0xe3406080c903a6 0x11fc242834903ce 0x1fcc1d88011119a 0x49c6ac800919e2))) (q (q (w 0x974131822d0452 0x12a419483750656 0x49e178800f0e2a 0x74e420883507e5) (w 0x246788f15024d 0x233413f4127801e 0x49c78a832b04c6 0x3c0048cf10952)) (q (w 0x56a093c71505e2 0x594206427f92ba 0xbb645382ab1d3e 0xd261fc883907e1) (w 0xca21bacc6717b1 0x56a1c6c3770fda 0x116464143b783ae 0x10641df43f190f6)))) (q (q (q (w 0x9743fb43f98722 0x1afc00a425d84c2 0x106c1c344618da2 0x127e21e84fc870f) (w 0x10f40fb865719ed 0x1dac50e8d2289ab 0x212c11a44e590d2 0x106e20d8d308a8f)) (q (w 0x22d22b7cc2f1165 0x1c5632c85231b3e 0x12be08f8887095d 0x12123f9c26b1d85) (w 0x9dc4d1431b8636 0x24fc4954811910a 0x129c1f248fd80c6 0x26264548c6292bb))) (q (q (w 0x26761d1844507c9 0x10424d9c2450779 0x221c04849b9827a 0x26ee1388cbe8123) (w 0x89a157c22f055d 0x4541f042278e0a 0x299e1d28090943b 0x9ec543c5f50a39)) (q (w 0x24fc0314ad384ce 0x1f1425e88f09603 0x2e044838b8c9607 0x2cb60b983e29617) (w 0x2d1e44081111339 0x1b5a0d5c1ab0359 0x39cc1de41ad9d72 0x1034782840a9697))))) (q (q (q (q (w 0x2d564438c06969f 0x72249bc885126d 0x2e0608d8b65811e 0x18aa5c1c21b17c5) (w 0x1dec733462b8a9a 0xc4be8258971b 0x96621583c48007 0x1412215c21d08dd)) (q (w 0x12545dc446f86de 0x22a41d589f892fb 0x109426084fc93f3 0x2d1e25d8b469757) (w 0x2ece1b4848b1755 0xfa5dcc4ab11e1 0x117c33f4bf380da 0x22ba33fc7991132))) (q (q (w 0x148c4b148998cb2 0x305e1d58410980f 0x318e41a88291da1 0x1412659c5350c3d) (w 0x288641c88291442 0x32fe59286cf154d 0x339e310803b0261 0x3c424b8e830375)) (q (w 0x33c621988391052 0x20e44148493057d 0x1e542f085788927 0x34c629c85189a47) (w 0x37c24c6c1f71319 0x3b226acc7cf0efe 0x1dfc3914d938a72 0x20d44148d589b3f)))) (q (q (q (w 0x1ebc45c815c9ab3 0xf0c4d489a71ab6 0x10cc41c88891052 0x22e66078dd48867) (w 0x2c12607c5f716d9 0x148464c4dcd8cc6 0x20a430e862101c2 0x1c8264cc8351072)) (q (w 0x32416f4e3f92fe 0x1c403e40c38186 0x188203ec70b08b6 0x1f2739c61d0076) (w 0x116c1f5407d8f26 0x1ca4290861e87d7 0x2c2cd8e168e53 0x3a0e58586a10026))) (q (q (w 0x1ac29985db0b05 0x3b0e68c86429d4b 0x70c0e586a30345 0x3b463f083128d47) (w 0x2aa100cb0b0401 0x2c2c26840ab9616 0x294e5858a5289a3 0x302a669cb0b19a5)) (q (w 0x2c2c6884c0b9616 0x24e658589389a23 0x324a1bbcb0b06ed 0x2c2c6794c939616) (w 0x31765858c5c99e7 0x135a648cb0b1921 0x2c2c00a44d79616 0x30665858c18802b)))))) (q (q (q (q (q (w 0x4a5decb0b1779 0x2c2c00540139616 0xdee585837a8017 0x37e2734cb0b1cd1) (w 0x2c2c4184df99616 0x2a065858a809063 0x3c52093cb0b024d 0x2c2c1bc4f059616)) (q (w 0xe36585838c86f3 0x3732230cb0b08c1 0x347c5ca4b0b8be2 0x347e012808111b6) (w 0x28ea501ca030c7d 0x15546d24f138766 0x217c30b87389e2b 0x17c40a486448c2f))) (q (q (w 0x20e4414898c8293 0x196e32d8c06931b 0x2f6a603c8070eb9 0x1b245604bdb8dc6) (w 0x196c5cf4f17974e 0x20e45c788b9171e 0x5ac5ca48b9906e 0x102a78ecae1175a)) (q (w 0x2dea78fc04b009a 0x13c3224f1d9e3a 0x4c471c4f218096 0x1c2c3f285390626) (w 0x201453f887d0f1e 0x9343c182408fcb 0x3262120c8391052 0x2c145d6824d0f06)))) (q (q (q (w 0x17c4334887f0d82 0x35745db888d173a 0x38e678b8e0c900b 0x1e2467882411afe) (w 0x2edc32e80f91072 0x287a678c0251aba 0x1f942908bad0f06 0x946788bb51a46)) (q (w 0x36842aa8dcb1112 0x19744468b9d0cd2 0x2ed250fcd5d176e 0x2e52691cbad1a76) (w 0x20165ac8805143e 0x2194219870b0801 0x39cc07080810262 0x21fc36086371d22))) (q (q (w 0x36846e58a7f1112 0x22345ce86610be2 0x53c5b58d5d176e 0x17c6ae8bb70f1a) (w 0x10ce5d3880516f6 0x10cc5ca8cf10fad 0xed42328b5915c2 0x2e92219c14f1aba)) (q (w 0x1e2449248059aba 0x20144468b96943f 0x1b3c6d28df899e3 0x37343c886230d96) (w 0x198c2f8887f0a6a 0x24146d34d3b8aaa 0x1d9420288649b9b 0x1b2c50988090e22))))) (q (q (q (q (w 0x2d4c58e824d1932 0x101643f88c71112 0x251c6348363010d 0x6dc39189d30b5e) (w 0x14c4b68bdd18c6 0x5644d489a700b2 0x2adc07884970786 0x326435686cf1bde)) (q (w 0x37342028b9f049a 0x304409486e31a76 0x222441485551956 0x53c1da88351072) (w 0x17c42ae887f0bfe 0x223c2198cf10cc6 0x20144458ba1100a 0x1e245bc415995ae))) (q (q (w 0x3c0c55b41b78f1a 0x28ec244853f131a 0xeac1d683af1676 0x2e5c02f85f110ca) (w 0x1c2c5a88b731652 0x21fc4638d5d1112 0x20145b1888f111a 0x61c5d14405829e)) (q (w 0x2dcc12689051e32 0x20142028b9f16a2 0x382a0acc1590866 0x222c5d04405897a) (w 0x56656b8159100a 0x16be46983ab10c9 0x287a4a3c7951791 0x369c6b0496d86da)))) (q (q (q (w 0x3594741498d8252 0x49c1d584e10da2 0x2adc5788b3b1c16 0x121c24b84950912) (w 0x2e8a4e9c87d118e 0x258c290878f1a9e 0x274c6ea89a917f2 0x2e8441b88391112)) (q (w 0x3e44478b291116 0x9045cf4a138cba 0x197407c8ad71426 0x39345d14a13971e) (w 0x284c5a84a1f8f12 0x5662198159100a 0x5660ac89070865 0x15ea091c0d50245))) (q (q (w 0xeac672443380a2 0x2c7618e8a8e9427 0x5625a9ce7313bd 0x14625e4cba71212) (w 0x166c608c013002a 0x31a629f853b18c7 0x33963c6878316e9 0x28ea5a6c2ad1699)) (q (w 0x34ee009800b002a 0x19844328ce71d21 0x364a673c6c10be2 0x39546f38acd0fba) (w 0x1f943c88d3f0aaa 0x2e746e588890cd2 0x1e846d0870b111a 0x4c00a8a008fcb))))))) (q (q (q (q (q (q (w 0x198464c4d4f8016 0x3266360887f0be2 0x5660ac89191791 0xc4a140c3af0501) (w 0x23c248cc6cb0d76 0x12b42404bc98d7e 0x77c05e82169b27 0x28826e6c1c50392)) (q (w 0x2db26f3c25306d2 0xa8c0554df98dc6 0x38fe2908e3e9c9b 0x3c0e15382811cf5) (w 0x2dd63c3877b16e9 0x3c8e27083ab0829 0x1fd43f08df91645 0x2b8c463887f11e2))) (q (q (w 0x17fc58d8aa7197e 0x65c69d4cbf8be2 0x23c46c98d650fea 0x21fc36784e10756) (w 0x337c5788b3b118e 0x125c24a8489197e 0x20144478ba7090e 0x1e045bc4cbf99e2)) (q (w 0x34ea5bacb751752 0x1c4c7218df98d96 0x18fc3b08da50dc6 0x15543cd8f211956) (w 0x2192721c5f10cc6 0x39ec7348f218502 0x39a615387930e16 0x94c3908b0315e1)))) (q (q (q (w 0x27ec2908e69173e 0x321455b83bf0d9e 0x291407080f11826 0x1e1c6a28d7f149e) (w 0x21fc7218b6316e6 0x2ca45d182a7118e 0x20d441c88891052 0x2e9c0ac8d5d029e)) (q (w 0x32fc5d085f1111e 0x2c0e402888b19e2 0x2c0c65fc905174d 0x329c78188649607) (w 0x2d42721c7930e16 0x15b43124b039606 0x233c5a4456d8c42 0x3c964848ba69cd3))) (q (q (w 0x3b8c1404b039606 0x3b8e43082a70ec2 0x254a793c7dd0e71 0x2aaa794c37f0fea) (w 0x2c8a555cb350922 0x2a59ac6bf0da2 0x65c529826b1e52 0x12046b18d7d1476)) (q (w 0x13841d589f103da 0x122455b8af11676 0x121c4638497092a 0x2dca794cb2916a2) (w 0x1dec3c38b9f1a7e 0x22e2795cba31afe 0x1d8c3ae8b730e16 0x3ca47958797100e))))) (q (q (q (q (w 0x2e3c15380f90cba 0x22245d08b971652 0x2c0c5d381591072 0x2014447888d1116) (w 0x177418948b99e4a 0x277c1358a711aa6 0x22c0e381970326 0x7b4529820d06fe)) (q (w 0x3c5c57d8b45119a 0x125c24a84891582 0x2c0e2438a7f16b2 0x3cae24b84891551) (w 0x241c5814aab9556 0x2eda0acc8b902b2 0x241c45c4b039b96 0x564797cb031e5b))) (q (q (w 0x36845db41599aba 0x564796cf2d1e63 0x1f945bd41599aba 0x35fc3bd8787175a) (w 0x1974799c8390fae 0x3cca79acb9501f2 0x1c4c28c8e5516d6 0x3846738e911ce6)) (q (w 0x1b0443f86610be2 0x22e40a788890c6e 0x2edc4468b9d14fe 0x56445c8f351aba) (w 0x2e520accd5d176e 0x56401280810c6e 0x35745db888d173a 0x1c443b241599172)))) (q (q (q (w 0x1c443a846379012 0x241c0ac47519012 0x201c3af41599172 0x56479748098f2e) (w 0x25646ae8f2d1aba 0x2d5c4868ba482b3 0x56421b8bb7085e 0x22e654a81599aba)) (q (w 0x294a486cbe914a5 0x1e146f24b57919a 0x23244658c688f0b 0x21f43608ce71d22) (w 0x20d4414878499cf 0x1e643d485588f0b 0x324401c82d68f33 0x1ea6036802d02fa))) (q (q (w 0x5da6f2c79300e1 0x10447718ead1922 0x1b422682a70816 0x3b8e37489009d5b) (w 0x35ca796c0750155 0x1e145bc4f2f9206 0x2f7a5bccb931752 0x2ea641a88391052)) (q (w 0x391a5efc24d0a46 0xf041df802701da 0x3342723c8391052 0x31746494cd1853e) (w 0xaac3b04c939dd2 0x234c254890c9dd3 0x3cbe7978dda921b 0x2c40e8835f11f9)))))) (q (q (q (q (q (w 0x1ebc0ac8a210826 0x26944e389a712ee 0x2ea44148839077e 0x1dfc1b6842d0926) (w 0x23f66d987848927 0x269657887e11a75 0x2aa510c2f519c5 0xd8427e4db3840e)) (q (w 0x4c51c4f33898e 0x3cde3338cec9e6b 0x15fc150813f1a61 0x155403c8d3f0c82) (w 0x330a320c7930ce2 0x389a661c87d04da 0x9343c24d31821e 0x83c10180aa8f0b))) (q (q (w 0x14fc13c8a768407 0x3ce646989f09c4f 0x3cee46886e31201 0x36f403a83550155) (w 0xd5638587911a7e 0x15fa6dec039144d 0x3cf63c885550a62 0x32f2351c08b0d45)) (q (w 0x125c71c4cbd8282 0x2b0478b84049c73 0x35fc60180ff15f6 0x343c5278c131c72) (w 0x347c5ca8b7b0cb2 0x20a448d8ce70fca 0x372c45688391112 0x10c44468b9d14fe)))) (q (q (q (w 0x370c3c48b591026 0x14fc69a47e58e32 0x34d638587e499cf 0x26440bc8051133d) (w 0x22dc1208a4f01c2 0x22345ce8dcb0286 0x370c3c48159153e 0x5e40708cb08483)) (q (w 0x147420a806f0506 0x2dec5208e5510c6 0x2e9c64c8b950cb2 0x34d45d6824d0482) (w 0x2224414836d0f12 0x2d642188a7f1072 0x22345ce81431d3e 0x370c6e58159153e))) (q (q (w 0x1134153840a933f 0x34d6336891a9963 0x22b46588ae1133e 0x22345ce8dcb0286) (w 0x370c4098159153e 0x39ec1408410933f 0x1134153802d1c73 0x222438587e515c2)) (q (w 0x22345ce8dcb0286 0x1f966e18159153e 0x5e42bd803b0a91 0x203c03a85e30b26) (w 0xb2407c3570156 0x203c3b28acd07f6 0x39544a7885f03de 0x19645bd8a410aaa))))) (q (q (q (q (w 0x9341208c99172a 0x50c53f888906da 0x2a7c4468b9d1b96 0x1dec409843102b2) (w 0x9066e18bad174e 0xb4c20883ad13bd 0x1134153802d07f7 0x22243f2824115c2)) (q (w 0x22345ce8dcb0286 0x370c5ac8159153e 0x22b44098d35133e 0x22345ce8159153e) (w 0x3ab471c42419b86 0x262a3f2c44d054e 0x49c78542418482 0x3c5c4cfcafb101f))) (q (q (w 0x3ab41fd4c999582 0x29fc22682a70f2e 0x19b45d343fb8286 0xa0456684109a6b) (w 0x50c4448edf020e 0x38e64468b9d1b96 0x38e2120cd6b0481 0x38e26b5c16f022e)) (q (w 0x1bbc3108e7302de 0x22242f888830c86 0x22345ce8dcb0286 0x3fc32c8d7e9c73) (w 0x2dec3c68e39172a 0x22345ce88391a7e 0x302c1568213086a 0x82c5608dcb14fe)))) (q (q (q (w 0x56454f8241174e 0x35ac30f4e399b86 0x22242f886430dde 0x22345ce8dcb0286) (w 0x1d941ab84149ad7 0x29042aa885f10c6 0x35ac5ca852316f6 0x1e0c1268ba90a42)) (q (w 0x84c1568e39175a 0x29fc4448ba71816 0x22345ce8dcb0286 0x10d41208159153e) (w 0xab464642139b86 0x84a1abc44b0406 0x2a7c4468b9d1a6a 0x2bea109cdc302b2))) (q (q (w 0x1b46f382d704d6 0xfac4ef8489175a 0x32445da83ad168a 0xfec1698411182e) (w 0x2b8422682a71962 0xd5c5ac82130862 0x2e740a1824103e2 0x22246e58a9f14fe)) (q (w 0x84e6e1888d02b2 0x22e2120c7df14ed 0x339a1abc213120e 0x23cc43243fb9106) (w 0x50c76f86430502 0x17c41fd88830e16 0x370c44788891652 0x33c45c783570426)))))))) (q (q (q (q (q (q (q (w 0x84c44489d28897 0x19c103817891e7 0x29065298067821e 0x3cf20dbc905036d) (w 0x1343738d3b06aa 0x34fc4a78da50bee 0x50c2aa8d290f22 0xaf419e8a7886ab)) (q (w 0x1442098e471c4a 0x5e45eb8c131322 0x35fc0f88a4f01c2 0xdb43c4896d116e) (w 0x10d4447888b1072 0xd5451785a11b86 0x84c6e18b6114e6 0x33c41ab88f30286))) (q (q (w 0x288459a43558896 0x2b8c58d87f11c16 0x125c24a8489154e 0x2ca2225c487118e) (w 0x2d446e1888f06aa 0x2e3c6768ab686ab 0x1b9e6788357092e 0x34ec08b87111e41)) (q (w 0x148437186cb0c46 0x21fc5d48643192e 0x2e3c12685f11dbe 0x20a40a18d83173e) (w 0x10d415b88351112 0x2ca410988c71b86 0xd5c6e1888f0dce 0x2af2373ccf106aa)))) (q (q (q (w 0x241414189911846 0x29a47918a4f0f06 0xadc79586ed1572 0x28ea479c497086a) (w 0x49c6be8f391482 0x2bc459d84e10756 0x121c24a848911e6 0x84c4638dc31112)) (q (w 0x124c5d14a418286 0x2dcc7278ea3128e 0x9345d485230a52 0x360c5bf8a73173e) (w 0xadc109888d1482 0x2aa249cdc3086a 0x11fc24082ef031e 0x223c2498b28928f))) (q (q (w 0x33c41aa83571b86 0x353a1aacb510dce 0x241c10943578fea 0x24021aac3550927) (w 0x52373c80b09ce 0x2f7a468c8cf11a2 0x29066e1878d086a 0x29a6109890719e1)) (q (w 0x223c10989d30895 0x2cea225c8891b86 0xdb415c82831e46 0x264424482131112) (w 0x339432588b7149e 0x370c21a83550ce2 0x274e45c8a690286 0x84c4e9890516f1))))) (q (q (q (q (w 0x22dc5228c850cce 0x19c42258ce50c96 0x10d453483551172 0x5cc48649d39b86) (w 0xeac50986ad1afa 0x2e4459e860909c2 0x274c1268d490776 0x2224414814311e6)) (q (w 0x199c2448213106e 0x192c45b8a4517a6 0x22e4338844b19ca 0x370c21a8a6906aa) (w 0x2c943c28b2091e7 0x291464288f31656 0x192c21a888f116e 0x370c2258ce50cce))) (q (q (w 0x29a41aa88b90ce2 0x7f42908d148897 0x27544b987390aa6 0x2bc45b98e470fe2) (w 0x2e3c07f8b6114e6 0x5644b6841303a2 0x35fc43e888d1116 0x300c526897917ae)) (q (w 0x293c60983bf046e 0x10d44148839116e 0x101455e47859b86 0x2bdc30280ff0d5a) (w 0x1ce43be85211726 0x300c11b87851bd2 0x29146098bd3077e 0x6dc6bf88b7149e)))) (q (q (q (w 0x20a445c86670ce2 0x370c21a88371072 0x112c53483550c96 0x1c2c38c8213118e) (w 0x29045b941b790fa 0x2e7c3338671171e 0xd540db8159152a 0x241c5a8844b14d2)) (q (w 0x5479a41598426 0xec39b41b78016 0x564484821286ab 0x5646588ad682b3) (w 0x112e45c8cf10286 0x3c0a0acc15915ad 0x213c43082a71bca 0x3b7c745851a8f0b))) (q (q (w 0x2dd241bc1430cce 0x2bc241cc767180e 0x31745d48db104a6 0x28ec5cf80050a46) (w 0x223c7948b8f16e6 0x10c415382131b86 0x20e45a8844d1b86 0xeb46948785106e)) (q (w 0x1044430884f10c6 0x56422682a705a6 0x222467881430896 0x242445c82131b86) (w 0x370c4478b290426 0x159c68a806082b3 0x566249815880c3 0x3684109c9071741)))))) (q (q (q (q (q (w 0x5666e1888b02b2 0x48470b444b9632 0x47c6754493821a 0xbc01e857c906f) (w 0x22e63898ee89073 0xf8a479c8c91d19 0x242664183e51b7a 0xe8c389825f1d39)) (q (w 0x37a486c443054e 0xebc2fc81451d86 0xf9c1378eea92e7 0x9bc51349d3910e) (w 0x9d44ef4a4184be 0xafc1b18afb04c6 0x34647074a69846e 0x29e62fc814501be))) (q (q (w 0x24e2571c4970779 0x1fa58dc175040e 0x27c0f08177005e 0x2576440895c964b) (w 0x246a2bac8a70ae9 0x22da595c8f10fd6 0x4c28f4b3597ce 0x21942cd800b002a)) (q (w 0x1aec365861111e6 0xd8c76e4b3d90fe 0x2d2e5a583be96eb 0x10c0238c4914dd) (w 0x2e462e28de296f3 0x134a5c9c4ab1c15 0x2d2a5d4c39701d2 0x7e44954bdf9ca6)))) (q (q (q (w 0x5a458d4c0783e6 0x41408a8e1682d3 0x2c9659283e69637 0x10ec605c3630a09) (w 0x323613a8a3a9847 0xac2648c03d0c49 0x325e20a847f069a 0x32c624a836309f9)) (q (w 0x2bfa672c6bf0389 0x8bc23f4aab9556 0x1fc47164aff882a 0x1f8c3ce873299cf) (w 0x33b60248f2c99d7 0x191a678caff192d 0x221c1594d298162 0x34d66f685ee8567))) (q (q (w 0x352678f8e4d0815 0x35ae21889c509f9 0x345c6bfca991165 0x29e61d78a789b63) (w 0x5da6d9c1ff1b65 0x1f9a103c073040e 0x7fc05547e78a3a 0x1b4087820702ee)) (q (w 0x36f608a83e683ff 0x370e08781031475 0x378e12f826f1475 0x2ad26f3c2a305ad) (w 0x2aa55acb0d092e 0x37b61b98de986fe 0x302a71cc7cf15f5 0x23346694c0b892a))))) (q (q (q (q (w 0x393643e87369c8f 0xa0643182811b59 0x12ac678c3ab19e1 0xdac4954dad919a) (w 0x233443f88649ca7 0x308e24c8c229cf7 0x5f40bd80bf1271 0x3ab645481431d47)) (q (w 0x26ca40fc881103d 0x12345554ec3892a 0x2f7c1cb8ecc9557 0xf1e1e3848097bf) (w 0x9146588c670779 0x17f2633c42d092a 0x21c46924cb18d52 0x4f4081817c9d9b))) (q (q (w 0x3c7c60b84ea9dd3 0x12c02680a3014a 0x5fc0638938809b 0x14e464e8131027a) (w 0x1e9466885810afe 0x1d1a051c079089a 0x1e942bf40a59852 0x32ea60bc0790a6a)) (q (w 0xa9c453879308b6 0x173643f85cc9e07 0x319663281170a35 0xe240a089391da9) (w 0x5f21c4c44d06f6 0x8d2785c105027a 0x36043878e9d08f6 0x21bc6cb4f21853e)))) (q (q (q (w 0x14e413c8d309b2f 0x339e43e8ce69a63 0x33da794c2530779 0x3b0c57d4f2b86d2) (w 0x3b0e4b28b45024e 0x3cb6775803d0c45 0x3c6a5bac28d16e9 0x277278dcd270a46)) (q (w 0x1c9a79ac27b04ce 0x216c18d4f3d8a52 0x70e0c980df0386 0x1c9a18dc3a51861) (w 0xc6c1f486ff046e 0x2e43234c31874a 0x1d6c1148e5c9e7f 0x1f145e44e5d8ec2))) (q (q (w 0x65c6724bc99a76 0x3d065eb8d7699cb 0x15127a1c3a512b9 0x31a43124f45806e) (w 0x2cb27a3c85b1196 0x2cb61d2881104ee 0x2cb27a4c0ff17b1 0x126427e4b2d910a)) (q (w 0x1c2c6624f4b86c6 0x140a662c8810f22 0x25721b5c36b03f2 0x25761d288cd1636) (w 0x24d643684971269 0x3bea58dc6bb1bf1 0x39746754df990ae 0x22943c8870b0f6e))))))) (q (q (q (q (q (q (w 0x1bc69847b78aaa 0x2d960878b649a63 0x32ac68c8863078d 0x21f43db43c7929e) (w 0x397613a83e88f6f 0x293a77dca2900c5 0x93c79e4f419e82 0x16c401e857e849f)) (q (w 0x25e04f80969e7b 0x2a1bac37509fd 0x1b4404782791aa6 0x23342568e0b0d7e) (w 0x64c44b801284f3 0xe946c44f4d8766 0x37ee08a8dfa9b13 0x17dc0cfc1e7033d))) (q (q (w 0x8ac432847f090a 0x129c4ae83e3045a 0x2572116c8cd074a 0x1cd2116c22d0022) (w 0xec473d4f4f8a72 0x67c2424f518e26 0x20b4395419f88fe 0x32341f047258e4a)) (q (w 0x1cae55b8e411ba6 0x22c2601c4951805 0x20346464f5390d2 0x3d5625c8a3f07c2) (w 0x2a9c25d8dd31e19 0x126427f4f0d9102 0x97c1378a169eaf 0x2a9c78684bb1ba6)))) (q (q (q (w 0xdcc7584f0d9102 0x5f403c8b5e9d63 0x115c08285f9027e 0x33962568ce496bf) (w 0x2d927acc26b05b5 0xf825b2c1970d7e 0x3b3c5a54f5b84d2 0x274a5a5c3cd1256)) (q (w 0x2d7a4e9c3e704e2 0x221c7774b5f801a 0xc9c1bf80949d9f 0x1f8425582f51aa6) (w 0x3bbe3c98e4c812b 0x3a2643f85f31d11 0x3c9a7aec4ab1655 0x31bc51d4f278e1a))) (q (q (w 0xea408283e69ebf 0x3d8e6f183e09ec3 0xf9a7b2c1f31695 0x2f7c7294f6790c2) (w 0x394e5eb8c130a0a 0x297c05b83331705 0x2de20c84fd09fe 0x3aea5c1c05d1cd9)) (q (w 0x45c62a4ebb851a 0x41408a89de9ed3 0x24cc56986229ed7 0x28744ef49338a6a) (w 0x115c6418c6f1bd6 0x45413d83e0943b 0x2da569cc8113be 0x2de0138a63019e))))) (q (q (q (q (w 0x2a32067c45f1969 0x145c2898b5b12c6 0x144e3fa88f088bf 0x1c3439945178da2) (w 0x8261048370951b 0x3b920f1c1e316d9 0xbd419343718d7e 0x23c2cb4b5b8fc2)) (q (w 0x29d469d8f4d1aa6 0x622772c8cd024e 0x5827b6c5e90bd6 0x1fbc478405380a6) (w 0x3dc619e87449edf 0x3dce1d1844707c9 0x96a4b9c8a912e5 0x96e44084bb1906))) (q (q (w 0x2372607c6bf181d 0x110c74b48dd9056 0x1ddc2a94f758746 0x3a522a9c5650ad6) (w 0x110c1f245658036 0xea44e0456b8746 0x28f41f2826f04d2 0x396251ec3f108b2)) (q (w 0xfc45c48f750072 0x3dde4408a3d08b2 0x3de6084811b13b9 0x3dee5508ac3024e) (w 0x5a1e3c66f078d 0xccc1044f7d8236 0x3df60848f7c8413 0x13401c822b1c2d)))) (q (q (q (w 0x35c44e84471712 0x3ddc786404d9ee6 0x30ec7bc8f729e1b 0x3c345618ac71542) (w 0x30ec3954f0d9102 0x295c46e472b9102 0x320c72083e491bb 0x2ab252bc3a30886)) (q (w 0xae415f84270512 0x3dbe3688f6e955b 0x3dde02f878d057d 0x190a7bcc1271bb1) (w 0x14a7bfc5f9028a 0x3de455f405381ee 0x376455f4f7995f2 0x207e1d2881e9bb3))) (q (q (w 0xcaa283c1970a0d 0x1afc2308f0505e6 0x8a451d41c18382 0x3dcc206803901aa) (w 0x111c5c4889d132e 0x17ec7a642f390f6 0x3bd406f809310b6 0x3902230c1931b9a)) (q (w 0xf322fdc1a5024e 0x37bc7ab499783f6 0x98c4ee4dcd956e 0x27027abcac304ea) (w 0x3d5c134825f04de 0x129c25c8ae49383 0x1a6c2f5818a9eaf 0x279645389e48d37)))))) (q (q (q (q (q (w 0x3e062f3864f0c11 0x2b7a79ac2711e69 0x8ac23f4a419482 0x27da7c1c9dd119a) (w 0x1934315476d8eda 0x31bc79a49f78bce 0x3cd644284a7103e 0x12127c2c2490615)) (q (w 0x233418d819f0d52 0x236c7784f879102 0x293a46dc6fd0d6e 0x17442bd432f865e) (w 0x7f605c81fc9de3 0x3aaa740c3691d01 0x1f1c3064347868e 0x3aae4f88a408f8f))) (q (q (w 0x1e9c1bd87bd0155 0x1ef415182d88f7b 0x4a3dec7a706f6 0x1b1c7a6cf4d11aa) (w 0x235c7a646b98d72 0x1b1e049808b19a6 0x387e02c805f1c3d 0x7127c4c02915d1)) (q (w 0x387a7c5c1930d72 0x1040ab815508f2 0x2fde5fb8e7c9f1b 0x39f65618f7b1345) (w 0x388a0e1c3b30385 0x178c5ab4e239c4a 0x38c60fa8e3096af 0x3d92326c64d1b2d)))) (q (q (q (w 0x13f427f836f06c2 0x11ba6cbcbd71826 0x11be5748eb51c62 0x265a6eac3911ba9) (w 0x2f4c24e499783ea 0x1ee438b449d9796 0x351e4548d469ecb 0xe8c64b81e519f9)) (q (w 0x33f60208d28992f 0x22ca694c8850e35 0x20f446e4f7b8cba 0x2be47bc8f5a907b) (w 0x33da46ecabf094a 0x4a46244f5b83f6 0x7ec1b785029f1f 0x11be1ca846e9f23))) (q (q (w 0x301a4a3c849128d 0x3cc0ad4f9393ae 0xa43054f9583ee 0x134c60f884308de) (w 0x2f4c5278c1317ae 0x21ac32e88b3148a 0x7dc49a446f81f2 0xdbc0fc8504926b)) (q (w 0x12c0a380aa9f2f 0x206c2d185d48097 0x1e2415e4147902e 0xf061cb83c08b47) (w 0x37d42834f9981da 0x364c256887d1ede 0x1dec5508ad90d92 0x2a8a283c8cd0f12))))) (q (q (q (w 0x3dba7cdcab91c16 0x229c5d74f6f90fa 0x3e7641f860c975f 0x2a0a7cfc07305ad) (w 0x330a54eca9d0f12 0xe8c7094fa18e16 0xabe1a682ae9c27 0x264a1a6c5b91e89)) (q (w 0x21e433f45b9874e 0x22e645388b88cff 0x284a31bc89f0c6d 0x228c79149939146) (w 0x3c8e4508f3a9427 0x2c6a793c87d1e4d 0x22a47bf4b1b8d82 0x3d1643d8f729e77))) (q (q (w 0x298a52fc15914bd 0x83c22e4a6382b2 0x117635f8dde841f 0xbb25c0c4b71701) (w 0x228c2d742ed875a 0x1d4644f87508b5f 0x185a373c8a30dcd 0x215c3c24617909a)) (q (w 0x184e44186128f0b 0xc6a6c9c8cd1b25 0x115c52a431b9102 0x377e2548f4c94ab) (w 0x3c2a555c1a51555 0x22441674f0b888a 0x2cb62518b2c859f 0x675c87d19d5)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(1,1338767792904755849467804898082820),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(18,2056277),(21,1121523313090568348),(22,7969822190145161576581),(37,968374536876777616),(38,345768428217465921583630187790491341643931),(41,693273021504043192437245681669),(48,54503702640835042062978554688285376516),(49,9740205143287027277828),(50,193140408490553001469529890820),(51,7969700589106730508421),(56,604184865318429923084078465157),(61,756688309946753156),(62,40878710350326970631920519491712385170),(63,900812294115631236),(64,2056341),(68,22838394147670992534588661047346903572227323732101),(72,7859159753297432559773),(74,581893480580790574513145479300),(75,918828892655034500),(77,14942214005766452543494),(81,4990039804325714370577877165088902),(82,113945612398711187842842662),(84,9224218816401005355167),(85,95668115996806),(91,1961826272627659293833359301915211971674993298178253692934),(97,8560230603689764896913),(103,9187586560124268126361),(105,15237393441090730926099),(109,8560118005452542083217),(115,102762974726248130400165907),(122,693273021061321341265286209541),(145,6641530511650326749316),(147,102815948365981),(150,1764762774112797123438590556241924),(152,887309743919513732),(154,2454463747326441678226592547356708),(155,10256632915856673923090),(156,10256777044239291965458),(157,959369535638675603),(163,911225422852347124973237043216),(164,40878710342895401940827433942558097560),(165,963857191877664914),(166,4381530368342877960579801465110664),(172,974901),(180,74356944617484283339317401),(181,3726625148993387438105),(195,299615644354943002531531620377),(198,3449113),(200,75566055071195379098968221),(206,986391685037916307),(207,619035913036677177452637946002),(213,841834288809837219202749177885),(214,294108571716292649710049254153935943980703851714052102),(219,1053962173263577112),(221,96718234826097956214775833),(224,66800088288692883122528405),(225,3813556047353336616464193581908115),(233,11437427216151650689062),(234,212522434585259103273066868442397856799337966311882756),(241,66499000698567626283278493),(242,117658147291287),(246,1040434329870999715),(254,10625689396170474094616),(255,455614528965879823710009999493),(256,1013405584475791494),(257,869290396399902854),(259,55616823408919120069165201),(260,2271823009066080390728097823064070),(263,7121204404911619604625),(265,17114644582),(272,153826074712310752356334116195437035700228),(275,124825317342716425280978979),(278,4990076942224144905196907810463878),(284,732891937394538163725098360867),(288,71032841529075849917472932),(295,881448370657337264749968433157),(300,93696215524046854884311065),(301,6789217063576938913816),(302,72544293987523163143315619),(316,1031427130616160389),(319,93392766444406249623830548),(320,7969961814379738636420),(322,6789122479188067024985),(330,10846928735012546469922),(331,10847144907794660253730),(332,10847144912192706764834),(333,10847144912193109418018),(343,100067035119783),(344,1035923583082487970),(345,7859159753297432559769),(346,1035927981531652258),(353,3854113441943309170948760694587529),(354,257522660409556646080314417160),(357,421986027565990630776084689534263832797234),(359,13208332683068834390054),(360,4381495706021261492624337459609732),(361,968375087236694163),(362,36573843380488864300204052),(373,15768827496442123310264593983873584913044992463107832351424518),(374,8523251546599267180693),(377,75263897268142983580393650),(384,465521676315952699018717667461),(393,139653681987788),(396,2040055),(397,1108009767241474229),(399,71636086715060426458071173),(400,16443506808),(407,13909137799641668386848),(408,299614134341569300789526421540),(411,89464606297072073175277604),(413,1657386792259280944),(417,126941269622481847776002086),(419,38552277319775392979926055206345834629),(420,11437260579666835849238),(422,125357748953229),(426,73753035317191151377883269),(427,8744810653112262303830),(430,96716463916148333211934761),(431,7464659628802952618334504932991017),(437,96716463925153882192453649),(440,8080520683829805162636),(442,2352920464969264934161034649010196),(443,1085464828586475654),(444,869292046204256390),(445,1085464828318040198),(446,137996830187545),(448,72845344643623477736407197),(451,93091568025197764837482537),(452,40878649465946055039734006725991268486),(454,596749063320563530166000779398),(464,1032478869355459468289701797907),(475,693273020692386448246155976724),(478,11363464596172608667668),(480,93091568025198314593091603),(482,93694961032856553415655449),(483,42208060085135955177613712166625960086),(486,14462598659850004201478),(489,96716463925155532466528281),(496,846777897163456660),(501,609136323243927384943985213586),(504,1121499673456353443),(508,93091568047718511887687716),(509,8449581680390569140357),(512,1144039653234778149),(514,1126025815689371805),(517,855785096552431766),(521,96718234826099057001668649),(525,11437445230550093045801),(526,2393542229418190921537392270819348),(531,421969742677092898114105378711087295365124),(533,777445085235297868102293020698),(537,7969930299079227113481),(544,9408947469215358951590),(549,17047126135),(551,9408668240540568248489),(557,74357461333478982599090322),(558,1099004217858039965),(559,12544740816812287483957),(560,304929558425733114329430414417468262088851),(567,90553729270607225680621520393537909719960379011047430),(570,1144019870548434969),(572,12544182333624384331796),(574,855787295844155546),(577,14794640053176776130566),(585,5071211541164580137799243078475910),(590,312047042723708229306562749209200006241437348312326150),(591,96718529974004236354453529),(599,959372835784401053),(613,93696104717478324525719593),(614,93696104717478324525588505),(616,869299743993495686),(617,299617156065637861826647965716),(618,2454463750953182266102529476763673),(619,869299743725060230),(621,1148524020133961894),(626,36574359961389319372341284),(643,4564012634560404154438013160333340),(647,933434598162037659675272847380),(648,13134568225872584286281),(649,9224471036123892121773),(651,9224471027876413939869),(652,887298196832829572),(653,109412279795844),(654,950348591616016516),(655,1022406185653944452),(661,11953868503918762827780),(662,441055131074998500295708946842028263940121),(670,1144000071621419033),(672,1026937276964864197),(673,954875284611965060),(674,1026932878649892996),(675,9039706330320982016163),(676,1026937276964839556),(679,179226167279687),(680,179227241021511),(681,6653437523476615024646991385231368),(683,14362935495),(684,15436677319),(685,15436792007),(690,1582216129874555527191914881294342),(693,9002857885317668872340),(694,73752592523266994701131924),(695,15532703510497325678648),(698,1040432681274597526),(706,435610613204176824845714217458476899311637),(710,15053020595190753755202),(711,923326993851793540),(714,986377388634980484),(715,1058434982672908420),(717,128657491853447),(720,2089072),(721,732897077432204853901338656776),(727,9408938480159858057399),(728,574473094970082794893887996036),(732,959366238043398301),(733,9003078578194030895252),(741,128107467563177),(742,972894631594533017),(743,1080995317913796782),(746,1513254010118275088),(747,1513271052884082704),(748,2454451367926048846944040179204121),(758,262469585527588075253608267780),(759,9076622342513851834518),(765,8264983617669610840213),(766,981902380739747986),(768,3547417),(769,107598235323379625314517013),(771,12544200349672429617172),(775,12433456811741953523718),(777,8560320693827207323812),(779,8707894648615906992292),(783,990910679573102740),(787,84629271867924987473240072),(789,846786653983331405525146026057),(790,19608019702233996458672799008914849812),(795,1148547113099509926),(800,631419243951203855224513175686),(803,193132549993065123368197554182),(806,12544240881519320178708),(810,257522661221276436268543426585),(813,102762421292397422382063641),(821,8117526769666905841817),(831,1121523315103834265),(845,10404346509174138716187),(846,8377477000597060416286307802914836),(848,8154447273364238590130),(849,3813553571473073569255707299168401),(860,68010231660983016593006739),(867,31240651152300351843461196176707133574),(875,462804125512959372647960955781397193293830),(876,192420910940190),(883,9408965504507206623407),(884,1008928926708973726),(885,1008923978503233625),(886,1693439229918904348),(906,20106967047814817423495603954800590884),(907,1053968771944571042),(909,5030641754480161663230886806749332),(910,693273021061321334668216442900),(914,13134568226422339960868),(916,59155108477396037443650163092941979684),(917,8264988122919042654236),(920,73753182891143743537709225),(922,1062977070777794724),(925,567041524507777975106390261784),(936,9408897950512460669094),(939,42374213577181429352155366463240552598),(943,1071984270166769830),(945,8781690628810659405990),(948,13134590743870720876589),(950,292184982837838984368496099348),(958,9003096605238333579428),(962,8523427187535832834217),(967,132506655170756),(972,136904835653801),(976,2056421),(980,4381473423100591276289134458617989),(983,3481897),(985,107598678090285486655184964),(987,76775312972733532064891048),(990,596747854247214998394070352006),(995,59157542118928731860879056489417310228),(1003,112),(1005,108312365498509),(1010,4990047236500454856520821634154630),(1011,604181237950387018668943917188),(1017,71333560125763489614766213),(1024,1648379043718709294),(1025,1648378493627318318),(1026,1835128),(1028,9408924972108949561510),(1030,959370087072440467),(1031,76774906955189633609343124),(1032,1031427131153162388),(1039,102816686710948),(1041,2454429084098647435464511446089748),(1042,108203214796077944535818278),(1047,12617996332616766644249),(1048,8707894644216182374533),(1049,64),(1051,972895731307683997),(1052,8560226109437932511365),(1054,462804458245933487907735583071899362754580),(1058,126035018231867610875183154),(1070,402930214835841725045671472385083341873188),(1097,9002839869819446394941),(1098,31132238197548901095252000),(1099,75566534542408513138040986),(1100,113643491687329514818019401),(1115,1693419987324829752),(1116,1044962120432017571),(1117,93091568007183366327926804),(1119,1144013823168233604),(1120,11363649243207575085076),(1128,140204578537635),(1132,1582191373794443236556237485244420),(1133,2743323812564636455144595969659912515960963218),(1134,614074783556832663838338154524),(1135,574474001664461016664517189785),(1145,9076897091782297927858),(1148,107598567364772951415431204),(1150,89767132886386055603101732),(1156,5030641753271088269669165849264248),(1157,279805582444985181619504750612),(1158,5152341175649403165017139655811235),(1161,9187586551327168594089),(1163,12544308436063486500884),(1164,139653682012373),(1166,14351864145614343290884),(1167,567041827846105093127747567750),(1168,14499438098204019703812),(1169,3449129),(1170,299612924825291730821897912352),(1171,792358398794670467272873009184),(1172,14794766178158820032578),(1173,14610172612439680614406),(1174,15089733908562725355524),(1175,15089787958356128956422),(1176,2454429080168789858892987496734752),(1177,4949474985118853765101300158201990),(1178,2454463742489889858547884463726617),(1179,8449455562006669402260),(1180,74355727132375418508853392),(1181,8301994210404001357972),(1183,3252489),(1184,3318025),(1186,3219725),(1187,4969660826936001104278528780796038),(1188,14351918195407746891782),(1189,9003002018100078518420),(1190,7221379650771543236786418746949652),(1191,8523395679932774949014),(1192,128451984121095870547787811),(1193,71333523232275341860118673),(1194,128654404575399),(1196,193),(1197,2810137),(1198,609140250703314633045509873798),(1199,73751264213560905203613829),(1200,17281748935912820717339926705188552712),(1201,102761941677051505598177305),(1202,93091568047717962198982676),(1203,3219739),(1205,16712073328),(1206,299615644908385863737540943904),(1207,3547421),(1209,76775054659769703767113875),(1210,3481959),(1211,3481969),(1212,3514697),(1213,10330573028833030774791),(1214,96718234826099056733233197),(1215,1126034062026702957),(1217,3252519),(1219,3350823),(1220,7932955736791659724953),(1221,2080880),(1222,39881464636831573885078238427923816468),(1223,2353026940205645760928668862193700),(1224,3547433),(1225,1148520721666203798),(1226,1117021365079736440),(1227,118477608307068424572575750),(1228,2793773),(1229,3547437),(1230,9002857885317668741268),(1231,76774906955182486582362156),(1232,693272114366956623696335413268),(1233,9002853380617992962196),(1234,1067476271620522028),(1237,8744815141316982169778),(1238,9187586552976436011177),(1241,93089501971846010809688084),(1242,3383611),(1243,3416379),(1244,74355727132375418844422291),(1245,1085493419445756073),(1247,193137688850243785514731831302),(1248,815242252061605928),(1250,97020761532489585297629204),(1253,2454463750953809455401036138545184),(1254,14499618272979467206722),(1255,1008905833407086636),(1256,3252549),(1257,40545835399340255605005844416533176468),(1259,3252551),(1262,756693807639068712),(1263,139648849559684),(1264,102766848650590000463364164),(1265,8412530538214551486492),(1266,8523251547150365376681),(1267,139645292421165),(1268,7121289988698977632404),(1272,9224227824150619857043),(1273,9224227824150619988131),(1274,5030641764152748955901420025086100),(1275,103367511472574634396393545),(1276,7932955738440927092889),(1277,614085967190660838672169107604),(1279,9003002018649834405957),(1280,963859390498111574),(1281,4990007617582793537179848369430674),(1282,810737003167514676),(1283,103915995889692),(1289,1148520721598955670),(1291,819744202422255670),(1292,17114234932),(1293,3449189),(1294,9372044971119771721881),(1295,42373848451716482939534790825767141417),(1296,9408902456312050704557),(1297,3383655),(1299,1116981777828708472),(1300,89464347826477860678582277),(1301,2990405),(1303,1008916275814670421),(1304,13540261456164526620678),(1308,729666712316706840),(1309,123156175143044),(1310,75264635128894883477225516),(1311,99517413482644),(1312,9150400302811999830056),(1315,3088753),(1316,13872496541113680330839),(1320,1245208),(1321,75564763632451740893315206),(1322,9002826357370692771973),(1323,73752739984614748943884316),(1324,8080516166485946712196),(1325,139650191515751),(1326,66801232054392092378579076),(1327,11437260579666835972134),(1329,11437260579666835972118),(1330,99517815881786),(1331,7859159754946901352605),(1332,49186588024265382620012986421460934664),(1333,990909029164671124),(1334,93694961032856553415680025),(1336,62870636635070970534658181),(1339,8707894651364685938852),(1340,76775054655256758290907283),(1344,797232802361991302),(1347,959382729979379844),(1350,9003074086690508021924),(1351,1148521271623344298),(1356,3088727),(1358,9150341748867803717656),(1362,9002826354621578190995),(1365,7084387492795567808541),(1366,15569026866786937058166443217811654215869652944811817961652228),(1368,121506639339669),(1369,3383639),(1370,7896017197248293642301),(1382,9371698170855431282807),(1384,6051198665896525602885),(1385,76775239001092608731848850),(1393,93089686439286747301126164),(1395,10883876259756947587076),(1396,14647012061241271173124),(1398,1067481769177907244),(1407,5071211524843159262822411359510678),(1408,14647039066893768007684),(1409,139654621216887),(1410,8449599696438547857609),(1412,1053962173263806516),(1413,1031445275377049801),(1421,15705284821),(1422,77077765603903094780174501),(1423,986391134744920196),(1425,1053962173263822902),(1426,332148824689126414179463418089370253705364),(1429,5152351084309570813962306178220205),(1430,8449586169694599356569),(1434,1445722007819452472),(1435,7859128224799693914259),(1438,75566940564451613040353458),(1440,123707541291066),(1441,12483231802),(1443,100617461932185),(1444,75566940582470409327886514),(1445,28135200099328433499368787843053945526821756993542),(1446,74357461157846294518423575),(1447,57430765657770610398552216),(1449,628947292549509959092209467538),(1450,7859159751647963676829),(1451,557136191468929379457467392134),(1453,8670816494189584687268),(1455,67103352950425198752112787),(1457,1008916277895307353),(1458,66195625441940910718001285),(1459,8302025745498272915603),(1461,1144024266716422233),(1462,8191345281055680061597),(1464,1008923974476701785),(1466,1349355717064204947539972458288046425933946916),(1467,7379521880032971399269),(1468,12618536781614682906631),(1472,8117382639083049926789),(1473,12961453738228705761251635348446978052),(1474,96716463916148333211803673),(1475,130306759041136),(1476,1121499673590669476),(1478,113643491678320666094346295),(1480,30830265051100522454581254),(1481,1126025815689486509),(1492,299617156065637861826647793683),(1493,96718529974003136775774256),(1495,1117028509555818598),(1497,96718530190178667668627501),(1500,9224471044920991768749),(1501,8855464076159304409142),(1502,65893984296366659362726035),(1503,8855473083358559150134),(1504,1008923977697927257),(1505,108203030288100962167349295),(1506,869295345141883030),(1507,1144019870682652697),(1508,619043772751771774804624121965),(1509,3416373),(1510,9076626847213795401767),(1511,3088741),(1512,2150158270771006118228631549427716),(1513,3416405),(1514,4464526444837890195512),(1515,3547457),(1516,93091568025198314727579668),(1517,9408947483511157735574),(1518,3481957),(1519,65969186560206413511435385841876443142),(1520,14647012050793696116740),(1521,1582191371073917402547305542893572),(1522,103368729025234195102449734),(1523,3088705),(1524,66497856833785376866992273),(1525,70125113957525223174881425),(1526,1026915284316102803),(1527,3383607),(1528,2629943),(1529,59243600899288204850593925),(1530,66497856896837421186056339),(1531,2292179710789637620605844568965145),(1532,3514709),(1533,11363649245956488470569),(1534,102765963355508643472253010),(1535,13909137799641399951392),(1536,762606126775075623240781414445),(1537,762606125446892033885715406889),(1538,73751374894025347125452948),(1539,119686534126683053747314694),(1540,124826092412252981700476978),(1541,96716463898130635429322784),(1542,9003002018649833939091),(1543,999919528229429405),(1544,8634058123378244501636),(1545,3547445),(1546,75566940623001157109457074),(1547,69218973125754597615673497),(1548,6899906537418279641241),(1549,9224471044920522014877),(1550,8707908163813707686021),(1551,93090424327065744601022489),(1552,131403183644834),(1553,96718529973994889230417949),(1554,100065961246871),(1555,120410819035284),(1556,3088743),(1557,9076870067985375895718),(1558,2454458795565435986478102445727780),(1559,3449209),(1560,3969867523733214765620085519258183951656460356),(1561,1148550411634647238),(1562,65289927187904618030112904),(1563,113643491687329515421761577),(1564,9408884439714182324393),(1565,101167217877155),(1566,9076770979996407218326),(1567,9187586561773334339737),(1568,544758907139085341769740632196),(1569,200569863074356010082480930825),(1570,2150158270771006118235229424582662),(1571,65305546110558776927524043133746167844),(1572,103367511405016791560798230),(1573,1004422574141300882),(1574,75566940623006104307515555),(1575,8449514108801221181593),(1576,17114284090),(1577,1523770),(1578,567045152502920110435027959940),(1579,113643491687329515422146616),(1580,113643491687329513677168696),(1581,1693419986183954488),(1582,1148522920622030982),(1583,3088725),(1584,113945538539667402288300052),(1585,1053962173263945860),(1586,4320650957624447180485462869581960),(1587,2398355981899217051668),(1588,1053968221517553861),(1589,75264709168099148881797304),(1590,9002880406064584663187),(1591,9002857885867424555155),(1592,3088685),(1593,9187325324954447356037),(1594,9408839395470833500310),(1595,2454463750047004410226721511833632),(1596,1053944579265757355),(1597,102762974703728481855021076),(1598,12544330953511867547668),(1599,9003002020299303198868),(1600,1031427681110368419),(1601,9002857885867424686243),(1602,3416421),(1603,1040457422299799716),(1604,11474419814281224323128),(1605,819747499278802997),(1606,8264956591673263276178),(1607,762607638485752462089067536425),(1608,73752592523266992284795013),(1609,631423775762676315617599103120),(1610,104466155479194),(1611,22838706388050115633852963963067347701561449267352),(1612,9371788250545633198108),(1613,631423777755086811763161129138),(1614,574469467638996418572978274436),(1615,13134626772667739963428),(1616,11363739315200122454036),(1617,9076626847213192241302),(1618,8560320698775009566884),(1619,8560320698775009304709),(1620,102762974726247580644352020),(1621,8523368657784919367830),(1622,792318197547033696467142705184),(1623,15348236069760230293592),(1624,963886882651070610),(1625,8449599696438547783828),(1626,9187586560124268249257),(1627,1148548761762881719),(1628,828761849185280164),(1629,70126220757662197494259848),(1630,9408668240540568117401),(1631,1974496),(1632,9224218816401341014189),(1633,1044961022799356073),(1634,1040457421494329517),(1635,73751411787513495148585108),(1636,1022438076189417620),(1637,4464580470439084851220),(1638,9003074085041173471428),(1639,11400632837986386247736),(1640,70126146975197199200444552),(1641,619026846056096037842839535750),(1642,72846340749790159054356616),(1643,1121499123700572329),(1644,534854479687616651638976315450),(1645,8560118009301034098824),(1646,2454463750953809626560362772365348),(1647,1277980),(1648,117659958976631),(1649,1148547663124029610),(1650,986391133470040212),(1651,1031432078418542755),(1652,67701543152012896275398660),(1653,1085493419445919908),(1654,905319193217540233),(1655,846779546229489727),(1656,5071211536932491250450796930990230),(1657,1148522920890466438),(1658,15975425333627510358036),(1659,2454463750953219159590677432893472),(1660,299616551602750574709354922016),(1661,73752924434039987816964244),(1662,23575750731575332442406921),(1663,73752924452054386326446228),(1664,8523395679382683590806),(1665,7932955736791659724950),(1666,8707894648065010139300),(1667,8707908163813708046537),(1668,75564800543959785789448349),(1669,4624944002790145084021426039685124),(1670,7221092470747723601504978024104039),(1671,113643491678306920319877161),(1672,74053606357933454424907910),(1673,11363739320698083385380),(1674,99135754527523827993837585),(1675,12618117933655130808342),(1676,139653010940059),(1677,11806208975238510813193),(1678,1032473428561955796012945842181),(1679,17047707864),(1680,14124386227962115924295612256487645190),(1681,628943665956090662293556985928),(1682,93091568047717962198982692),(1683,13872496535615048327224),(1684,5030604616278983101822639833022612),(1685,17614319690375003868447385070854488080),(1686,732891636823294734149783724068),(1687,138003206545609),(1688,8449514104402369257605),(1689,93695551328666912121307177),(1690,4990042272649342409390900605296790),(1691,7564011843719496237213),(1692,8707921674611717644457),(1693,128657894621388),(1694,9003074084491282948259),(1695,1040457422434017446),(1696,9003002020299303198916),(1697,13872496542762075095095),(1698,13872496536163998695449),(1699,7932928714643804045465),(1700,57430765657765662059315344),(1701,13872496542763753201752),(1702,36574175403855696391118880),(1703,1053962173935091798),(1704,93091568020694714965925929),(1705,1058448728380440716),(1706,75566534551416262752641197),(1707,73753035317191153861034117),(1708,13134617770966043172905),(1709,3514649),(1710,249),(1711,113944505377854945593835540),(1712,299612924825251183030008201236),(1713,8670825501939333521581),(1714,8670825501389309190301),(1715,732891937394506636878170759173),(1716,71334187369106840803901597),(1717,299608088273449534115476275220),(1718,2080832),(1719,65289410679062857581273236),(1720,2081017),(1721,2080888),(1722,117659959255191),(1723,96716463925155532466659369),(1724,8191327264457341984921),(1725,756688308402593845),(1726,104465887019143),(1727,12655011434998635626552),(1728,9076653869361651851427),(1729,1026943871618064489),(1730,71334740861516989435388037),(1731,6369374839421517564170001812013084),(1732,9002853382267797217433),(1733,930967483902603376592316465193),(1734,102762421323925919114010644),(1735,930967483902603384839660445752),(1736,20106967028006567832216418427947294761),(1737,855786745484255386),(1738,107598678076773038303895588),(1739,39553181657313487933931776722733154461505175134214),(1740,73753182900152593737392292),(1741,8449410519962276364451),(1742,74960485199096212289282200),(1743,881448370989410184924271812644),(1744,139653412757623),(1745,102762974757773327792111636),(1746,1148547113166889158),(1747,1080989263015518249),(1748,3772827801924709484113824456089625),(1749,812122821726039217393512292360),(1750,609136019573639958184787771542),(1751,71334777741484990446018724),(1752,2454463750953440624117198730231830),(1753,783714856385847430),(1754,1112518865702125732),(1755,604184865318429938479321612420),(1756,84628054292737532555853841),(1757,1058469072567173276),(1758,73751264213560904868110469),(1759,2081009),(1760,10469965852),(1761,1008895387510186133),(1762,61146779985817826153514535316963442704),(1763,9002880406064719110308),(1764,75566940622992358264578211),(1765,139650191532151),(1766,792349330744218714231001161753),(1767,107598678076773038303813667),(1768,841834288957424684241984593945),(1769,9002857885867424587923),(1770,93090424327065744735379481),(1771,9002857885867424719011),(1772,9150400301162933714972),(1773,17114792056),(1774,10330573028832560971783),(1775,8043699253277296402579),(1776,7221379648655332684584615657373716),(1777,1008905833676054674),(1778,604184563086975019426784788613),(1779,55617340003333672759754888),(1780,6530931123547442233478),(1781,1144013822497169554),(1782,797232253143072902),(1783,1008892082800304153),(1784,881448370804924729788666847273),(1785,402935200049372491452959304843208031395848),(1786,129207985995964),(1787,8412490009117514285197),(1788,999917878962077875),(1789,6936804533563640979589),(1790,7464659628802952667877399368949801),(1791,254428802028591282491371421251298301037893019624325124),(1792,1744450650320982405170890815881220),(1793,25692736069540179337207812),(1794,11363577191111498047513),(1795,102762974739760578751537172),(1796,96716463925153882192420881),(1797,1126025815689494701),(1798,76776013908412705335124021),(1799,999917328065290387),(1800,102762974708232082422341652),(1801,99517815881782),(1802,1058448727910678691),(1803,619044377583409274917980520580),(1804,76770700660638330011238416),(1805,11363739317399145652249),(1806,9003074083391569952837),(1807,1643068319513201681459426290114566),(1808,8560320691077555454115),(1809,49187399129987718734583328971937882120),(1810,89464347826477860678557704),(1811,8707894651364685750405),(1812,8276064954694311554513083642109972),(1813,732891939054749633958316810245),(1814,9003074083389556687011),(1815,221519075162676594288500897901043367037336191871688712),(1816,119686534126683053747281926),(1817,2454463750953219119042885543182356),(1818,8117522257819062239384),(1819,9408938480160462266546),(1820,1144008870936289381),(1821,6346436628220253446184),(1822,1044961022799421613),(1823,59155717019010906622033685300841848930),(1824,1008905833206161436),(1825,5071211541165244436777923411108009),(1826,93695551328668561455898665),(1827,56826413405900393277423750),(1828,107598678076774687773073476),(1829,107598678072269438676475945),(1830,1044961022799544484),(1831,1040454672580264008),(1832,1062977070777917636),(1833,324019663746401410488997068657118548833655997421821958),(1834,8523368657784315240595),(1835,55012803243485373355442204),(1836,4949373464363045084762321486970908),(1837,84627943648315082530856985),(1838,73751411787513495148462213),(1839,70126147119328882098208916),(1840,7859155248048000762009),(1841,14499438109751106387972),(1842,287236245069096510587331256361),(1843,13872496542763148910647),(1844,77078097856988695796269234),(1845,693273020434064477219677478917),(1846,1582191373794258791636246970105860),(1847,2454463750953809432880838777126932),(1848,1582216129875072045033178003456004),(1849,9003002018649834406021),(1850,8671001134076987064454),(1851,619039238763389849583985402004),(1852,9003002018649834152084),(1853,9076816014892967878834),(1854,604171263131810607647852658716),(1855,1008928926708973729),(1856,111225344864159682825560109),(1857,340323245631296215656538201988285179773090),(1858,4949492321115697447297210518143141),(1859,73752444949314405024342149),(1860,120411020501140),(1861,604180029024783596613562187909),(1862,75566940623006105717063858),(1863,8376927354313624386563727231098902),(1864,9003002018649968648388),(1865,103367511432038939215175750),(1866,1582216129874555527191914881269764),(1867,828761849185280169),(1868,1026942225304035460),(1869,609131789255712101706524459157),(1870,345767763136843860664083333211401401696419),(1871,1040435979809480854),(1872,8080529691580627828893),(1873,609131788111892360949530804372),(1874,8560262140434175893637),(1875,76774648705282250026328229),(1876,74357461130824696754151574),(1877,41543405376334367984373027405130825768),(1878,65289927187904619238072468),(1879,9003033546046249140372),(1880,56826413392396192471875724),(1881,59156893081821415007425472583243833380),(1882,230483558957223622893112604929533109661092648379793412),(1883,15680241429891399876656),(1884,118780098020886115820675078),(1885,732894659211671279964430606372),(1886,107602773289988398068310084),(1887,215510655123486),(1888,1121523864994226360),(1889,51180429973374496056475488101119369236),(1890,13872496542763081728041),(1891,13577312604388730216457),(1892,1062977070912282820),(1893,982954919004746136508650536964),(1894,93091014645395750912434212),(1895,64383085249239957564981382),(1896,1144044612111401133),(1897,7969822189595405746312),(1898,65288746528717261757423752),(1899,1582183947061197104456279076708358),(1900,8338788606713825362083),(1901,113945095673674101466365960),(1902,20106967047813607907177496640575815716),(1903,968391031162069145),(1904,9261364524271848161428),(1905,5172633493308538213648956292317342),(1906,554663031584137722064220225693),(1907,4868352767089857845237123508388004),(1908,65288783485254154289569928),(1909,604183655912936430039030988932),(1910,7785341243557791547526),(1911,8523427210626449350820),(1912,7969898772232433369169),(1913,9076626847213796245663),(1914,66497819940297229112336524),(1915,7221379654700699738004498948890644),(1916,1121501872545800217),(1917,402938189067800922036604726386664038072329),(1918,1058449279075770522),(1919,9076640358562769789097),(1920,57733144655100011179442316),(1921,69823915515782244624121992),(1922,130306759041187),(1923,1040457421293019305),(1924,139650661785664),(1925,7969817698090406273160),(1926,616550965866858264818411175964),(1927,544755279439118144216222564484),(1928,71335183677961897055526984),(1929,1008909132882002052),(1930,9408897951063156121801),(1931,17047461916),(1932,1080987067146051633),(1933,36573806527532013210501156),(1934,76775202215699647589425177),(1935,104465954168967),(1936,345767763197691090381732709194215237910691),(1937,1148548761561784510),(1938,1835201),(1939,129207985799332),(1940,93091014622876103306747924),(1941,20106967047816327990312168550941696032),(1942,604183655912936430039031128212),(1943,2089080),(1944,139654621610103),(1945,96718234826097957221621807),(1946,8449451060056510636072),(1947,118211795460249),(1948,9408695264887715373203),(1949,999917878961954963),(1950,574473094970082794893888233608),(1951,200569862114963179866100531206),(1952,113943656854663998206222377),(1953,102816686710932),(1954,1121499673590669460),(1955,75869098245894172625772692),(1956,762606126184779812882210005021),(1957,96716463925153882460987421),(1959,8707908163812029923461),(1960,9076838532891104731299),(1961,13872496543862660833336),(1962,8265100712909726916756),(1963,103915996004396),(1964,70124191570778093303955589),(1965,20106967047808771355366829530263265297),(1966,5152351084309570813962306178212013),(1967,604182445953968526947458949252),(1968,9002839869818506780819),(1969,67706782702952797156049042),(1970,1067479570826682530),(1971,9003033526252892094612),(1972,567045152502920110435028082822),(1973,1144013822027309205),(1974,10404346509172259651611),(1975,1126025814682861725),(1976,886400735498763035597200678959),(1978,100617462063273),(1979,732897075956465328004574511129),(1980,74960300713624030427840540),(1981,113643491687329513542713369),(1982,8855252395984117997680),(1984,102763159301777457710538772),(1985,3854123346672438548102951239450664),(1986,742796668294870305185462566953),(1987,4990032368222481335595817302720658),(1988,119988433544700833395154950),(1989,557129844091804505550192017555),(1990,56493914026245097105397045890795118601),(1991,103368729025234195102474310),(1992,96718234826099056733003793),(1993,98832563738330700483633158),(1994,693273021504083733080027897878),(1995,96718234826097957221408785),(1996,93091568137790504502206483),(1997,75565981140069254185713692),(1998,102762974757775526815367188),(1999,55617081717386495296479377),(2000,1044962122512310441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1936020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3422743c67d1d0d 0x11c5c84d098756 0x27de44889f69723 0x3bba7a6c86b1f01) (w 0x12ac5ad4eef8e16 0xdc6256837096b7 0x28f228bc4bd0a2d 0x12a435c4a3d90f6)) (q (w 0x3dce4398f988d73 0x1db26e8c8731ba1 0x222c272476d9122 0x2e364348b8c89cb) (w 0x237a6f2c70b1bc9 0x113464948df8ce2 0x302e2168c0a9927 0x93a0ffc00503fd))) (q (q (w 0xe8c179424f90de 0x10862108eba85e7 0x300a395c4b90e55 0x21ac44c4c03885a) (w 0x2d962548b649133 0x3e2a0e0c4bd0381 0x5642694ebb8952 0x4d60ac813489a7)) (q (w 0x61a20ec1590839 0x22447474187887e 0x124e44384929d1f 0x390a3f2c7930fc9) (w 0x143d44e43914e 0x2436453890c8f53 0x2bfa4aec88112b9 0x5645d44aff875a)))) (q (q (q (w 0x159605785649753 0x3c3204ac5930129 0x170c79f4a07940e 0x1dbe3b78d909e1b) (w 0x30b238ac8690e29 0x223426a4c2d8832 0x1d5e451875689ab 0x8b24e9c88713a5)) (q (w 0xe947c3422d9102 0x387e0208e1e9b23 0x3a7249ac1591269 0x7ac5924e9d875a) (w 0x2c961d68f2083d7 0x222026c3a30099 0x22046184089813e 0x2d2e4388b4a9863))) (q (q (w 0x365a41ec82b1079 0x125c7294d9790e2 0x2de1dc80b69ca7 0x11721dcc8c71a3d) (w 0x994673445d90fa 0x2aae2778aaa84cb 0x324a46fc79b11bd 0x229c3f24c939146)) (q (w 0x339e4418e428fcb 0x15924b6c43b12d9 0x222c3b740418082 0x1c563c087148acb) (w 0x70a3b7c86d1859 0x129c6c841c38952 0x170e2e18e1e985b 0x2c9249ac42f1269))))) (q (q (q (q (w 0x21ec0264b2584c2 0x2262c88088809b 0x365a618c4a71861 0x10b47294d1f892e) (w 0x2de1dd80b69b23 0x365e25684ab1545 0x1f1a70fc7931f41 0x2523e3c5270f9a)) (q (w 0x1c82019cd530066 0x125c5ec47cd9082 0x4545324e4381fe 0x9a425c8e9707c2) (w 0x2a245648ae508ae 0x299624684991556 0x2c42544cf0d1039 0x1f3c478887d1102))) (q (q (w 0x13423f4aab8f8a 0x129c46683a3192a 0xfa41aa8db6809b 0x2c00a8e1686ab) (w 0x37606e8cb09593 0x2fda572c6db181d 0x1645c84bf78492 0x1944624815f00be)) (q (w 0x394e11b871a9963 0x220425d8dd31211 0x3c8613489a29213 0x102a79fcaf91ef2) (w 0x3dfe7ba844312aa 0x165a681c4431a05 0x320c78f803901ae 0x110c7bf83e307ca)))) (q (q (q (w 0xe9423f8c951102 0x1c5a7c0c8cd094e 0x385a38bc7c10466 0x320c78f81450072) (w 0x340c45483e307ca 0x229c75447c18886 0x110c4f24ea98886 0x6ec71d85049e3f)) (q (w 0xa9c20a4e3b83ee 0x261c5194f87914e 0x37c42a8938930f 0x11c022874681bf) (w 0x11e5e682b8808b 0x2f3608a827b07cd 0x377a44ec89d175d 0x1af623086cd0d7a))) (q (q (w 0x1872366c0571705 0xf428c4b8398d2 0x14fc08b861e975f 0x1e9c1bd8cda822f) (w 0x2e4e4668b9299b7 0x397a5dcc8cd1771 0x14d43d28ca51ed2 0x8d41788e9c9ed3)) (q (w 0x39cc08585189f17 0x39cc6204f998c3a 0x42c08e8a3a9883 0x3e8e08e81ca9f43) (w 0xdd27cccf990c41 0x10bc0fb80f1092e 0x3be62778ef886eb 0x28ea7d2c7070e85)))))) (q (q (q (q (q (w 0x28ea7d3c121021a 0x27ac2eb4fa9874e 0x12945aa45d79292 0x26446f9815c9f57) (w 0x23545a4415d8c02 0x3eb60948d029be7 0x146a7d5c3a51f55 0x2427d7ce7b0766)) (q (w 0x93476640918976 0x23244658b829d9b 0x3d447d74b8390b6 0x12942518aa29ea3) (w 0x217c3898c408947 0x18742978c629f5f 0xe845f04c639ce6 0x3ec613484628743))) (q (q (w 0x3ece46684a711e1 0xfd4149829111b1 0x11144c44fb587e6 0x210c2694fb78746) (w 0x2f4c7dcc86b0c16 0x196429188b1148a 0x2b8a7ddc86b0f02 0x15545864ae381fe)) (q (w 0x2b9c7114b0d9626 0x388e742873295cf 0x1fca742c3ab1d41 0x64c00b80051bda) (w 0x391a6f6c127031e 0x391e0e481c50116 0x42477a86c71d75 0x225a363c3a5001a)))) (q (q (q (w 0x1ab46c6489791aa 0x1ef622187bc9b1b 0x8d275dced909d9 0x3440c5429d853a) (w 0x75404386af035e 0x25244a1848312d2 0x384434d81b2810f 0x3e2460f40d18d62)) (q (w 0x2be44a38abe8317 0xe9451e8f3f14f6 0x270473e41d58946 0x2a84570887b1e72) (w 0x265234dc4a315be 0xbd4034831f0b6e 0x3a8423f8a2712a6 0xdfc79c83d9024e))) (q (q (w 0x237457c8abf1092 0x28f479f81d5176e 0x2a8a0eac4a3074a 0x11641f88e5918e6) (w 0x7547bc887b19ae 0x15aa0eac69b0946 0x2b845998ac1094a 0x36c218fc84911a6)) (q (w 0x88c1fb43d9911a 0x3aac55f4223906a 0x2e941798b288947 0x360408d858e85e7) (w 0x2ccc56083130212 0x235c18f8ae114fe 0xc7e42888d311aa 0xf841f2887b0945))))) (q (q (q (q (w 0x157c2ea44a3874a 0x2641a08819102e 0x108c77c8b308133 0x12946e0455f887a) (w 0x165c01c8b888d37 0x35c11789551bb2 0x120423f84a3169e 0x35f420b831f0d36)) (q (w 0x1efc4aa431f874a 0xc2c01180848947 0x343c50f4023861e 0x2e8478f8ad71b06) (w 0x22cc45b888b0ece 0x343c3c18d22810b 0x1d9c78f8ae10f12 0x165e45988b71b42))) (q (q (w 0x46c34dc27b07d1 0x221470b4819910a 0x385a424c11b13c6 0x312a1edc11b07b6) (w 0x23764518cb71936 0x5440a9878902b9 0x5763fc8cb682a7 0x35f4513887b1c2d)) (q (w 0x3df243dc11b1cae 0x1dec5bb89dd0f7a 0xf7c0948d610f06 0x212470b8993081a) (w 0x46c72b8d7d07b6 0x39723dec3a501c2 0x1a9c62548498236 0x22346bf8e929287)))) (q (q (q (w 0x1944099827e928f 0x18b213fc0f91baa 0x2112316c1d103ae 0x88e75c8e630446) (w 0x2c445838b0d1e0d 0x1dec3c38b13158a 0x265645b8d4b0f12 0x27060eb81db07b1)) (q (w 0x18b21dbc1d1076d 0x11944c941db83b6 0x3772316c3ab1f0e 0x19443148b7912b6) (w 0x35a40448a3a92b7 0xe141c687ed13e2 0x177c53a81270952 0x1a9c3744385811a))) (q (q (w 0xa0c3b641e983d2 0x2bc428b8ee4871b 0x3ce475083691bc6 0xe945948ab719f2) (w 0x21ac25f84a71102 0x34400d80868edb 0x25a47ca8161035e 0x120c300896f17a6)) (q (w 0xda41b78a4f148a 0x13244478cf91166 0x2dfc5398b29098e 0x2e943b680f310d6) (w 0x240c64a8183120e 0x3462d084bf118e 0xe47c1896d144d 0x3d0c40f80d70456))))))) (q (q (q (q (q (q (w 0x13bc0a780d108c6 0x129c481847f192a 0x168425f88c7074a 0x2aac2ce802281a3) (w 0x6f417d801515e2 0x207c1f483db0bf6 0xb8c2538881074a 0x118c7a1402394ea)) (q (w 0x8c1158de31c82 0x22cc4a28a4f1336 0x131c447886b132e 0x2ca45d28f391d42) (w 0x13dc6f78b7f14e6 0x240c06881f703f6 0x228464a84a708fe 0x231c25f84ef029e))) (q (q (w 0x2e5c2d08907074a 0x25b456b4023920e 0x240c3e080d1974a 0x12fc2538881074a) (w 0x2ac47d9476d918e 0x205c11b87c50e36 0x292c4c889770572 0xd0419e8085149e)) (q (w 0x34244df886b0f12 0x2dfc5398ba515ae 0x7d40fd84f71bde 0x129c3e089030eda) (w 0x13bc0a78c951102 0x241c1d288c7097e 0x241c0118b9707da 0x303a011cc510b42)))) (q (q (q (w 0x8c50c476d8dc6 0x1fb64818ba48047 0x8c4a2c65d1e5d 0x25a64838b288047) (w 0x27763bf82490571 0x29341d1886b0109 0xf9c070815b1ab6 0x4a40a28e1704de)) (q (w 0x228468184431b02 0x35f44408025120e 0x4c56449e38746 0x1d9c78a8bbe943f) (w 0x241c4f180d0944f 0x278e25f8969115a 0x38946c381550c11 0x259c6b3892105ce))) (q (q (w 0x7041ed42e781ce 0x220413b8937154a 0x17a43044a3d8976 0x3894623815514f7) (w 0x38ac4908155847a 0x2bc43958a3d173e 0x1e2435680e705ce 0x2f4c6428ad71c6a)) (q (w 0x29143e089b51322 0x12ec4cb8a43149e 0x2d84539808516fe 0x7c40fb84f71bde) (w 0x25a41d18d7d13c6 0x2204797886b0b42 0x130c23385ff029e 0x241c45084c1098a))))) (q (q (q (q (w 0x241c58784bf004a 0x241c5cb40238046 0x11da011c9450046 0x231434c8845044a) (w 0x3ae450a839f0db2 0x21ac1e6892f0dae 0xdbc67b422597a6 0x130c11242e783f6)) (q (w 0xe7e2cd8a1e844b 0x21163df83510b9d 0xbf44f1c517073d 0x1efc1a8831b0466) (w 0x325423f8ea101ba 0xbf625d8881074a 0x2aa455080e11e41 0x13040998f9502b6))) (q (q (w 0xda45788b290ca2 0x18046f7896d19ee 0x194443588b3149e 0x1a5c11147bf911a) (w 0x179c36b86d901ee 0x2f4c446886b0ca2 0x24bc28a8a150266 0x2dfc4178c49079a)) (q (w 0x29144e084c70266 0x290c5598b7917de 0x21ac17386291166 0x6945948651111a) (w 0x220448385a10f7e 0x3c640a940f79e5e 0x110c4568ad701a2 0xe8c25f8129081e)))) (q (q (q (w 0x223443588b3149e 0x89459d41538ca2 0x145448082fd0b8e 0x54c1ec8c490daa) (w 0x2acc5bc85a105ce 0x27045218a45136a 0x69448389051166 0x19442f386290bfe)) (q (w 0x3cbc446886b004a 0x54e07b84bf1146 0xda45788f7501a1 0x16844838def19ee) (w 0x21ac44680f702a6 0x28643288f2f115a 0x18e443240238046 0x3de23f8aff0466))) (q (q (w 0x14a418689990c15 0x56c02088d904aa 0x16747b78b9f02c2 0xc6c1cf80ad0bca) (w 0x8cc17d8aab0156 0x6f4578821905ee 0xfa407085fb07b6 0x29d456b8de3103e)) (q (w 0x69444085a116c2 0x3ce4171818f074a 0x223c4598a4f0c02 0x3a8464a865d10d6) (w 0x10624383a508fe 0x5c73687891db9 0x8dc11589171b72 0xf9440f80e10072)))))) (q (q (q (q (q (w 0x53c15b805308c6 0x19741d2888109de 0x10400bc88f10d6 0x2914069860117a6) (w 0x2dfc4598a43149e 0x13cc26384c9111e 0x121c79c847f09ea 0x240c64a81830046)) (q (w 0x12fc01283a5120a 0x3ada01cc86b0cba 0x1064df8a4b0682 0x240c5d280391651) (w 0xe64838b3b120e 0x241c01c88a1172d 0x18e437f831a8073 0x2e7c48087cf1be2))) (q (q (w 0x206420a8af11842 0xae451d82831092 0x3ce423f82370456 0x22043e08ad70f12) (w 0xe8c2d08903174a 0x4a457f41539146 0xfa407087bd1ac2 0x29144c88c8502a6)) (q (w 0x21ac3c48085149e 0x6942d08ba515ae 0x3ce4451890307da 0xe8c44087c11a12) (w 0x28dc7404223804a 0x13d42798222844b 0x8c2438039120e 0xbf47714223897e)))) (q (q (q (w 0x8ac4a282228457 0x121c2ff8ea11a12 0x12fc0118907004a 0x2cec01c83a31146) (w 0x330c5634039920e 0x2efc3c48bbb0e16 0xf92111cb2f0ece 0x2b0a119c3e91f62)) (q (w 0x2b6c5678ad9198a 0x1dc43c487870ef6 0x8f4143822685fb 0x28f40738b9f19d2) (w 0x1f8440188f10d5a 0x1fe4791839f0f62 0x24bc4f58a33028e 0x1cac02c805f1292))) (q (q (w 0x2bc40298e2f0a2e 0x35f445181a515ae 0x25ec01288810f82 0x26445e989770676) (w 0x293c5228a4b0c02 0x168417e88b71486 0x2ca444080250f82 0x1fb45cb886b0cba)) (q (w 0xe8c5944227897e 0x130c26284c1044e 0xe4235848b08d2 0x241c27a84f3090e) (w 0x128c3ad40398046 0x89e2aa8d3f0e16 0x126455d8aaf1572 0x89c579430d8606))))) (q (q (q (q (w 0x2e7a113caeb15ea 0x250c48085cf1c3e 0xbbc13483e901ae 0xc3417e822705ea) (w 0x16843b887870ef6 0x121c23f88810ece 0x12fc0128905192a 0x126455b42279142)) (q (w 0x23c46c68064861b 0x387c3e280b5173e 0x1fe42e788171036 0x4944a180191202) (w 0xadc13483e901ae 0x17fc4828c951102 0x11fc17782f50676 0xf9406b801687b7))) (q (q (w 0x5841ed846315ae 0x53c55b8af101e6 0x11fc456888109de 0x293c3008025120a) (w 0x25dc19d8a4517a6 0x22dc52180d31496 0x132464a81830cba 0x168418688a1098e)) (q (w 0x1fb4113848709ea 0x12fc483803909e6 0x2e5c4838b290046 0x35e4838b3b120e) (w 0x89e24684c1154d 0x35e01c802301ae 0x121c1f6890705e5 0x380c30542f3897e)))) (q (q (q (w 0xae45cf823d06be 0x2dcc678833d198a 0x36e44d08129137e 0x25dc6b083b700a6) (w 0x2bc4300899117a6 0x293c5228a4b0f12 0x21456b849901e6 0x121c5398b7f156e)) (q (w 0x241c01284f509e6 0x197445183ed097e 0xe42d082f310d6 0x121c01288810f82) (w 0x2cec06b84bf0046 0x123455b4085920e 0xe4483808501af 0x2164838b970046))) (q (q (w 0xe941d182271675 0x8c4838039010a 0x77406282168073 0x24c0e583290392) (w 0x2862042c6d10fea 0x378c1f440398072 0x56c00b80e115ae 0x228c594813301a6)) (q (w 0x3a840c1818f0456 0x17fc64a847f1e72 0x2dfc3288629004a 0x37fa062c881120e) (w 0x200c38087091d72 0x27ac51981470f6a 0x17c1e68949125e 0x2b5c0298e2f00b2)))))))) (q (q (q (q (q (q (q (w 0x2ca47ba88a305fa 0x130c2608c0915e2 0x2cec236848b08d2 0x2dfc2d08813018a) (w 0x13d427984bf16c2 0x270424389070bce 0x2f4c52789910c02 0x2de45258977148a)) (q (w 0x21ac4598a431566 0x14e314888d0ca2 0x32540c78ea10455 0xe40298f2e80b3) (w 0x2dca029c0231206 0x1d3472d87550afe 0x16bc4518ad7192e 0x27cc29080511426))) (q (q (w 0x4a406e8b291eea 0x4cc5788c7d02c2 0x12640798f95192a 0x241c3438ab71676) (w 0x9424385ff029e 0x22046ed86510c52 0x12344838ab6818b 0x29143008bd3018a)) (q (w 0x21ac44688b3149e 0x240c02986511bb6 0xe401184f5097e 0x2cec2608b288047) (w 0xe8c1d289070073 0x2902011ca190046 0xf941f1890301aa 0x10f479740539102)))) (q (q (q (w 0x240c58b40238046 0x3e421784d2818b 0x89e1c8865d01ab 0x56411384f51c65) (w 0x197443980f9085e 0xedc76b8626844f 0x293c1c983350c02 0x177c0448d688457)) (q (w 0xbbc05587eb06ee 0x226240818f08fe 0x8c06ac39101a9 0x2b400c8d0a847b) (w 0x34ec055858f1ede 0xbc40cb818f0326 0x11fc24082f505de 0x1db477242f394ea))) (q (q (w 0xbcc11b884f0a2e 0x2bc45278c131942 0x125c24a88b3156e 0x89c095823d090e) (w 0x2ca401c84c70992 0x21cc07c842f02b2 0x12fc01289070046 0x27141158504847b)) (q (w 0x10bc0ac88b309a6 0x8c115c87301f2 0x241c5d28b7f14e6 0x20945d042f387da) (w 0xd0419e862d1746 0x26fc0948b9f070a 0xedc0ad82791a76 0x180451d80ad1d42))))) (q (q (q (q (w 0x294c6b283ab1446 0x293c79c8d09024e 0x2adc5788b3b1486 0x125c24a84891166) (w 0x8f41f682f3090e 0x29cc5bf8a75174a 0x5641da84ef029e 0x8c43980f9085e)) (q (w 0x8f625f8025120e 0x1c141e18951134d 0x2ac05688d90486 0x11fc0c782e305de) (w 0x131c21784bf19de 0x37b2179c3ef0722 0xbf657b8add170e 0x284c67882c70fe5))) (q (q (w 0xc361d5862d081e 0xeac5c38ded0901 0x2cbc57b862d19e2 0x1fd44708ac88677) (w 0xb0416380ab12a6 0x264c5098cf11afa 0x12040c78f390c5a 0x134a160c47f05ea)) (q (w 0x35411542c78722 0x2e6c5be8a6f0046 0x78c1b840d5847a 0x2b46a780ab0d7e) (w 0x354c46c8eb10a2e 0x90c56a884f10c6 0x328446082f3046e 0x145ae8b7d098e)))) (q (q (q (w 0x9e45cc808f0032 0x12fc4f881271402 0xc34750835683c7 0x2c9c45183ab1aca) (w 0x28040ad812903c6 0x49c4f88c130c02 0x22cc5778b39149e 0x121c24a8489156a)) (q (w 0x53c11e8b9b01aa 0x5641da84bf09de 0x8c43980f9085e 0x19746ed40d5804a) (w 0x1c7c6828b9e83c7 0x24145d180990f8a 0x62c256823713de 0x2cec4df8c1f0a42))) (q (q (w 0x25dc35689631c22 0xe441c98c1317a6 0x2914525850f1086 0x2dfc45984d3149e) (w 0x37bc5d28b6114e6 0x21cc07c842f02b2 0x13d40fd81f50046 0x241c0f180d509ee)) (q (w 0x240448386e881ab 0x342475082c10946 0x284c15183ab1146 0x78e547899308ca) (w 0x103c20a82cd08c9 0x17142e38946847b 0x256c32888730456 0x10bc13f815901f2)))))) (q (q (q (q (q (w 0xb36198813484ff 0x9fc6ed430d84a6 0x1a1a1abc0d50046 0x15f42bf89010de6) (w 0x242c4128aaf0ff2 0x78c55e8abb1f36 0x8f42ad8283120a 0x53c1d5862d1426)) (q (w 0x228c31480250bfe 0x1ab4290896918a2 0x31ec02881290266 0x2f4c313815b1952) (w 0x293c5228a230c02 0x12246ed88b31486 0xd5c2438497092a 0x21cc1da84bf09de))) (q (q (w 0x10bc06a865102b2 0x25a211ec02301f2 0x19446ed84d30722 0x8c07c842f01aa) (w 0x78a1abc23d09ea 0x53c4838def095a 0x1dc43a2438589de 0xe1459d8b41167e)) (q (w 0x103c20a8465054e 0xcf434883d90252 0x282426786b30682 0x3ee4708818b137a) (w 0x288c6098bd308be 0x290c5278a450a1e 0x22cc1c788410726 0xfb44518ddb09a6)))) (q (q (q (w 0x8f40fb84f506ae 0x179c328895b03b6 0x13bc0a780d50c52 0x5641da84bf0bfe) (w 0x8c43980f9085e 0xc4a011c903004a 0x2f3c77b40d58fea 0x76e4358781116a)) (q (w 0x2eb457d87831261 0x25b45da87e30fd6 0xd5e2568ac0847b 0x6ce0fb80f30365) (w 0xfa47a18deb08c5 0x2b041c2c9f1037a 0x25bc0c186ad0366 0x325425383a51f66))) (q (q (w 0x13044598b45149e 0x13bc0a78b331606 0x10f432e8025097e 0xf6e0118bb710d6) (w 0x2b0478b84bb11e1 0x3e547d68ae088cb 0x2f5c30084650376 0x2e9c3eb8597149e)) (q (w 0x19745ce8025097e 0x8c5db886b087a 0xf6e6ae83db0746 0xc4c5a28d5515f5) (w 0x1adc362848d0932 0x121c4788ba708ca 0xe161d2838488d7 0x584057801b1ce1))))) (q (q (q (q (w 0x3cc24c81b10b3a 0x60c1c28ac10da6 0xe94350860112de 0x22cc5a28a4f192a) (w 0x2c0c26084c70992 0x17fc277814f1666 0x945c58a7d097e 0x1ab427a84f1090e)) (q (w 0x2be0118bb710d6 0x8c012846b07b5 0x7dc1ab41b1897e 0x1ab41158b4511e2) (w 0x134c28783910726 0x2e2c53e865d1166 0x3e40ac8023004a 0x11d46b9835790e6))) (q (q (w 0x8c0d88b1909de 0x3c74337891a870b 0x218c13583770c86 0x309468c818f10ae) (w 0x11f423f832b0652 0x358c17a808f04f2 0x27c44f9831313be 0x2d1436486d10d7e)) (q (w 0x12244788ac115f6 0xe142438497092a 0x13bc0a781b11632 0x9453f84bf0bfe) (w 0x3a520d8c023173a 0xb9c185830f04aa 0x2eb457d8bb506d2 0x16747b787f50fd2)))) (q (q (q (w 0x11fc4d582e30626 0x293c1d28ea11336 0x131c26488b3168a 0x12fc5998b030982) (w 0x10f43e28b8b14fa 0x165a12acac1176e 0x1f5c23385070082 0x7ec27b8e35174e)) (q (w 0x2b8411e81f103ea 0x9541f683a30f82 0x29f425f85ff029e 0x1f145ce80251716) (w 0x19740d888e711d2 0x8c5db886b087a 0x1f5c79580868083 0x6cc05985ad0036))) (q (q (w 0x60c7ca8161035e 0x293c64a860112de 0x132467c88b3168a 0x2ccc58184c1098e) (w 0x19745c58a7d097e 0x8c5db886b087a 0x1f0200dc0f303ee 0x8f4570801b0746)) (q (w 0x197421e804103ee 0x2e7401284bf176e 0x10601181b111d2 0x10346e9822910f5) (w 0xe8c2238b891e8a 0x3574020408787da 0x584621894c8083 0x20741f480e103b6))))))) (q (q (q (q (q (q (w 0x2ed4570877b1bd6 0x3dbc3f48017175a 0x25dc0c1831301a6 0x26ac3008bd3190a) (w 0xe944f88ea108fe 0x293c5228a4b192a 0x13244598b451486 0x2ccc58184c1098e)) (q (w 0x1f140128b8b097e 0x8c5db886b0cba 0x15542198960802f 0x2dec5d881290cd2) (w 0x9245fb8565082a 0x25545da891b1b4e 0x16cc2db8bad15f6 0xc4c7b787f50fd2))) (q (q (w 0x13bc750847f1356 0x23a43e28025097e 0x197427a84f309e2 0x8c5ce88a9176e) (w 0x16540dc8a3e8167 0xc4c79d85f70d56 0x1fd442486f50df6 0x122c57d8b2b0fc2)) (q (w 0x2b840598b451c6a 0x53c00b83a30f82 0x29fc25f85ff09de 0x239c4748b9d004a) (w 0x13cc27880230362 0x183a059c04109ea 0x205c29385d50682 0x25dc4a68ef7103a)))) (q (q (q (w 0x75c0568bd3190a 0x35840558a451496 0xc4c3bd819b116e 0x1fd41778bad176a) (w 0x11fc4d58e0b0fd6 0x2d1457d8c95074a 0x2b0424680f30932 0x12fc5db865d0166)) (q (w 0x9453f8b8b14fa 0x6c447388e90f8a 0x13d427984f10046 0x37ac40f40b38082) (w 0xf1c5d840d388b2 0x2b845fb8e6516f6 0x2eb457d886f01a6 0x30941898f6f0fea))) (q (q (w 0xe944f88ea11356 0x2ccc2608b45192a 0x8c01284bf029e 0x12fc56080870f8a) (w 0xc644568023004a 0x17dc45e8642810f 0x309418e8313103e 0x26ac02687f51a32)) (q (w 0x2bec64a83a508fe 0x21c2468499168a 0xc64488890f12d6 0x53c02084f10166) (w 0x2e7401284bf09de 0x10601181b111d2 0x38c43eb84f70131 0x62c11585a713de))))) (q (q (q (q (w 0x134c2878dd51f72 0x8c5b78b8b14fa 0x2f4c5278c1301f2 0x22cc5258977148a) (w 0x1360ac865d10e6 0x1f843fa8ae50625 0x12545608afb1656 0x38145a2804d092e)) (q (w 0x19744598a4f1826 0x1f145ce8025176e 0x11d40d888e711d2 0x2c64439815909de) (w 0x1066ae80230082 0x13460f871f1f71 0x304c07c887d175a 0x22cc5228bd3149e))) (q (q (w 0x220423a8b1902b2 0x2edc32e886709de 0x21e011804110ea 0x103c20a8d9d0195) (w 0x246c59982010bba 0x23400c808905e6 0xbbc189858f0156 0x27c40c789f305ea)) (q (w 0x2bec02881291d42 0x1254313815b1582 0x11fc04384f5092e 0x18047028b450902) (w 0x3e44598a4f1826 0x11d45d6865d02b2 0x21f44728bb71632 0x213c42388751102)))) (q (q (q (w 0x13bc0a7804110ce 0x2dbc53f8b8b097e 0x1192020c023004a 0x2260118087804a) (w 0x2bec5da836d1f09 0x1fd43f48ae1175a 0xb8c1898f7f1ede 0x11fc4d58ea103ca)) (q (w 0xe8c3e284bb192a 0x4246f583e2811b 0x2661d1856b0886 0x2b8471a81f10479) (w 0x239c12a808d0132 0x22cc527899b0112 0x17fc0a78ac10976 0x19443148025097e))) (q (q (w 0x2edc446886b087a 0x32a2044c0410046 0x23c435688b318be 0x236446886b0ca2) (w 0x2ce57d8f2b0fad 0x6c11e8ae11eea 0x10f43288025011a 0x8c5db888d10d6)) (q (w 0x22407981f70082 0x6c25c80b28037 0x10f4328808903ee 0x8c5db888d10d6) (w 0x10f41ab401b8082 0x8c00d8b19176e 0x2243e2804c8113 0x2edc21e801b1632)))))) (q (q (q (q (q (w 0x7dc13f401b8046 0x6e6ae801a8113 0x3e52059c4bb0131 0x89a069c129031a) (w 0x21d45db80410266 0x62e01188811632 0xc4c20a87f512a9 0x120423f89ab03ca)) (q (w 0xe4c26941af9d42 0x53c56081af168a 0x211c4278025097e 0x194427784750c52) (w 0x62c59980f90082 0x21d45db88811632 0x224011801b11da 0x2c6443a8bb70082))) (q (q (w 0x226011801b1102 0x2d5c4ef8d850625 0x358c1b889f1101e 0x2b045a289f31a22) (w 0x7dc1c98b7b15f6 0x134c7dd87cf03e2 0x238c02687d704fe 0x2ccc5d3808911ca)) (q (w 0x112c5d680f90316 0x21f45db8b1908ea 0x13bc00d88751102 0x8c0128a7f097e) (w 0x2ba00dc0410ca2 0x9400b88f10d92 0x13c424380410ca2 0x5e00d84f509e6)))) (q (q (q (w 0x1fd45d6856515f5 0x229c1898bb11ede 0x11943e281af1356 0x2b841d184bf1d42) (w 0x2d32026cac10132 0x1c045d88cb1114e 0x45958bad0402 0x2bec04388e70fe2)) (q (w 0x11b424584691812 0x2b840268b450986 0x53c00b83a30132 0x29fc25f85ff09de) (w 0x121c2f38629004a 0x290c55989c109ea 0x22344598a4f0c02 0x1944435801b09e2))) (q (q (w 0x8c5608bb70082 0xc4c7428b32802f 0x2d143f087f50266 0x1224046815b15f6) (w 0x5c58c80f9092a 0x121c01284bf1582 0x22cc527860109ea 0x21ac00d84f1111a)) (q (w 0x8c5db80410ca2 0x20741af85c2802f 0x2eb47bf877b15c2 0x1fc43f08b3308fe) (w 0x4cc3eb83a50f8a 0x384458c8afb0252 0x2d14046816118fa 0x3cc24b84991f2a))))) (q (q (q (q (w 0x2f4c4bb8017091a 0x291452586011322 0x22344e088b3149e 0x9425f8bb710d6) (w 0x10432885e70046 0x13d427984f1090e 0x8c6b840178036 0x176c2e04017802e)) (q (w 0xc4c356852116f6 0x294c6e889630cb6 0x6bc7508d111ac6 0x2b0457d8b4517a6) (w 0x125c24a8489148a 0x112c5d68b331166 0x21f40c58bb71632 0x213c42388751102))) (q (q (w 0x121c278801710ce 0x18a42f386510036 0x8c53f80250082 0x350a00bc14f097e) (w 0x15bc4e3401b90d6 0x10632e8ba48047 0x6247b686930c11 0x24bc4b38e2908e6)) (q (w 0x54419981fb132e 0x133427f84fd0256 0x2f5c5e983f507e6 0x293c5228bef136a) (w 0x197400b801b1486 0x1361cc888f10d6 0x7d40fd81ad132d 0x13fc27e839b0666)))) (q (q (q (w 0x2f5c5e982590692 0x290c5278a4517de 0x194400b801b07b2 0x13f2043c13310d6) (w 0x2261b68789166a 0x35da046ca5715ad 0xc0c0ea40998046 0x626270840c815f)) (q (w 0x62e0c986b90d8d 0x3ed20d6c7cf17ed 0x11ba0d7c05b00aa 0x56457e41b186c2) (w 0x11ba0d9c8b30036 0x27141b084ff03ea 0x9a477241d59ad6 0x13f41b48af10a2e))) (q (q (w 0x2cec527876d17ae 0x21c026801b172e 0x2dfc5398b2915ae 0x22425d802516c2) (w 0x21e00b865d0b42 0x21c2d080890119 0x5c25d8f2f0cba 0x28644838ab7120e)) (q (w 0x230c462883c810f 0x2dcc0b58ad683af 0xb1c5d24201973e 0x7545d242279652) (w 0x5c5b08b7f14e6 0x10602080f902b2 0x21c48189070b42 0x2afc1d18908810f))))))))) (q (q (q (q (q (q (q (q (w 0x105c115cb1715be 0x157c21e842f0872 0x582043c903010e 0x2f9c7bd41af835e) (w 0x8f6435801709fe 0x293c5f78601035d 0x223c32e8d271486 0x9567b28864835f)) (q (w 0x24043ab874f0af9 0x15ea13cc8a3082a 0x34213fc5830b96 0x2c3c2d083a31d52) (w 0x4a44b489071742 0x223c4e3818d1f2a 0x24d411e84ff1116 0x5c6ed865d087a))) (q (q (w 0x21e481808703ee 0x21d458b40d19102 0x21c4838320858f 0x241c0208ba285e7) (w 0x241417988ad1432 0x2204163404181a2 0x10f421780c481a3 0x10bc21e80d0818b)) (q (w 0x35cc020c0870082 0x212455289de810f 0xda457d8269024e 0x12ec5a287d7074a) (w 0x2f5c560804d09fa 0x6c11e8a4f03ee 0x29f400b8b331606 0x19744568b6f1716)))) (q (q (q (w 0x3aa2026c041010e 0x13fc6d089c701a6 0x2cc56081f7047a 0x197400b804d0746) (w 0x1f5a026c041010e 0x13457080d18112 0x10404380170cba 0x7d40d887d6809b)) (q (w 0x29f400b8d6b047a 0x3e432e8b6f1716 0x21c0268b1902b2 0x1046df404d8082) (w 0x34c0ea8bb481a7 0x220458c815901f2 0x5c043865d009a 0x1045b78b8b14fa))) (q (q (w 0x13421e8d72809b 0x9ac01f40418082 0x1b8c321403f80d2 0x6e401f404d8bee) (w 0x1fcc2d985b714e2 0x63c04780ab06fe 0x281417782f51612 0x27c423f8ea10902)) (q (w 0x78a01fc12714c2 0x138468489f10296 0x63c6f487f2810f 0x11fc240858f05de) (w 0x162069c12713e2 0x1661d188a309c2 0x2e1c57687d915ed 0x11fc1a889008363))))) (q (q (q (q (w 0xe7400141b989c6 0x6f477e8e168007 0x7561d2811b0212 0x78e0e480bd0389) (w 0x17541f98e6313d9 0x109a11ecdc50a52 0x293c5f78bd71c12 0x21ac00b8f7b1486)) (q (w 0x293c1258cf4858f 0x5644358f7b058e 0xc92125c39101f2 0xb1e047830106a2) (w 0xbce0478f010601 0x76c4a684790479 0x2f4c5218bef111e 0x25dc40e8a45190a))) (q (q (w 0x1d0a11ec01b1496 0x1dc4010854f1b46 0x2f8414b8161035e 0x288c435865d1d72) (w 0x29145e98a4f0c02 0xfd409583f304b2 0x275c4478a4317de 0x30242f482ea835f)) (q (w 0x6bc0eb87fb0e7e 0x21ac32e8eb9052e 0xfcc5228bd3136a 0xf341cc83f50256) (w 0x133404d89851256 0x26e4478a4317de 0x2bc20d7c905165d 0x289c59141d786d2)))) (q (q (q (w 0x1e1c3b68f6f1642 0x6c45b8ce11776 0x140c4e38c2f1ef6 0x197400b881303ae) (w 0x241c0128f2f10d6 0x75e2d08041090e 0x22047a18fb11345 0x75c175c5fb052f)) (q (w 0x3cbc45684ef029e 0x125457b41d7920e 0xc964828321962a 0x8221a8c1d70082) (w 0x297c125812f1a36 0x2da407c841d0c4e 0x6bc4828b7f162a 0x140c5218bef120e))) (q (q (w 0x18044bd801717ae 0x197443581b3149e 0x75c1a883031e5e 0x86c00f8be2835f) (w 0x22ec22f812f0256 0x3e420e862714be 0x17fc0a78b7f161e 0x19744bd886b002e)) (q (w 0x25a479789070413 0x140c0d78f9106c2 0x2f5c609860117a6 0x290c5278a4517de) (w 0x21ac32e80170366 0x34320d7cf2f03ae 0x31141f48ba10fa2 0x17a43d881d511e6)))))) (q (q (q (q (q (w 0x1b443048d3b0bca 0x2d841d288810d5a 0x75653a8a7316fe 0x34ea0ebc77b0479) (w 0x75c5cf8f6f1bea 0x8f65398b611556 0x23cc1a8c2931741 0x210c45083f303aa)) (q (w 0x182469d8b970bca 0x8f435686d11952 0xe9444083b510d6 0x2f4c5218bef111e) (w 0x197400d8a45190a 0xd4436b41d58b42 0x1fdc1178c2b0692 0x23ec7208133105e))) (q (q (w 0x2e5c7d9848511ee 0x1afc0cb8ea119ca 0x7542c885990eda 0x29cc1d28881034a) (w 0x2f4c5218ab317de 0x204c32e801b148a 0x2ab20eacaf10b42 0x207c3c482371ace)) (q (w 0x22b40a7846315ae 0x2ca44478b7f16c2 0x1dec3e78330845f 0xfd411b8271173e) (w 0x754070815107d2 0x22040f88af1045e 0x290c5f7888f074a 0x2ca400d8a4f1322)))) (q (q (q (w 0x241c17585a10cba 0x75601288ad029e 0x2e8c117c49d03ad 0x3b947b78381173e) (w 0x2e5c56b82370eda 0xe4412588bb15e2 0x29cc07c849514da 0x2ca45878b6116fe)) (q (w 0x29145f78c13120e 0x7540d98a43149e 0x6bc0fa81fb09f2 0x104243801709de) (w 0x94797886b0cba 0xda45ff86ec835f 0x5c0208af10932 0x1fd46d78fb283ab))) (q (q (w 0x8c415a423d9102 0x1a342aa857305b6 0x17dc02681b90c92 0x8f469d86e31c6e) (w 0x4cc0288b971142 0x18047ca81610252 0x6c1348a4f16b6 0x17fc55b8b2915ae)) (q (w 0x22040128041090e 0x5c32e8d4d074a 0x16840ea829701c2 0x3cbc45681af120e) (w 0x1361ac814f09de 0x6e600d8223116d 0x13428189c7185e 0x241c2d0881303aa))))) (q (q (q (q (w 0x6bc797865d002e 0x2c5424b8abc809b 0x1040d7804d120a 0x2fbc1048aa683ab) (w 0x2f4c3008c131486 0x140c1b08f91148a 0x19740d98a4f17ae 0x2c3a104c01710d6)) (q (w 0x241c0ea8209092e 0x6bc7978041009a 0x7564838dee809b 0x3e02026c1af009a) (w 0xeac24087c103ca 0x353456b41af9102 0x3cbc32e80170b42 0x13427081af120e))) (q (q (w 0x53c0208487004a 0x3dc0ae881683cb 0x6f47208af11556 0x25dc0a9871b0bf6) (w 0x29145258991190a 0x1643c488b7149e 0x13e46f7808d0b42 0x241c0d781e503ee)) (q (w 0x13bc0a783b51102 0x21ac32e88ad0bfe 0x138424088a31e5e 0x1341d58041090e) (w 0xc0c1924059804a 0x1b446b18ac881ef 0x228c48288f10642 0xeac2708ea113e2)))) (q (q (q (w 0x3e44c64153890e 0x241458a833b05fa 0x3dc0d8815310fa 0x197445684ef029e) (w 0x35f445183ed1e5e 0x3a8402c80250902 0x121c02683ab09c2 0x2ffc4ca40f78082)) (q (w 0x2bc20a9c49506d2 0x21c3148153120e 0x13bc24388ad004a 0x13402c80f7029e) (w 0x104797865d10d6 0xfc5624087802e 0x3e46af8f7a807f 0xb04094803f02b2))) (q (q (w 0x3dc6a680871982 0x5c277814f1d42 0x19744568041090e 0x228c0128f2f10d6) (w 0x16402684e10756 0x2c3c24b8ab6807f 0x164020803f120e 0x8042ed8d84807f)) (q (w 0x1b443fa80d30396 0x28ec69d808b10fa 0x49c6b18a5313c6 0x241c587849515e2) (w 0x10424389f11d42 0x13846be88a3004a 0x7c402c804d0756 0xfe01f81d5007e))))))) (q (q (q (q (q (q (w 0x2bc4026c48b18a5 0x3c8c4d240598082 0x86451d82c70fe6 0x2e5c19983590136) (w 0x9641f985031f22 0x293c5528bef17ae 0x223c00d82691486 0x2dfc5398ad70732)) (q (w 0x69459d8b2916c2 0x5c32e804d1a9a 0x241c2d080590a2e 0x3cbc01f8041090e) (w 0x28ea043c0251102 0x9a410c8aa505e6 0x2d845bf8ad70136 0x25ec0d28b3b1652))) (q (q (w 0x21c32e8a4f0c02 0x140c7c8835906c2 0x1640dc8a4f17ae 0x16844098d4d009a) (w 0xfc797865d002e 0x1042438881120e 0x1f140eb8b9e809b 0x29cc5b088f11c16)) (q (w 0x31141478bd080b3 0x2e7c3bd87c70a52 0x17a429087b11e4e 0x1afc30486071a76) (w 0x54409580590d5a 0x118c1fa83f304d2 0x1cac5f78bd3190a 0x2bc45218a450a2e)))) (q (q (q (w 0x122c447801b0732 0x16845b08b7f14e6 0x7ec27c8b3b1652 0x2204483804d03ea) (w 0x121c00b84ef029e 0x21ac32e88ad0082 0x69401f80251e5e 0x2cec2448b0e809b)) (q (w 0x1040268087920e 0x3534046404d807e 0x3cbc32e80170b42 0x2204483804d034a) (w 0x33a2069c041090e 0x7ec0fa899702aa 0x38ac5398b7f16c2 0x3de073804109f2))) (q (q (w 0x1f1c2f48d2b1bf9 0x16120a9c6090c0e 0x3dc0a980e11ca6 0x32144bb87b1173e) (w 0x28f45eb899117a6 0x29145258d3b0e56 0x1b4435f8af1149e 0x424588b70d5a)) (q (w 0x29d45b08b7f0f12 0x2342d08a571676 0x34c0f881fb09f2 0x53c44083a3120e) (w 0x121c00b85ff09de 0x21ac32e88ad0082 0x69401f80251e5e 0x642000c04d1146))))) (q (q (q (q (w 0x4043404d8dca 0x2cea000c03f0082 0x4483804101ae 0x2bc18f4001807e) (w 0x281c115403f89c2 0x105c01f8b430916 0x2d0c0298992807f 0x3141d1803f091a)) (q (w 0x10e4217843d0abe 0x53c00084170846 0x35cc000c041090e 0x46c08489de807f) (w 0xdc404b8eba80a7 0x37d438780151d42 0x75c6f58bad1ede 0x38408d810900a6))) (q (q (w 0x2ccc1d28b6f14fa 0x22040d284650f8a 0x7140c98dea810f 0x22041d2808707d2) (w 0x23619b8f8c810f 0x207440b823714d2 0x118c3c48dd307c6 0x7c40fa808715c2)) (q (w 0x2f4c4bb85031f22 0x29145258bd71322 0x1f1400d8369149e 0x53c36484650fae) (w 0x104243801709de 0x22b40d283a51716 0x2204466803f0cba 0x2e9c0008afb1666)))) (q (q (q (w 0x14c14b40878002 0x13bc0a78087024e 0x21e000803f115a 0x1a244e8855d0a59) (w 0x17dc3528a0911b6 0x39c18d860b0d66 0x3a8411083ff0bd6 0x37d438783130d1e)) (q (w 0x17fc0a78bad1ede 0x6941d28b6f14fa 0x22040598ae1119a 0x2be10c87d70d92) (w 0xd8c0d68dc513b9 0x2eb40578c80818b 0x4240298479018a 0x22b4020848701c2))) (q (q (w 0x7ec0fa81f110d6 0x29145e980171a9a 0x205c52789911ace 0x292c4bb881d0ba2) (w 0x11943e2865d116e 0x1e241b188cd034a 0x2cc570803f0fae 0x2be0008881010e)) (q (w 0xfa411b808d057d 0x25dc40e8817015e 0x2914525899117a6 0x1e240fa88b7149e) (w 0x11943eb87c51a9a 0x2e2c0208487002e 0xfc32e81a5074a 0x2cc5708363119a)))))) (q (q (q (q (q (w 0x2e9c0008881010e 0x1afc6ef40878002 0x277c0c58461011b 0x49c28b884900a6) (w 0x2334440808715f6 0x10424384ef029e 0x192043c3a50002 0x1f145d6801903b6)) (q (w 0x2d9c7d98b93024a 0x8f45ce83130d6e 0xd641b08133025e 0x140c7c88f9502c2) (w 0x2f5c3008bd30066 0xa5c00d8a4f148a 0x13bc0a78b331606 0x9a40798b8b0bfe))) (q (q (w 0x2ed40fb8d4d15c2 0x24445db865d122a 0x2bec00b84871102 0x1040438ac10932) (w 0x35345708f750002 0x2ed44888bb70cba 0x2bec0fb8017122a 0x1040438ac10932)) (q (w 0x1960008ba70002 0xf3404d821b188d 0x2e2c53e8c7706c2 0x1f84189868f16de) (w 0x2914642851708ca 0x13345278bd71f22 0x5c4568b0307e6 0x1dec45b8a4317de)))) (q (q (q (w 0x2b043648e0b175a 0x122c57d8487091a 0x10401288810fae 0x2ccc1cc803f0cba) (w 0x21e0008065168a 0x29f427c815103ad 0x3e4423287c516de 0xfd42668a4f17ae)) (q (w 0x290c5f788ad1606 0x382c5d6877b116e 0x121c2468ac10d92 0x22043eb848b15f6) (w 0xfc32e8041004a 0x2ccc0328b450732 0x21a04dc0170002 0x197400b809b1a9a))) (q (q (w 0x3532043c7d7007e 0x2cc5708e3503e2 0x53c36487d7010e 0x123456080170bfe) (w 0x1040328b451102 0x2e9c01f865d0002 0x46b8403f8002 0x24ac12b8eca80cb)) (q (w 0x31dc1b783611996 0x24547068bb50ef6 0x2e2c53e8ba71e2e 0x4bc24b815916de) (w 0x3e400b841d0256 0x19740208b19004a 0x1940008b33176e 0x8bc5da4087807e))))) (q (q (q (q (w 0x6cc48a8e0d148a 0x7ec27c8ba71e2e 0x2ccc1c8808703ea 0x2dbc5c58a7d002e) (w 0x9424b887301f2 0x1974020803f1632 0x21e0008065176e 0x9ac3f98d5301a9)) (q (w 0x71c1b8819313be 0x49c5d38f17041a 0x294c1bf8ac10116 0x29fc2438ae1010e) (w 0x2bec24b8ac1004a 0x2c642448b45092a 0x21e0008041007e 0x27bc7188337028d))) (q (q (w 0x35341b683c315d2 0x9340b5877b1a3a 0x3c5c48a8e0d176a 0x2dbc5c58a7d174e) (w 0x291432e802501f2 0x292c4bb89911826 0x3dec5278bd71c12 0x2edc043815910e6)) (q (w 0xfc58c849700ca 0x5e00b80010082 0x14c57d84991581 0x2e247a283f104d2) (w 0x11d42af8ae1176e 0x400b8439087a 0x62778041090e 0x18bc31886950db1)))) (q (q (q (w 0x21c412983f8802f 0x3a844f88ac8807f 0xeac2708f6f1bea 0x10646388a3095a) (w 0x2f62029c2a71011 0x7b4249406581e2 0x221c46983a51346 0x198c2ac408784d2)) (q (w 0x2841bf83008137 0x3160ee8217015f 0x522069c26d1e4d 0x26b47608cb50f32) (w 0x356332887908b2 0xe7a06bc7df1519 0xecc35e40e78be6 0x222c62b40f38952))) (q (q (w 0xe64260825881ef 0x1724518880081f3 0x398c14883f68213 0x15343bb87468237) (w 0x8445d3412b911a 0x17d42f981a2825f 0x221c25d856a828f 0x324413e4149823e)) (q (w 0xf941f384b7037e 0x3a320a8c11f110e 0x65428c4153919e 0x13410b809d03c6) (w 0x2dc45d2409d873e 0x16ec01e809c82ab 0x231c36788f10c4a 0x12bc451888702a6)))))))) (q (q (q (w 0x111425d8b55023e 0x5461d1814902a2 0x231c367825511e1 0xe8c44388a30976) (w 0x47c49d815182a2 0x10f421d8a8282bb 0x2b2c21f8a8a82d7 0x77c0a5416b82d6)) (q (w 0x62e25d83e48297 0x321c133827b0a35 0x309c0d181c88323 0x317405e86cf0976) (w 0x13c08f81e109c2 0x17cc73f8756809f 0x13c74f815d10b6 0x47c49d855b0322))) (q (q (w 0x228c1d181690296 0x9e442d815c809f 0x31c05f83a31d3e 0x216c4108900817b) (w 0x8a41f481bf0c4a 0x221c05e82b10f56 0x228c20a8149023e 0x189205ec0a10746)) (q (w 0x2f437485f30d3e 0x85c05f80c70afa 0x47c49d84af110e 0xe8c0b4814b0cf6) (w 0x27c04f1146 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,10967246626514936306703003272402223108),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,866661395011171209219940794390),(13,13872496527368710979639),(17,11843354695755415355448),(18,2056277),(21,1121523313090568348),(22,7969822190145161576581),(25,71031291763858686661066901),(28,1008908583326720063),(31,93091014645396300601139245),(32,631423172960140113071825985670),(34,13208400238713586335751),(35,402935199927678033831049313829120431693860),(37,968374536876777616),(38,77078245363381793302241437),(39,190834482588176821508687065883299429769027522105942162),(41,9408924972108949676201),(44,102856289108443497770375369177798815344730959508635510370994389008),(48,54503702640835042062978554688285376516),(49,9740205143287027277828),(50,762606125262424594248332714009),(51,7969700589106730508421),(56,604184865318429923084078465157),(61,756688309946753156),(62,40878710350326970631920519491712385170),(63,900812294115631236),(64,2056341),(66,4543767364669457277367012667097236),(67,5172623585253829603194682287136902),(68,299615644908385864837321130025),(70,8154379717719553712275),(72,959367887847833757),(74,71031291763858686661066884),(75,918828892655034500),(76,20106967047808771355375838379322482729),(77,1035947225736978631),(78,7040623873270508133102143765369194779393983653124045967469671928567070852),(81,4990039804325714370577877165088902),(82,113945612398711187842842662),(84,9224218816401005355167),(85,95668115996806),(87,56826376489898645969313925),(89,9372044968370992652445),(91,29233489522750069109102477161628479718023365828614),(97,8560230603689764896913),(98,304924906046613272717538963788144468754565),(103,9187586560124268126361),(104,36573252963067570082480169),(105,1058471819668201641),(106,616568496435084995077451620504),(107,9003069581441411424420),(109,8560118005452542083217),(110,117661972979867),(111,3732416506929425325266455986593936),(115,619044377583661504539022426290),(121,4543787171710048949956116472823955),(122,693273021061321341265286209541),(123,13872496542763753201720),(124,93696215524048504420229145),(132,33854018603800831694340102),(139,8449599696438547390597),(141,534975390778131298882832110463589650841604),(145,6641530511650326749316),(147,102815948365981),(149,108203325431499792375685158),(150,1764762774112797123438590556241924),(151,139648782508177),(152,887309743919513732),(154,299612924825269210624536494116),(155,10256632915856673923090),(156,10256777044239291965458),(157,959369535638675603),(163,959382731590189211),(164,959367338091946141),(165,963858841145106578),(166,4381530368342877960579801465110664),(168,42373767309695346677867121384585699485),(169,77078097897524392185446578),(170,1117015867252736089),(172,974901),(180,74356944617484283339317401),(181,864783497633407033),(195,36574175336292354722398233),(196,77078097640791172657332390),(197,9002839869819446337684),(198,3449113),(200,69823915650907828718575762),(206,986391685037916307),(207,619035913036677177452637946002),(213,841834288809837219202749177885),(219,1053962173263577112),(221,96718234826097956214775833),(224,8154240093486050418837),(225,463041866822576762110340137107),(233,11437427216151650689062),(241,8117414155484147122321),(244,123160269340827),(245,40545510826309376730891530528487579796),(246,1040434329870999715),(254,10625689396170474094616),(255,55617007930405251917725829),(257,869290396399902854),(259,55616823408919120069165201),(263,7121204404911619604625),(265,17114644582),(274,126941380519149862096740397),(275,614085966046458228170341916692),(278,609131485991122426983590600838),(281,41211017252701484382139467361456160916),(284,732891937394538163725098360867),(288,71032841529075849917472932),(295,107598235323386772274356229),(300,93696215524046854884311065),(301,6789217063576938913816),(302,72544293987523163143315619),(306,125907236135075),(319,65289890402512759688601736),(320,7969961814379738636420),(322,6789122479188067024985),(330,10846928735012546469922),(332,10847144912192706764834),(333,10847144912193109418018),(334,68310876637340193592213667),(343,100067035119783),(344,1035923583082487970),(345,7859159753297432559769),(353,3854113441943309170948760694587529),(354,257522660409556646080314417160),(357,421986027565990630776084689534263832797234),(358,2454438988526135712069999804194852),(359,13208332683068834390054),(360,4381495706021261492624337459609732),(361,968375087236694163),(362,36573843380488864300204052),(371,20106967047816327990312168550941532177),(374,8523251546599267180693),(390,2454438988526135712069999804194861),(393,139653681987788),(396,2040055),(397,1108009767241474229),(407,13909137799641668386848),(411,89464606297072073175277604),(417,126941269622481847776002086),(419,38552277319775392979926055206345834629),(422,125357748953229),(426,40546159957512831434937174097583816868),(430,96716463916148333211934761),(437,96716463925153882192453649),(440,986391133470040204),(442,35061247124807245331931161),(444,869292046204256390),(445,1085464828318040198),(446,137996830187545),(451,93091568025197764837482537),(452,40878649465946055039734006725991268486),(454,50476453453101349036695572),(463,75566940623005555088785586),(464,4650245762565425922575085990649413202125832196),(475,84628054283738580041015316),(476,2056408),(478,11363464596172608667668),(480,93091568025198314593091603),(482,93694961032856553415655449),(486,14462598659850004201478),(489,96716463925155532466528281),(496,846777897163456660),(501,609136323243927384943985213586),(508,93091568047718511887687716),(509,8449581680390569140357),(512,1144039653234778149),(514,1126025815689371805),(517,855785096552431766),(521,96718234826099057001668649),(525,11437445230550093045801),(528,89464680079549716725309476),(533,777445085235297868102293020698),(544,9408947469215358951590),(551,9408668240540568248489),(557,74357461333478982599090322),(558,125908779638941),(577,14794640053176776130566),(585,619044376439724661944037318790),(591,96718529974004236354453529),(599,959372835784401053),(613,93696104717478324525719593),(614,93696104717478324525588505),(616,869299743993495686),(617,36573252940546272940933140),(618,299616551565857086561465901081),(619,869299743725060230),(621,1148524020133961894),(626,4464598511229094789156),(648,13134568225872584286281),(649,9224471036123892121773),(651,1126034061019947165),(652,887298196832829572),(654,950348591616016516),(655,1022406185653944452),(661,11953868503918762827780),(670,1144000071621419033),(672,1026937276964864197),(673,954875284611965060),(674,1026932878649892996),(675,9039706330320982016163),(676,1026937276964839556),(679,179226167279687),(680,179227241021511),(681,6653437523476615024646991385231368),(683,14362935495),(684,15436677319),(685,15436792007),(690,299614134304675812642107269161),(693,9002857885317668872340),(694,73752592523266994701131924),(698,1040432681274597526),(710,15053020595190753755202),(717,128657491853447),(720,2089072),(721,732897077432204853901338656776),(727,9408938480159858057399),(728,574473094970082794893887996036),(732,959366238043398301),(733,9003078578194030895252),(741,128107467563177),(742,972894631594533017),(743,1080995317913796782),(746,1513254010118275088),(747,277323052425806752179342671878),(748,2454451367926048846944040179204121),(758,262469585527588075253608267780),(759,9076622342513851834518),(765,8264983617669610840213),(766,981902380739747986),(768,3547417),(769,107598235323379625314517013),(777,8560320693827207323812),(779,8707894648615906992292),(783,990910679573102740),(789,846786653983331405525146026057),(795,1148547113099509926),(800,631419243951203855224513175686),(803,193132549993065123368197554182),(806,12544240881519320178708),(810,257522661221276436268543426585),(821,8117526769666905841817),(831,1121523315103834265),(845,73752924452054386326274181),(846,8377477000597060416286307802914836),(848,8154447273364238590130),(849,3813553571473073569255707299168401),(870,1582208708279871308746537518120969),(876,192420910940190),(883,9408965504507206623407),(885,1008923978503233625),(906,299617156803692288304013049892),(907,126459139874987),(909,5030641754480161663230886806749332),(910,693273021061321334668216442900),(914,13134568226422339960868),(916,59155108477396037443650163092941979684),(920,73753182891143743537709225),(922,1062977070777794724),(925,567041524507777975106390261784),(936,9408897950512460669094),(943,1071984270166769830),(945,8781690628810659405990),(948,13134590743870720876589),(951,36573843258876828940935204),(958,9003096605238333579428),(962,8523427187535832834217),(967,132506655170756),(972,136904835653801),(976,2056421),(980,534847829968333896031388483717),(983,3481897),(985,107598678090285486655184964),(987,76775312972733532064891048),(998,107598678076773038304034867),(1003,112),(1005,108312365498509),(1010,69823915515782244624154758),(1011,604181237950387018668943917188),(1017,71333560125763489614766213),(1025,1648378493627318318),(1026,1835128),(1030,959370087072440467),(1032,1031427131153162388),(1039,102816686710948),(1041,2454429084098647435464511446089748),(1048,8707894644216182374533),(1049,64),(1051,972895731307683997),(1052,8560226109437932511365),(1058,131957436235947),(1060,73751411787513495148535941),(1070,402930214835841725045671472385083341873188),(1097,9002839869819446394941),(1098,31132238197548901095252000),(1099,8670816494189718904986),(1100,13872496543862660702281),(1102,135801967935590),(1115,1693419987324829752),(1116,1044962120432017571),(1119,1144013823168233604),(1128,140204578537635),(1134,42373970049603903888242681691306680466),(1135,8523364146487770816665),(1145,9076897091782297927858),(1148,107598567364772951415431204),(1150,89767132886386055603101732),(1158,628943362507443418936215150755),(1161,9187586551327168594089),(1164,139653682012373),(1166,14351864145614343290884),(1167,567041827846105093127747567750),(1168,14499438098204019703812),(1169,3449129),(1170,299612924825291730821897912352),(1171,792358398794670467272873009184),(1172,14794766178158820032578),(1173,14610172612439680614406),(1174,15089733908562725355524),(1177,4949474985118853765101300158201990),(1178,36573252963067569612496921),(1179,8449455562006669402260),(1180,74355727132375418508853392),(1181,8301994210404001357972),(1183,3252489),(1184,3318025),(1185,122606016749714),(1189,9003002018100078518420),(1190,7221379650771543236786418746949652),(1191,8523395679932774949014),(1196,193),(1198,74355837817345109728108678),(1199,73751264213560905203613829),(1202,93091568047717962198982676),(1206,36574175403855696256901152),(1207,3547421),(1209,76775054659769703767113875),(1210,3481959),(1211,3481969),(1212,3514697),(1214,96718234826099056733233197),(1215,1126034062026702957),(1217,3252519),(1219,3006759),(1220,7932955736791659724953),(1221,2080880),(1223,2353026940205645760928668862193700),(1224,3547433),(1225,1148520721666203798),(1229,3547437),(1230,9002857885317668741268),(1231,76774906955182486582362156),(1233,9002853380617992962196),(1234,1067476271620522028),(1241,93089501971846010809688084),(1242,3383611),(1243,3416379),(1244,74355727132375418844422291),(1245,1085493419445756073),(1247,193137688850243785514731831302),(1253,2454463750953809455401036138545184),(1254,14499618272979467206722),(1255,1008905833407086636),(1256,3252549),(1257,4381527900321481439729077982666900),(1262,732894659137843766874228465702),(1263,139648849559684),(1264,102766848650590000463364164),(1265,619044377583661507285586649245),(1266,8523251547150365376681),(1267,139645292421165),(1268,7121289988698977632404),(1272,9224227824150619857043),(1273,9224227824150619988131),(1274,5030641764152748955901420025086100),(1275,12618036868861838139465),(1276,7932955738440927092889),(1277,614085967190660838672169107604),(1279,9003002018649834405957),(1281,4990007617582793537179848369430674),(1282,810737003167514676),(1291,819744202422255670),(1293,3449189),(1294,9372044971119771721881),(1296,9408902456312050704557),(1297,3383655),(1300,89464347826477860678582277),(1301,2990405),(1303,1008916275814670421),(1308,729666712316706840),(1309,123156175143044),(1311,99517413482644),(1315,3088753),(1316,13872496541113680330839),(1320,1245208),(1321,75564763632451740893315206),(1322,9002826357370692771973),(1324,8080516166485946712196),(1325,139650191515751),(1326,66801232054392092378579076),(1329,11437260579666835972118),(1330,6862481562933521522712),(1331,7859159754946901352605),(1332,49186588024265382620012986421460934664),(1333,990909029164671124),(1339,8707894651364685938852),(1340,76775054655256758290907283),(1341,102762974726249779869425684),(1344,797232802361991302),(1347,959382729979379844),(1348,500914421643819623386151037763385055969286),(1351,1148521271623344298),(1356,3088727),(1358,9150341748867803717656),(1362,9002826354621578190995),(1365,75565981140045615289761837),(1369,3383639),(1380,5071211541165355067697819817230470),(1382,9371698170855431282807),(1384,6051198665896525602885),(1385,76775239001092608731848850),(1393,93090424349583742737874973),(1395,221502997038843498904193415161062974473715602939756548),(1408,14647039066893768007684),(1409,139654621216887),(1410,8449599696438547857609),(1413,1031445275377049801),(1421,15705284821),(1422,77077765603903094780174501),(1423,986391134744920196),(1426,5152341175044940268721173840601251),(1429,5152351084309570813962306178220205),(1430,8449586169694599356569),(1435,7859128224799693914259),(1438,75566940564451613040353458),(1443,100617461932185),(1444,75566940582470409327886514),(1445,3434452247611263769442242219671641149629661190),(1449,628947292549509959092209467538),(1450,7859159751647963676829),(1453,1058448728581841060),(1455,67103352950425198752112787),(1457,1008916277895307353),(1458,8080516172533395038341),(1461,1144024266716422233),(1462,8191345281055680061597),(1464,1008923974476701785),(1466,1349355717064204947539972458288046425933946916),(1472,8117382639083049926789),(1473,9261364529220120412373),(1474,96716463916148333211803673),(1478,13872496541113680142391),(1480,3763460089245669244944),(1481,125908846862509),(1492,36573252940546272940761107),(1493,96718529974003136775774256),(1495,887299847174111366),(1497,96718530190178667668627501),(1500,1099008066215960749),(1502,65893984296366659362726035),(1504,1008923977697927257),(1505,108203030288100962167349295),(1506,869295345141883030),(1507,1144019870682652697),(1508,619043772751771774804624121965),(1509,3416373),(1510,73752924434039987816833157),(1511,3088741),(1512,2150158270771006118228631549427716),(1513,3416405),(1514,4464526444837890195512),(1515,3547457),(1516,93091568025198314727579668),(1517,9408947483511157735574),(1518,3481957),(1519,65969186560206413511435385841876443142),(1520,14647012050793696116740),(1522,103368729025234195102449734),(1523,3088705),(1524,66497856833785376866992273),(1525,70125113957525223174881425),(1526,1026915284316102803),(1527,3383607),(1528,2629943),(1529,59243600899288204850593925),(1530,66497856896837421186056339),(1532,3514709),(1533,11363649245956488470569),(1534,102765963355508643472253010),(1536,762606126775075623240781414445),(1537,93091568047714663261380649),(1538,73751374894025347125452948),(1539,119686534126683053747314694),(1541,11806208970289970487328),(1542,9003002018649833939091),(1544,8634058123378244501636),(1545,3547445),(1546,75566940623001157109457074),(1547,69218973125754597615673497),(1548,6899906537418279641241),(1549,9224471044920522014877),(1550,8707908163813707686021),(1551,93090424327065744601022489),(1553,96718529973994889230417949),(1554,100065961246871),(1555,120410819035284),(1556,3088743),(1557,9076870067985375895718),(1558,74357276676893658492141714),(1559,3449209),(1560,59155635805182595115458355784204460100),(1561,1148550411634647238),(1562,65289927187904618030112904),(1563,113643491687329515421761577),(1564,9408884439714182324393),(1565,101167217877155),(1566,9076770979996407218326),(1567,9187586561773334339737),(1568,604181238061297200779406622854),(1570,2150158270771006118235229424582662),(1571,65305546110558776927524043133746167844),(1572,103367511405016791560798230),(1574,75566940623006104307515555),(1575,8449514108801221181593),(1577,1523770),(1578,567045152502920110435027959940),(1579,113643491687329515422146616),(1580,113643491687329513677168696),(1581,1693419986183954488),(1582,1148522920622030982),(1584,113945538539667402288300052),(1585,604185469449262325870014120137),(1586,4320650957624447180485462869581960),(1587,2398355981899217051668),(1588,1053968221517553861),(1589,75264709168099148881797304),(1590,9002880406064584663187),(1591,9002857885867424555155),(1592,3088685),(1594,9408839395470833500310),(1595,2454463750047004410226721511833632),(1596,1053944579265757355),(1598,12544330953511867547668),(1599,9003002020299303198868),(1600,1031427681110368419),(1601,9002857885867424686243),(1602,3416421),(1603,1040457422299799716),(1604,11474419814281224323128),(1605,819747499278802997),(1606,8264956591673263276178),(1607,762607638485752462089067536425),(1609,9408663734191557648528),(1612,9371788250545633198108),(1613,631423777755086811763161129138),(1614,574469467638996418572978274436),(1615,13134626772667739963428),(1617,9076626847213192241302),(1618,8560320698775009566884),(1619,8560320698775009304709),(1621,8523368657784919367830),(1622,792318197547033696467142705184),(1623,15348236069760230293592),(1625,8449599696438547783828),(1626,9187586560124268249257),(1627,1148548761762881719),(1628,828761849185280164),(1629,70126220757662197494259848),(1630,9408668240540568117401),(1631,1974496),(1632,9224218816401341014189),(1633,1044961022799356073),(1635,73751411787513495148585108),(1636,1022438076189417620),(1637,4464580470439084851220),(1638,9003074085041173471428),(1639,11400632837986386247736),(1640,70126146975197199200444552),(1641,619026846056096037842839535750),(1642,72846340749790159054356616),(1644,534854479687616651638976315450),(1645,596747854247151944700349448326),(1646,2454463750953809626560362772365348),(1647,1277980),(1649,1148547663124029610),(1650,986391133470040212),(1651,75566387153117803982545065),(1652,67701543152012896275398660),(1653,1085493419445919908),(1654,905319193217540233),(1655,846779546229489727),(1657,1148522920890466438),(1660,299616551602750574709354922016),(1661,73752924434039987816964244),(1662,23575750731575332442406921),(1663,73752924452054386326446228),(1664,8523395679382683590806),(1667,8707908163813708046537),(1668,9224218816401340883101),(1669,4624944002790145084021426039685124),(1673,11363739320698083385380),(1674,99135754527523827993837585),(1675,12618117933655130808342),(1679,589387836901222389219891198113036049293318),(1680,14124386227962115924295612256487645190),(1682,93091568047717962198982692),(1683,13872496535615048327224),(1684,5030604616278983101822639833022612),(1686,732891636823294734149783724068),(1687,138003206545609),(1688,8449514104402369257605),(1689,93695551328666912121307177),(1690,4990042272649342409390900605296790),(1691,7564011843719496237213),(1692,8707921674611717644457),(1693,128657894621388),(1694,9003074084491282948259),(1695,1040457422434017446),(1696,9003002020299303198916),(1698,13872496536163998695449),(1699,7932928714643804045465),(1700,57430765657765662059315344),(1701,13872496542763753201752),(1702,36574175403855696391118880),(1704,93091568020694714965925929),(1705,1058448728380440716),(1707,73753035317191153861034117),(1708,13134617770966043172905),(1709,3514649),(1710,249),(1712,299612924825251183030008201236),(1713,8670825501939333521581),(1718,2080832),(1719,65289410679062857581273236),(1721,2080888),(1722,117659959255191),(1723,96716463925155532466659369),(1724,8191327264457341984921),(1725,756688308402593845),(1728,9076653869361651851427),(1729,1026943871618064489),(1732,9002853382267797217433),(1733,930967483902603376592316465193),(1735,930967483902603384839660445752),(1736,4828269239461442984474525854400767496464605190),(1737,855786745484255386),(1738,107598678076773038303895588),(1739,103916398542876),(1740,73753182900152593737392292),(1741,8449410519962276364451),(1743,881448370989410184924271812644),(1746,1148547113166889158),(1748,3772827801924709484113824456089625),(1749,812122821726039217393512292360),(1750,609136019573639958184787771542),(1753,783714856385847430),(1754,1112518865702125732),(1755,604184865318429938479321612420),(1757,1058469072567173276),(1758,73751264213560904868110469),(1761,1008895387510186133),(1763,9002880406064719110308),(1764,75566940622992358264578211),(1765,139650191532151),(1766,792349330744218714231001161753),(1767,107598678076773038303813667),(1769,9002857885867424587923),(1771,9002857885867424719011),(1775,8043699253277296402579),(1776,7221379648655332684584615657373716),(1777,1008905833676054674),(1778,73752998423679914550280325),(1779,55617340003333672759754888),(1781,1144013822497169554),(1783,1008892082800304153),(1785,74357608907455764484284594),(1786,129207985995964),(1787,8412490009117514285197),(1788,999917878962077875),(1789,6936804533563640979589),(1792,1744450650320982405170890815881220),(1795,102762974739760578751537172),(1797,1126025815689494701),(1798,76776013908412705335124021),(1799,999917328065290387),(1800,102762974708232082422341652),(1801,99517815881782),(1802,1058448727910678691),(1803,619044377583409274917980520580),(1804,76770700660638330011238416),(1805,11363739317399145652249),(1806,9003074083391569952837),(1807,127008962355369),(1808,8560320691077555454115),(1809,604186074354943536047022768328),(1811,8707894651364685750405),(1814,9003074083389556687011),(1819,9408938480160462266546),(1820,1144008870936289381),(1821,6490796975321102387219734292832281),(1822,1044961022799421613),(1823,59155717019010906622033685300841848930),(1825,762606126184802330880346857501),(1826,93695551328668561455898665),(1827,4462595634781988683334969405374598),(1828,107598678076774687773073476),(1829,107598678072269438676475945),(1830,1044961022799544484),(1831,1040454672580264008),(1832,1062977070777917636),(1834,8523368657784315240595),(1839,70126147119328882098208916),(1840,7859155248048000762009),(1843,13872496542763148910647),(1844,77078097856988695796269234),(1845,693273020434064477219677478917),(1847,2454463750953809432880838777126932),(1849,9003002018649834406021),(1850,8671001134076987064454),(1851,619039238763389849583985402004),(1852,9003002018649834152084),(1853,9076816014892967878834),(1856,111225344864159682825560109),(1857,340323245631296215656538201988285179773090),(1859,9002970490153102155909),(1860,120411020501140),(1861,604180029024783596613562187909),(1863,1022572628662875835702933266454),(1864,9003002018649968648388),(1865,103367511432038939215175750),(1867,828761849185280169),(1868,1026942225304035460),(1869,609131789255712101706524459157),(1870,42207978898540510334971110010352074915),(1871,1040435979809480854),(1872,8080529691580627828893),(1873,609131788111892360949530804372),(1874,8560262140434175893637),(1875,76774648705282250026328229),(1876,8523220020303370723478),(1878,65289927187904619238072468),(1879,9003033546046249140372),(1881,59156893081821415007425472583243833380),(1882,230483558957223622893112604929533109661092648379793412),(1886,107602773289988398068310084),(1887,215510655123486),(1888,1121523864994226360),(1889,51180429973374496056475488101119369236),(1890,13872496542763081728041),(1891,13577312604388730216457),(1892,1062977070912282820),(1894,93091014645395750912434217),(1895,64383085249239957564981382),(1896,1144044612111401133),(1897,7969822189595405746312),(1898,65288746528717261757423752),(1900,8338788606713825362083),(1901,113945095673674101466365960),(1902,20106967047813607907177496640575815716),(1903,968391031162069145),(1904,9261364524271848161428),(1906,554663031584137722064220225693),(1907,4868352767089857845237123508388004),(1908,65288783485254154289569928),(1909,604183655912936430039030988932),(1910,7785341243557791547526),(1911,1040457421158686884),(1912,7969898772232433369169),(1913,9076626847213796245663),(1915,7221379654700699738004498948890644),(1917,402938189067800922036604726386664038072329),(1919,9076640358562769789097),(1921,69823915515782244624121992),(1922,130306759041187),(1923,1040457421293019305),(1924,139650661785664),(1925,7969817698090406273160),(1926,24482445096286304323436550),(1927,544755279439118144216222564484),(1928,71335183677961897055526984),(1929,1008909132882002052),(1931,17047461916),(1932,1080987067146051633),(1933,36573806527532013210501156),(1935,8523251546600475345065),(1936,9002853380617993003156),(1938,1835201),(1939,129207985799332),(1940,93091014622876103306747924),(1942,604183655912936430039031128212),(1944,139654621610103),(1945,96718234826097957221621807),(1946,8449451060056510636072),(1947,118211795460249),(1950,574473094970082794893888233608),(1952,113943656854663998206222377),(1953,102816686710932),(1955,75869098245894172625772692),(1956,762606126184779812882210005021),(1957,96716463925153882460987421),(1958,12544330956260780974100),(1959,8707908163812029923461),(1960,609136323133377543584632758404),(1961,13872496543862660833336),(1962,8265100712909726916756),(1963,103915996004396),(1964,70124191570778093303955589),(1965,20106967047808771355366829530263265297),(1966,5152351084309570813962306178212013),(1967,604182445953968526947458949252),(1968,9002839869818506780819),(1969,67706782702952797156049042),(1971,9003033526252892094612),(1972,567041827846181647724343140486),(1973,1144013822027309205),(1975,1126025814682861725),(1976,886400735498763035597200678959),(1977,11363577188362517651475),(1978,100617462063273),(1979,732897075956465328004574511129),(1989,345767763136843860059583507395192479318179),(1991,103368729025234195102474310),(1992,96718234826099056733003793),(1993,98832563738330700483633158),(1995,96718234826097957221408785),(1996,604181238061297200778131513478),(1998,102762974757775526815367188),(1999,55617081717386495296479377),(2000,1008923425392271509),(2001,66498779238544706290942085),(2002,108203214782565496453390406),(2003,1008923426667380885),(2004,1008905834346987652),(2005,959369537115160733),(2007,604184563013161039129321316486),(2009,1099008066215960757),(2010,3456776136164825906999493341162072378068566020),(2011,968378385771700377),(2013,2454463746419636691600172789440532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1936020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5440df822916a9 0x47c44383a30c4a 0x8a41918df6817b 0x12ec5aa88f10392) (w 0x105405e885b0d9e 0x221c1d181df03ba 0x52408f893b1146 0x2fe367861e817b)) (q (w 0x13e08f80bd009e 0x160c2bd87950ab5 0x2fe08f80be817b 0x18445aa8dc902a1) (w 0x228c1d18887037e 0x51c25d81e2818f 0x5a410b80c70c4a 0x12bc1d18887017e))) (q (q (w 0x24ec27484e11146 0x23446e440bf823e 0xe8c221895e818f 0x26621d80988293) (w 0x39da0a8c2670a39 0x221c7b78df501ce 0x39e25d8b55023e 0xf4191809d0395)) (q (w 0x17cc61387f7018e 0x2414257811f0b22 0x221c25d88f116aa 0x1b3c46380e7120e) (w 0x13a04ec3a31146 0x27d40e5804f817e 0x16dc2df85f10bea 0x1114223811f0b76)))) (q (q (q (w 0x241c44384bb11e2 0x228c36788c701ce 0x2741cf40bf8746 0x231c45183a3110e) (w 0x51c01a8096813b 0x27d201ac1c50396 0x39c4838447009e 0x2a3c01a85f50be2)) (q (w 0x228c3dc88650f76 0x23c4222809d0fc2 0x2d5405f8887118e 0x47c36784bb0746) (w 0x31740a381e2809f 0x3c114841509d2 0x52c027803d04fa 0x2a3c2f885f5006a))) (q (q (w 0x1f843dc87bb10ca 0x23c407380bf013a 0x221c46384bb16aa 0x1b3c45183a3023e) (w 0x54201ac4450886 0xd40c5403d84f6 0xd608f88870746 0x3912027c4c10131)) (q (w 0x10945a840978982 0x1b43f3409d9652 0x5340be40498092 0x31e0188346817f) (w 0x39e325897316e1 0x51e443810d1345 0x22c20a5c36513b9 0x1dfc50d8c2f1ab2))))) (q (q (q (q (w 0x1dec21b88b0829b 0x33a0a8c87102b2 0xcb2067c6731136 0x57625c82631e0a) (w 0x38dc39c87ef1591 0x31438d41699e4e 0x2e0413a83a50396 0x3372062c849011e)) (q (w 0x31020c5c8690ed6 0x221c32580e70d82 0x110c67d40e78bea 0x3abc53b41a38746) (w 0x6be24c8504835b 0xe4c129848f077d 0x6ce3fd8fa48363 0x205c40e87ff1e19))) (q (q (w 0x6f60e88cfc8373 0x3d720c4c8a30311 0x98454341bf919a 0x1c2c6438b05194e) (w 0x21941d38c40838f 0x1ca20eac8a50be2 0xef41df80e11082 0x76e4e889ee83af)) (q (w 0x331a018c031017d 0x21c460040bf874e 0x79612282b883bf 0x10420fac3ad1f15) (w 0x80643185e517ca 0x82601383bb1d69 0x4c28c851d0c39 0x85e2cd80150016)))) (q (q (q (w 0x2072110cbcf0e41 0x88e1b488b7148e 0x3ca2115c77b0619 0x1fbc10b422f892a) (w 0x14dc2978c10842f 0xea408689d28463 0x391c0478b1e847b 0x39ba125c1970392)) (q (w 0xe4c0ac84890862 0x188c003803084ab 0xb416840319dd6 0x9ec7b38a7684f3) (w 0x191213ec8870a7e 0x3d3a147c5f9027e 0x31940be42978f4a 0x22a40a18edf1946))) (q (q (w 0xad603c8667089a 0xb72160c70b1b31 0xf02163c0790f36 0x227c0a940e581ca) (w 0xb465808a2c82a7 0x3ed216dc11f0ad5 0x321439080290006 0x22c45218a4517de)) (q (w 0x1dac380888f09ca 0xe9c12f8b548007 0x74419e8cfc8053 0x2f5c27e82b9057e) (w 0x7441e642eb9322 0x248427e85051e66 0x293c11f825117ae 0x21b43c388b10ede)))))) (q (q (q (q (q (w 0xbce20c849502b2 0x38b479385f3042d 0x2a10bc8830c3a 0xbf66fa853f184e) (w 0xc0629a86cf0cd5 0x3e8a186ca43116d 0x84c5d8431f811e 0xebc1038c928427)) (q (w 0x324a103c44d027a 0x11341d6829f1f3e 0x4f469a840e8643 0xc8e22283a30022) (w 0x26e53c809b12e5 0xf82192c4b11b8d 0x284400b43318242 0x2cda00bc4831722))) (q (q (w 0x2f9c5d943338752 0x341a1a3cc5b0677 0x4541f443498f3a 0x3bb40ba846286a3) (w 0x16ec0e5861f0bea 0x306a1abc5bf0b6e 0x199c310435f90fe 0x21fc5dc436f8be2)) (q (w 0xe0633e8f6886ef 0x3b821c2c6711869 0x220c22e8e0b18d2 0x65c787439b9bea) (w 0x12cc705439d85fa 0xeee33e8c16873f 0x36521e0c4bd06bd 0x21c40ef82530f9e)))) (q (q (q (w 0xec44a18480878f 0x1e243b743d98022 0x261c40143db848a 0xfc60ac8e6e87cb) (w 0x3d621fbc6591b15 0x241c53a406980d2 0x3c002800d13be 0x9dc3868240800b)) (q (w 0x3e48389de801b 0x298c120c1cf09fd 0x1cf44554417816e 0x108e39e87ac883b) (w 0x1eaa213c73d0ab1 0x1cf42ad44338e7a 0x111e38582128873 0x84a225c7110425))) (q (q (w 0x1d24109445f8ea6 0x11963a5821288c3 0x84a234c8070425 0x1d74109446b8ec2) (w 0x11be3af821288db 0x173a23ac7650425 0x1cf415844798e7a 0x11f63ca82128563)) (q (w 0x84a24ec7910425 0x1e6c10944a3914e 0x12be3c982128953 0x84a259c7970425) (w 0x227c10944cf914a 0x13c63ac821289c7 0x84a153c2a70425 0x202c10944f38e26))))) (q (q (q (q (w 0x13de3a7821289eb 0x84a27cc5550425 0xa8410942ab8556 0xa9615282128543) (w 0x84a156c2ad0425 0x34fc10945079956 0x145664382128a1f 0x84a28ccd3d0425)) (q (w 0x3694109451b9872 0x14b667182128a4f 0x84a297ce4f0425 0x30cc10945559caa) (w 0x156e65d82128ab3 0x84a2afc78f0425 0x3a7c109456b8efa 0x15ce76482128adf))) (q (q (w 0x84a015c02b0425 0x1d8c109445b88b6 0x7b60f682128afb 0x84a2c2cd010425) (w 0xfac109407d80fa 0x163e4a7821287d7 0x84a2cac67f0425 0x379410942ed85da)) (q (w 0x166e3f282128b2f 0x84a2cec8df0425 0x339c10945ad9172 0x170631b82128b77) (w 0x84a2e1c7510425 0x1b9c10945c5999a 0x172639e8f308b8f 0x84a2e7ca210425)))) (q (q (q (w 0x30ac10945dd8f0a 0x17de32082128bbf 0x84a303c90d0425 0x15d4109460f91e6) (w 0x18463db82128aeb 0x84a313cf030425 0x1cf46d6462d967a 0x18de77782128c63)) (q (w 0x84a31cce1f0425 0x279410946419e0e 0x194678f82128c93 0x84a32dcea90425) (w 0x3d4410946639f5e 0x14e02982128cd7 0x31a043c0870425 0x64410940c78e7a))) (q (q (w 0xb1e16382128323 0x84a0a9c1530425 0xb0410941d583aa 0x71e0e382128583) (w 0x1c5a109c73d1089 0x1cf4191466f8e7a 0x26e39e809a8647 0x28ea339ca030c89)) (q (w 0x228c70b400f801e 0x22040028a171c26 0x231c0ac888f140a 0x19fe3bc8b748cf7) (w 0x127a021c0431c01 0x2e1410484c306b6 0xefc11f8bd709a6 0x5644598a4f1826))))))) (q (q (q (q (q (q (w 0x21b41c9848f086e 0x8241b38f5a8413 0x10dc436848f02b2 0x123e43f8f468413) (w 0x363a24fc49b1365 0x1405546878ca6 0x1a260028c548157 0x294a268c00509a1)) (q (w 0x14669468d800a 0x1a560028cf28d27 0x135a34bc00518b9 0x1452e44d7800a) (w 0x1476002851c8d3f 0x147a352c0051939 0x1458f451f800a 0x1ae60028a588d57))) (q (q (w 0xdea35ec005123d 0x1473a437b800a 0x4c600281308d8f 0xde2368c0051501) (w 0x142494379800a 0x166e002859a8927 0x17da101c0050405 0x144ae45f7800a)) (q (w 0x1b5600287e68da7 0xe22051c0050145 0x147674389800a 0x1b9600289328daf) (w 0x3102116c0050459 0x1466d46e7800a 0x198e00286628dd3 0x391a376c0051f31)))) (q (q (q (w 0x1404346f3800a 0x1060028040810f 0x2eba0b4c00502d1 0x1407346f5800a) (w 0x1c260028db281cf 0x752118c0050461 0x1412541d5800a 0xf6002803c8497)) (q (w 0xd5a0e3c005038d 0x141c04357800a 0x17c42678864800b 0x1c2e25184148703) (w 0x441788127033d 0xd5621183548e23 0xa761d882f70539 0x199476087991879))) (q (q (w 0x4641b742f79136 0x36445ef8c068ccb 0x106a389c4971826 0x312238bcb290072) (w 0x255c40d81370e82 0x6f44908f0d057a 0x104c1ae823b098a 0x40407f80ed12da)) (q (w 0x2dfc12a84891a4a 0x1dc40008a7316c2 0x304c5eb8a431566 0x292c4bb8a4f1322) (w 0x21b40ac843118ae 0x7a465b471f86da 0xeac6b184790902 0x2cec25584e11982))))) (q (q (q (q (w 0x2e9c5cb86eb0e3e 0x1c7e1f68b8f004a 0x108a318c4e10c61 0x35c20a81311a62) (w 0xaf469d82831e4e 0x12fc0de851708ba 0xd742828237156e 0x122469280ff0826)) (q (w 0x50c3188b3b04aa 0x454a8b7f0e3e 0x1dc45c78025174e 0x293c4c88c1317ae) (w 0x21b40ac843118ae 0x18c61b682b7174a 0x1c7e28b845d1dc9 0x131c11b8713156e))) (q (q (w 0x106c21084ab0992 0x2dfc3188b290e2e 0x2e3c0128a7316c2 0x293c4c88a4317de) (w 0x21b40ac843118ae 0x12ac38f441b974a 0x2de12080b68c63 0x95424484171a49)) (q (w 0x2adc3188b3b0072 0x2d845bf8b291c86 0x2fbc3b8802514e6 0x293c6098bd71486) (w 0x21b40ac843118ae 0xb2434b840a8483 0x2e5c3f980af0286 0x14843d28bd50a86)))) (q (q (q (w 0x1ab469d8f2701ae 0x145c202845d0c62 0x9b43f88b8f097a 0x4f446e42c9889a) (w 0x264c2408dbb08f2 0x2e4c2558eff09c2 0x9541f88b3b071e 0xb2455b80ff092e)) (q (w 0x2b5c1368241089a 0x2a54218886d0836 0x2e3c0128ba70002 0x3dc2136cba50ee2) (w 0xfc44df88410ffe 0x3fc7a481f904aa 0x304c5218a230ee2 0xda4282897d03a2))) (q (q (w 0x10c462b8a4f17ae 0xb2624a886d02b2 0x9145cb89f915ad 0x2f641de8f4d1652) (w 0x454a843110da 0x29145e98a4f1826 0x18cc033441b892a 0x147465b80ab0286)) (q (w 0xbec10982f90bfa 0x19e6848a8f0b5e 0x1e942f48a2f0c09 0x3c9c3998bd10a42) (w 0x1dbc56b8237047e 0x4040338b2907b6 0x1afc69d870d0836 0x27c44788f6f0d5a)))))) (q (q (q (q (q (w 0x2e9c54a8b61095a 0x3dcc5228bd3004a 0x1f1455b84bf1826 0xb240dc87d10f92) (w 0x2e3c000877116fe 0x2f5c282897d03a2 0x292c4bb8495149e 0x21b40ac843118ae)) (q (w 0x154a033ca7306d2 0x345c5b98a2f0a42 0x218434c82970e72 0x324c23b81371476) (w 0x23144ea89571b02 0x2f44490844d015a 0x33a47868cfd040e 0x8dc11f830515ae))) (q (q (w 0x130426180e10202 0xe4c12a8d251aa2 0x1f440338b3b0072 0x2adc0dc87c50f92) (w 0x141425f81d10592 0x12541b4897d1ee6 0x2d845bf826d15e2 0x2e9c0008a9514e6)) (q (w 0x2acc4da8771171e 0x293c6098bd71486 0x292c4bb8a4d12f2 0x21b40ac843118ae) (w 0x9045784137974a 0x2f5c6928bb3046e 0x10c462b8a4f1826 0x906594886d02b2)))) (q (q (q (w 0x11fc57882f51a75 0x12b40338ea11ede 0x390c55b82411676 0x215c47b88a31652) (w 0x2e9c4828025026e 0x10c462b8a4f1826 0x21b45c781590fae 0x108456b4067974a)) (q (w 0x2c6a9823704d6 0x1bca09bc08f16ca 0x64c1d98ddf0d7e 0x49c6e181371476) (w 0x21b47218ab70a2e 0x2a546ae8ba50862 0x4de25580250002 0x278c0f485f911b9))) (q (q (w 0x19bc64d890110ca 0x2a3c2408d630426 0x2ca445183ab09c2 0x945d384ab026e) (w 0x1c2404f86a2826f 0x1134103844f1926 0x9060a080aa8427 0x2bc3f9837303fe)) (q (w 0x113410983ad1476 0xe420b41ff840e 0x29cc5b08b7f1652 0x2f5c5218bef02b2) (w 0x9ae59d8489149e 0x1c84047806d15a1 0x7fc1d687c51476 0x12f413582070426))))) (q (q (q (q (w 0x3fc56b8237156e 0x9547668d2501c2 0x1da457881371676 0x2a540338b9f0e02) (w 0x1dc45d389050002 0x321452789911826 0x1f5c2188c57148a 0x2e944368b8f02b2)) (q (w 0x84c55b40679aba 0x38407f8ad704d6 0x2cec12a8ecd1a4a 0x454a843110da) (w 0x4de5278c13174e 0x63c23f82ef0155 0x370c5f486f30d2a 0x7a448041ff824e))) (q (q (w 0x358c240898908f2 0x12fc56b8cc1089a 0x3d2468f824d1652 0x7fc55b849715c6) (w 0x2e7c3b48af1026e 0x211c43e88e311ca 0x304c6428067109e 0x315c3b88a4f148a)) (q (w 0x21b45398b6116fe 0x2a546ae8ba50862 0x24143eb80250002 0x19e5c78159174e) (w 0x2b5c22682a7058d 0x8dc1268b2916e6 0x125c5718f491f76 0x10c4436815901fe)))) (q (q (q (w 0xf1a0f4c001152a 0x7fc09b4213892a 0x7a455b821315e2 0x293c5228c13190a) (w 0x23945cf877b1162 0x21b4427887d11c6 0x2a546ae8ba50862 0x1f5c0128ba70002)) (q (w 0x173c4f1426d82b2 0x4dc0ff88e70d7e 0x138c0128001152a 0x2adc25e826d174e) (w 0x32141098af103d2 0x22c45278c13148a 0x5643eb877b10da 0x4de6ae8ba50862))) (q (q (w 0x2d9400589a50b9d 0x2bc409383b31476 0x15040478bf2852f 0x113416383ad1476) (w 0x8dc1358207054e 0x3b3469280e115ae 0x4dc14b8b3b04aa 0x84c55b8af10a2e)) (q (w 0x29146098c8503d2 0x1c643bd88b1149e 0x35745d2843110da 0x945d38001152a) (w 0x19c13681590fae 0x6f45734137971e 0x104c1ae85050476 0x34945d5810101da)))))))) (q (q (q (q (q (q (q (w 0x3b659d82550912 0x2dfc0d28517052e 0x454a8a7316c2 0x2f5c1818025174e) (w 0x22c452789911826 0x21b421881590f12 0x3fc24b83f0837b 0x21b41c781bd156e)) (q (w 0x3a0a0dec7890862 0x12ac2e789f30b6a 0x2cec25f87391726 0x2b8c12a8413046e) (w 0x138c01280ff092e 0x2f5c3f88447174e 0x1e244588a4f1826 0x10c40ac863915ae))) (q (q (w 0x173c07641e990da 0x7a455b845d13c6 0x2f5c6098991037a 0x3c643c488b1149e) (w 0x2dfc3f8863915ae 0x44368a7316c2 0x2e9c27180250862 0x91417540ed82b2)) (q (w 0x6f624a8bd70a0a 0x2aa0f4c44d0c91 0x191c0c78207815a 0x2ca401c8f331b26) (w 0x2b5c257851b03d2 0x29cc5bf81a5037a 0x74425f8447152a 0x25f41b484950a0a)))) (q (q (q (w 0x7a456b418f97ae 0x3fc7a4849f1652 0x454a818f156e 0x12fc6098495174e) (w 0x20720c7cbd712fa 0x24743e2897103fa 0x3fc11b823f0582 0xfc41df8ad70202)) (q (w 0x7440c7838f1806 0x25dc4be85051ee6 0x293c5258bd71826 0x5645398b611162) (w 0x1254218800110da 0x1aac69d410186d2 0x16dc29c87dd0072 0x8dc31b82c10ab6))) (q (q (w 0x63e03c838f077e 0xe47218d93156d 0x21940f480dd1652 0x304c4be84bf031e) (w 0x2e5c62d8a4f17ae 0x1e1c56b8b730bee 0x125408087670f12 0x2e7c22380ed15e2)) (q (w 0x19c271826d026e 0x2e9c01287d7120a 0x21b40008431152a 0x19e5c78d5d174a) (w 0xa3c29c82a11475 0x14bc267859d0a1e 0x2e3c325864f0dd6 0xec478940ed96e6))))) (q (q (q (q (w 0x4de1b281e48203 0x2e4c19685bd1d05 0x9345cf887d0fe2 0x20ca0c7c8cd046e) (w 0x30dc5d1406780ce 0x2e8c3bd88b0834b 0x2e7c32c80ec837b 0x2e8c0de8c571166)) (q (w 0x3b65c78001152a 0x796547866f0b5d 0x125c55b81271f41 0x95459d81e5044e) (w 0x309c30e80e10c96 0x1c0439085f30a42 0x1fc43fa8b9f134a 0x32143b8887f0606))) (q (q (w 0x10c45d18c57148a 0x1f145d2886d02b2 0x94475a8a9483cb 0xc44582867d043a) (w 0x174c2d28b73061e 0x34ec34785f3188a 0x1fbc3fd83410172 0x205c40e81d10fba)) (q (w 0xda44be8b9f0a0a 0x79457884950426 0x1f1448d88e711d2 0x13bc5398b6116fe) (w 0x266c6098bd70ee2 0x25dc5228c85149e 0x10c45d18c571496 0x7965d2886d02b2)))) (q (q (q (w 0x10643f86cf0081 0x24841e683390611 0x2adc07d81f90352 0xe541cb8b290082) (w 0xef41df83f91676 0x29cc5b08b7f1a4a 0x74424a899b1826 0x2f040948e8e8083)) (q (w 0x27e43ff8993172e 0x2dfc59489bf089a 0x2cec5b984bf14e6 0x2f6407482f28353) (w 0xda424a843110da 0x8760748ce883fb 0x7f40d489650986 0x7e454a800516e6))) (q (q (w 0x29cc5b08b7f03ee 0x6a60e8843110da 0x2d845bf8eb50c8d 0x2f046d541fd94e6) (w 0xc0479b8b73172e 0x7ec05880b9152a 0x12b459d84c303fa 0x8fc0d48ab706be)) (q (w 0x744020823704a2 0xda44be8b9f0a0a 0x290c3b884950426 0x32145278c1317ae) (w 0x315c5268979148a 0x21b40ac84311746 0x4c47344041918e 0x23c406988310c2e)))))) (q (q (q (q (q (w 0x2e645188c710fe 0x1314069c4c31a15 0x8dc05c8b9f1a3e 0x344c01380e904d6) (w 0x2d845bf846712ca 0x3e5c609886d14e6 0x2f5c1e08ab7092e 0x2c6c2188ba3149e)) (q (w 0x2e6463887f11e2 0xdfc68581cd0155 0x2545ad883106e6 0x1dbc01380e9046e) (w 0x2a3c5948bd91e66 0x2c6c05c8b3b05ea 0x304c43f886d11e2 0xf0455b84971f2e))) (q (q (w 0x2e8c5278bd7118e 0x7cc27f40958862 0x10ac67441a9898a 0x13f427f8361034e) (w 0x9c7cb8a43136a 0x69e5278bd70352 0x86c10f812b16e5 0x130c6858ce9000a)) (q (w 0xdbc5cb81a9034e 0x9c0748237152a 0x25946898e1b01c2 0x23ac2558b3b0726) (w 0x2adc24b8f97012a 0x231c0208af10782 0x1dc4277887f1236 0x304c5eb8a431446)))) (q (q (q (w 0x10c45d18c57149e 0x7945d2886d02b2 0x2dcc58d81c6800b 0x2e7c3b387870fba) (w 0x22cc0de88b10c96 0x67400740419746 0x111c653825d1a76 0x2e7c28a87f10fde)) (q (w 0x1d9c3c3877b16e6 0x40460a41a79746 0x111c6538d3b03cb 0x233443f87ef095e) (w 0x40435c848083f7 0xc5c03480aa8203 0x11fc22f84f50336 0x138c4328c9b0902))) (q (q (w 0x3ccc2648d0a80d3 0x326c23080688337 0x66c59483ab0b5e 0x39cc32582cd1752) (w 0x26942f981010032 0x2bc425f87f503da 0x7ec5cf83c71a3e 0x304c6428f97034e)) (q (w 0x23a45278a4517ae 0x2d845bf87c50082 0x21fc436815914e6 0x233424b8ba30862) (w 0x32140eb406989c6 0x293c522864b1826 0x6f43e782530456 0x2e8c218886d02b2))))) (q (q (q (q (w 0x329c0f28c688203 0x2e7c25784470ae6 0x1a41bb8af10202 0x138c466849710fe) (w 0x1bd42fa866a80d3 0x15cc28c8c1d0a4e 0x21fc3ee84af0582 0x2520cdc44b09c6)) (q (w 0x40457889a50956 0x66c5cf81bd0ef6 0x56403485930b32 0x125c5d1843110da) (w 0x94c638830a80d3 0xb8c0de83690f9e 0x173c2968b9f15e2 0x1a458d88e70336))) (q (q (w 0x13bc43681591236 0x145d18ba50862 0x34c1df4069892e 0x3a407d8f970352) (w 0x9545eb8c131a3e 0x2e7c0de877b149e 0x5645398b6116fe 0x125c5d1843110da)) (q (w 0x8fc10e40958726 0xefc4b284c304a2 0x304c7cb897d0352 0x34e1c9849717ae) (w 0x22c402087871e21 0x111c57880d3149e 0x2cec04a8639095e 0x10c4436815900d2)))) (q (q (q (w 0x1060028ba51746 0x1d9c3c381c716e5 0x6f4458864b173e 0x205a034cba31166) (w 0x1f143fc83690f0e 0xb042ef8af116e6 0x25643f86390a2a 0x2bc35385c70155)) (q (w 0x1341a685450392 0x232c2f98c271656 0x21fc3f087f51a76 0x246a026c4bd0d9e) (w 0x2bc425e84ef0172 0xa9c04a8b9f0202 0x8dc4b2826b0946 0xe4c5278c13077e))) (q (q (w 0x10c40348a4b12ee 0x2e8c002815910da 0x2e9459d84890d9e 0x11aa057c041156e) (w 0x309c2b685211d7a 0x13469d84a90be6 0x2bc3e287e10fea 0x2e7c3bd810115e2)) (q (w 0x38425182a7012a 0xefc4b2823704d6 0x21fc59d83930912 0x293c6098ba309de) (w 0x292c4bb8a45190a 0x10455b86cf00d2 0x2e944368431000a 0x92c69d404d82b2))))))) (q (q (q (q (q (q (w 0x145c3f080699f42 0xd7c367887f03da 0x7ea04ac4ad119a 0x12540808b9f1bea) (w 0xd7c271809515e2 0x13446684ad1236 0x140208ab70d9e 0x13bc0338d5d174a)) (q (w 0x10640987d6800b 0x12026c5a1174d 0x23341e04005997e 0x125c2448ab71676) (w 0x2be256835e812b 0xe5c058801d19d1 0xafc19e81d1072a 0x302c6018137077a))) (q (q (w 0x2c624a824512fa 0x228c5cf818f1b3d 0x2cac5c987c5062e 0x358c23f8b1b06ee) (w 0x2cec46684ab13e6 0x21041c883931652 0x21fc5d2886d071e 0x2adc1ae87128173)) (q (w 0x123c1bb84051676 0x29cc5b08b7f1636 0x2cea069c7f117ae 0x1c4c5d3835d0b9e) (w 0xf0429a8ab70846 0x34c4648f2701ae 0x9340708b9f0fe2 0x2e41df83f1046e)))) (q (q (q (w 0x104c28284bf03a2 0x21fc5398b6116fe 0x2bc45228c8509de 0x2f5c60989910162) (w 0x1e240ac81a5149e 0x2b5c0208ba31e32 0x2e65d2886d0862 0x1fd4367812700d1)) (q (w 0x25455b8b3b0fc2 0x2e424384970912 0x304c4c880b115e2 0x6943c48a4f17ae) (w 0x2b5c0208ba31e32 0x21b40ac8431000a 0x160338d5d174a 0x19e1c98491077d))) (q (q (w 0x160028f2516a1 0x13cc25183ad10c9 0x25624d83f080d3 0xfc2058c2611e4d) (w 0x1f7469c40b981c2 0x16ec2fa83ea81a7 0x157a06bc4a3054e 0x2b5c3bc8d830a6a)) (q (w 0x21fc58d8c6281d3 0x1c9432589fe81f7 0x2e47444101859a 0x1aec2c8839c8173) (w 0x28ec6f18330831f 0x4547af419b901a 0x69e0028b0f1102 0x2e9a0e8c70f1375))))) (q (q (q (q (w 0x8c1e941d79142 0x14d43454023887a 0x124c58d86e70c4a 0x217c430870d0e1e) (w 0x2c3c440885310b2 0x126449241e5800a 0x3a2408f8ab71bde 0x1f7469d878706d2)) (q (w 0x14ec5b9868b15e2 0x39346528e3d0e66 0x10f40028b0f1102 0x45c781e502aa) (w 0x2ada0fdc8ad152a 0x12e425d8af11b52 0x2c3c44088f11f66 0x350469d41fd800a))) (q (q (w 0x2e0c0fe87ef0e5a 0x1458788811636 0x86e3b38001171e 0x195431782910bd9) (w 0x174c0d18b290266 0x159c2b1861b00aa 0x3c9c3ee852103fa 0x25e40d9821b1192)) (q (w 0x29342a68ab31446 0x22dc5b9868b1486 0x7ec3b384af0f4a 0x2dfc5cb8155111a) (w 0x10f4456888114e6 0x1f5c54a8001171e 0x2c3c138895916a2 0x20445784055800a)))) (q (q (q (w 0x13242668dcd1676 0xd84263850283f7 0xf3408d8ce88437 0x57c07780e300b6) (w 0x29cc5b08b7f1ac2 0x18045218bef1116 0x191202dc8b7149e 0x86c02d812903ae)) (q (w 0x37bc0d18b2903f6 0x18645f78bd7156e 0x290c52786cf0c36 0x1dc444588b703fa) (w 0xb045b98b63084e 0x232479387dd0a6a 0x9c43eb843d1102 0x1542f88005161e))) (q (q (w 0x2d4454a8001171e 0x12642ec405b92b2 0x382c463891a81c7 0x37bc07140ef8972) (w 0x14fc51d411b956e 0x2d544fd80290752 0x2bc408d811f0976 0x2dcc5b1878701de)) (q (w 0x15402d8b1b1616 0x22b40028b0f04e2 0x2d4454a8001171e 0x1563eb881312b2) (w 0x378c1ab81931e1d 0x2cec7d58fb304de 0x2e345278bd71766 0xb6c0148b290336)))))) (q (q (q (q (q (w 0x220408f86cf0976 0x2e3c4568005161e 0x25645a88a950002 0xc0c02a8b9f0fae) (w 0x1fe4153857c8053 0x2e34740888b1652 0x27246178977037a 0x2d8c5b88505138e)) (q (w 0x2adc6f7811b0932 0x2a5421e83690052 0x21a44ac8b511026 0x1f5c02a8b9f0ef6) (w 0x39ec337847e8053 0xe445083a5010e 0x13fc5d3837d097e 0x293c5eb84b9087a))) (q (q (w 0x2bc47ba8b29171a 0x2e7c0028b0f0052 0x2dc42f887d700aa 0x2d4454a8001171e) (w 0x309463a405b92b2 0x2c6c24286a7037e 0x3e9c01982f10e22 0x2cec66c88cd1346)) (q (w 0x2dc42f8805b091a 0x22b4440864b16c6 0x12e47ba8001171e 0x2c3c0148af104d2) (w 0x2d446f78ab7000a 0xa02dca9512b2 0x12fc0fe8f910f8a 0x8640f689f31636)))) (q (q (q (w 0x23344d18fa70066 0x22045398b6116fe 0x45c7843d056e 0x12e43bd8869152a) (w 0x2e345278bd704d2 0xa45788f751652 0x1545cf8005161e 0x16c4ac8b510fae)) (q (w 0x2cec01c83d28007 0x2a5421e8ab70006 0x2ca45c68a4f17ae 0x2c3c0148af11eea) (w 0x1f5c02a8b9f000a 0x28ea001c95916a2 0x16e43678aa5018a 0x12e41348003023e))) (q (q (w 0x45c7802915e2 0x145878881152a 0xe4ac8b51115a 0x12ec12d8dd31ec5) (w 0xa60028b0f1102 0x320c63781a71ec5 0x1458784571102 0x2ecc5f380ec8067)) (q (w 0x2e3c435888f1026 0x22dc3258e8a80ab 0x2dcc1fa87870252 0x271c7438bef185e) (w 0x16845d980551386 0xe451d888f174e 0xe8c1d38b29013a 0x25645a8838f10c6))))) (q (q (q (q (w 0x12e457884a71676 0x115c4408f610066 0x16e0028b0f0006 0x2ca404e80550b41) (w 0x12e457884a71676 0x25645a88ba70066 0x115c02d83e70232 0xc0028b0f1102)) (q (w 0xba43fe834280ab 0x2734241854d0532 0x28345088b731306 0x148436c857b141e) (w 0x1a7463e8e1103e6 0x2f4c68b8c490a02 0x29146178ab317ae 0x179c4578a43149e))) (q (q (w 0x1bac2e58ba3111a 0xe240648767172e 0x4a40a1816706b2 0x2b403980db097e) (w 0x324c6c08ca30642 0x1541f6829f1146 0x2e3c10c886b174e 0x295407081191476)) (q (w 0x2dfc7b0805b07ce 0xadc4408a7316c2 0xa455b895916a2 0x2cec243814f08ae) (w 0xcc25c8af1094e 0xa60028b0f0006 0x16841b4832f115d 0x3c2c0bb864b03e2)))) (q (q (q (w 0x324c2078073097e 0x222c3b58ba71146 0x25645a8813d0cb6 0x12e4578848708ae) (w 0xcc1e78de307ba 0x9c45cf88690006 0x1560028b0f0052 0x2ecc02dcbe71719)) (q (w 0x2ca4026c04d010f 0xa41388b9f00aa 0x129c25c8b3b15e2 0x25645a880030066) (w 0x2e3a001c005161e 0x2a54231800114ce 0x1f3c2d0402989de 0x200c01082d08067))) (q (q (w 0x1c9405a8561067e 0x3a0415f82b91c96 0x28dc4c88c85103a 0x399c0a68a4f148a) (w 0x21a41b1843b0fae 0x2b5c02ac2490f06 0xa45d38033029e 0x129c456800307da)) (q (w 0x14587804d1676 0x10ec5d38033131e 0x2b5c124886906c6 0x2f9c71d404d8006) (w 0x263c3eb80551cce 0xd8c181843b0066 0x2b5c124878310d2 0x13455b84990006))))))))) (q (q (q (q (q (q (q (q (w 0x37bc6114033974e 0x45c7404d956e 0x2c3c5a38035152a 0x2c6c3314055800a) (w 0x3b1404ec15310ca 0x2e5c3258c2f0be2 0x13426a8925138e 0x21a41b1843b1102)) (q (w 0xe8c0018ad70f06 0x228c4638005161e 0x1546f78ab70932 0x2e3c0198b29174e) (w 0x199c756404d8002 0x26440238d76816b 0x10ec4588a4f17ae 0x2e5c446804786c6))) (q (q (w 0x3d0c59d80b5018b 0x9243c188690232 0x228c1d1800315ae 0x13454a8445174e) (w 0xcc5948005161e 0xae447e8edc8193 0x192c338828316e6 0x21a40a18ead0822)) (q (w 0x3d0c59d80c50f06 0x1e0c43483630876 0xe8c0018ad70492 0x2a542228ba71146) (w 0x2ca40028b0f009a 0x3160648b8f0066 0x12fc59d86eb0131 0x17bc20681890286)))) (q (q (q (w 0x228c1d188690506 0xe1204cca95088a 0x13a427d8ced03e2 0x271c4c484bf09ce) (w 0x3b7449186eb145e 0xd8c21d80990572 0xe8c124878310d2 0x2e3c54a84450932)) (q (w 0x15d40a18b968133 0x28ec04c888b111a 0x3240628115020a 0x2adc0268a95088a) (w 0xcc5948ba700aa 0xc56b8005161e 0xf46de867a8067 0x21940a185f90aea))) (q (q (w 0x222c4468447172e 0x228c1d188c71102 0x1360028b0f088a 0x17e401e8dbd1475) (w 0x2204223857510ca 0x1458784450746 0x318445a40998286 0x2f9c7a540c590d6)) (q (w 0x3145178ceb034a 0x219407085210bca 0x99c38783e702d2 0x2643bc83230562) (w 0x50c25f84e70822 0x2b5c21d88811312 0xe8c43588c70006 0x1458784451146))))) (q (q (q (q (w 0x2a540268055156e 0x2660198b9f0002 0x38406288e91c39 0x217c01e83e307ce) (w 0x2f32064c6eb1102 0x322076c4450746 0x21944828ba30f12 0x2b5c21d8a3b0e1e)) (q (w 0x228c1d188c70006 0x2e5c2f3804d088a 0x454a80ed0132 0x22040198b9f171e) (w 0x11a04cc005161e 0x8dc59d8ba30f12 0x447b086d3120a 0x228c222804d0132))) (q (q (w 0x1458788810746 0xcc5cf800315ae 0x2e3c0008a9510d6 0x3d0c64081a68023) (w 0x1360028b0f094e 0x69204cc7e30ad5 0x223c21d8ba30676 0x62659d89050193)) (q (w 0x2e7c0018ad7009a 0x454a886b0066 0x1360088b29171e 0x182c157850f145d) (w 0x3840888521185a 0x17e401e83e902d2 0xe9443588c71102 0x138c18d85e5094e)))) (q (q (q (w 0x12742ab4193888e 0xabc47d846d08ea 0x64c06e8481090a 0x2f4c1d284a70636) (w 0x6940648a451676 0x2c3c22384e3120a 0xc56b843b000a 0x21ac4638033173e)) (q (w 0x223c5c78001152a 0x207206ec0111652 0x1f5c3e283551de2 0x148438788f1120a) (w 0xb5463e8a3b0d5a 0x4540b98171020a 0xfa45e9897701c2 0x22d411b8a451496))) (q (q (w 0x2e5c37584390cfe 0xd8c21d88ad1102 0x21ac4638033173e 0x223c5c78001152a) (w 0x1de402680111652 0xe940018ad701ba 0x1360028b0f094e 0xbec51785311a75)) (q (w 0x14840cf8a3b018a 0x5a40708111022a 0x17942fc803d07d2 0x231c4408e370636) (w 0x1458784a7074a 0x45434d41699142 0x1d1c6148c568327 0x10ec147854b0b42)))))) (q (q (q (q (q (w 0x22840018ad70ef2 0xfa411b867f0c96 0x1c3c0c98a3b020a 0x129c02681690dfe) (w 0x145878881074a 0x21ac0198b9f0876 0x223c5c78001152a 0x2b5c06e828d0ef2)) (q (w 0x6240088b290006 0x2e3c43580111652 0x2c6a008c00315ae 0x22841b7804d9692) (w 0x228c19140dd918e 0x11c441d812a82d3 0x33a449e82e500c6 0x25d411c8a29123a))) (q (q (w 0x26bc4d889b70f5e 0xb1469981f303f2 0xe41cc828d112a 0x2d843bc81691652) (w 0x2b5c1b1843b14e6 0x3340a78b3b0916 0x111c271886480c7 0x17d406e8b9700c6)) (q (w 0x2e7c00188810752 0x2c3c08c88c70066 0x222031c011000a 0x14542228bc10072) (w 0x2204432803d07ce 0x4640018ad70876 0x5a62238005161e 0xe428a8bc10111)))) (q (q (q (w 0x2c3c0b483a3079e 0xc56b843b000a 0xe041fd8fa882d3 0x2e8c0b486670be2) (w 0x220422384e3120a 0x5a64638005161e 0x17c41fd8fa901b9 0x2c3c08c88810cce)) (q (w 0x23bc5354189800a 0xf2451d827d0a7e 0x66e0028b0f074e 0x18943f7885f0e71) (w 0x309c7938b1b1a76 0x2c3c440827b0a7e 0x20b4343419f800a 0x2e8c6758b730256))) (q (q (w 0x25d44e18a431766 0xa3469989b117de 0x111459480390732 0x28ec133870f07ce) (w 0x222c0c48b970336 0x12ec55b806302d2 0xc56b843b1102 0x4640cf8b3b0916)) (q (w 0x2e7c0088005161e 0xccc0c440638066 0xfd45e081830252 0x2fbc4da86e508e6) (w 0x3244e1864b1056 0x2ecc044888f0732 0x1f5c59480391026 0x220408c8063133a))))) (q (q (q (q (w 0x2b5c21d8005161e 0x440198b9f0006 0x2d22031cb3b0916 0x39dc2318b1b1146) (w 0xea44638d29101a 0x46a064c5f5021a 0x24145858ba316c6 0x111c0f28b1b0ef2)) (q (w 0x2b5c44088651692 0x17d41d48a95118e 0x2e7c00880c90976 0x22b400184ef0066) (w 0x2ca20b4c005161e 0x5a445184e3112a 0x2c3c06484bb1bde 0xc56b88ad000a))) (q (q (w 0x440198b9f09de 0x3260318a951676 0x138c0488def1129 0x2fbc186409190ae) (w 0x22541628d3302ae 0xe641b1843b0ef2 0x6442f8867282af 0x2243258b6316e2)) (q (w 0x2440ab89051746 0x2c3c594803908c6 0x10ec27788ad000a 0xcc5cf800315ae) (w 0x2a5459d848b0022 0x46a048c0c900c6 0xe045d181550f12 0x22b44408447120a)))) (q (q (q (w 0xcc5cf800315ae 0x18c54a8011118e 0x1540028b0f0746 0x17c402640c98122) (w 0x46c5b18b711616 0x15406487790fae 0x2a5404883a31146 0x2b5c0028b0f00c6)) (q (w 0x231c0198b9f0006 0x37cc58d404d8022 0x2dc458588a10be2 0xd4014405596c6) (w 0x22b40a780550236 0x1e241d28033173e 0x2c3c02684a70fae 0xc56b8011000a))) (q (q (w 0x2f0403a81788053 0x22dc05581f10c96 0x292c17c8d751846 0x1ebc3e18481138e) (w 0x108447a88f71246 0x1f743868df302a6 0x39dc3678b1b156e 0x28ec2fa813b01ba)) (q (w 0xfa4594823704ce 0x2a5408c899d0326 0x129c3eb87890052 0x231c008804d074a) (w 0x10ec0028b0f1102 0xcc5cf800315ae 0xa63c68d448023 0x2e9a019c0e91745))))))) (q (q (q (q (q (q (w 0x1e2401940118022 0x3458d403395ae 0x1458780ef0a6a 0x2ca41d1809c806b) (w 0x2e7c4348b8d1d8a 0x2dc445085f1006a 0x24143eb88b70c96 0x2e3c0198ba7118e)) (q (w 0x22b44408a950002 0xc56b843b09de 0x14587801115e2 0x2e7c5c68b28806b) (w 0x19f4372899d0fae 0x2bc425c88810232 0xd40028b0f0022 0x15d408a867a809b))) (q (q (w 0x50c1478445133a 0x2e5c32584f91652 0x22dc7628889111e 0x2e8c0d2878918b6) (w 0x2e3c4358ba7120a 0x10ec4408035009a 0x2bc425c800315ae 0xd60028b0f0022)) (q (w 0x11144ce8dd7034d 0x1458784b91102 0x1562468baa809b 0x31d40f986eb00b1) (w 0x250c354850306d6 0x1c4424284bf0d3e 0x15459d82f113e6 0x28ec1d38c3b02ca)))) (q (q (q (w 0x44408a8105156e 0x2e8c56b843b01c2 0x12e45d389051e32 0x145878881004a) (w 0x2a540268b290006 0x445788b8f0002 0x13241f7801680b3 0x2a410a8d4d015a)) (q (w 0x13bc5398b7f03e2 0x140a031c289111e 0x312467785511f26 0x18c0bc81291aea) (w 0x15745398b7f172e 0xe944478a431566 0x2ca415c82890842 0xafc0288a95009a))) (q (q (w 0x2f5c02c89a3046e 0x24145d187891e32 0x401284b9174e 0x22040088af1171e) (w 0x293c4c88005161e 0xc56b843b006a 0x13e41474063956e 0x145c04681fe8123)) (q (w 0x138c04886eb00c6 0x8dc13a84211476 0xc56b83a51346 0x2e9c4828ba31322) (w 0x2a540268b29004a 0x16405f8b8f0002 0x220401a8a4f17ae 0x2c3c0088af10972))))) (q (q (q (q (w 0x2a9451d4063800a 0x5e415f806f046e 0x7c40e7812919fa 0x15428183f5156e) (w 0x2cec01c83990996 0x2dfc02c80bf00c6 0x2f5c5218bef0876 0x3c6401a8a4f1322)) (q (w 0x2e9c4828ba30f12 0x1458788810972 0x2ca4447800315ae 0x2e3c0008a95009a) (w 0x2f22031c01115e2 0xa0c28b881d0b86 0x34cc55b81cf1e1a 0x15428183f307ea))) (q (q (w 0x2cec01c83990996 0x290c5f7843b14e6 0x292c4bb8a4f17ae 0x2e8c3c48f19006a) (w 0x9425c8ba7120a 0x2b5c0028b0f1102 0x134594888f0006 0x2bc45c78001152a)) (q (w 0x28ea046c0630022 0x268c0b681750386 0x49c2fd8d891092 0x2c3c1d284b91102) (w 0x6ac27e409d800a 0x2f4c5278bd70a06 0x66410340a9948a 0x108414483ef002e)))) (q (q (q (w 0x4144d182370572 0x13244408a7316fe 0x12e40268b2919de 0x5e0028b0f074a) (w 0x28ea056c27506a1 0xbbc00b80ad13e6 0x2adc05484bf08fe 0x179c04683a5013a)) (q (w 0x18c3258671172e 0x1e240268b29111e 0x944828ba31e32 0x21ac0008a95174e) (w 0x2b5c21d8881171e 0x4457884b90006 0x2acc2ae8005161e 0xd452789911486))) (q (q (w 0x148464f8152802f 0x17d45d3862301f6 0x3a2411b89cf1476 0x19f473080ad017e) (w 0x2bc425c88810232 0xd45228c850022 0x1458783a5002e 0x358c1ff8c3080c7)) (q (w 0x3a2431180fb0a42 0x1f52046c4b91102 0x13942d4852b1456 0xffc6a6862d1862) (w 0x1f846b18fb3097e 0x12e421d88810f62 0x21a446683a50bfe 0x2c747d940a98c96)))))) (q (q (q (q (q (w 0x39ac0548b1b037e 0x273c434808d0c96 0x8cc55b8def046e 0x3cc0a385f5101a) (w 0x13bc4568881021a 0x2bc425c8ad70876 0x293c300855d0022 0xcc01a8a45190a)) (q (w 0x2c3c1d28003002e 0x2360318a95000a 0x220405f8c8d0e35 0x12e42778003115a) (w 0x14587801115e2 0x138435d81be8153 0x30ec4f9871108c6 0x18c04680a91f4e))) (q (q (w 0x22b444083a5119a 0x2bc425c84ef0006 0x5c0028b0f0022 0x12340dd87d680c7) (w 0x2c3c08f808d956e 0x1b3c04640c9800a 0x21944658230811b 0x1c9c25186ff0c1e)) (q (w 0x2343128521193e 0xf2c4e785f510d2 0x1c6c0548463046e 0x220454a80c91eaa) (w 0x12e456b84ef115a 0x14587801115e2 0x29146428a4f17ae 0xc00b8033006a)))) (q (q (q (w 0xd7a046c0631676 0x3c3455b881d0f8a 0x3c6463b8055039e 0x2e9c46389050fae) (w 0xe6426583f5173e 0x2ca401c86e5111e 0x53c02681190cfa 0xcc0318b3b011a)) (q (w 0x2fbc5eb8977002e 0xd45218a4f1496 0x2b5c21d888114e6 0x4457884b90006) (w 0x28ea00bc005161e 0xc7c0e289a5032a 0xce57886cf06be 0x152c1f4886108e9))) (q (q (w 0x206c2b482370ff2 0x73c67e8f0d057e 0x34cc1fa828309c6 0x25e44bb84cb07e6) (w 0x29345258bef1322 0x28bc44c8a43149e 0x44405f8033171e 0x140c55b81f10a2e)) (q (w 0x2dfc1cc84c100aa 0x2dcc3c6843b14e6 0x2e8c0a78ad7002e 0x231c25c89051e32) (w 0x134594888f174e 0x2c3c440801115e2 0x3eca019c003000a 0x37843e2860313c2))))) (q (q (q (q (w 0x2e7c11b85230e2a 0x2c3c44088111346 0x44578843b000a 0xc56b8b730f1a) (w 0xd600b8a2f10d6 0x16451d81731875 0x2f4c6428035020a 0x1e345c78899148a)) (q (w 0xc56b801716e6 0x2b40268b29111e 0x12e40198b3b074a 0x2c3c440801115e2) (w 0x7cc2814035800a 0xae455b86cd0992 0x3bac4c8809d057e 0x2e3406685f5149e))) (q (q (w 0x204411b89cf1476 0xd408c8e61017e 0xcc59d83a5015a 0x1e3421d8b6116fe) (w 0x2e8c56b801716e6 0x2e9c25c89051e32 0x44578804d1652 0xc0028b0f1102)) (q (w 0x6241d480dc8067 0x4643f880ef0c2e 0x2e3c5cf89cf1782 0x30bc44c8b8d116e) (w 0x24145d18033138e 0x134594888f174e 0x10ec27788ad1102 0x14587801115e2)))) (q (q (q (w 0x2b5c00b8b730f1a 0x10ec01440338006 0x5c5b9800315ae 0x18b201ac033152a) (w 0x22a448288f10136 0xd3c04240398fd6 0x233400981a109d6 0xe446388cb1192)) (q (w 0x3c64141841503ce 0x293c4c88f770576 0x5144548333006a 0x9d42fa8eeb0d16) (w 0x118c11b83cb04ee 0x22047aa871b0152 0x12e421d84ef115a 0x14587801115e2))) (q (q (w 0x5c5b9805f0f1a 0x45c7800315ae 0xa2008c033152a 0x37bc0b08d5b149a) (w 0x2e3c00880e1023e 0x2a545b1800100be 0x10ec00b8b730066 0xc56b8005161e)) (q (w 0x70409240039066 0x4612488f8800b 0x9e2001c0031009 0x184c31240178282) (w 0xa644185351cbe 0x31aa019c1070c45 0x5da01ac8770d0a 0x83c10184d70586)))))))) (q (q (q (q (w 0xe61d18445178a 0x1752026c7a51aad 0x1662cf852b03b6 0x17e27182ab0881) (w 0x18e1d1844307cd 0x21617a87df0655 0xfd2046c3af1371 0x293c5f78bd7016e)) (q (w 0x22c43b783f11486 0x71204dc39102b2 0x2aa04ec1e30d26 0x1a22054c37f06e6) (w 0x2a2a05bc5350cfa 0x3532064c4370862 0x145c76840dd897e 0x194c31540e98782))) (q (q (w 0x3ce4838b8a81df 0x3be0778a990d0d 0x11aa079c0f30005 0xa08dc4cf09f2) (w 0x1b0400141258d6e 0x51e33a80028277 0xa0a9c6770005 0x1a0c0014155920e)) (q (w 0x59633c800282af 0xa0b4c6f70005 0x1b24001416d8de2 0x5e6106800282eb) (w 0xa0c1c20b0005 0x1b1400141898d86 0x66636f80028323 0xa0cdc6dd0005)))) (w 0x1bbc001419f8dc2 0x343 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,224),(2,4482937461275769129488100447371396),(5,128657491853445),(6,8671001156069300281517),(7,10872832132),(8,107598567364772951415431209),(9,128657491853459),(10,128657491853475),(11,4381495706021814930979194659872912),(13,13872496527368710979639),(17,2454463750953219159591777145692185),(18,2056277),(20,70126147137343280607690900),(21,1121496923871871078),(22,7969822190145161576581),(24,332153477494246187551254757495941190852756),(25,73752444949314404688797843),(26,9187586560123261616281),(28,58337423119981286930956436),(30,1031440325292630162),(31,93091014645396300601139245),(32,241),(33,212945636025510547506212257796),(34,13208400238713586335751),(35,22472639591637167548207596176265712824099725975588),(36,4949452701289828774407264516849801),(37,968374536876777616),(38,73752924623202166678782085),(39,2454463750953219159590127609946153),(41,9408924953966001070182),(42,96718529974002586751467549),(44,3099417835540070924292),(45,11843354693005629464631),(47,9408708772937415811174),(48,54503702640835042062978554688285376516),(49,9002835366219215044756),(50,762606125262424594248332714009),(51,93091568020694714965852189),(52,9224471030624857383014),(56,604184865318429923084078465157),(61,756688309946753156),(62,40878710345366445172223426327276044390),(63,900812294115631236),(64,2056341),(66,71032841357924768882655372),(67,36574175462402491345723437),(68,299615644908385864837321130025),(70,9076626847212990832787),(72,74356907868123967842836582),(74,2454458795565103913556279076036628),(75,93695551342179360338010153),(76,1099010815598821478),(77,1349352992810900152090681657261079799223721990),(78,619036517499586984766352867476),(81,609135718301478805002182271129),(82,113945612398711187842842662),(84,97318390276254),(85,11678236816),(86,73751411787513495148503173),(87,1126029663510421661),(88,1058471819668168867),(89,9372044968370992652445),(90,64987621946024667106189460),(91,8449631219985866236036),(92,36391997912485491803281662971983863858),(94,72845750589105933259407496),(95,9002857884217620324500),(97,8560230603689764896913),(98,2454463747326441790830877889462292),(99,4706006832039969056498352718389351),(100,864774699459485749),(103,1121522215726424217),(104,36573252963067570082480169),(105,1058471820809281705),(106,616568496435084995077451620504),(107,619039238505004813318645686374),(109,8560118005452542083217),(110,57730672507619521570611232),(111,3732416506929425325266455986593936),(113,2454451367926048846935792969555993),(114,93091568025198314593132563),(115,42207309472557421019712625910641270873),(116,76776014016563977511084189),(118,9003042532902390931589),(119,2454463750953772692532123065196600),(121,79),(122,693273021061321341265286209541),(123,13872496542763753201720),(124,93696215524048504420229145),(125,8634058129976388632777),(128,32521132421010688511474507019644637004703352660004),(132,33854018603800831694340102),(139,8449599696438547390597),(141,8560307181928007909478),(145,6641530511650326749316),(146,1810651),(147,102815948365981),(149,108203325431499792375685158),(150,1764762774112797123438590556241924),(151,139648782508177),(152,108314177724548),(154,299612924825269210624536494116),(155,732894659248524234065264844838),(156,10256777044239291965458),(157,1810645),(163,14564368585),(164,9002835366219214913669),(165,89464680070537568997154854),(166,1042382087364487121385201967145),(168,13872496541113680044057),(169,16711885013),(170,255),(171,16711884953),(172,974901),(174,8043595664438552977548),(178,14564368537),(180,1810649),(181,864783497633407033),(182,1827033),(186,1810589),(188,10805813393),(193,10805813401),(195,36574175336292354722398233),(196,14832803997),(197,36574359938870219509268516),(198,3449113),(199,567042734540487821797209907348),(200,1810637),(201,73752924452054386326315141),(204,17114587351),(205,14967070879),(206,986391685037916307),(207,14967038111),(208,14967087265),(209,9003042532902391062676),(212,96716463916148333211803677),(214,604186074244222532060219474068),(215,96716463898127886650179613),(216,93091568209847548784320557),(217,108203214796076295335501894),(219,1053962173263577112),(220,500914421643819640008954844440831046385670),(227,574473397349129672136638931046),(232,1085493416425758883),(233,11437427216151650689062),(234,5071206583964515220075675475419238),(239,93091014622876103306788909),(244,7010587004609315938406),(245,40545510826309376730891530528487579796),(250,42207978898540510261179624618328359075),(256,56829486815033965795950785193199722566),(260,20106358481430569727552824510834221062),(265,7221300424120186246954465341382701),(267,69219120713224583109705891),(272,113945538629749841471488068),(273,2454451369135565065962815947735085),(274,126941380519149862096740397),(277,2454451369135454385487377970143277),(278,74356870848525686887645337),(279,93091014645394101443600404),(284,732891937394538163725098360867),(286,534854480019712089810678390931),(288,824254399589310608),(295,107598235323386772274356229),(298,36574286156377732485128212),(300,93696215524046854884311065),(306,125907236135075),(319,65289890402512759688601736),(320,7969961814379738636420),(322,6789122479188067024985),(330,10846928735012546469922),(333,10847144912193109418018),(334,8338770590665645785251),(336,92919941062758),(338,96218610196582),(339,100616656707686),(341,100616522457190),(342,100617059360870),(344,783718705347706983),(345,7859159753297432559769),(346,7933059328928938008729),(352,9003074083387744747622),(355,60755311598653848641806438),(356,20106865603573405860867973939865034758),(357,421986027565990630776084689534263832797234),(359,13208332683068834390054),(360,13540234422471194910724),(361,968375087236694163),(362,36573843380488864300204052),(371,20106967047816327990312168550941532177),(373,4828252905907810484640182336047073541291737112),(374,7010586996361904955494),(379,9187446939737579135126),(382,69219120699708835888267397),(393,139653681987788),(396,2040055),(399,66498779238551853317988485),(402,1098984424232886436),(408,7859159753297432445061),(411,89464606297072073175277604),(413,113945723119687133408190509),(419,2454451362788003433116874911965229),(420,8892393618949313044681),(430,96716463916148333211934761),(431,1126029663510429853),(440,986391133470040204),(442,35061247124807245331931161),(443,1062970472634212525),(444,106114751733918),(445,132503030800542),(448,75566866754954021261688934),(450,64987179224166896868991112),(451,93091568025197764837482537),(454,50476453453101349036695572),(461,69219120699700038788685972),(463,1126025815689535661),(464,4650245762565425922575085990649413202125832196),(475,84628054283738580041015316),(476,2056408),(477,8449568162993812086937),(478,11363464596172608667668),(480,1126029663510306973),(482,93694961032856553415655449),(483,7221300424120186246951716562313261),(486,14462598659850004201478),(489,96716463925155532466528281),(492,75566091829558493723254940),(496,846777897163456660),(498,1328622920084013102),(504,299616552193023864870766264340),(507,930967483902603374943049023529),(508,93091568047718511887687716),(512,1144039653234778149),(514,1126025815689371805),(517,855785096552431766),(521,96718234826099057001668649),(526,9372063017956088922215),(528,89464680079549716725309476),(529,9150666052577034305639),(531,13423403111),(537,9150666052578913353831),(540,14362927207),(547,15369789542),(557,74357387276285060783947878),(560,131407277744230),(562,128108339978342),(564,140203907735654),(565,9076843043636752203878),(567,1071984267951915110),(570,9076870065234516426854),(574,132506789159014),(585,75566940483364826897465493),(590,128108474212454),(593,16577388646),(596,128106594902118),(599,128108473950310),(601,132506788896870),(613,93696104717478324525719593),(615,16577650790),(616,106115691405456),(617,36573252940546272940933140),(618,299616551565857086561465901081),(619,106115691372688),(621,1148524020133961894),(626,4464598511229094789156),(632,135803042062438),(633,15235047526),(634,140203772993638),(635,131407277252710),(636,118210990497894),(643,7969961829224621981798),(647,1031442525658071142),(648,13134568225872584286281),(649,9224471036123892121773),(651,1126034061019947165),(652,9003074083387744739430),(654,116009349562500),(655,124805442584708),(670,1144000071621419033),(673,954875284611965060),(674,1026932878649892996),(675,9039706330320982016163),(676,1026937276964839556),(679,179226167279687),(680,179227241021511),(682,7969961824275611672678),(683,14362935495),(684,1148550411500175462),(690,299614134304675812642107269161),(695,855784545454309478),(698,828762947690086502),(706,8191322758109136601190),(710,15053020595190753755202),(711,8191327264457543041126),(714,1121513416546263142),(715,73752924434033389941596262),(717,8449433037409784873062),(718,7933005282983690838118),(721,732897077432204853901338656776),(726,1044943977483362406),(728,574473094970082794893887996036),(732,959366238043398301),(733,75566313294082264026914918),(736,1148547110884655206),(738,9003074085041038983270),(740,139654620700775),(742,972894631594533017),(747,277323052425806752179342671878),(750,8449437548707738624102),(751,9076870066881837711462),(759,9076622342513851834518),(768,3547417),(771,628931575259327735518048051302),(775,9076897091780888379494),(776,76775239122699144586920038),(783,990910679573102740),(787,69217755442460957411967078),(795,1031432078150107238),(800,1031433178601300070),(804,7010591510958326489190),(806,12544240881519320178708),(808,7010587006259187490918),(817,73752850809212523366490214),(818,9003002018100078354585),(838,9224214310602019152016),(843,140200551833744),(848,8154447273364238590130),(850,70125667436400930001584260),(860,986391133604241540),(862,69218973125745250625945748),(867,1058471818124632210),(872,97318457319579),(874,73752592523240602864861316),(875,7859263336088862007444),(876,192420910940190),(883,73752592536779443454517410),(884,72845197051654290124554376),(886,73752592536779443454361757),(890,108312969625746),(901,7010587004609114587238),(904,75565907353110007013286051),(906,299617156803692288304013049892),(909,5030641754480161663230886806749332),(910,693273021061321334668216442900),(914,13134568226422339960868),(920,73753182891143743537709225),(922,1062977070777794724),(925,567041524507777975106390261784),(951,36573843258876828940935204),(976,2056421),(980,534847829968333896031388483717),(983,3481897),(985,107598678090285486655184964),(998,107598678076773038304034867),(1003,112),(1005,108312365498509),(1025,1648378493627318318),(1030,959370087072440467),(1039,102816686710948),(1041,2454429084098647435464511446089748),(1048,8707894644216182374533),(1049,64),(1051,972895731307683997),(1052,8560226109437932511365),(1070,402930214835841725045671472385083341873188),(1097,9002839869819446394941),(1099,8670816494189718904986),(1100,13872496543862660702281),(1102,135801967935590),(1115,1693419987324829752),(1119,1144013823168233604),(1161,9187586551327168594089),(1164,139653682012373),(1168,14499438098204019703812),(1171,792358398794670467272873009184),(1172,14794766178158820032578),(1173,14610172612439680614406),(1174,15089733908562725355524),(1178,36573252963067569612496921),(1179,8449455562006669402260),(1180,74355727132375418508853392),(1183,3252489),(1184,3318025),(1189,9003002018100078518420),(1190,7221379650771543236786418746949652),(1196,193),(1202,93091568047717962198982676),(1207,3547421),(1211,3481969),(1212,3514697),(1214,96718234826099056733233197),(1215,1126034062026702957),(1220,7932955736791659724953),(1221,2080880),(1224,3547433),(1229,3547437),(1230,9002857885317668741268),(1231,76774906955182486582362156),(1233,9002853380617992962196),(1247,193137688850243785514731831302),(1253,2454463750953809455401036138545184),(1254,14499618272979467206722),(1263,139648849559684),(1267,139645292421165),(1268,7121289988698977632404),(1273,9224227824150619988131),(1275,12618036868861838139465),(1294,9372044971119771721881),(1297,3383655),(1308,729666712316706840),(1311,99517413482644),(1316,13872496541113680330839),(1320,1245208),(1322,9002826357370692771973),(1325,139650191515751),(1329,11437260579666835972118),(1330,6862481562933521522712),(1332,49186588024265382620012986421460934664),(1341,102762974726249779869425684),(1348,500914421643819623386151037763385055969286),(1358,9150341748867803717656),(1362,9002826354621578190995),(1365,75565981140045615289761837),(1369,3383639),(1382,9371698170855431282807),(1385,76775239001092608731848850),(1409,139654621216887),(1410,8449599696438547857609),(1413,1031445275377049801),(1426,5152341175044940268721173840601251),(1430,8449586169694599356569),(1445,3434452247611263769442242219671641149629661190),(1449,628947292549509959092209467538),(1450,7859159751647963676829),(1455,67103352950425198752112787),(1461,1144024266716422233),(1462,8191345281055680061597),(1478,13872496541113680142391),(1481,125908846862509),(1493,96718529974003136775774256),(1497,96718530190178667668627501),(1500,1099008066215960749),(1502,65893984296366659362726035),(1505,108203030288100962167349295),(1507,1144019870682652697),(1509,3416373),(1512,2150158270771006118228631549427716),(1513,3416405),(1515,3547457),(1516,93091568025198314727579668),(1517,9408947483511157735574),(1518,3481957),(1519,65969186560206413511435385841876443142),(1520,14647012050793696116740),(1523,3088705),(1524,66497856833785376866992273),(1525,70125113957525223174881425),(1526,1026915284316102803),(1527,3383607),(1528,2629943),(1530,66497856896837421186056339),(1532,3514709),(1533,11363649245956488470569),(1534,102765963355508643472253010),(1538,73751374894025347125452948),(1539,119686534126683053747314694),(1542,9003002018649833939091),(1545,3547445),(1548,6899906537418279641241),(1551,93090424327065744601022489),(1553,96718529973994889230417949),(1555,120410819035284),(1559,3449209),(1563,113643491687329515421761577),(1565,101167217877155),(1566,9076770979996407218326),(1567,9187586561773334339737),(1571,65305546110558776927524043133746167844),(1572,103367511405016791560798230),(1574,75566940623006104307515555),(1575,8449514108801221181593),(1577,1523770),(1579,113643491687329515422146616),(1580,113643491687329513677168696),(1587,2398355981899217051668),(1588,1053968221517553861),(1590,9002880406064584663187),(1591,9002857885867424555155),(1595,2454463750047004410226721511833632),(1596,1053944579265757355),(1598,12544330953511867547668),(1599,9003002020299303198868),(1601,9002857885867424686243),(1602,3416421),(1604,11474419814281224323128),(1605,819747499278802997),(1607,762607638485752462089067536425),(1612,9371788250545633198108),(1615,13134626772667739963428),(1618,8560320698775009566884),(1619,8560320698775009304709),(1622,792318197547033696467142705184),(1623,15348236069760230293592),(1625,8449599696438547783828),(1626,9187586560124268249257),(1628,828761849185280164),(1630,9408668240540568117401),(1632,9224218816401341014189),(1633,1044961022799356073),(1636,1022438076189417620),(1637,4464580470439084851220),(1639,11400632837986386247736),(1640,70126146975197199200444552),(1642,72846340749790159054356616),(1647,1277980),(1650,986391133470040212),(1654,905319193217540233),(1660,299616551602750574709354922016),(1663,73752924452054386326446228),(1673,11363739320698083385380),(1674,99135754527523827993837585),(1675,12618117933655130808342),(1679,589387836901222389219891198113036049293318),(1680,14124386227962115924295612256487645190),(1683,13872496535615048327224),(1686,732891636823294734149783724068),(1687,138003206545609),(1691,7564011843719496237213),(1696,9003002020299303198916),(1698,13872496536163998695449),(1699,7932928714643804045465),(1700,57430765657765662059315344),(1701,13872496542763753201752),(1702,36574175403855696391118880),(1708,13134617770966043172905),(1710,249),(1712,299612924825251183030008201236),(1713,8670825501939333521581),(1718,2080832),(1719,65289410679062857581273236),(1721,2080888),(1724,8191327264457341984921),(1725,756688308402593845),(1733,930967483902603376592316465193),(1739,103916398542876),(1741,8449410519962276364451),(1748,3772827801924709484113824456089625),(1754,1112518865702125732),(1755,604184865318429938479321612420),(1758,73751264213560904868110469),(1765,139650191532151),(1767,107598678076773038303813667),(1771,9002857885867424719011),(1779,55617340003333672759754888),(1781,1144013822497169554),(1786,129207985995964),(1788,999917878962077875),(1789,6936804533563640979589),(1795,102762974739760578751537172),(1797,1126025815689494701),(1798,76776013908412705335124021),(1799,999917328065290387),(1800,102762974708232082422341652),(1802,1058448727910678691),(1804,76770700660638330011238416),(1805,11363739317399145652249),(1808,8560320691077555454115),(1809,604186074354943536047022768328),(1811,8707894651364685750405),(1814,9003074083389556687011),(1819,9408938480160462266546),(1820,1144008870936289381),(1823,59155717019010906622033685300841848930),(1825,762606126184802330880346857501),(1828,107598678076774687773073476),(1829,107598678072269438676475945),(1832,1062977070777917636),(1843,13872496542763148910647),(1849,9003002018649834406021),(1852,9003002018649834152084),(1859,9002970490153102155909),(1860,120411020501140),(1864,9003002018649968648388),(1865,103367511432038939215175750),(1867,828761849185280169),(1868,1026942225304035460),(1869,609131789255712101706524459157),(1870,42207978898540510334971110010352074915),(1872,8080529691580627828893),(1873,609131788111892360949530804372),(1874,8560262140434175893637),(1875,76774648705282250026328229),(1878,65289927187904619238072468),(1881,59156893081821415007425472583243833380),(1882,230483558957223622893112604929533109661092648379793412),(1887,215510655123486),(1889,51180429973374496056475488101119369236),(1890,13872496542763081728041),(1891,13577312604388730216457),(1894,93091014645395750912434217),(1897,7969822189595405746312),(1898,65288746528717261757423752),(1900,8338788606713825362083),(1901,113945095673674101466365960),(1902,20106967047813607907177496640575815716),(1907,4868352767089857845237123508388004),(1908,65288783485254154289569928),(1912,7969898772232433369169),(1913,9076626847213796245663),(1915,7221379654700699738004498948890644),(1917,402938189067800922036604726386664038072329),(1919,9076640358562769789097),(1924,139650661785664),(1925,7969817698090406273160),(1927,544755279439118144216222564484),(1931,17047461916),(1933,36573806527532013210501156),(1936,9002853380617993003156),(1939,129207985799332),(1942,604183655912936430039031128212),(1945,96718234826097957221621807),(1946,8449451060056510636072),(1950,574473094970082794893888233608),(1952,113943656854663998206222377),(1956,762606126184779812882210005021),(1957,96716463925153882460987421),(1958,12544330956260780974100),(1961,13872496543862660833336),(1963,103915996004396),(1968,9002839869818506780819),(1973,1144013822027309205),(1975,1126025814682861725),(1978,100617462063273),(1991,103368729025234195102474310),(1995,96718234826097957221408785),(1998,102762974757775526815367188),(2005,959369537115160733),(2009,1099008066215960757),(2011,968378385771700377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1936020 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0d2c5e10005 0x1a0400141a78bc6 0x6ee33480028357 0xa0dec66d0005) (w 0x198400141bf8df6 0x70e35a80028383 0xa0ebc6f90005 0x81400141db8db6)) (q (w 0x796108800283c7 0x34ba001c6fd0005 0x10b476641e7828e 0xfe24a803e83db) (w 0x2420d8c8710361 0x12bc0e340918ce2 0x7ce367839a838f 0x6a20fcc4191c85))) (q (q (w 0x51c07d41a9891a 0x7ee3e7822a81f7 0x3ba0c7c1f3031d 0xdb40c340ef9122) (w 0x7f621f871c830f 0x29420ffc2711ec1 0xa101c1110002 0x69c2bd419b8336)) (q (w 0x31f429081ab040b 0x82e6458134840f 0x155a106c2a70bbd 0x83e32082a705a6) (w 0x26fa108c2290561 0x3cc495421581e6 0x87607983cc8437 0x273210fc0f30b19)))) (q (q (q (w 0x3cc494422781e6 0x8c60798c468457 0x3ad2096c0f30259 0x3cc603423381e6) (w 0x92e0798b4a8477 0x175a128c0f31a3d 0x3cc5e8425b81e6 0x826079820884bb)) (q (w 0xb22134c0f305d5 0x3cc04d426b81e6 0x3ce09e85ee8137 0x141210dcbe10435) (w 0x198c0ea426d86da 0x9be08c80be83ab 0x4a13cc4b113d1 0x9ee3d08df51ede))) (q (q (w 0x22b43bc85c91169 0x17cc0e18b0484fb 0xb40828acc8387 0x11146a381431d5a) (w 0x2e740de8dcb0746 0xa3e0ac888d1632 0x24e200bc09f002d 0x7941d184450286)) (q (w 0x22341478b19173a 0x272147c88902b2 0x83204ec8d7032e 0x1c46db41978946) (w 0x9c444284af189e 0x128c0794071888e 0x223c21488b081e7 0x842b08058841b))))) (q (q (q (q (w 0xafc392881d1d8e 0x32143e7824906ca 0x293c5228a371322 0x1dec43488b1029a) (w 0x32f2010c429111e 0x60c0c042918746 0xd3c0b18d48852f 0xbfc16b80a1014e)) (q (w 0x130404d429998f2 0xb0e0d2857a855f 0xb162cd813d0c4d 0x2f7439280591039) (w 0xebc4ef405992ee 0x40c4ef42c9875a 0x12945fa4103821e 0x221422b81fe821f))) (q (q (w 0xb361ca84d283ff 0x55e18c81571969 0xe6082813d0071 0xd1a13ccdeb04f1) (w 0x2e740ab8bb7084a 0xadc22b8f35168a 0x2d645da84b915f6 0x2ccc4428a1d0962)) (q (w 0x315c141807085b7 0x271c5f78c2f07e6 0x21ac2128bb31386 0xb6c0678bb71606) (w 0x12e457d8bb50bfe 0x28742588b590982 0x2d145998399110a 0x33e15b84571e6a)))) (q (q (q (w 0x21841d38ca713bd 0x221422b811907ce 0x334216dc1ff04e2 0x3b44ef8e2100f2) (w 0x115c16d8b95019e 0xb960ff8271110a 0xa642c985430161 0x2eac599829f046a)) (q (w 0xda46a58a4f17ae 0x12c45a28afb16b2 0x1c3c1f38f350972 0x115c15b8009074e) (w 0x221450e848704e2 0x1e7c5da84af0bfe 0x1e945bd865910d6 0x352a058c7a3176e))) (q (q (w 0x12c457d8b590676 0x2ccc1d28b450972 0x2c44ef80ed1b7a 0x2edc5bd886b0cb2) (w 0x1e8c25787a5176a 0x7fc13884570f3e 0x33a058c885143a 0x2e5403882a70132)) (q (w 0x221422b84af05b6 0x31c4ef407184e2 0x9c43f181d10e6a 0x26407689de8133) (w 0x221422b82e503a2 0x1c6058807103fe 0x2e5408c81650d79 0x1c622b827100e2)))))) (q (q (q (q (q (w 0xc40c081a11bf1 0x2ed2018c1650c42 0x16542598bb7010e 0x21c2138030810f) (w 0x12e42588afb16b2 0x2ccc50e8071175a 0x1b41d28b4500c6 0xf9c1d389df1d0e)) (q (w 0x46422b86d71ec2 0x7c41424031910e 0x270c5218cad116a 0x130421283f317de) (w 0xa0c43487811e12 0xb745db8b0306b2 0x2dec0188c3f05c2 0x2d144ef8e8700da))) (q (q (w 0x215c1d283a71666 0x3d841f38063071e 0x115c36b8071175a 0x221c50e84870232) (w 0x1b62588a1c8063 0x19f4043c13b1819 0x2660188deb110e 0x1b5c04c81651e59)) (q (w 0xc4443811908ae 0xe8c6a3403180e2 0x22346e582a7173a 0x35745db84571116) (w 0xa9c07989de8133 0x220419240b18c0e 0x1b201cc0391bd6 0x26444c406d9102)))) (q (q (q (w 0x2e540388bad0f02 0x31e6ae8bb70062 0x24b435786b1043d 0x1c1401380eb0c0a) (w 0x33e3928e49107e 0x148c43787211dee 0x279c0d0c6590f02 0x12e425d8afb1582)) (q (w 0x2f4c6428881143a 0x2dbc53e80c7148a 0xc45ca8071175a 0x1f5a063cd5d176e) (w 0x220450e84b91c72 0x28720ffc071175a 0x2d6210fc8810976 0x4fc599842504f2))) (q (q (w 0x115c338817d0286 0x9e603c8d5d176e 0x21bc142cc85195d 0x1c45d68031172a) (w 0xa6604c8d5d176e 0xa6439080cf1299 0x2e544378b6f14fa 0x7fc0388bad0062)) (q (w 0x8dc25d83e0819f 0x1c45d684570e4a 0x33c56082850222 0xc45ca886f03fe) (w 0x35745db8071175a 0xa9466a40cf8132 0xdec0828ed2850b 0x115c16382df1bd6))))) (q (q (q (q (w 0x2ed43b5876700f2 0x2edc0388bad0ef6 0x4bc05542999aba 0xa847b58ed30302) (w 0x1dec5da82850532 0x2eb46ae8bb70ed6 0x115c03c876700e2 0x2dec06781ab050b)) (q (w 0x4bc49c40cf818e 0xa960d58b7a8533 0x50c14c42db818e 0x17ac12e4299870a) (w 0x3dac53d86090432 0xb765b78a7d01c2 0xb863d381a50b05 0x9fa14bc111052d))) (q (q (w 0x2ccc2e883a30532 0x2d141b48bb3103a 0x2d6425c84a715f6 0x7fc440806d143a) (w 0x293c5258bd712ee 0xa141708bb5115e 0x115c067852105b6 0x2eb40188b9510de)) (q (w 0x2646ae8bb700e2 0x33e0638b7b00f2 0x2e544378285115d 0x2edc0388bad0062) (w 0x29140d580991aba 0x31c5bd80cf17a6 0x9e40f889ca819f 0x2645d6886f0302)))) (q (q (q (w 0xadc1168a65050a 0x115c03c82971582 0x1045da8369029e 0x35745db864f173a) (w 0x2dec067864b172a 0x2bec0388031018e 0x2d644408a1d0972 0x2f9c5d5427980da)) (q (w 0xf4414c8b331cce 0x1045da836904f2 0x2d1453284b915f6 0x1b41168a1d16b2) (w 0x21bc0a782b71102 0x2e741428071175a 0x2edc14b8ac10c9e 0x192c0188b951aba))) (q (q (w 0x31c5bd8079019e 0x78c37440c788ae 0x18f45af817f13be 0x115c3d385b10c76) (w 0x215c52a80710062 0x33e0638079108e 0x115c3e78e9715f5 0x31c42b8071175a)) (q (w 0x399c0368b58845b 0x2e544378c85148a 0x2edc0388bad0062 0x31c4548b331aba) (w 0x2bec19d8e6684f3 0x207c74b8b59168a 0x2e54437845700da 0x2edc0388bad0062))))))) (q (q (q (q (q (q (w 0x8dc06388571aba 0x2ed411682790e46 0x133c5998701019e 0xc45ca886f1152) (w 0xa140638071175a 0xd14103838a819f 0x38416b8235062a 0x29141f3829f17a6)) (q (w 0x22bc3d38deb13be 0x10742d880391e16 0x2eb443784570872 0x2874429809900e2) (w 0x31c42b884714aa 0x2e74327828500f2 0x2edc0188b95019e 0x33e45ac40399aba))) (q (q (w 0x3b4c0c0837903e2 0xb1c16f83dd06b2 0x128c2d88b3309e2 0x2e7432780390952) (w 0x2e544378457019e 0x2edc0388bad0062 0x121c42b8a551aba 0x1e40638847143a)) (q (w 0x205408440398356 0x158c0ec833f0f66 0xb3c3a185111a2a 0x32144bc89f71892) (w 0x29145268ab31446 0x1c04291886f1486 0x7fc28840cf8a9a 0x2c40388bad190a)))) (q (q (q (w 0x215c52a8a1d094e 0x211c01c8b7b00da 0x81e0188b95018e 0x76412d85890211) (w 0x312468a8563067e 0x276c167874313ee 0x352c1038a2513fa 0x1c045ce854d019e)) (q (w 0x21bc53e80b11152 0x148c42b8a550132 0x19640388bad0f02 0x35745db8031172a) (w 0x2dec0368a1d094e 0x2c606388470072 0x2f4c64281ff0341 0x2ccc21288b5148a))) (q (q (w 0x87c5ac8ac10162 0x2dec3c0865900da 0x35745db80990072 0x2eb40188b9510de) (w 0xc65b78a7d00e2 0x2a7c01cc0011065 0x3a9c40f406d8062 0xcc44ef4071894e)) (q (w 0x221c4068c831bd6 0x2c622984b10133 0xbdc5db87771a89 0x296c5bd83f50252) (w 0x221c13882c11616 0xf145ce806d172a 0x31e5998031153e 0x352084cdcb1ea5))))) (q (q (q (q (w 0x2e343eb40d58632 0x2eb406a8bb703ff 0x30bc1e28b9d018e 0xf4c4e189c717de) (w 0x2d1456084c10732 0x1c425d88eb11d2 0x2f1c5ac8b330132 0x2a7c0368b950162)) (q (w 0x129c49340c78062 0x1c0471f40d5890e 0x18840ea8e9107aa 0x1f5c0e0877b0772) (w 0x7fc5228c850276 0x221c5998bad10d2 0x11645db80b116b2 0x1b45ca85f1018e))) (q (q (w 0x7dc0718afa840f 0xf543b88ac11c16 0x18840ea883716d6 0x4ec3eb81c11616) (w 0x1e842f88887153e 0x2e540588b59040e 0x11645db803100da 0x2fbc07c4207818e)) (q (w 0x129c06a8b451386 0x2eb41d28cfe81ab 0x56c0ff8b4501c2 0x2fbc0c68c2f01f2) (w 0x195c44389c3138e 0x81c5ce80d50266 0x2f1c0638459176e 0x1b45ca80b116b2)))) (q (q (q (w 0x6360188a9f1666 0x47c52481f31759 0x2bec5f78ac11486 0x13045d980f907a6) (w 0x158402c41f38cae 0x8dc1b482230e4a 0xfa4763801d15f6 0x25dc070815f1e42)) (q (w 0x292c6b08601190a 0x7fc3bd8a4f148a 0x1f141d281330cae 0x6340f98b451f66) (w 0x2edc1038b9d0fae 0x2d645e380c708b2 0xc454f8b330162 0x1b45ca813b110e))) (q (q (w 0x2b041b481ae803b 0x9c47058fab15f6 0x2d14466801d175a 0x2d64599818d03e6) (w 0xc454f80b1178e 0x2e740638459176e 0x1b45ca813b040e 0x43c6f5401d8fae)) (q (w 0x7ca02cc11f1f56 0x1645a280f917e2 0x740f881f71582 0x2c45e38b591666) (w 0x11645db8031153e 0x4ec1038b9d018e 0x763eb806d172a 0x7425d853d01a9)))))) (q (q (q (q (q (w 0x11645db8207173a 0x2c45ac8bc7018e 0x2e545998031153e 0x2234011401d80da) (w 0x3c16980e7173a 0x221c0598ac10292 0x742218071168a 0x2a7c4198001172a)) (q (w 0x20424940598062 0x2edc25f886900b2 0xac30382a70ca2 0x2cc27783a30946) (w 0x742218071110e 0x2a7c4198001172a 0x2dac0b0402b8062 0xb5c5da80510f4e))) (q (q (w 0xd641b4860105b2 0x1dac45889cb149e 0x2edc2e4843d10d2 0x7dc7ba8afb090e) (w 0xac44380b31582 0x110c04c83dd01c2 0x484086800f053e 0xc454f8001172a)) (q (w 0x1666ae801d1066 0xc6448981530479 0x18c6f584430dae 0x2e54443801d00b2) (w 0xc454f88330002 0x61435681b480db 0x13144b78e190c4a 0x1f2c3e983070a42)))) (q (q (q (w 0x8c527835b06ce 0x22d44e584e50316 0x10f4434876b01ce 0x97c0368bb70b92) (w 0x1b5c03182371bd6 0x264243802b00b2 0x1c45a28f7515f6 0x2cc56081f70886)) (q (w 0x45ca8887003a 0x8e4198031153e 0x2e743b886571b51 0x2ed418c88a9176e) (w 0x3c0e88607164a 0x2eb40d18121021a 0x1c457d8ac10046 0x221c04c8f750166))) (q (q (w 0x20cc2778001172a 0xc454f801d0886 0x8e09d8b92803b 0xdec054845b1dcd) (w 0x177477985f50696 0x16ec0cb84af01ae 0x3292015c4a3054e 0x1dec1e340318f4a)) (q (w 0x24dc05f88be80b3 0x23c448c800d0c36 0x1e843f884b91062 0x277a006c2771106) (w 0x18e6378dfb1bae 0xc9c39c83830fb5 0x1f7c441870d010a 0x93a036c2f50942))))) (q (q (q (q (w 0x1c607e85291f3a 0x1cca042c393191d 0x9cc0264099888e 0x2a609082fc809b) (w 0x21a058c1ab1add 0x322412c408782ca 0x107c436888f0cae 0xa8408d40b38722)) (q (w 0x125c03240bf89e6 0x17d429b851c80cb 0x109424482ae818f 0x17d428e40d590da) (w 0xeec21c82c481af 0x802073c079056a 0x1134015829f0a9a 0x78c05540f990aa))) (q (q (w 0x43616580fd83ca 0x220c139853f0359 0xa63d28028821f 0xc7a08dc5210f99) (w 0x4ec6138545037e 0xec0984121897a 0x1e40d5817e8263 0x5263258ef08267)) (q (w 0xf9a0a9c1e502ed 0xdcc6f3415f9102 0x10e40d580a282c3 0x2e72051c079058a) (w 0x6f4756418582aa 0x67c0f28d48831b 0x6f41408643005a 0x50c226898910c6)))) (q (q (q (w 0x24e20cfc1851152 0xb43d481e50806 0x67c4548143089a 0x5fa0d1c185037a) (w 0x6be03981ad83ca 0x4cc0f784271af1 0xa9c0d789390156 0x68c1408d470546)) (q (w 0x22a40a1844d037a 0x3afa099c19f030a 0x6167088e07044e 0x67e37a813b0c3d) (w 0x37e04f81dd01bd 0x5dc0bd81ab00fd 0xe8c003810501be 0x1e2228141013e))) (q (q (w 0x36dc39c88270845 0x3142908523175a 0x2b345ca82ab0452 0x38408a86151ed6) (w 0x5c0f5878d0c96 0x213442f88ad16f6 0x27c49c8ef30bca 0x5041d18855081e)) (q (w 0x37e222829115c2 0x1ab45da81a50005 0x2f4c15e860906da 0x9f45278a451322) (w 0x41643587790876 0x2eb438080a51d89 0x152c2b885770e6e 0x4143278b9d1af2)))))))) (q (q (q (q (q (q (q (w 0x8a45ca877910d6 0x38408c80510556 0x5ec0bf8acd0a3a 0x10ec06f81ab005a) (w 0x103c14181ef15c2 0x179442a8ef31272 0x27c1d1885f109a 0x1c22282910282)) (q (w 0x193c2f38104814b 0x5fc5ce80e100a2 0x37e0d5864302f6 0x179c74987070309) (w 0x288c5e9812b0a9a 0x29145ce80e11566 0x349c0de81771486 0x2dec00b807f0cb2))) (q (q (w 0x29c158800901be 0x2dbc0a081cd013e 0x7844358ae10876 0x1024141828f03de) (w 0x6ac44081ea802f 0x15d44ef8f6b005a 0x1c0a083a3002e 0x111414881e1014a)) (q (w 0x283c29283a0800f 0x31410c88c30e0e 0x3dac70381850db2 0x2dec0f580ef01c2) (w 0x179c5b78a7d039a 0x9f45228bd30ef2 0x5e570886b0c9e 0x444560848d01a1)))) (q (q (q (w 0x193c00b81ab02f6 0x17bc5ce88470946 0xe8c14780071a8e 0x12fc570843b0282) (w 0xa4426f8b4503c2 0x1f8c2114007888a 0x5fc39b8db50356 0xaf41248051175a)) (q (w 0x32e457d83630572 0x384062852103c6 0x84452783e71322 0x193c2f3877904fa) (w 0x214c42388890946 0x102c2078b9d0506 0xe8c43580071f6e 0x10ec4568141014e))) (q (q (w 0x1e222829115c2 0x102c20782110945 0x7ac0d5817a802f 0x221c1f3801703c2) (w 0xe8c0038b950232 0x11141488141014e 0x1e22282911ae6 0x5e22283a31d45)) (q (w 0x59c208838d0ae9 0x36f41f389df01c2 0xb622283a31ec2 0xaec055805102a5) (w 0x128c2088283055a 0x282c07586b280ff 0x1a4402b822b04ba 0x4a409e8d1714d2))))) (q (q (q (q (w 0x16ac382870300fe 0x2f4c64286050e4e 0x29142f38ab31322 0x1c545ce8a43149e) (w 0xe8c14781bd1b16 0x21ac5b78a7d088a 0x196441180e11e36 0x148c11b87830876)) (q (w 0xa5c560407f976e 0x1c14381825d01d6 0x1a4402880570b56 0x345c53486050e4e) (w 0x2acc4c88bd3190a 0x1c545218a4f148a 0x4f444685e71b16 0x3ab400b8b9d0252))) (q (q (w 0x208c25180e100fe 0xe8c32c85231e36 0x10ec5b78a7d088a 0x8dc5db878310d6) (w 0x27541188bb480ff 0x2dec5b7855108fa 0x1594356897e813f 0x2e74428864f05aa)) (q (w 0x15d46a385ef15f6 0xf7c1ee822904c6 0x11141d180e11ed6 0x12e45f640a58f06) (w 0x9f4527899114d2 0x128c028864f133a 0x5c0be8b9d108e 0x11141d180a51d5a)))) (q (q (q (w 0x1e0c38c886b0876 0x2965708d5d176e 0x327c21985210585 0x37420640a78e32) (w 0x7c409780ab055a 0xb740c040d18946 0x1abc5da807101a2 0x27c23e85870b16)) (q (w 0xa5c79e8ac1014e 0x3124534854b00a2 0x2acc4c88bd3190a 0x22d45218a4f148a) (w 0x4f40a18b9d0c9e 0xe8c14780a50252 0x21ac2ff843b088a 0x8dc5db87830e32))) (q (q (w 0x2b846ae807f16f6 0x1fc5bd81ab000e 0x1c66ae8ae1000e 0x33c25188810059) (w 0xa3c0de88b5173a 0x10ec53e864b054a 0xb65db878310d6 0xe8c63e80e102bd)) (q (w 0x13aa03fcbd3088a 0x351c1a9809f903e 0x291403f8b9d1f6e 0x13bc32c85231b16) (w 0x21ac21d84450746 0xa641a98cec814b 0xe8c4548fb71a8e 0x33b40d640a7888a)))))) (q (q (q (q (q (w 0x34620383530156 0x8140bf854b1f1d 0x3760558ced03ca 0x2f206fc43b0111) (w 0x123406f8bb5034a 0xf9a05ec2971582 0x211c76c81059ed6 0x151c1f3411590a6)) (q (w 0x1044046816313be 0x2d1405e806f022a 0x12fc068834f09ba 0x2f605384450746) (w 0x15fc2bd81a50865 0x128c1f3816301a3 0x45622283a3108e 0xaa44ef806f01a1))) (q (q (w 0x152c08a840d055a 0xe8c094813d1892 0x2edc327828f088a 0xaa4423810480df) (w 0x2f4037840b081e 0x2acc03f852101ba 0x193c45a8a43148a 0x2945bd80a7173a)) (q (w 0x10ec22283a3051e 0x2edc3c1871910d6 0x2b846ae8071005a 0xe8c0c6402d800e) (w 0x3b6c13e406f888a 0x5c02884a30ef2 0x86a00bc13d1e16 0x15c02e8c4903b2)))) (q (q (q (w 0x15344fb828b050e 0x2acc4c880f3057e 0x3b745218a4f0506 0x6ac5bd878d1b16) (w 0x1bc5ce864f002e 0x3dac4ef8363019a 0x8dc13b826715f6 0x21ac21d8b6f14fa)) (q (w 0x5e147888501da 0xd740d487fb1c31 0x2ed41b188171f2e 0x1f143f18b4515f6) (w 0x25dc39c881f1972 0x169c357852117ae 0xb540628a4f1496 0x21ac21d877904fa))) (q (q (w 0xf8c24383e701c2 0x1462f3864f110a 0xbb46cd847b1d39 0xf8c1f384a30556) (w 0x1c3c1d18885088a 0x3edc76c809e80af 0x2b0402b8051173a 0xf9c4ef81110e1e)) (q (w 0x3b414780171ec2 0x13bc0168bad110a 0x2edc00384450746 0x62a003cae11aba) (w 0x59409d861f0a42 0x221c1f38237002f 0x111405a8b9d111a 0x2d12016c1190746))))) (q (q (q (q (w 0x8dc15984a7008e 0x21a405a8b9d111a 0x2bec3c1802d0946 0x10ec1338bad04c6) (w 0xe8c443811907ce 0x21c0cf402d888a 0xf9c016804782ca 0x1c5ca8119110e)) (q (w 0xe8c5708d5d176e 0x6243764007888a 0x135c1bc8bea805b 0x1882028c44909b2) (w 0x350202bce730246 0x55457d405d8d76 0xc6387803080df 0x187a038c4a9017d))) (q (q (w 0x4ec0a386e7018e 0x1f74057407f910e 0xcfc14a409f91aa 0x142052c7430e8e) (w 0x602028c2a70952 0x28403a80dd17fa 0x39e203ac5e70356 0xf41f440a1909e)) (q (w 0x192c6448a62807b 0x223c0bb81810252 0x92a053c41f10da 0x9447cb8f330992) (w 0x2d66098bd7092e 0x168a05ec1bf0395 0x131c0e940bf9df6 0x288c5f78bc30526)))) (q (q (q (w 0x315c3b38098818b 0x51c0e140999162 0x17c40e08620818f 0x14d424e85c4819b) (w 0x16fc05e861e81a3 0x5428e40bd8b6e 0x21fc613862504f6 0x37636782fd1bea)) (q (w 0x6545aa83a70da9 0x3747878c690e5e 0x3dbc43f811f0152 0x1e841af86cf1bea) (w 0x44c06483f08153 0xfda064c86d01c2 0x37621a815910d6 0x3b63d081750809))) (q (q (w 0x29403089411309 0x288c02280ce80c3 0x1032022c7011486 0xa9c03e40cf8d2e) (w 0x3134016407d841e 0x76c02b813101f6 0x17c431f8c3d1d36 0x4ec748894b03ce)) (q (w 0x1774324402d90fe 0x3ce279851e80af 0xc207dc13b11e1 0x17d406b855708b6) (w 0x382c03740318be2 0x44e61d806e820b 0x2a0a08ac1471609 0x15640298a970f06))))))) (q (q (q (q (q (q (w 0x2a0a029ca9f1116 0x1e043c68a97032e 0x11a402984f91522 0x22345498a9f1116) (w 0x1e1c39d8a9680a7 0x14c54d877b153a 0x2234549888b115a 0x36c41c8a3880a7)) (q (w 0x12a406780c305a6 0xe8c22182a700e2 0x192c11140c389f2 0x1bc2bf85d10f9e) (w 0x1bd413a802f1072 0x23fc38540cf9472 0x37a06dc1451c1e 0x161432583fd1126))) (q (q (w 0xe8c25f88ff0c7e 0x6ec31f412389f2 0x4a644584f91112 0x1b8c31a8ea5036d) (w 0x48c20a804b0252 0x13d406d8a39019e 0x11ac237884b10be 0x13e42e083a300a6)) (q (w 0x2a2c2878a9702d6 0x2a4c0618a8309b6 0x5645428a9f111a 0x15ea067c8891116) (w 0x36e2ed85330376 0x1ac4408e37036e 0xe8c44484150096 0x36a091c159150a)))) (q (q (q (w 0x222c4468a9309f2 0x220471b40db80d6 0x48c34b80db036e 0x17041d1846109ea) (w 0x2a7c4468a9309f2 0x33c4458159150a 0x192c24380de819f 0x1b8c1fe863f07c6)) (q (w 0x1a5c06d81b717b6 0x30c54183a3097e 0x2a7c26d8a8b0b82 0x217c4258159150a) (w 0x2a4c27c80cf08ea 0x36e444888b111a 0x216406d81991201 0x222427c80cf08ea))) (q (q (w 0x2a7c4468a931116 0x2a4c0dd8554819f 0x22da06dc88b111a 0x28dc522881d0292) (w 0x35643e7814d190a 0x1bd413a802f00de 0x14c4148a39019e 0x143c54b816b09f2)) (q (w 0x2a0c26d8a8b06da 0x2a7c4468a930186 0x22244458159150a 0x534112402f81b6) (w 0x13e41028696819f 0x15bc102804a81b7 0xaac23a84f501b6 0x22244468a9309f2))))) (q (q (q (q (w 0x3a6206dca9f1116 0x220425c88f10702 0x148439087c5118e 0x38dc0ae40df952e) (w 0x1ec05d80c11102 0x20d464280df01b6 0x2a5c067806f0746 0x11d43fc85ad093a)) (q (w 0x5ac27c82ab01e6 0x155451c805f1516 0x223454980c31506 0x222c0ac8a85153e) (w 0x1ee41480531112 0x12e447883810009 0x1f144638881147e 0x1651c826301e6))) (q (q (w 0x1440b807b1469 0xdb454b80cf00de 0x2a2c0b5849d0ff2 0x17c2d682ab08ea) (w 0x20a42aa8a3901e6 0x2a0c27c83a300a6 0x2a7c4468a930186 0x22244458159150a)) (q (w 0x164468a930376 0x2a4a029c8c7153d 0x17e54f888d0332 0x1ac0d384f70b01) (w 0x163c203804b1202 0x17c15684f90376 0x2a7c4468a9300a6 0x14004802f1112)))) (q (q (q (w 0x3d0461b40059116 0xbe43f805c8013 0x1ba025c05100ad 0x333c0424051873e) (w 0x1ba029c86d1af6 0x3a1c05b40578972 0x2d6202ec88310be 0x25c419405f8982)) (q (w 0x1ae2148a4317de 0x47c2dc8aa50da9 0xfa203dc887063e 0x46425c8a3f008e) (w 0x25e0aa8bb4810b 0x11fa05bc87f01f5 0x1afc04e40c1919a 0x13e447804e813b))) (q (q (w 0x1ba061c3a51809 0xdfc03740db896e 0x3ee255806e81bf 0x1ba091c7f100dd) (w 0xca403740938126 0x4ae25e806e8253 0x1ba047c08f00dd 0x1f84037412f863a)) (q (w 0x4f617a806e8263 0x1ba0a0c37300dd 0x1a34037408b8116 0x51651f806e8287) (w 0x1ba0a4ccc100dd 0x2fa403741539346 0x57e6b1806e82bb 0x1ba0b1cc1900dd)))))) (q (q (q (q (q (w 0x1b1c0374167977a 0x5de181819c82d7 0x1ba0bec9f300dd 0x330c0374127824e) (w 0x626132806e82ff 0x1ba0c5cb2d00dd 0x2ee4037418d8a2e 0x65e5c9806e832b)) (q (w 0x1ba0ccc89700dd 0xddc037419d83ea 0x68e69b806e833f 0x1ba0d2c3c100dd) (w 0x1c4403740e981d2 0x2b6056806e8353 0x1ba006c00d00dd 0x8c03741ad84de))) (q (q (w 0x486090806e8047 0x1ba0d7ce2700dd 0x1b4037406380c6 0x6d6289806e80db) (w 0x1ba054c3030151 0x58403740ed81da 0x1ee03d806e82c3 0x3a037c08500dd)) (q (w 0x1822005c0130016 0x2a009c5eb01d6 0x49c5a2400b802a 0x2c6476189de802b) (w 0x38408e811f0216 0x2acc03a80aa810b 0x1d65228bd31486 0x1a92025c04b00f9)))) (q (q (q (w 0x12a403c80710122 0x16e02d8baa80e3 0x19e629824d00cd 0x392c6e783e50535) (w 0x2644642814b066e 0x1f3c1248a4f148a 0xa3c0028b6a80fb 0x1f445b88b10cba)) (q (w 0x5342728a37102e 0x9243c18b3310d2 0x2462002c3650f9e 0xe8c0ea85f10c1e) (w 0x21fc1dc8b19173a 0x22c43258159111a 0x128c40b807d116e 0x5342728b95146e))) (q (q (w 0x2ccc3e78365000a 0x16124878310d2 0x262a03ec4bb0151 0x17fc0038b330042) (w 0x24600e8ae11ae6 0x464048814500fd 0x3b14380822080ff 0x1484089846300d2)) (q (w 0xc4c2f9802f0dce 0x23c40da87c50262 0x15c0a3813b03ce 0x13bc3c18869115a) (w 0x221c00e8ae10876 0x12034cd7300fe 0x1045da80690042 0x2b846b9843b0bfe))))) (q (q (q (q (w 0x14a41684069803a 0x33c3928ec71006 0x924000843b0f9e 0x262c3c188691c96) (w 0xae469682bf0512 0x292c4c88c8512ee 0x1e0c0848a4f148a 0x2ccc6b9843b0aba)) (q (w 0x2e540008a9f000e 0x2b841b1824900d2 0x399a03fcbad003a 0x35cc570878310d2) (w 0x454f80071666 0x6440da4091803a 0x75c11b885c8153 0x277c0cc815301b2))) (q (q (w 0x4940d483131ed6 0xe94056801d15c2 0x1212055c8810152 0x5140a986b9025e) (w 0x3b62067c3a51102 0x5f4276843308ca 0xf5c0cd85830af6 0x33c0b781711ed6)) (q (w 0x4c440e83130ba2 0x152405588f10f8a 0x13bc3c181ab0152 0x9452589771322) (w 0x18c5a283a5015a 0xdb402a8f571102 0x2444568a4f17ae 0x1c5998041176a)))) (q (q (q (w 0x745708d730876 0x1a45ca8001153e 0xa031c07f175a 0x60c2e881c50d4e) (w 0x4c440e83130356 0x6340ba88f10f8a 0x36c5da8881004a 0xdb40318cdf0406)) (q (w 0x292c4bb8041176a 0x454f807f0122 0x2eb43c18069172a 0x35b46b9801d15c2) (w 0x1a60c1899e80c7 0x2b845da802100dd 0x2ccc4408bad1ae6 0xe945ca801d000e))) (q (q (w 0x11c03d406f8082 0x7c42468cdf0d9e 0x31dc02d8057035a 0x1045da836d0042) (w 0x4640378b4500be 0x13bc4408bad172a 0x372c5998ae10876 0x866b9801d000e)) (q (w 0x5d447887c51511 0x15402b81cf19be 0x2ed41b680111a9a 0x53c440878314fa) (w 0x32145278bd7004a 0x132c5258977148a 0xe64277805f07ea 0x19646c58a4317de))))))))) (q (q (q (q (q (q (q (q (w 0x18c5bd8dcb0042 0x2eb44348ae10876 0x740038b331ae6 0x30a023cb450082) (w 0x1c9466f80e1046e 0x16e29181a11dee 0x1f1447881690155 0x2ed41b6801100b6)) (q (w 0x321402384a70082 0x293c522899117a6 0x8432c80251b16 0x2dbc53e80071b96) (w 0x2dec5d6878310d2 0x35cc21d888100c6 0x337a008c01d15c2 0x38408f81fd03ee))) (q (q (w 0x293c02b86010e36 0x61c6a282370492 0x1040008bb5172a 0x10ec0088a9f16d6) (w 0x2eb43c188ad09de 0x2dec6b9801d15c2 0x466b6888100c6 0x2dac32b8b0b1739)) (q (w 0x1f466f81f701c6 0x45ca800d0276 0x2ed43c4801116b2 0x745708a9f0082) (w 0x2b4a010c9591ae6 0x2214258845518da 0x2b4a012c0210022 0x11e008888518de)))) (q (q (q (w 0x10ec02f80091315 0x129c5a2886b1b96 0x15c6b980071666 0x74570802516b2) (w 0x337a004c021008e 0x13c02a804781da 0x65c0c580aa809f 0x35cc21d80110f42)) (q (w 0x740128b5915c2 0xc2202ac4a70042 0x24841718083048e 0x12fc264821d0182) (w 0x12647a58f971e66 0x29f43568f170026 0xf62009c36d16de 0x337c0018f4b097e))) (q (q (w 0xfa4088816f02e6 0x17440bb89df04ce 0x2aac3f782230626 0x8e40098df511e2) (w 0xe94253819300aa 0x1e241b6804f168a 0x22141da8041176a 0x2443580110f42)) (q (w 0x293c4c8899b17ae 0x10ec00d8a4517a6 0x2d640038b3315c2 0x35cc010801d004a) (w 0x8ec49f80be8007 0x337c24c8c231f2e 0x15411b83e90222 0x2ed41b680c50842))))) (q (q (q (q (w 0x26441d284a70082 0x290c5278b4517ae 0x1de4762806b051a 0x193c5bd8b9d0c22) (w 0x29f443580030cb2 0x10ec0a78011110a 0x1c5998ae11ae6 0x8400e802516b2)) (q (w 0x2d1402f80888007 0x2e745bd84a70ca6 0x1994659803d176a 0x4ec31080a10082) (w 0x10ec442808702ca 0x1c5998ae11ae6 0x12640108119003a 0x2e54006807d19be))) (q (q (w 0x945ac80110006 0x1a8405483128007 0x4dc1d5819701f6 0x8ec1ae833d168a) (w 0x2f5c209826d097e 0x2dbc53e8bdf1322 0x1e244588a4f1826 0x2c6421a886d02b2)) (q (w 0x1e3d0887d0006 0x2d1409b80fb02bd 0x12fc11d835d067a 0x2d64209826d000e) (w 0x2f7c4c88bd712b2 0x293c6098b6f14fa 0x21b40ac87891162 0x1e0018b19086a)))) (q (q (q (w 0x1f1407f80b71729 0x3acc1de88cd01f6 0x2eb4002824d00ce 0x293c6098b33000e) (w 0x1e244588a45190a 0x2c6421a886d02b2 0x125c6b640078006 0x262c0018b19000e)) (q (w 0x41420040079ae6 0x2c6407080810786 0x30dc6b940098006 0x2dec2288034801b) (w 0x1e243c5889d176e 0x146b940118eea 0x9a45274005885a 0x21b4009cc371396))) (q (q (w 0x10b40ac8d5d176e 0x2c6424a8245029e 0x2ed441983630006 0x2eb200dc0070082) (w 0x2ed400d877f0022 0x2eda008cb330082 0x53c0ac8d5d0026 0x934438877f06da)) (q (w 0x2c64419898b085a 0x572009c0070006 0x49c0a1810302ea 0x4c2448b45119a) (w 0xc58c8cdf0256 0x20cc59980070022 0x4c0238bac8027 0x412008c0070022)))))) (q (q (q (q (q (w 0x4e09587a10d9e 0x6e0008b9519be 0xeac04e88cd01d1 0x10b40f68085168a) (w 0x4ac0018b1910e2 0x2914006401d90fe 0x2eb4438801d1796 0x10b466f81590036)) (q (w 0x45ca80031632 0x2ed2006c041176a 0x2a7c0068041000a 0x20cc59980070022) (w 0x319a002c0031632 0x63c75080e1097e 0x2bc25687ef0016 0x6e3d083ab013e))) (q (q (w 0xadc0ac878900a5 0x2ed400d8b451ae6 0x2a7c0008b950082 0x2eb40018b19092a) (w 0x4454f800d000a 0x2ccc0038cdf1066 0x5ec0398240800b 0x28a003c0fd0302)) (q (w 0x3a22006c1330c52 0x232418940118242 0x4643f801101d2 0x72c0e481410da1) (w 0x8dc00880930346 0x2c64129812b0276 0x3a008cbad0006 0x4740858255002a)))) (q (q (q (w 0x21c4419801101c2 0x1dec0018b1904a6 0x4b409c400f975a 0x272c0ad83b7066a) (w 0x2d640fb82e7126a 0x25c0ac80f112b2 0x39449089570082 0x2dbc53e80031632)) (q (w 0xbc08d80c88023 0x69407487c518fe 0x21fc007814703ce 0x25645ac8001172a) (w 0x32140088cdf1e2e 0x5445278a450c02 0x25c4388ae10ef6 0x94c12180050082))) (q (q (w 0xc58c8bad04ae 0x13e438080a4802b 0x2e742a788a9005a 0x197c32b8b6b172a) (w 0x260400a864b0cba 0x394496892113b2 0x2ccc0ac8b6f14fa 0x95c121814f10e2)) (q (w 0x5445218a230ef6 0x10404b8d5d176e 0x2eb40018b19000a 0x37c04580ca802b) (w 0x3c03b8179034e 0x2e5466f88cd0286 0x12240008497168a 0x2edc00a895916b2))))) (q (q (q (q (w 0xc58c82531aba 0x25c5d68ae11666 0xdc2007c0050082 0x21fc07481790116) (w 0x2e5466f88cd0286 0x424b8213168a 0x2ccc4ac8b590912 0x5445228c850ef6)) (q (w 0xc58c8041012e 0x21fc0ca8b44802b 0x2e541c987c50276 0x307c1df8eb300b2) (w 0x5445228c85002a 0xc58c88710ef6 0x3bfa00ac041012e 0x59400b80070946))) (q (q (w 0x11340018b1902b2 0x5e0028ae11666 0x2e5432781fb0fad 0x12540998253002e) (w 0x2b84599895916b2 0x3840018b19000a 0x2a7c4ac8b59045e 0x94c0d88015168a)) (q (w 0x35745db80031632 0x38407f8c98802f 0x1d200dc0031632 0x2dec0d580791daa) (w 0x29145e9801b0c9a 0x4cc07e864f1166 0x5640008a9f089a 0x2edc0018b1910e2)))) (q (q (q (w 0x2b844ac8b591aba 0x2ccc07d8149000a 0x2d4a00dc017119a 0x2ccc0b18165010e) (w 0xc4c2f9800515c2 0x4ec0da819f0262 0x76466887f01f6 0x35745db800f0029)) (q (w 0x745ca400f975a 0x12200ac0170036 0xa8c0b08855033a 0x21c00386211992) (w 0x256409d887f02ca 0x3cc76c4007889a 0x23477984eb13be 0x11425182a703d2))) (q (q (w 0x23c3bd8b7b0592 0x60c0e580970162 0x337c78b80410256 0x2e5432780ff1166) (w 0x344c0708237000e 0x2d6400a8b4512ca 0x2a7c4ac844d0266 0x35745db8017001e)) (q (w 0x145708b3302b2 0xc58c8bad10e2 0x22c43bd87d6800f 0x21c40ac8d5d176e) (w 0x2f2c52280031632 0x2eda003cbad000e 0x25646ae8b590862 0x1e0018b19000e))))))) (q (q (q (q (q (q (w 0x3b4706823f0269 0x348466f8f17072a 0x6cc0ec818501fe 0x29f42a680ef1892) (w 0x1e8438c815916de 0x288c5598771029e 0x3dc5228bd31486 0x21b44ac8b590862)) (q (w 0x193c2f380031632 0x1c2268157176e 0x2ccc0028ae10266 0x9ac7748cde801f) (w 0x214c29c817f13be 0x1e940068cd10afe 0x3c5bd81ab00f2 0x2d640018b1914fa))) (q (q (w 0x11340ab8bb712b2 0x4cc3148439000e 0x3e599800515c2 0x34046845b1b6d) (w 0xa9c257802b0b2e 0x11344ac84a3088e 0x7c4208060801b 0x3842b383bd09a6)) (q (w 0x98410b86210a42 0x15344ef821901f2 0x38345bd81170ca6 0x4ec0738165010e) (w 0x2acc5118c1312f2 0x290c5278a4d172a 0x1f5c3b880f7001e 0x2edc4368431001a)))) (q (q (q (w 0x1134099815716b2 0x2c640ac814f12b2 0x145708b330006 0x1c3d0887d0e32) (w 0x2c47480bc801b 0x4ec08e8c27021e 0x3e139853f1e4e 0x337c07882cd0021)) (q (w 0x145708019001e 0x35745db886d085e 0x45ca813b1c1a 0x20cc38c800d153e) (w 0xc58c80070f42 0xedc19a8214801f 0x3c470d893509aa 0x2a008c86d085e))) (q (q (w 0x12b404f8ea11ede 0x8244be8b45097e 0x1e845b78a7d01da 0x2e540018b19085e) (w 0x10a00aca9f0002 0xedc0ad80f5072a 0x7dc49a801109a6 0xb2400a8cdf01e2)) (q (w 0x180407282e7001e 0x293c7068bd71826 0x21b46a28b6b0276 0x10bc0008bb7172a) (w 0x2dbc53e88331aba 0x2ccc0018b1902b2 0x25c00387a10e32 0x2dec0068a9f0082))))) (q (q (q (q (w 0x10404b8b7b0ee6 0x2c2d98e50801f 0x51c08a84390af2 0x34c5858535018e) (w 0x20cc0008b950276 0x14570800f0f4a 0x2e0068a9f000e 0x128c2dd8ca70061)) (q (w 0x190425782a7088e 0x2d64224804a801f 0x128c0078b950002 0x1e840068a9f0016) (w 0x2b84599800710fa 0x16745ce4001800a 0x388c69384ae800b 0xc58c841f16f6))) (q (q (w 0x141a003cb950002 0x277c2f2813f01ee 0x1ccc29082610c1a 0x1c3d28731009a) (w 0x29147a68b9d037a 0x21b44d48bcb17f2 0x40018b19083e 0x7e4419400b972a)) (q (w 0x3fc3ee870d0016 0x4940c88b950626 0x21b43568f170276 0x21f400080031632) (w 0x352005c041012e 0x12b41608b450ee2 0x3d241df8cdf046e 0x21b41c88b6f14fa)))) (q (q (q (w 0x40018b19083e 0x1c2006c48710fa 0x134338800f899e 0x316400380f7173a) (w 0x2e540068bcb148a 0x2c6420f886d02b2 0x10404b80010006 0x21f43d0883311e2)) (q (w 0x1e38685930016 0x2fbc14e810d1c29 0x35452180e1168a 0x9843c3809907e2) (w 0x34c08b89df16f6 0x1c340038165010e 0xe440ac8b6f14fa 0xc58c841f10da))) (q (q (w 0x20cc02080970002 0x21f400588f1090e 0x2e463440078f42 0x98428c8e2d0ee2) (w 0x594043811713be 0x2c6420f886d0722 0x10404b80010006 0x21f400588f1090e)) (q (w 0x2dea003c0070f42 0x196413984cf00e2 0x26407b8b9d0c96 0x2f2c5228c591166) (w 0x20cc0038b95001a 0x107c436815911e2 0x21f400080031632 0x2c02080970f42)))))) (q (q (q (q (q (w 0x2dec62c8004800f 0x1dbc5e58787148a 0x21b40ac849507f2 0x40018b19083e) (w 0x12543b78771000b 0x2c6411b872f1066 0x10404b80010006 0x6e2006c0070246)) (q (w 0x9ac04d89cb0992 0x1dc40ac849506d2 0x21b407b8a4b12ee 0x2dbc53e8833083e) (w 0x4600080031632 0x3fc0f88ce519bd 0x2d142698cf901c2 0x3c5ce83470c9e))) (q (q (w 0x150c419849506d2 0x21b41c8800d0c6e 0x40018b19083e 0x443ee87ef0626) (w 0x1c3e28123172a 0x360a78041012e 0x36dc11b80051065 0x21f400681ab0a86)) (q (w 0x4425784470fde 0x1c3e28123172a 0x160a78041012e 0x2d1425a8bb316b1) (w 0x40c18ce50396 0x337c24d8f48801b 0x293c5eb8c13001a 0xdc01d86591166)))) (q (q (q (w 0x9cc026863716f6 0x5640088447000a 0xc58c841f10da 0x25c43e814f0002) (w 0x48c3e2800b0082 0x1c3ee87ef0626 0x1e1c04a4005972a 0x17345bd80e119be)) (q (w 0x5942f980c71d12 0x1f743f78313000a 0x10404b80070246 0x2c6420f886d0722) (w 0x337a002c0010006 0x304c05a803f024e 0x2e3406a8a4f168a 0x2c6420f8b6f14fa))) (q (q (w 0x1e3bd80010006 0x3c5c0c18103133d 0x304c05a803f19be 0x3540038a4f168a) (w 0x29f43bd8833171a 0xc58c841f16de 0x1f5c0028bad0002 0x3540118b44800b)) (q (w 0xc58c8b6f14fa 0x1e346b6800b8002 0x277a006c00515c2 0x6240d780d70066) (w 0x2dec33e853500ba 0x3643f8123001a 0xa343bc81371769 0x2c6420f80d10692))))) (q (q (q (q (w 0xc4a007c0010006 0xbc00787dd0fde 0x21fc33e853500ba 0x341c389a70f5e) (w 0xc58c800110da 0x832007c00515c2 0x29140078b7b0f1a 0x21b400683871796)) (q (w 0x2b8400080031632 0x1254419400d800a 0x29c05d8128801f 0x1434284850b09a2) (w 0x5ac0838167097e 0x12445a2806d027a 0x246436586bb16b2 0x48c082800b19be))) (q (q (w 0x2ed43c4800f0026 0x1e8400684870082 0x2b8400080031632 0x1a45a2400b800a) (w 0x125c0f68cdf1e2e 0x3845278c131066 0x107c1f68ccb0212 0xc58c824d0002)) (q (w 0x2b840058bad0f06 0x2914084400d800a 0x565fd8bcb0023 0x2c6420f83ed001a) (w 0x2eb43c180010006 0x360028ae10016 0x1e0c006800f0029 0x107c1f6800b175a)))) (q (q (q (w 0x2b8400080031632 0x4dc4c5400b800a 0x193c5ce8611051a 0x269c3d783ed0416) (w 0x2f2c52280dd16f6 0x41c8841f077e 0x14570886d048a 0x2c5ca80031632)) (q (w 0x2b843c4898a801b 0x445d64015800a 0xfb41df800d1796 0x420f886d0722) (w 0x145708245002a 0x2c6400780031632 0x244cf400d8006 0x337c78b8d970306))) (q (q (w 0x20cc06a81f9168a 0x107c1c88b6f14fa 0x304c006800b172a 0x14570820d149e) (w 0x2c6443680150002 0x131c11940058006 0x20cc05982e70992 0xa40668b6b173a)) (q (w 0x9c11f8ae101c2 0xefc1c38bd9046e 0xe440ac8b6f14fa 0x2ed4000841f10da) (w 0x220c0028a9f0082 0x4ec0018b19001e 0x71c5704009972a 0x22cc3c4864b16d6)))))))) (q (w 0x2f2c52288b101ee 0x21b40ac813b0012 0x40018b19083e 0x2e540028041176a) (w 0x13 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2080822),(1,2080949),(2,17046904953),(3,9371680142711751221313),(4,1144040207554347053),(7,4094074925),(9,125908376854572),(28,696345),(32,241),(40,1126025815689535532),(50,762606125446892034985428230169),(106,299612924013634991028854759430),(116,76776014016563977510953004),(128,32521132421010688511474507019644637004703352660004),(157,1810645),(168,13872496541113680044057),(170,255),(182,1827033),(203,125908846862380),(239,93091014622876103306788909),(253,299615645388104792445418905645),(442,35061247124807245331931161),(886,73752592536779443454361757),(976,2056421),(1049,64),(1462,8191345281055680061597),(1518,3481957),(1545,3547445),(1647,1277980),(1721,2080888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1936020 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x2d645a284c106e9 0x4ec66f8051032e 0x2e5400487a10026 0xc58c886d0002) (w 0xe45d68005153e 0x402004c005153e 0x269c5ce8bdd0be2 0x3c0fd81df0cae)) (q (w 0x107c1c8887f0276 0x94c5ca877b0002 0x243e780031632 0x1454f8041176a) (w 0x2db40b686ec8017 0x2d1446680e90be6 0x19406a800719be 0x5445278c131066))) (q (w 0x2e54005887f0276 0x107c4368b6f14fa 0x1dec00080031632 0x2a7c0208bb50012) (w 0x1454f8039000a 0x1551ae6 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h48 h63 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1936020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2830 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z3722,Z788,Z788⟩,Z1375,Z2122⟩,⟨⟨Z247,(R u126 (R u121 Z2979 121) 126),Z247,Z247⟩,⟨Z915,Z3939,Z915,Z915⟩,Z1496,Z2267⟩,⟨⟨Z460,Z3263,Z460,Z460⟩,⟨(R Z1075 u69 69),Z4019,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R Z1630 u64 64),(R u57 Z2490 57)⟩,⟨⟨Z598,Z3500,Z598,Z598⟩,⟨Z1221,(R Z4119 u48 48),Z1221,Z1221⟩,Z1869,Z2661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z2890 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z3783,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1399,Z2166⟩,⟨⟨(R u71 Z321 71),(R u121 Z3037 121),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z947,Z3960,Z947,Z947⟩,Z1528,(R u101 Z2310 101)⟩,⟨⟨Z486,Z3319,Z486,Z486⟩,⟨Z1115,Z4038,Z1115,Z1115⟩,Z1712,Z2562⟩,⟨⟨(R Z649 u69 69),Z3563,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u57 Z1254 57),(R Z4148 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u37 Z1907 37),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z871,Z3854,Z871,Z871⟩,Z1421,Z2218⟩,⟨⟨(R u71 Z366 71),Z3105,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z998,(R Z3979 u63 63),Z998,Z998⟩,Z1554,(R u126 Z2367 126)⟩,⟨⟨Z525,Z3357,Z525,Z525⟩,⟨(R u7 Z1149 7),Z4061,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1759,Z2613⟩,⟨⟨Z696,Z3613,Z696,Z696⟩,Z1311,Z1957,(R u101 Z2745 101)⟩⟩,⟨⟨⟨Z162,(R u121 Z2943 121),Z162,Z162⟩,⟨Z894,Z3904,Z894,Z894⟩,Z1442,Z2250⟩,⟨⟨Z440,(R u128 (R u126 Z3195 126) 128),Z440,Z440⟩,⟨Z1022,(R Z3998 u63 63),Z1022,Z1022⟩,Z1592,Z2415⟩,⟨⟨Z572,Z3436,Z572,Z572⟩,⟨Z1191,(R Z4089 u48 48),Z1191,Z1191⟩,Z1831,Z2644⟩,⟨⟨(R u71 Z739 71),Z3661,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1335,Z2054,(R u126 Z2788 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z3745,Z796,Z796⟩,Z1385,Z2140⟩,⟨⟨Z285,Z2999,Z285,Z285⟩,⟨Z922,Z3944,Z922,Z922⟩,Z1501,Z2273⟩,⟨⟨Z472,(R u128 (R u126 Z3294 126) 128),Z472,Z472⟩,⟨Z1097,Z4024,Z1097,Z1097⟩,(R u128 Z1639 128),(R u57 Z2503 57)⟩,⟨⟨(R Z621 u5 5),Z3508,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1227,Z4127,Z1227,Z1227⟩,(R u37 Z1876 37),Z2665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z2914 57),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z3810,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1403,Z2170⟩,⟨⟨(R u71 Z331 71),(R u121 Z3041 121),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z954,Z3964,Z954,Z954⟩,Z1534,(R u101 Z2320 101)⟩,⟨⟨Z493,Z3324,Z493,Z493⟩,⟨Z1126,(R Z4043 u48 48),Z1126,Z1126⟩,Z1732,Z2566⟩,⟨⟨Z663,Z3569,Z663,Z663⟩,⟨(R u121 Z1271 121),Z4154,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u37 Z1911 37),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2931 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z877,Z3861,Z877,Z877⟩,Z1425,Z2222⟩,⟨⟨(R u71 Z370 71),(R u126 (R u121 Z3136 121) 126),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1003,Z3983,Z1003,Z1003⟩,Z1559,(R u126 Z2371 126)⟩,⟨⟨Z540,Z3382,Z540,Z540⟩,⟨(R u71 Z1163 71),Z4066,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1763,Z2621⟩,⟨⟨Z703,Z3617,Z703,Z703⟩,Z1315,(R u37 (R u7 Z1974 7) 37),Z2757⟩⟩,⟨⟨⟨Z179,(R u57 Z2948 57),Z179,Z179⟩,⟨Z901,Z3910,Z901,Z901⟩,Z1448,Z2254⟩,⟨⟨Z446,(R u128 (R u126 Z3199 126) 128),Z446,Z446⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,Z1598,Z2430⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨Z1197,Z4095,Z1197,Z1197⟩,Z1843,Z2648⟩,⟨⟨(R u71 Z746 71),Z3670,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1339,(R u57 Z2070 57),(R u126 Z2793 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,Z3754,Z802,Z802⟩,Z1391,Z2144⟩,⟨⟨Z291,(R u57 Z3013 57),Z291,Z291⟩,⟨Z932,Z3948,Z932,Z932⟩,Z1506,(R u37 Z2278 37)⟩,⟨⟨Z478,(R u128 (R u126 Z3302 126) 128),Z478,Z478⟩,⟨Z1102,Z4028,Z1102,Z1102⟩,Z1653,(R u121 Z2525 121)⟩,⟨⟨Z629,Z3515,Z629,Z629⟩,⟨(R u57 Z1239 57),Z4134,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u101 Z1891 101),Z2676⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z2918 57),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),Z3824,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1407,Z2195⟩,⟨⟨(R u7 Z339 7),(R Z3074 u64 64),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z966,Z3970,Z966,Z966⟩,(R u126 Z1539 126),Z2347⟩,⟨⟨Z500,Z3331,Z500,Z500⟩,⟨(R u7 Z1132 7),Z4047,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1750,Z2588⟩,⟨⟨Z674,Z3577,Z674,Z674⟩,⟨(R u121 Z1279 121),(R Z4161 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u101 Z1932 101),Z2700⟩⟩,⟨⟨⟨Z141,(R u121 Z2935 121),Z141,Z141⟩,⟨Z881,Z3866,Z881,Z881⟩,Z1430,Z2227⟩,⟨⟨(R u1 Z398 1),(R u121 Z3143 121),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1011,Z3989,Z1011,Z1011⟩,Z1581,(R u126 Z2375 126)⟩,⟨⟨Z547,Z3388,Z547,Z547⟩,⟨(R u71 Z1171 71),(R Z4072 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z1788,Z2632⟩,⟨⟨(R u7 Z713 7),Z3635,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1320,Z2011,Z2769⟩⟩,⟨⟨⟨Z183,(R u57 Z2955 57),Z183,Z183⟩,⟨Z905,Z3924,Z905,Z905⟩,Z1469,Z2258⟩,⟨⟨Z452,(R u126 Z3209 126),Z452,Z452⟩,⟨Z1054,(R Z4010 u48 48),Z1054,Z1054⟩,Z1607,(R u128 Z2467 128)⟩,⟨⟨Z586,Z3469,Z586,Z586⟩,⟨Z1205,(R Z4102 u63 63),Z1205,Z1205⟩,Z1848,Z2652⟩,⟨⟨Z758,Z3707,Z758,Z758⟩,Z1362,(R u121 Z2093 121),(R u126 Z2797 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2883 u64 64),Z35,Z35⟩,⟨Z811,Z3776,Z811,Z811⟩,Z1395,Z2154⟩,⟨⟨(R u7 Z305 7),(R u121 Z3027 121),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z941,Z3955,Z941,Z941⟩,Z1514,(R u37 Z2291 37)⟩,⟨⟨Z482,(R u128 (R u126 Z3306 126) 128),Z482,Z482⟩,⟨Z1107,(R Z4033 u63 63),Z1107,Z1107⟩,(R u101 (R u65 Z1692 65) 101),Z2541⟩,⟨⟨Z637,Z3530,Z637,Z637⟩,⟨(R u57 Z1248 57),Z4141,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u101 Z1901 101),Z2682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z2922 57),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z865,Z3829,Z865,Z865⟩,Z1411,Z2209⟩,⟨⟨(R u7 Z343 7),(R Z3078 u64 64),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z992,Z3974,Z992,Z992⟩,(R u126 Z1544 126),Z2359⟩,⟨⟨Z519,Z3339,Z519,Z519⟩,⟨(R u7 Z1143 7),Z4057,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1754,Z2592⟩,⟨⟨Z679,Z3601,Z679,Z679⟩,Z1302,(R u101 Z1938 101),(R u101 Z2732 101)⟩⟩,⟨⟨⟨Z158,(R u121 Z2939 121),Z158,Z158⟩,⟨Z885,Z3896,Z885,Z885⟩,Z1435,Z2237⟩,⟨⟨(R u65 Z424 65),(R u128 (R u126 Z3186 126) 128),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1018,Z3993,Z1018,Z1018⟩,Z1585,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨Z567,Z3427,Z567,Z567⟩,⟨Z1182,(R Z4078 u63 63),Z1182,Z1182⟩,Z1814,Z2640⟩,⟨⟨(R u7 Z723 7),Z3651,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1329,Z2048,(R u126 Z2781 126)⟩⟩,⟨⟨⟨Z187,(R u121 Z2975 121),Z187,Z187⟩,⟨Z909,Z3932,Z909,Z909⟩,Z1473,Z2262⟩,⟨⟨Z456,(R u128 Z3245 128),Z456,Z456⟩,⟨Z1064,Z4014,Z1064,Z1064⟩,Z1620,(R u128 Z2477 128)⟩,⟨⟨Z594,Z3483,Z594,Z594⟩,⟨Z1213,Z4110,Z1213,Z1213⟩,Z1865,Z2656⟩,⟨⟨Z772,Z3713,Z772,Z772⟩,Z1366,(R u121 Z2106 121),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2832 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z790,Z3724,Z790,Z790⟩,Z1378,Z2126⟩,⟨⟨Z264,(R u121 Z2980 121),Z264,Z264⟩,⟨Z917,Z3940,Z917,Z917⟩,Z1497,Z2268⟩,⟨⟨Z467,(R u128 (R u126 Z3291 126) 128),Z467,Z467⟩,⟨Z1076,Z4020,Z1076,Z1076⟩,(R Z1631 u64 64),(R u57 Z2493 57)⟩,⟨⟨Z599,Z3501,Z599,Z599⟩,⟨Z1222,Z4120,Z1222,Z1222⟩,Z1870,Z2662⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z2893 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),Z3784,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1400,Z2167⟩,⟨⟨(R u71 Z327 71),(R u121 Z3038 121),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z948,Z3961,Z948,Z948⟩,Z1531,(R u101 Z2311 101)⟩,⟨⟨Z487,Z3320,Z487,Z487⟩,⟨Z1121,Z4040,Z1121,Z1121⟩,Z1726,Z2563⟩,⟨⟨(R Z651 u69 69),Z3564,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u121 Z1265 121),(R Z4149 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u37 Z1908 37),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3858,Z873,Z873⟩,Z1422,Z2219⟩,⟨⟨(R u71 Z367 71),(R u57 Z3123 57),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z999,Z3980,Z999,Z999⟩,Z1555,Z2368⟩,⟨⟨Z529,Z3372,Z529,Z529⟩,⟨Z1151,Z4062,Z1151,Z1151⟩,Z1760,Z2615⟩,⟨⟨Z699,Z3614,Z699,Z699⟩,Z1312,(R u37 (R u7 Z1962 7) 37),Z2748⟩⟩,⟨⟨⟨Z163,(R u121 Z2944 121),Z163,Z163⟩,⟨Z895,Z3906,Z895,Z895⟩,Z1445,Z2251⟩,⟨⟨Z441,(R u128 (R u126 Z3196 126) 128),Z441,Z441⟩,⟨Z1023,Z4000,Z1023,Z1023⟩,Z1594,Z2420⟩,⟨⟨Z574,Z3437,Z574,Z574⟩,⟨Z1193,(R Z4090 u48 48),Z1193,Z1193⟩,Z1839,Z2645⟩,⟨⟨(R u71 Z740 71),Z3663,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1336,Z2055,(R u126 Z2790 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,Z3746,Z797,Z797⟩,Z1388,Z2141⟩,⟨⟨Z287,(R u57 Z3001 57),Z287,Z287⟩,⟨Z924,Z3945,Z924,Z924⟩,Z1502,Z2274⟩,⟨⟨Z473,(R u128 Z3298 128),Z473,Z473⟩,⟨Z1098,Z4025,Z1098,Z1098⟩,(R u128 Z1641 128),(R u121 Z2516 121)⟩,⟨⟨(R Z625 u5 5),Z3509,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1232,(R Z4130 u63 63),Z1232,Z1232⟩,(R u37 Z1885 37),Z2666⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z2915 57),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z3813,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1404,Z2191⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3050,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z958,Z3965,Z958,Z958⟩,(R u126 Z1535 126),Z2325⟩,⟨⟨Z496,Z3325,Z496,Z496⟩,⟨Z1127,Z4044,Z1127,Z1127⟩,Z1734,Z2567⟩,⟨⟨Z664,Z3570,Z664,Z664⟩,⟨(R u121 Z1274 121),Z4155,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u37 Z1913 37),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2932 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,Z3862,Z878,Z878⟩,Z1426,Z2223⟩,⟨⟨Z386,(R u126 (R u121 Z3137 121) 126),Z386,Z386⟩,⟨Z1004,Z3984,Z1004,Z1004⟩,Z1564,(R u126 Z2372 126)⟩,⟨⟨Z541,Z3384,Z541,Z541⟩,⟨(R u71 Z1165 71),Z4067,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z1765,Z2623⟩,⟨⟨Z704,Z3619,Z704,Z704⟩,Z1316,(R u101 (R u71 Z1997 71) 101),Z2760⟩⟩,⟨⟨⟨Z180,(R u57 Z2949 57),Z180,Z180⟩,⟨Z902,Z3914,Z902,Z902⟩,Z1449,Z2255⟩,⟨⟨Z447,(R u128 (R u126 Z3200 126) 128),Z447,Z447⟩,⟨(R Z1046 u5 5),Z4005,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1603,Z2432⟩,⟨⟨Z581,Z3449,Z581,Z581⟩,⟨Z1199,Z4096,Z1199,Z1199⟩,Z1844,Z2649⟩,⟨⟨(R u71 Z748 71),Z3689,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1340,(R u57 Z2074 57),(R u126 Z2794 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z803,Z3756,Z803,Z803⟩,Z1392,Z2145⟩,⟨⟨Z293,(R u57 Z3014 57),Z293,Z293⟩,⟨Z935,Z3952,Z935,Z935⟩,Z1508,(R u37 Z2285 37)⟩,⟨⟨Z479,(R u128 (R u126 Z3303 126) 128),Z479,Z479⟩,⟨Z1103,Z4029,Z1103,Z1103⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121)⟩,⟨⟨Z631,Z3522,Z631,Z631⟩,⟨(R u57 Z1242 57),Z4136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u101 Z1892 101),Z2677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z2919 57),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z3825,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1408,Z2197⟩,⟨⟨(R u7 Z340 7),(R Z3075 u64 64),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z967,Z3971,Z967,Z967⟩,(R u126 Z1541 126),(R (R Z2353 u48 48) u62 62)⟩,⟨⟨Z503,Z3333,Z503,Z503⟩,⟨(R u7 Z1135 7),(R Z4049 u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1751,Z2589⟩,⟨⟨Z675,Z3579,Z675,Z675⟩,⟨(R u121 Z1280 121),Z4162,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u101 Z1934 101),(R u37 Z2703 37)⟩⟩,⟨⟨⟨Z155,(R u121 Z2936 121),Z155,Z155⟩,⟨Z882,Z3868,Z882,Z882⟩,Z1431,Z2231⟩,⟨⟨Z410,(R u121 Z3144 121),Z410,Z410⟩,⟨Z1012,Z3990,Z1012,Z1012⟩,Z1582,Z2377⟩,⟨⟨Z551,Z3390,Z551,Z551⟩,⟨(R u71 Z1172 71),Z4073,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1791,Z2633⟩,⟨⟨(R u7 Z714 7),Z3641,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1325,Z2023,Z2772⟩⟩,⟨⟨⟨Z184,(R u57 Z2956 57),Z184,Z184⟩,⟨Z906,(R Z3925 u48 48),Z906,Z906⟩,Z1470,Z2259⟩,⟨⟨Z453,(R u128 Z3240 128),Z453,Z453⟩,⟨Z1056,Z4011,Z1056,Z1056⟩,Z1608,(R u128 Z2469 128)⟩,⟨⟨Z588,Z3470,Z588,Z588⟩,⟨Z1209,(R Z4107 u48 48),Z1209,Z1209⟩,Z1852,Z2653⟩,⟨⟨Z761,Z3708,Z761,Z761⟩,Z1363,(R u121 Z2096 121),Z2798⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z2884 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z3778,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1396,Z2161⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z3028 121),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z943,Z3956,Z943,Z943⟩,Z1517,(R u37 Z2294 37)⟩,⟨⟨Z483,(R u128 Z3315 128),Z483,Z483⟩,⟨Z1108,Z4034,Z1108,Z1108⟩,(R u101 (R u65 Z1698 65) 101),Z2544⟩,⟨⟨Z641,Z3534,Z641,Z641⟩,⟨(R u57 Z1250 57),Z4144,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u101 (R Z1904 u69 69) 101),Z2683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z2923 57),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z866,Z3830,Z866,Z866⟩,Z1412,Z2213⟩,⟨⟨(R u71 Z361 71),(R u128 Z3095 128),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z994,Z3975,Z994,Z994⟩,(R u126 Z1545 126),(R u126 Z2361 126)⟩,⟨⟨Z520,Z3341,Z520,Z520⟩,⟨(R u7 Z1145 7),(R Z4058 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1755,Z2593⟩,⟨⟨Z682,Z3602,Z682,Z682⟩,Z1305,(R u101 Z1939 101),(R u101 Z2736 101)⟩⟩,⟨⟨⟨Z159,(R u121 Z2940 121),Z159,Z159⟩,⟨Z889,Z3898,Z889,Z889⟩,Z1436,Z2238⟩,⟨⟨(R u65 Z428 65),(R u128 (R u126 Z3187 126) 128),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1586,Z2409⟩,⟨⟨Z569,Z3432,Z569,Z569⟩,⟨Z1184,Z4085,Z1184,Z1184⟩,Z1817,Z2641⟩,⟨⟨(R u7 Z725 7),Z3653,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1330,Z2050,Z2783⟩⟩,⟨⟨⟨Z188,(R u121 Z2976 121),Z188,Z188⟩,⟨Z910,Z3934,Z910,Z910⟩,Z1475,Z2263⟩,⟨⟨Z457,(R u128 Z3246 128),Z457,Z457⟩,⟨Z1067,(R Z4016 u63 63),Z1067,Z1067⟩,Z1627,(R u128 Z2480 128)⟩,⟨⟨Z595,Z3488,Z595,Z595⟩,⟨Z1215,(R Z4113 u63 63),Z1215,Z1215⟩,Z1866,Z2658⟩,⟨⟨Z775,Z3716,Z775,Z775⟩,Z1372,(R u121 Z2109 121),Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,Z3733,Z791,Z791⟩,Z1381,Z2138⟩,⟨⟨(R Z269 u5 5),(R u121 Z2981 121),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z919,Z3942,Z919,Z919⟩,Z1498,Z2269⟩,⟨⟨Z469,(R u128 (R u126 Z3292 126) 128),Z469,Z469⟩,⟨Z1083,Z4021,Z1083,Z1083⟩,(R Z1632 u64 64),(R u57 Z2497 57)⟩,⟨⟨Z609,Z3505,Z609,Z609⟩,⟨Z1224,Z4124,Z1224,Z1224⟩,(R u37 Z1874 37),Z2663⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z2894 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z830 1),Z3786,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1401,Z2168⟩,⟨⟨(R u71 Z328 71),(R u121 Z3039 121),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z950,Z3962,Z950,Z950⟩,Z1532,(R u101 Z2313 101)⟩,⟨⟨Z488,Z3321,Z488,Z488⟩,⟨Z1123,Z4041,Z1123,Z1123⟩,Z1727,Z2564⟩,⟨⟨Z652,Z3566,Z652,Z652⟩,⟨(R u121 Z1268 121),(R Z4150 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u37 Z1909 37),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2929 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3859,Z875,Z875⟩,Z1423,Z2220⟩,⟨⟨(R u71 Z368 71),(R u57 Z3124 57),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1000,Z3981,Z1000,Z1000⟩,Z1556,(R u126 Z2369 126)⟩,⟨⟨Z535,Z3373,Z535,Z535⟩,⟨(R u71 Z1158 71),(R Z4064 u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z1761,Z2616⟩,⟨⟨Z701,Z3615,Z701,Z701⟩,Z1313,(R u37 (R u7 Z1971 7) 37),Z2753⟩⟩,⟨⟨⟨Z164,(R u121 Z2945 121),Z164,Z164⟩,⟨Z897,Z3908,Z897,Z897⟩,Z1446,Z2252⟩,⟨⟨Z443,(R u128 (R u126 Z3197 126) 128),Z443,Z443⟩,⟨Z1025,Z4001,Z1025,Z1025⟩,Z1595,Z2424⟩,⟨⟨Z575,Z3439,Z575,Z575⟩,⟨Z1195,Z4091,Z1195,Z1195⟩,Z1840,Z2646⟩,⟨⟨(R u71 Z742 71),Z3665,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1337,Z2064,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,Z3752,Z799,Z799⟩,Z1389,Z2142⟩,⟨⟨Z288,(R u57 Z3002 57),Z288,Z288⟩,⟨Z926,Z3946,Z926,Z926⟩,Z1503,Z2275⟩,⟨⟨Z476,(R u128 Z3300 128),Z476,Z476⟩,⟨Z1099,Z4026,Z1099,Z1099⟩,(R u128 Z1642 128),(R u121 Z2519 121)⟩,⟨⟨Z626,Z3510,Z626,Z626⟩,⟨Z1233,(R Z4131 u63 63),Z1233,Z1233⟩,(R u37 (R Z1888 u5 5) 37),Z2667⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z2916 57),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z3821,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1405,Z2193⟩,⟨⟨Z334,Z3052,Z334,Z334⟩,⟨Z961,Z3967,Z961,Z961⟩,(R u126 Z1536 126),Z2329⟩,⟨⟨Z497,Z3327,Z497,Z497⟩,⟨Z1128,Z4045,Z1128,Z1128⟩,Z1735,Z2579⟩,⟨⟨Z668,Z3572,Z668,Z668⟩,⟨(R u121 Z1276 121),(R Z4157 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u37 Z1914 37),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2933 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,Z3863,Z879,Z879⟩,Z1428,Z2225⟩,⟨⟨Z387,(R u126 (R u121 Z3138 121) 126),Z387,Z387⟩,⟨Z1005,Z3986,Z1005,Z1005⟩,Z1565,Z2373⟩,⟨⟨Z545,Z3385,Z545,Z545⟩,⟨(R u71 Z1167 71),Z4069,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1773,Z2624⟩,⟨⟨Z705,Z3620,Z705,Z705⟩,Z1317,(R u101 (R u71 Z1999 71) 101),Z2765⟩⟩,⟨⟨⟨Z181,(R u57 Z2950 57),Z181,Z181⟩,⟨Z903,Z3920,Z903,Z903⟩,Z1451,Z2256⟩,⟨⟨Z450,(R u126 Z3202 126),Z450,Z450⟩,⟨(R Z1047 u5 5),Z4007,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z1604,Z2463⟩,⟨⟨Z582,Z3456,Z582,Z582⟩,⟨Z1200,Z4098,Z1200,Z1200⟩,Z1846,Z2650⟩,⟨⟨(R u71 Z749 71),Z3690,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1341,(R u57 Z2076 57),Z2795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,Z3757,Z808,Z808⟩,Z1393,Z2147⟩,⟨⟨(R Z295 u69 69),(R u57 Z3015 57),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z938,(R Z3953 u48 48),Z938,Z938⟩,Z1511,(R u37 Z2287 37)⟩,⟨⟨Z480,(R u128 (R u126 Z3304 126) 128),Z480,Z480⟩,⟨Z1104,Z4030,Z1104,Z1104⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121)⟩,⟨⟨Z632,Z3524,Z632,Z632⟩,⟨(R u57 Z1244 57),(R Z4139 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u101 Z1898 101),Z2679⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z2920 57),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z3827,Z859,Z859⟩,Z1409,Z2203⟩,⟨⟨(R u7 Z341 7),Z3076,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z969,Z3972,Z969,Z969⟩,(R u126 Z1542 126),Z2356⟩,⟨⟨Z509,Z3335,Z509,Z509⟩,⟨(R u7 Z1137 7),Z4050,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1752,Z2590⟩,⟨⟨Z676,Z3589,Z676,Z676⟩,⟨Z1288,(R Z4164 u63 63),Z1288,Z1288⟩,(R u101 Z1936 101),(R u37 Z2712 37)⟩⟩,⟨⟨⟨Z156,(R u121 Z2937 121),Z156,Z156⟩,⟨Z883,Z3875,Z883,Z883⟩,Z1432,Z2232⟩,⟨⟨(R u65 Z415 65),(R u121 Z3149 121),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1014,Z3991,Z1014,Z1014⟩,Z1583,Z2382⟩,⟨⟨Z557,Z3401,Z557,Z557⟩,⟨(R u71 Z1174 71),Z4075,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1799,Z2636⟩,⟨⟨(R u7 Z719 7),Z3644,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1326,(R Z2033 u48 48),(R Z2777 u62 62)⟩⟩,⟨⟨⟨Z185,(R u126 (R u121 Z2973 121) 126),Z185,Z185⟩,⟨Z907,(R Z3926 u48 48),Z907,Z907⟩,Z1471,Z2260⟩,⟨⟨Z454,(R u128 Z3242 128),Z454,Z454⟩,⟨Z1058,Z4012,Z1058,Z1058⟩,Z1609,(R u128 Z2471 128)⟩,⟨⟨Z591,Z3477,Z591,Z591⟩,⟨Z1210,Z4108,Z1210,Z1210⟩,Z1853,Z2654⟩,⟨⟨Z764,Z3710,Z764,Z764⟩,Z1364,(R u121 Z2100 121),(R u126 Z2799 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2885 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z3780,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1397,Z2164⟩,⟨⟨(R u71 Z319 71),(R u121 Z3029 121),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z944,Z3957,Z944,Z944⟩,(R Z1524 u62 62),Z2299⟩,⟨⟨Z484,Z3317,Z484,Z484⟩,⟨Z1109,Z4035,Z1109,Z1109⟩,(R u101 (R u65 Z1703 65) 101),Z2551⟩,⟨⟨Z644,Z3539,Z644,Z644⟩,⟨(R u57 Z1251 57),(R Z4146 u63 63),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z1905,Z2685⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z2924 57),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z868,Z3833,Z868,Z868⟩,Z1413,Z2216⟩,⟨⟨(R u71 Z362 71),(R u128 Z3097 128),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z995,Z3976,Z995,Z995⟩,(R u126 Z1546 126),Z2362⟩,⟨⟨Z522,Z3351,Z522,Z522⟩,⟨(R u7 Z1146 7),Z4059,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1756,Z2594⟩,⟨⟨Z685,Z3609,Z685,Z685⟩,Z1309,(R u101 Z1940 101),(R u101 Z2740 101)⟩⟩,⟨⟨⟨Z160,(R u121 Z2941 121),Z160,Z160⟩,⟨Z891,Z3900,Z891,Z891⟩,Z1437,Z2239⟩,⟨⟨(R u65 Z431 65),(R u128 (R u126 Z3188 126) 128),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1020,Z3995,Z1020,Z1020⟩,Z1590,Z2412⟩,⟨⟨Z570,Z3433,Z570,Z570⟩,⟨Z1187,Z4087,Z1187,Z1187⟩,Z1818,Z2642⟩,⟨⟨(R u71 Z733 71),Z3656,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1331,Z2052,(R u126 Z2784 126)⟩⟩,⟨⟨⟨Z189,(R u126 (R u121 Z2977 121) 126),Z189,Z189⟩,⟨Z913,(R Z3937 u63 63),Z913,Z913⟩,Z1494,Z2264⟩,⟨⟨Z458,(R u128 Z3247 128),Z458,Z458⟩,⟨(R Z1072 u69 69),Z4017,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z1628 u64 64),Z2483⟩,⟨⟨Z596,Z3495,Z596,Z596⟩,⟨Z1219,Z4116,Z1219,Z1219⟩,Z1867,Z2659⟩,⟨⟨(R Z780 u48 48),Z3718,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1373,Z2112,Z2810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z3742,Z795,Z795⟩,Z1384,Z2139⟩,⟨⟨(R Z270 u5 5),(R u121 Z2982 121),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z921,Z3943,Z921,Z921⟩,Z1500,Z2272⟩,⟨⟨Z470,(R u128 (R u126 Z3293 126) 128),Z470,Z470⟩,⟨Z1092,Z4022,Z1092,Z1092⟩,(R u128 Z1636 128),(R u57 Z2499 57)⟩,⟨⟨Z618,Z3506,Z618,Z618⟩,⟨Z1225,Z4125,Z1225,Z1225⟩,(R u37 Z1875 37),Z2664⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z2896 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z833,Z3789,Z833,Z833⟩,Z1402,Z2169⟩,⟨⟨(R u71 Z330 71),(R u121 Z3040 121),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z952,Z3963,Z952,Z952⟩,(R u126 Z1533 126),(R u101 Z2317 101)⟩,⟨⟨Z490,Z3322,Z490,Z490⟩,⟨Z1124,Z4042,Z1124,Z1124⟩,Z1729,Z2565⟩,⟨⟨Z653,Z3568,Z653,Z653⟩,⟨(R u121 Z1270 121),(R (R Z4152 u48 48) u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u37 Z1910 37),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2930 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3860,Z876,Z876⟩,Z1424,Z2221⟩,⟨⟨(R u71 Z369 71),(R u126 (R u121 Z3132 121) 126),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1001,Z3982,Z1001,Z1001⟩,Z1558,Z2370⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,⟨(R u71 Z1161 71),Z4065,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z1762,Z2618⟩,⟨⟨Z702,Z3616,Z702,Z702⟩,Z1314,(R u37 (R u7 Z1973 7) 37),Z2754⟩⟩,⟨⟨⟨Z178,Z2946,Z178,Z178⟩,⟨Z899,Z3909,Z899,Z899⟩,Z1447,Z2253⟩,⟨⟨Z444,(R u128 (R u126 Z3198 126) 128),Z444,Z444⟩,⟨Z1028,Z4002,Z1028,Z1028⟩,Z1597,Z2427⟩,⟨⟨Z576,Z3443,Z576,Z576⟩,⟨Z1196,Z4092,Z1196,Z1196⟩,Z1842,Z2647⟩,⟨⟨(R u71 Z745 71),Z3666,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1338,(R u57 Z2067 57),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2856,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z801,Z3753,Z801,Z801⟩,Z1390,Z2143⟩,⟨⟨Z290,(R u57 Z3003 57),Z290,Z290⟩,⟨Z928,Z3947,Z928,Z928⟩,Z1505,Z2276⟩,⟨⟨Z477,(R u128 (R u126 Z3301 126) 128),Z477,Z477⟩,⟨Z1100,(R Z4027 u48 48),Z1100,Z1100⟩,(R u128 Z1652 128),(R u121 Z2523 121)⟩,⟨⟨Z628,Z3512,Z628,Z628⟩,⟨Z1235,(R Z4133 u48 48),Z1235,Z1235⟩,(R u101 Z1890 101),Z2674⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z2917 57),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z3823,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1406,Z2194⟩,⟨⟨(R u7 Z335 7),(R Z3073 u64 64),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z964,Z3968,Z964,Z964⟩,Z1538,Z2336⟩,⟨⟨Z499,Z3328,Z499,Z499⟩,⟨Z1129,Z4046,Z1129,Z1129⟩,Z1749,Z2586⟩,⟨⟨Z673,Z3574,Z673,Z673⟩,⟨(R u121 Z1277 121),Z4159,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u37 Z1915 37),Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2934 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z880,Z3864,Z880,Z880⟩,Z1429,Z2226⟩,⟨⟨(R u1 Z389 1),(R u121 Z3142 121),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1009,Z3987,Z1009,Z1009⟩,(R Z1579 u63 63),(R u126 Z2374 126)⟩,⟨⟨Z546,Z3386,Z546,Z546⟩,⟨(R u71 Z1169 71),Z4070,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1787,Z2627⟩,⟨⟨(R u7 Z710 7),Z3632,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1319,(R u101 (R u71 Z2000 71) 101),Z2766⟩⟩,⟨⟨⟨Z182,(R u57 Z2954 57),Z182,Z182⟩,⟨Z904,Z3923,Z904,Z904⟩,Z1468,Z2257⟩,⟨⟨Z451,(R u126 Z3204 126),Z451,Z451⟩,⟨Z1051,Z4009,Z1051,Z1051⟩,Z1606,Z2465⟩,⟨⟨Z584,Z3458,Z584,Z584⟩,⟨Z1202,(R Z4101 u63 63),Z1202,Z1202⟩,Z1847,Z2651⟩,⟨⟨(R u71 Z751 71),Z3691,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1358,(R u57 Z2080 57),(R u126 Z2796 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2881 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z809,Z3763,Z809,Z809⟩,Z1394,Z2148⟩,⟨⟨(R Z296 u69 69),(R u121 Z3026 121),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z940,Z3954,Z940,Z940⟩,Z1512,(R u37 Z2290 37)⟩,⟨⟨Z481,(R u128 (R u126 Z3305 126) 128),Z481,Z481⟩,⟨Z1106,Z4031,Z1106,Z1106⟩,(R u37 (R u1 Z1677 1) 37),Z2537⟩,⟨⟨Z635,Z3528,Z635,Z635⟩,⟨(R u57 Z1245 57),(R Z4140 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u101 Z1899 101),Z2680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z2921 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z3828,Z864,Z864⟩,Z1410,Z2205⟩,⟨⟨(R u7 Z342 7),(R Z3077 u64 64),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z970,(R Z3973 u48 48),Z970,Z970⟩,Z1543,(R u126 Z2358 126)⟩,⟨⟨Z514,Z3337,Z514,Z514⟩,⟨(R u7 Z1139 7),Z4052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1753,Z2591⟩,⟨⟨Z678,Z3591,Z678,Z678⟩,⟨Z1300,(R Z4166 u63 63),Z1300,Z1300⟩,(R u101 Z1937 101),(R u101 Z2729 101)⟩⟩,⟨⟨⟨Z157,(R u121 Z2938 121),Z157,Z157⟩,⟨Z884,Z3881,Z884,Z884⟩,Z1434,Z2233⟩,⟨⟨(R u65 Z418 65),(R u121 Z3150 121),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1017,(R Z3992 u48 48),Z1017,Z1017⟩,Z1584,(R Z2404 u48 48)⟩,⟨⟨Z564,Z3424,Z564,Z564⟩,⟨(R u71 Z1175 71),Z4076,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1813,Z2639⟩,⟨⟨(R u7 Z722 7),Z3645,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1328,(R Z2035 u48 48),(R Z2778 u62 62)⟩⟩,⟨⟨⟨Z186,(R u121 Z2974 121),Z186,Z186⟩,⟨Z908,Z3928,Z908,Z908⟩,Z1472,Z2261⟩,⟨⟨Z455,(R u128 Z3244 128),Z455,Z455⟩,⟨Z1060,Z4013,Z1060,Z1060⟩,Z1614,(R u128 Z2473 128)⟩,⟨⟨Z593,Z3479,Z593,Z593⟩,⟨Z1212,Z4109,Z1212,Z1212⟩,Z1854,Z2655⟩,⟨⟨Z770,Z3712,Z770,Z770⟩,Z1365,(R u121 Z2102 121),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u128 Z2887 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z821 1),Z3782,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1398,Z2165⟩,⟨⟨(R u71 Z320 71),(R u121 Z3036 121),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z945,(R Z3959 u63 63),Z945,Z945⟩,(R Z1525 u62 62),(R u101 Z2304 101)⟩,⟨⟨Z485,Z3318,Z485,Z485⟩,⟨Z1112,Z4037,Z1112,Z1112⟩,(R u101 (R u65 Z1704 65) 101),Z2560⟩,⟨⟨(R Z647 u69 69),Z3545,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u57 Z1253 57),(R Z4147 u48 48),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u37 Z1906 37),Z2686⟩⟩,⟨⟨⟨Z87,(R u57 Z2926 57),Z87,Z87⟩,⟨Z869,Z3835,Z869,Z869⟩,Z1414,Z2217⟩,⟨⟨(R u71 Z365 71),Z3102,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z996,Z3977,Z996,Z996⟩,Z1553,(R u126 Z2365 126)⟩,⟨⟨Z523,Z3353,Z523,Z523⟩,⟨(R u7 Z1148 7),Z4060,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1758,Z2607⟩,⟨⟨Z694,Z3610,Z694,Z694⟩,Z1310,(R u101 Z1941 101),(R u101 Z2742 101)⟩⟩,⟨⟨⟨Z161,(R u121 Z2942 121),Z161,Z161⟩,⟨Z892,Z3902,Z892,Z892⟩,Z1440,Z2243⟩,⟨⟨Z436,(R u126 Z3193 126),Z436,Z436⟩,⟨Z1021,Z3996,Z1021,Z1021⟩,Z1591,Z2414⟩,⟨⟨Z571,Z3434,Z571,Z571⟩,⟨Z1189,Z4088,Z1189,Z1189⟩,Z1830,Z2643⟩,⟨⟨(R u71 Z736 71),Z3658,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1334,Z2053,Z2786⟩⟩,⟨⟨⟨Z190,(R u126 (R u121 Z2978 121) 126),Z190,Z190⟩,⟨Z914,(R Z3938 u63 63),Z914,Z914⟩,Z1495,Z2265⟩,⟨⟨Z459,Z3257,Z459,Z459⟩,⟨(R Z1073 u69 69),Z4018,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R Z1629 u64 64),Z2488⟩,⟨⟨Z597,Z3498,Z597,Z597⟩,⟨Z1220,(R Z4118 u48 48),Z1220,Z1220⟩,Z1868,Z2660⟩,⟨⟨Z785,Z3721,Z785,Z785⟩,Z1374,Z2117,Z2813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
