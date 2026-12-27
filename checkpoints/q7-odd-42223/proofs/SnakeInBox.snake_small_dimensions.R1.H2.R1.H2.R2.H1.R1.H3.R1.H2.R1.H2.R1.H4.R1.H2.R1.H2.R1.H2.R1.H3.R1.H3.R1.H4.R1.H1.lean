import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s1792481 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 4228309039) (lf 57731273498665)) (node (node (lf 11678236816) (lf 109962706092076) (lf 11678236816) (lf 11678236816)) (lf 89464347826477860678582280) (lf 8560262138234951729288) (lf 958563)) (node (lf 30238247673875) (lf 3288719401) (lf 103367511432038939215151174) (lf 137454792966332)) (node (lf 51131384569877) (lf 9076653869361651925158) (lf 1826911) (lf 3522861))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 1441184869865881632) (lf 1049465172316979368)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (lf 58827026571307) (lf 14832738501) (lf 2023635)) (node (lf 118209782210711) (lf 3691421747) (lf 5973401673) (lf 3383707)) (node (lf 1302559) (lf 101717107974313) (lf 1859683) (lf 3277119))) (node (node (node (lf 9740061028098951421956) (lf 3187075) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8412526040113556504708) (lf 117111478853765) (lf 59930565189677)) (node (lf 46730922074131) (lf 1417261) (lf 6107619411) (lf 2023655)) (node (lf 119307817394327) (lf 1482805) (lf 1794139) (lf 3277079)) (node (lf 14966841503) (lf 94905178124558541550665754) (lf 107598678076773038304280644) (lf 3424585))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (lf 127005875314855) (lf 15436792007) (lf 7449927727)) (node (lf 117108525670547) (lf 4228243495) (lf 102762974708232082422267924) (lf 2056315)) (node (lf 50031738724379) (lf 846777897163456660) (lf 6241869909) (lf 3391779)) (node (lf 88521290514584) (lf 4094074909) (lf 108203214782563847118798918) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 105015911309487) (lf 7047258185)) (node (node (lf 3288473609) (lf 1409068) (lf 3288473609) (lf 3288473609)) (lf 101716168335497) (lf 1794253) (lf 974947)) (node (lf 47832447000599) (lf 3288703017) (lf 119311441748167) (lf 3219847)) (node (lf 85837127663781805736230924) (lf 9076653868811560468630) (lf 1576312102422495262) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 55531042054213) (lf 7181459499)) (node (node (lf 10134659219) (lf 1736788) (lf 10134659219) (lf 10134659219)) (lf 10994520702001000833058) (lf 15906480269) (lf 2056371)) (node (lf 1253401) (lf 3959873587) (lf 5973385241) (lf 3178765)) (node (lf 4228112407) (lf 12416639145) (lf 7181492323) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (lf 56627600613411) (lf 125908377182341) (lf 59930162339885)) (node (lf 46731190542357) (lf 90673421238059478307602444) (lf 14295916691) (lf 16577781943)) (node (lf 101715631349897) (lf 93091568025198314593337380) (lf 6376087579) (lf 3473689)) (node (lf 2214846489) (lf 7010609527555859234970) (lf 107598678076771388835266596) (lf 3162443))) (node (node (node (lf 9887797112474236461060) (lf 126454307012636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875364007) (lf 44535120437257) (lf 16040902830)) (node (lf 117108525703317) (lf 11879702695) (lf 117112149942421) (lf 2056427)) (node (lf 87421711769747) (lf 65425170161703) (lf 6241820701) (lf 3375401)) (node (lf 1335331) (lf 12685107381) (lf 108203214782563297027211302) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 4228358201) (lf 15638257893)) (node (node (lf 14026940557) (lf 125356405981236) (lf 14026940557) (lf 14026940557)) (lf 128104447385737) (lf 1679437) (lf 1007699)) (node (lf 10256777044239291965458) (lf 401449) (lf 9076798002144061571222) (lf 3293443)) (node (lf 103914654638229) (lf 31339772813337) (lf 6376104017) (lf 3359031))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 55531042021381) (lf 15906726059)) (node (node (lf 10403111059) (lf 1867876) (lf 10403111059) (lf 10403111059)) (lf 129204361732267) (lf 663625) (lf 1126035161941164210)) (node (lf 84628054252200188107210772) (lf 12550840499) (lf 119311441764505) (lf 3244303)) (node (lf 10805829783) (lf 12416622745) (lf 15369789603) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 102264782405656) (lf 92919001391241) (lf 92919001391241)) (lf 56628540137507) (lf 1026937276696404100) (lf 15906726061)) (node (lf 29139004465157) (lf 130303739076749) (lf 981902380739747986) (lf 2023609)) (node (lf 7969714099905612644488) (lf 93091568025198314593222676) (lf 16846135515) (lf 3195163)) (node (lf 2214830105) (lf 9224218816401005428890) (lf 130307497435301) (lf 3293515))) (node (node (node (lf 95118293049477) (lf 102265856147496) (lf 95118293049477) (lf 95118293049477)) (lf 1035927981531652258) (lf 99135754527527676485861384) (lf 7315529777)) (node (lf 99516339626117) (lf 12819226795) (lf 990910679573217428) (lf 16846119099)) (node (lf 120407060603027) (lf 93696104730989123407855638) (lf 14832853205) (lf 3506473)) (node (lf 11208532131) (lf 103915996946589) (lf 9076870068535266394278) (lf 3244383)))) (node (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (lf 95119098552483) (lf 1441185969646010416) (lf 15638241481)) (node (node (lf 11879587985) (lf 116560715481146) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034123400) (lf 5167947789) (lf 679987)) (node (lf 100615985504407) (lf 97318390276241) (lf 1777753) (lf 3449251)) (node (lf 8117414157133615939732) (lf 3825639465) (lf 1585318752055656480) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (lf 6641602578041397330052) (lf 117111747322053) (lf 9224444023324234498218)) (node (lf 7748434236364146507923) (lf 129205167055019) (lf 1728595) (lf 2023543)) (node (lf 88520954929301) (lf 12282388643) (lf 119311307448473) (lf 3358995)) (node (lf 12819095707) (lf 34638576050203) (lf 1053968771944571042) (lf 3211591))) (node (node (node (lf 756688309946753156) (lf 92369446043676) (lf 756688309946753156) (lf 756688309946753156)) (lf 10847144912193109418018) (lf 179227241021511) (lf 15906480301)) (node (lf 86321931657363) (lf 8707709976289488437388) (lf 51132995510293) (lf 1908953)) (node (lf 7969822190145161560200) (lf 846777897163571364) (lf 14967070875) (lf 3473693)) (node (lf 270361) (lf 4094124077) (lf 1062975421309026468) (lf 3424597))) (node (node (node (lf 148437157003280) (lf 1376296) (lf 148437157003280) (lf 148437157003280)) (lf 89462576903014139050622984) (lf 128106595131529) (lf 1657385142991847472)) (node (lf 7822122132367603810436) (lf 16040583343) (lf 1761367) (lf 1941725)) (node (lf 981871590655615122) (lf 105015642841255) (lf 121510330736797) (lf 3244331)) (node (lf 15235080355) (lf 1564735) (lf 9076870067985174806694) (lf 3375457))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 29139809902627) (lf 4228309023) (lf 7047274569)) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (lf 89464347826477860678565896) (lf 8560262142083443769480) (lf 958547)) (node (lf 47830433718291) (lf 401455) (lf 103367511432038939215151126) (lf 3162371)) (node (lf 85837127537679366701088780) (lf 9076653869361651925142) (lf 6376087639) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 1613893) (lf 7449976939)) (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 15906480325) (lf 2023603)) (node (lf 819742003801809042) (lf 3959857203) (lf 5973401625) (lf 3178761)) (node (lf 4228128799) (lf 101717107974297) (lf 6913040483) (lf 3350935))) (node (node (node (lf 9740205143287027277828) (lf 3195259) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8412526040113757855876) (lf 125907571875973) (lf 7315693645)) (node (lf 29139004465171) (lf 26941055082509) (lf 5839151123) (lf 2023639)) (node (lf 101715094462601) (lf 33538930286613) (lf 6376104027) (lf 3375385)) (node (lf 1318945) (lf 94905178124558541550600218) (lf 107598678076773038304280612) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 100617059360931) (lf 1646665) (lf 1648378493627318318)) (node (lf 117110136283283) (lf 7449468967) (lf 102762974726248130400518164) (lf 8255266875)) (node (lf 50031738707987) (lf 1499191) (lf 6241869853) (lf 3162407)) (node (lf 88521290514576) (lf 4094009373) (lf 108203214782563847118798886) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 105015911309471) (lf 7047258153)) (node (node (lf 5435957257) (lf 102266661453876) (lf 5435957257) (lf 5435957257)) (lf 128104447402121) (lf 1925325) (lf 974931)) (node (lf 47832446984211) (lf 3288702993) (lf 119311441649815) (lf 3227907)) (node (lf 121506840682651) (lf 1515577) (lf 122610245099679) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 46734143692805) (lf 109412288176133265261609002)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 1859795)) (node (lf 31337759301653) (lf 3691405347) (lf 48933972287513) (lf 3195149)) (node (lf 6375596055) (lf 12416639129) (lf 6913024035) (lf 3473729))) (node (node (node (lf 92919001325701) (lf 85772107743256) (lf 92919001325701) (lf 92919001325701)) (lf 30239724216359) (lf 1026937276964864197) (lf 13429720636300764741676)) (node (lf 29138736029701) (lf 130304007577771) (lf 14698602707) (lf 16577650871)) (node (lf 119307817394313) (lf 93091568025198314593337364) (lf 8255135771) (lf 3490073)) (node (lf 270367) (lf 9224227824150620029098) (lf 107598678076773038304034852) (lf 3195211))) (node (node (node (lf 9887797121270329483268) (lf 1277980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 819750800968704162) (lf 99135754527527676485877828) (lf 7449976913)) (node (lf 99516071190661) (lf 12819243183) (lf 119311307415701) (lf 2056411)) (node (lf 102815008792731) (lf 65425170161687) (lf 6241755165) (lf 3408169)) (node (lf 2617548835) (lf 103916399599773) (lf 128108608413863) (lf 3539287)))) (node (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 4228358193) (lf 128108608659657)) (node (node (lf 10805715081) (lf 1474612) (lf 10805715081) (lf 10805715081)) (lf 6789194545579406164104) (lf 5436448781) (lf 1007667)) (node (lf 87421443301523) (lf 3288670225) (lf 9076770979996205891734) (lf 3326211)) (node (lf 121508719763613) (lf 3825655849) (lf 6376103969) (lf 3408183))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 13745036271621) (lf 13745036271621)) (lf 125906229502117) (lf 11953868503918762827780) (lf 16846282987)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (lf 102815948431523) (lf 5436416017) (lf 7852564565)) (node (lf 84628054252196339615170568) (lf 12148170915) (lf 14564384969) (lf 3260687)) (node (lf 12819112095) (lf 12416524441) (lf 15772475619) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 56628540203047) (lf 1026937276964839556) (lf 15906676941)) (node (lf 46732801187861) (lf 6936768500368374268044) (lf 1744981) (lf 16577798361)) (node (lf 7969822190145161576596) (lf 103916265447589) (lf 14832853147) (lf 3277083)) (node (lf 270365) (lf 9224227823600260169882) (lf 1062977070778040516) (lf 3342667))) (node (node (node (lf 112710479093893) (lf 109962437656616) (lf 112710479093893) (lf 112710479093893)) (lf 1384489) (lf 119310502125765) (lf 1657385143260479568)) (node (lf 117108525670533) (lf 16040452267) (lf 972894631594852500) (lf 2056429)) (node (lf 120409073885339) (lf 93696104703966975552176150) (lf 121510733455517) (lf 3522857)) (node (lf 11476967587) (lf 12685058221) (lf 8781695141208057757862) (lf 3277151)))) (node (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 1441185969646010400) (lf 15638241449)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (lf 8560118009301034107016) (lf 7315628109) (lf 111830139851395718072385586)) (node (lf 118209782161559) (lf 97318457409680) (lf 5973401685) (lf 3482023)) (node (lf 8117414157133615939724) (lf 3825639449) (lf 1585318752055590944) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 3506547) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113757855906) (lf 125907840344261) (lf 1941613)) (node (lf 1220629) (lf 129205167022243) (lf 5839167571) (lf 7986798679)) (node (lf 84122774184073) (lf 12282388627) (lf 14564368537) (lf 3195157)) (node (lf 14966579355) (lf 67624193450011) (lf 1876069) (lf 3342663))) (node (node (node (lf 900803498022609028) (lf 94568469331996) (lf 900803498022609028) (lf 900803498022609028)) (lf 100616656707747) (lf 127008023060679) (lf 1957999)) (node (lf 99516071190675) (lf 1433647) (lf 102762974726248130400632900) (lf 1908921)) (node (lf 1269787) (lf 846777897163571348) (lf 14698569883) (lf 3490077)) (node (lf 270353) (lf 4094124061) (lf 1062977070777794724) (lf 3473749))) (node (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (lf 89464347826477860678582308) (lf 8560262142083443769540) (lf 1657384043480219696)) (node (lf 7822230218758660702340) (lf 1450033) (lf 52232641470487) (lf 1941693)) (node (lf 981886983952621714) (lf 100617327796375) (lf 14832803997) (lf 3309867)) (node (lf 15235113123) (lf 4228341815) (lf 1908841) (lf 3408225))))) (node (node (node (node (node (lf 141839281831940) (lf 3539297) (lf 141839281831940) (lf 141839281831940)) (lf 29140078338083) (lf 34638576148527) (lf 7047274537)) (node (node (lf 1140957193) (lf 117659287601196) (lf 1140957193) (lf 1140957193)) (lf 92919941079177) (lf 8560262142083443753096) (lf 958515)) (node (lf 30238650343447) (lf 3288703017) (lf 103367511405016791359471638) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 9076626847213796245654) (lf 6376054815) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 46734412161093) (lf 7315742763)) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 58827831877675) (lf 13758931085) (lf 2056419)) (node (lf 963857191877664914) (lf 3557187619) (lf 48934106505241) (lf 3211529)) (node (lf 6375612447) (lf 12416639157) (lf 7181475939) (lf 3375425))) (node (node (node (lf 9740205152083120300036) (lf 3219847) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1368103) (lf 125908377247941) (lf 7315693613)) (node (lf 46732801122323) (lf 90671650296583557193433100) (lf 14430150867) (lf 2023607)) (node (lf 119307280507017) (lf 33538661720085) (lf 6241869851) (lf 3408153)) (node (lf 18144022470681) (lf 94905178115550791936065562) (lf 107598382910851810972958756) (lf 3490121))) (node (node (node (lf 24740957888517) (lf 117658213859356) (lf 24740957888517) (lf 24740957888517)) (lf 127005338427555) (lf 44535120453701) (lf 131407411994799)) (node (lf 86321931657349) (lf 91277957943850287122169894) (lf 119311307530437) (lf 8255135803)) (node (lf 10404369013426501156891) (lf 31339772698647) (lf 51133398294557) (lf 3309863)) (node (lf 88521290481808) (lf 103916399665325) (lf 108203214755541699262988326) (lf 3424599)))) (node (node (node (node (lf 10872832132) (lf 3457381) (lf 10872832132) (lf 10872832132)) (lf 55528357437477) (lf 105015844126878) (lf 57731139051561)) (node (node (lf 5436219409) (lf 109963242962996) (lf 5436219409) (lf 5436219409)) (lf 128104984289445) (lf 1925339) (lf 974899)) (node (lf 47832447049751) (lf 401453) (lf 9076798002144061571270) (lf 3252619)) (node (lf 103914386186389) (lf 3825655861) (lf 14967062686) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 55530236715013) (lf 16040960235)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 10994736881380318601250) (lf 1712209) (lf 1859763)) (node (lf 84626873552489231146975240) (lf 3691405331) (lf 5973286937) (lf 3162383)) (node (lf 6375858207) (lf 101716973658265) (lf 15504023779) (lf 3506497))) (node (node (node (lf 110511187370117) (lf 92369177608216) (lf 110511187370117) (lf 110511187370117)) (lf 56628540153895) (lf 954875284611965060) (lf 15906726117)) (node (lf 46730922074117) (lf 130303739125925) (lf 14430134419) (lf 2023657)) (node (lf 119309428072601) (lf 93091568007182266614972436) (lf 14967087323) (lf 3522841)) (node (lf 18143888220177) (lf 9224227824150620029082) (lf 130307766132933) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 94569274638376) (lf 86321394720901) (lf 86321394720901)) (lf 1035923583082487970) (lf 99135754527523827993837576) (lf 7449976881)) (node (lf 117108257235077) (lf 16040468655) (lf 121510330671253) (lf 2056379)) (node (lf 120407194837147) (lf 93694038668630720082395158) (lf 51132995575837) (lf 3424553)) (node (lf 2886000675) (lf 12685107373) (lf 131407143526599) (lf 3277149)))) (node (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 4228358177) (lf 15638257865)) (node (node (lf 11879456905) (lf 1490998) (lf 11879456905) (lf 11879456905)) (lf 8560118009301034123428) (lf 6241755205) (lf 811091)) (node (lf 100615582834835) (lf 401425) (lf 9076798002144061472918) (lf 3350935)) (node (lf 121506572181645) (lf 3825655833) (lf 1585318752055656528) (lf 3473719))) (node (node (node (lf 22541666164741) (lf 3539313) (lf 22541666164741) (lf 22541666164741)) (lf 125905692565637) (lf 11953940561512800755716) (lf 16040943787)) (node (lf 14161207443) (lf 129204227498147) (lf 663569) (lf 7852564533)) (node (lf 84628054252200188107210760) (lf 12148170899) (lf 14564384921) (lf 3293455)) (node (lf 14966595743) (lf 833265998702641304) (lf 15504007331) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 125354526933016) (lf 110512261177481) (lf 110512261177481)) (lf 10846928735012546469922) (lf 1630279) (lf 15906676909)) (node (lf 46732801122309) (lf 8707709976289488486540) (lf 46734814781461) (lf 16577798329)) (node (lf 7969822186296669536392) (lf 101716973625493) (lf 14967070931) (lf 3391773)) (node (lf 2214797329) (lf 1548349) (lf 1062977070778040484) (lf 3375445))) (node (node (node (lf 112711552966797) (lf 117659019165736) (lf 112711552966797) (lf 112711552966797)) (lf 22542605918217) (lf 119310502125705) (lf 1657385143260479536)) (node (lf 117110136348821) (lf 12819226791) (lf 990909030104334484) (lf 2056413)) (node (lf 102815008776339) (lf 93696104730989123407757334) (lf 14832853149) (lf 3162411)) (node (lf 15235063971) (lf 12685058205) (lf 9076843046387410583718) (lf 3318163)))) (node (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (lf 125905424130211) (lf 1441185969645944864) (lf 128108474212521)) (node (node (lf 14027202705) (lf 1523770) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 14027432133) (lf 2056439)) (node (lf 100615985488019) (lf 97318457376912) (lf 48934106603593) (lf 3514795)) (node (lf 8117414155484147122316) (lf 31339638497305) (lf 1585318751787155488) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 8412490009117514285188) (lf 112713432342661) (lf 7315742821)) (node (lf 15944596496403) (lf 1053937981860438178) (lf 6107603027) (lf 7986798647)) (node (lf 101715094462613) (lf 12550824099) (lf 14564270233) (lf 3211543)) (node (lf 12819095703) (lf 94902964506261946789871642) (lf 57731139018789) (lf 3375433))) (node (node (node (lf 900812294115631236) (lf 98966515908636) (lf 900812294115631236) (lf 900812294115631236)) (lf 127004935774371) (lf 14362935495) (lf 7449960551)) (node (lf 117108257235091) (lf 4228259887) (lf 102762089264516544363790356) (lf 1777849)) (node (lf 32437673631771) (lf 828761849185206420) (lf 9224371956933029675162) (lf 3522845)) (node (lf 88521357631641) (lf 33539064504365) (lf 1892455) (lf 3490133))) (node (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (lf 89464347790445215167578120) (lf 7969930299079227113608) (lf 974965)) (node (lf 7822230220957683957892) (lf 3288719405) (lf 52232641372183) (lf 1810621)) (node (lf 1286173) (lf 105015642742935) (lf 14832738461) (lf 3391789)) (node (lf 8338730055520019054755) (lf 4228341807) (lf 7047274597) (lf 3440993))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 11732412989545260630046) (lf 57731273269289)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 128104447402149) (lf 181426532859980) (lf 1007735)) (node (lf 47830836387863) (lf 26941055115281) (lf 103367511432038939215052822) (lf 3195139)) (node (lf 85837127663781805736280076) (lf 9076653869361651826838) (lf 52232909938719) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 55530505183301) (lf 7449960491)) (node (node (lf 82814444134824463330082835) (lf 125358553464916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 58827831894059) (lf 14832738445) (lf 2056403)) (node (lf 963870386419851410) (lf 3557187603) (lf 5973385289) (lf 3227913)) (node (lf 6375596059) (lf 101717107875993) (lf 6778806307) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (lf 30239321546787) (lf 117111747289221) (lf 7315497005)) (node (lf 29139004497941) (lf 90673421238059478307651620) (lf 14698586323) (lf 16577781975)) (node (lf 88520954912905) (lf 93089501971846011145191444) (lf 8255168603) (lf 3424537)) (node (lf 2214846489) (lf 105016045559979) (lf 107598678058756990325784612) (lf 3539273))) (node (node (node (lf 42334217805837) (lf 125354795368476) (lf 42334217805837) (lf 42334217805837)) (lf 127005875298467) (lf 40136939708425) (lf 16040935598)) (node (lf 99516339658901) (lf 11879702699) (lf 121510330785941) (lf 1702428286225432634)) (node (lf 10404369013426501148690) (lf 34638307581975) (lf 6241820749) (lf 3326247)) (node (lf 88521156264080) (lf 103916399665309) (lf 108203214782563847118569510) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 105015575691422) (lf 7047028777)) (node (node (lf 10805715085) (lf 116560312827956) (lf 10805715085) (lf 10805715085)) (lf 101716168319113) (lf 15705260236) (lf 1007715)) (node (lf 10256632915856673923090) (lf 3288670225) (lf 8191327264458147414166) (lf 3285391)) (node (lf 121506572230805) (lf 31339772813353) (lf 14967029918) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 55531042086981) (lf 15906726115)) (node (node (lf 14161191059) (lf 1753174) (lf 14161191059) (lf 14161191059)) (lf 102816082665643) (lf 663629) (lf 1728691)) (node (lf 84628054144109948558278664) (lf 12282405043) (lf 14564384981) (lf 3211535)) (node (lf 10805829787) (lf 12416622761) (lf 15772459235) (lf 3522881))) (node (node (node (lf 110512261111941) (lf 94568200896536) (lf 110512261111941) (lf 110512261111941)) (lf 30239724199971) (lf 1026932878649892996) (lf 130307900350637)) (node (lf 46732801155093) (lf 130304812916909) (lf 14698569875) (lf 2023641)) (node (lf 6789122479188201341064) (lf 93091568025196665124454420) (lf 14832853203) (lf 3162395)) (node (lf 2214830105) (lf 9224227824150619963546) (lf 128108474179749) (lf 3260747))) (node (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 1035927981128999074) (lf 99135754527527676485877768) (lf 7449747505)) (node (lf 117110136316053) (lf 11745452199) (lf 990910679573217476) (lf 16846250171)) (node (lf 102814874558611) (lf 93696104730989123407855654) (lf 12839352759550854397980) (lf 3457321)) (node (lf 87650737709102135901454371) (lf 12685107357) (lf 9076870068535266394310) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 11806195463340117327904) (lf 15638257833)) (node (node (lf 14026940553) (lf 109963645616186) (lf 14026940553) (lf 14026940553)) (lf 8560118005452542083208) (lf 7315497029) (lf 811059)) (node (lf 118207768879251) (lf 97318524526761) (lf 9076798001593970114710) (lf 3416479)) (node (lf 6936696433977169445004) (lf 31339772715033) (lf 12986931216839938277408) (lf 3506487))) (node (node (node (lf 40134925950981) (lf 3359091) (lf 40134925950981) (lf 40134925950981)) (lf 125906229436549) (lf 11953940565911115702276) (lf 15772442795)) (node (lf 14161240211) (lf 129205167038635) (lf 14027423888) (lf 7852433461)) (node (lf 84628054252200188107194376) (lf 12550856883) (lf 14564368585) (lf 3326223)) (node (lf 10671579287) (lf 67624193466427) (lf 15772442787) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 1245208) (lf 110512261243017) (lf 110512261243017)) (lf 10847144907794660253730) (lf 56630687899719) (lf 130307497500845)) (node (lf 83418980840616371454885892) (lf 8707709974640019669132) (lf 48933972254741) (lf 16577667257)) (node (lf 7969822190145161576584) (lf 103915996881045) (lf 16846151899) (lf 3440925)) (node (lf 2214797329) (lf 4094124085) (lf 1044961022799544484) (lf 3391829))) (node (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786647049) (lf 128106595147913) (lf 13577299093589848621104)) (node (lf 117110136283269) (lf 16040452263) (lf 990910679573102740) (lf 2056381)) (node (lf 120409073868947) (lf 101717107859607) (lf 14832804045) (lf 3195179)) (node (lf 11476983971) (lf 12684992669) (lf 9076870068535266164902) (lf 3342687)))) (node (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 1441185969377509408) (lf 15638012073)) (node (node (lf 7674638256168252833928) (lf 117661166649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 15906513101) (lf 2023651)) (node (lf 118209782145171) (lf 1466419) (lf 48934106603545) (lf 3547567)) (node (lf 8117414157133615890572) (lf 3825541145) (lf 1585317652275527712) (lf 3244351))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 8412526037914533249156) (lf 125908377215173) (lf 7315742765)) (node (lf 29138736029715) (lf 1053944579064422562) (lf 5704933395) (lf 7986667575)) (node (lf 119307280507029) (lf 12550824083) (lf 977398781112287384) (lf 3227927)) (node (lf 14966579351) (lf 94905178124558541550665770) (lf 59930162274341) (lf 3408201))) (node (node (node (lf 900812294652559497) (lf 102265050841116) (lf 900812294652559497) (lf 900812294652559497)) (lf 100617059377319) (lf 15436677319) (lf 7449960495)) (node (lf 99516339626131) (lf 7449485359) (lf 102762974726248130400632852) (lf 135255501242552)) (node (lf 32437539397651) (lf 846776247694688404) (lf 1810525) (lf 3359011)) (node (lf 88521223381137) (lf 4094074925) (lf 61029808136231) (lf 3539285))) (node (node (node (lf 1433759) (lf 102266124582956) (lf 1433759) (lf 1433759)) (lf 89464347826474012186542088) (lf 8560226109437932765320) (lf 1007733)) (node (lf 1237015) (lf 3288719401) (lf 65427317907479) (lf 15906611389)) (node (lf 33537319477269) (lf 7010591510958326464662) (lf 995415378645057692) (lf 3457325)) (node (lf 1351717) (lf 4228341791) (lf 57731273498697) (lf 3473761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba45ac30d0831 0x160c2cc48b7887e 0x15ac2cf48b98ac6 0x1a641b848bb895e) (w 0x4342c284030a06 0x94c33085e2917b 0x15d42be848e917f 0x137434184e29183)) (q (w 0x8ac06d800c89bb 0x138e1d6835906b6 0x1cfc0028247021d 0x1cc4384870d0e0e) (w 0x8ac00647098e5e 0x211c3c3473f8436 0x23163c883709187 0x1f32463c7190f11))) (q (q (w 0x14243870b107a 0x232e42387d69193 0x15dc24748cd8f4e 0x1c7c3d748cf8ae2) (w 0x2346190834a8f5f 0x1e2c469c8311019 0x14386870a91ab 0x1c1c422872e8e17)) (q (w 0x574386c00500f2 0x6240c2806502be 0x236641f87a891af 0x3413680a90709) (w 0x2376424879091b7 0x105c1b788df8f4a 0x1af41c98305049a 0x238e424881291c3)))) (q (q (q (w 0xafa472c8470f4d 0x239e16c82d503e6 0xd22474c71d0fb9 0x233426f48eb8422) (w 0x23b61048348919b 0x1c5603c87150e6d 0x1c8a39bc0f506bd 0x1e4022872d1082)) (q (w 0x23c641b869a91df 0x1d12479c8e90f19 0x23de3c388f5908e 0x131428648f98266) (w 0x1e3e38f878e91f7 0x174a47ec4c70d61 0x23fe379848f088a 0x24062d982f90ccd))) (q (q (w 0x9841c085f50bee 0x15ec3804903865e 0x241e2628510920b 0x1a9437486eb11fd) (w 0x242619d800c91ff 0x242e11182370019 0x48a486c1cf0841 0x32487c1b70162)) (q (w 0x244e19a89118666 0x1ac248ac4490019 0xcbc1c149178dda 0xd6c071873e9233) (w 0xe7c20f491b86b2 0x15a40e98598923b 0x1e6638f8798923f 0xd62490c6f706b1))))) (q (q (q (q (w 0x38c1ad49238df6 0x13142894925866a 0x24a642387fa924f 0xec4495c53b0dbd) (w 0x1b642e784f2925b 0x24be40188008b9f 0x108c27949318f5a 0x24d63d784209267)) (q (w 0xe041c281bd0249 0x1cbc42287ca926f 0x197449cc079090e 0x21243a1493b8cc2) (w 0x24fe098893d8f22 0x2124414494186e2 0x251646e87689287 0xa5a470c3fb11c1))) (q (q (w 0x251e30e83ad045a 0x2e24a4c83f1015 0x374006494b8992 0x12ec359869a929b) (w 0x1dde4228776929f 0x254629c80dd02a9 0xd1c4a9c8c30f4d 0x255e30c86de92ab)) (q (w 0x20224acc91306b9 0x24a43eb48e591ca 0xd6a4adc59f1253 0x1df24aec33501b6) (w 0x25863d3895f908e 0x242a3a8c8450ea1 0x258e1ac835b01b6 0x1d663bf88310eb1)))) (q (q (q (w 0x13ca4b2c4bb09c1 0x253635585b1129a 0x114a4b3c7190ff9 0x25a62418481093a) (w 0xd624b5c4c709e1 0x86c1ac496d8666 0x138e1d684e312df 0x20ac4b8c8471011)) (q (w 0x25d633d85cb12e7 0x1d723bfc8310efd 0x1c6c3c5475d8e3e 0x25e60d9808092ef) (w 0xce41bf497b85d6 0x1a8c1c3497d84b6 0x203441887da92ff 0x171a4c1c4df1303))) (q (q (w 0x261e1a6898591aa 0x120c2408439096d 0x96c19c83849313 0x263621f85d69317) (w 0xd5e39f83571295 0x252e1c1869d0799 0x25a24c7c69f0ba9 0x1b0c23049899312)) (q (w 0x7dc1e949918d82 0x116c36385129327 0xd5e1ab835c932b 0x265e35a86b7114d) (w 0x12da4ccc9910dbd 0x266e24084830876 0xa5a4cec3f306b1 0x254c1a8499f84c2)))))) (q (q (q (q (q (w 0x211c3aa49a18842 0x268e10f899c8eab 0x8cc4d2c6550ba9 0x26a610f835e934f) (w 0x16b42e949ab87e6 0x26be4a98420935b 0x2024d8c21d052d 0x1acc44849b385e2)) (q (w 0x32447c997111e 0x1b7a448c33f067a 0x23cc27049978d8a 0x26de12f8080936b) (w 0x21fa4a1c9431025 0x166a4dcc3df07ae 0x123a2a2c5490a8a 0xd5a2cdc6e90dd6))) (q (q (w 0xd5e1d7891b01ea 0x26ee1ac80df0e7d 0x26fe1d789bd86b6 0xab24e0c6ab09e1) (w 0xb1616282c90c4a 0x6361e5818d07a5 0x26ca312c6c50705 0x26ce1e683d10366)) (q (w 0x102c4a549c3835e 0x13c24a5c33702d6 0x3a44e2c57b098a 0xfe437683cc938f) (w 0x272e15983d09393 0x1a942d788c10e01 0x24224e6c6550baa 0x1e9c20e49098672)))) (q (q (q (w 0x273e3eb83f90e2e 0x25524e8c22d06b9 0x25564d084210d0a 0xf2a3adc71d0eb5) (w 0xfd44de49a18812 0x1f2e3e58486937b 0xe0a4e9c9730cf5 0x1a9438049d58d96)) (q (w 0x273611489cc93af 0x26824ecc43f0ba5 0x102c1e649a1855e 0x268404089db82d6) (w 0x86418b829293bb 0x464006808104b6 0xe344aa49df822a 0x6c40f149e187c2))) (q (q (w 0x1f6641f87d893c7 0xbb617b82ed0531 0xd224f2c69d0dbd 0x1a4c2e389e791aa) (w 0x77404046938d1e 0x11b4045846a93d3 0x27b625d850293d7 0x6ee0dd85590b19)) (q (w 0x95613a81eb04a9 0x15660448087083d 0x7860f0807b03cd 0x116c4ca86ab0be9) (w 0xbe417983ca83cf 0x19ea179c62d0cce 0x1c1a4f7c315096a 0x94438649f1908a))))) (q (q (q (q (w 0xdc41b7810b04a6 0xc8c1eb834893e7 0x1c143e4848693eb 0x233c21c84ee93ef) (w 0x27ee07684f293f3 0x175a4fec6330d61 0x123a4ffc22f0892 0x1ba43758445888a)) (q (w 0x131c27a4a0189de 0x28063538a009407 0x281630d822f052d 0x101c39988250f41) (w 0x2412147a180f2 0x21243f0423b8476 0x1adc06783508487 0x280e2b88a02940f))) (q (q (w 0x2826126860704fd 0x282e300824d04f5 0x844443861710d9 0x17042e585a3042a) (w 0x4244574a0d8bf6 0x1af4126836e941f 0x1b0430a81e69423 0x116c30985f483cf)) (q (w 0xe12509c5ad0d8e 0x12c42374a158236 0x8c2264a178c1e 0xa5c2ea85d70946) (w 0x23b250cc9ff045e 0xadc16b4a1b8646 0xf7450d4a1d87da 0x196c22a85f89437)))) (q (q (q (w 0x1d1a50fc67908d6 0x4c420b8a2191b2 0xe141c080ff07f2 0x289622185d69447) (w 0x5ea513c8030e95 0x1d416c41b7836e 0xf6417d88891453 0x2652515c41b083e)) (q (w 0x4c4516c8b301fe 0x1c643c887471422 0x28ac3d287a90e42 0x225419483fb0a52) (w 0x166c35383a50dba 0x28be1c586ed113a 0x1c3e243870f0f9d 0x215a3e7c3d90831))) (q (q (w 0xe02518c0e703b2 0x1a9c4fc4a3384b6 0x22c24fcc59b0dd2 0xa741e24a358ba6) (w 0x1d40ce82d702b6 0x28e606784e0946f 0x28d251bc3f7146d 0x28d635284230852)) (q (w 0x17d42f782f70ccd 0x28d423584551477 0x28f637486a50d3a 0xe0a51fc1ff0699) (w 0x1752520c11b074e 0x21e4458861d8c3a 0x7fc35288ed042a 0x56c0e1819a9487))))))) (q (q (q (q (q (q (w 0xa7417d83c50842 0xfdc03a82d705b2 0x1876352861c878b 0x67c17381df0639) (w 0x215c1fb82d705b2 0x2ec06980cf10d6 0x291e0e98420948b 0x14ac524c03f026d)) (q (w 0x2936523886a9497 0x1c5c3cd87a7078a 0xd2c3c287870e42 0x22241eb8311148a) (w 0x129425088790412 0x7fc2ea85d90c36 0xc8c2cd86e10d4a 0x224c35b86ed113a))) (q (q (w 0x293e1888954948b 0x1752528c61b10f2 0x21e44448a510452 0x291c188830d03a6) (w 0x1e1c38b87a70d4a 0x22741918a450692 0x224c06986b70dda 0x29260e88a4894a7)) (q (w 0xeac52ac3f90701 0x93442b88950832 0x9ec45981d9048a 0x1a742fd861114a2) (w 0x46c1c14a518d52 0x215c52088ae94af 0xfec0ec84bb112a 0x10644aa84e107f2)))) (q (q (q (w 0x2224451830d0a4e 0x174c4e684230876 0x1aa4352869d0c36 0x1e1c38b87a70b36) (w 0xd243c6871d0fba 0x1bb444e8323148a 0x294c43588930d6e 0xeac1c149cd8dee)) (q (w 0x215c05581b71483 0x129444a819f0336 0xfe41fd81c303b2 0x294420c89550ba6) (w 0x1bdc4e688790622 0x1bac35486a50d3a 0x1c5c3d3876b0b36 0xc8c52283490f0e))) (q (q (w 0x224c35b86ed113a 0x1ba4529886b1182 0x230437b819e939b 0xfec20d4a518dd2) (w 0x29660e183ab112a 0x70c52dc3110841 0x1a942e984a514a2 0xeac1c04a5d8b36)) (q (w 0xfe41fd8245112a 0x17ec188841904f6 0x2274354869d14ba 0xc342104a5d8dda) (w 0x12944448a510386 0x186c2ea85d30452 0x166c3528a5d10f2 0x273405d80cf10ae))))) (q (q (q (q (w 0x1dac3d38a5310d6 0xc8c1a487870e2e 0x224c35b86ed113a 0x10a426e49cd948a) (w 0x29462148964948b 0x294e30f8a5b10f1 0x1382522c5271489 0x170a52dc5c70d2a)) (q (w 0x283252ec5a30c8a 0x22ca506c8890c8a 0x28f42e38a5f8b46 0x1c5c38d87bf101a) (w 0xc8c1a487870f16 0x22c430484290d6e 0x227444983d7139a 0x298629384b10dda))) (q (q (w 0x34c531c5691489 0x1f741e2886b14cb 0x1e34390871d0f36 0x22240ff83230f0a) (w 0xf163c488d9042a 0x67c173831913d1 0x215c03a82d705b2 0x2ec06980cf10d6)) (q (w 0x222443c83c50696 0xc8c0ff82150422 0x2c40db42e78d6e 0x1d40aa819d0163) (w 0x34c067886b10ae 0x283452d80310176 0x1efc40687dd08e2 0x1b6438b871b0e3a)))) (q (q (q (w 0x1e1c3c5878d0db6 0x149c173834914c2 0x1b8421486090962 0x22c435b83230dd6) (w 0x166c44983d7139a 0x1bd437b86ed113a 0x91452a8894836f 0x1e9c13d8a0b0832)) (q (w 0xd243c387170ed6 0x22cc43c82110622 0x17ec30a861f0db6 0x4c2173c6a90d3a) (w 0x215c06783c583b2 0xf123c4c5190a7a 0xc4452643c58a52 0x296409e88790332))) (q (q (w 0x1bd437b889d0766 0x4f637686eb0162 0x4f442b80cf0789 0x1d143d3878913ca) (w 0x22c40db88a305ce 0xc8c35b83d7139a 0x3fc44986ed113a 0x222451b886a827b)) (q (w 0x7fc52180bb01a6 0x1e1c3ce89f50696 0xf5c35b83230dc2 0x1bb444e859b1126) (w 0x1e260db88a30dea 0x182c3cec0310505 0x21e40a882110622 0x14f44f283b314b2)))))) (q (q (q (q (q (w 0x28de05d80cf10ae 0xfec44a83a90705 0x290e354869d07f2 0x74c16a807510d5) (w 0x290c1df841b053a 0xc4418688791112 0x2252526c6e105f6 0xfe41fd88571482)) (q (w 0x2934210841903b2 0xd2c3c287210f36 0x1dac3d3813d146e 0x228c17387890e2e) (w 0x273445886f7036e 0x1adc19186a90d3a 0x22742cd889307ae 0x18242e5413d8dda))) (q (q (w 0x297c2e141b78852 0x4c2173c5fb0c2a 0x1bcc09e47898b26 0x273629e86de827b) (w 0xe6c43c88570c3e 0x28de1c5869d0732 0x1a74520c11b0a25 0x212441b4a558d4e)) (q (w 0x1aec235894f0f7a 0x168c52a88af08ae 0x22c4459845f0852 0x215c44a861b0c2e) (w 0xe34258852710f2 0x27942fd83990736 0x1bb444e83230dc2 0x4f451b88a30716)))) (q (q (q (w 0x16442804a599126 0x1f543f1846b09b6 0x20e439087170f7a 0x10a42d1894f106e) (w 0x253e35d84570976 0x107252fc6d914b1 0x3fc2c9830d1486 0x141428084db1112)) (q (w 0x1f843eb87a90452 0x1c8438b87190baa 0x1ef43df87c11162 0x180c43c846b129e) (w 0x1bcc51a83990962 0x1a9422b86bb14be 0xf5c35b83230dc2 0x28dc45186ed113a))) (q (q (w 0x12ec28c8893027a 0x28d652c8535115e 0x1ba4352869d1475 0x22cc530c6d914bf) (w 0x28dc29a845d146a 0x28d652c8893027a 0x4f451a839b10ad 0x168c2e0413d9126)) (q (w 0x28de1fa886a946b 0x1f5a52cc9710ed5 0x20c43a448f591ea 0x29a609b8a678ede) (w 0xc441cf803f0506 0x22bc194894e94d7 0x117c1c28513112a 0x185c14380a91166))))) (q (q (q (q (w 0x1aa4353869d0e7e 0x17ec35984630dc2 0x764535494f8a4e 0x15a44ad8a4494d7) (w 0x215c073886b03a6 0x149c4a7887914d6 0xd6405d81ff0962 0x1bdc36c86db06b6)) (q (w 0x4f4376889d0d52 0x202452d494f8bf6 0x106a536c6b30fae 0x1f342434a6f839e) (w 0x29be1ed8a6e8f9b 0x21aa538c11f0709 0x137443c8569137a 0x1c6c42b87db073e))) (q (q (w 0x171c457880d0a6a 0x11ac45985a308ae 0x29b438b87bf147a 0x1bdc1ac81ff0962) (w 0x1a741c586df0de6 0x10a4359813d0d52 0x12c42cf480d929e 0x215c0e7856914e7)) (q (w 0xebc4de84e310d6 0x22ca271c13d0d52 0x19e451e846b0bbe 0x1bcc18884b104f6) (w 0x138c43c894f0852 0x1fec3df876b101a 0x10a453687171056 0x23643e044e38dee)))) (q (q (q (w 0x764238841f129f 0xfec01f83110962 0xe941d8889510ae 0x1aa41068889133a) (w 0x10a409e86ed113a 0x203627181ff101a 0x203443c83af1241 0x4f435484e303fe)) (q (w 0x203637b835a89c7 0x2032490c6a9075e 0x23643b6480d8d52 0x764141841f11b3) (w 0xfd41af81ff0622 0xfec01f80c910d6 0xe941d8889510ae 0x248443c880d0716))) (q (q (w 0x1bb444e86a90176 0x149c271480d827a 0xa02271c609101a 0xfec1268a11128a) (w 0x1c743b8480d8652 0x167a38ec74b0502 0x1aa44b14a3d9262 0x29b60648a4892c7)) (q (w 0x215a53ac23306bd 0xd6c4b180bb14d6 0x1db2535c60f0d52 0x23641414a77907e) (w 0xfec01f841914f3 0xe941d8889510ae 0x8cc44483d914d6 0xd62535c60f03fe)))))))) (q (q (q (q (q (q (q (w 0x1aa435285d50db6 0x21e41828a6a94f7 0x29ec119822d1112 0x4f4376889d0a4e) (w 0x166c27188b10ca6 0xe7c43c4a6b8dee 0xd644b1822d10ae 0x22c437b8a6b0716)) (q (w 0x138e09e86a909c6 0x236c1c282f50705 0x1aa434e800b0152 0x29ae175840c91b7) (w 0x96c1c283810232 0x29f637686a90d3a 0x1872514c6591451 0x107230ec653045a))) (q (q (w 0x290c3ef8a7f8f5e 0x222405484df061a 0x1cfc2b481d30976 0xf6c1ac88af044a) (w 0x21ac37b85190a66 0x24844de86df0176 0x22c435983af0c3e 0x2274354869d0c3a)) (q (w 0x228c09e859b0dda 0x2334210461d89c6 0x21e4466c3110ad2 0x1bb444e83db0c3a) (w 0xe7c05d84bb0d66 0x147c0e7861d10f2 0x248609e80db10ae 0x194c21d86190ba5)))) (q (q (q (w 0x166c35289211162 0xb9a490c4e31146 0x19142b4851b1306 0x1acc444853d13ca) (w 0x3e400688b1043e 0xd5401489211216 0x228c09e84d30176 0x12ec43581ff09c6)) (q (w 0x147c4a04921915e 0x1afc08481cf0192 0x225442b832907f6 0x25061c583a50762) (w 0x1aa4457892106b6 0x1bb444e886b027a 0x260e1c088949243 0x26f6459832911c1))) (q (q (w 0xff42fd89ef11ad 0x1e9c4158757083a 0x202440587170e32 0xc44444864505ce) (w 0x3435981e9043e 0x2ec01480db1162 0xec41ad896313ca 0x138c451813d0d52)) (q (w 0xf6c0ff861d10f2 0x74c2b486ed113a 0x1c643b68a0a9017 0x1ea4188889511af) (w 0x3e445888b311b6 0xa430c861514a6 0x134c354835b13ca 0x22741ed81ff027a))))) (q (q (q (q (w 0x215c1cf81d30dda 0x138c45185331016 0x187443c886b1242 0x258e38d876e91b7) (w 0x22cc3d583111416 0x186430a8a531162 0x284451683c493cb 0x1c8438c87910e8e)) (q (w 0xfec53787a50f52 0x236c1d288950652 0x202c42b839f0192 0x4f435389210a66) (w 0x187443c84e31146 0x1bdc376889d10d6 0x4040b180a69017 0x1f240028259090e))) (q (q (w 0x1ca438287030ec6 0x1a5434b85a300d2 0xa7c15280850032 0x170c2e5828304f6) (w 0x20243b682c70592 0x1c5c38c87390efa 0x1e943d387a90e42 0x260a0b1c6450c16)) (q (w 0x1aa434e83f907f6 0x215c1cf841884b3 0xfd4354835b01ce 0x58c30e8879027a) (w 0x22241ec830504b2 0x87c0f8839f0d66 0x3442b88b103d2 0x37c07380f11216)))) (q (q (q (w 0x2274354835b0176 0x21e42cd84910dda 0xfd40be81ff0c3a 0x22ca0b1c13d1016) (w 0x196c17382a58be2 0x19142e186750b46 0x1a9434e86b30c16 0x187443c84e31146)) (q (w 0x1e9c38b880903fe 0x12463d5871b105e 0x194c21d86db0ba5 0x166c35284911162) (w 0x12460b184e31146 0x1c160b183b10279 0x225416a8a6b0711 0xf041e18329053a))) (q (q (w 0x67c0ad81af0162 0x222432c8075033a 0x1b84354869d0922 0x166c376889d0dd6) (w 0x202c1fa86e91182 0x1e6c09e816306aa 0x22ba058c7a50e42 0xbdc35f85ef08b6)) (q (w 0x9bc135832906de 0x9ec2fd83a5112a 0x1a74058824503e2 0x4f4376889d0d4a) (w 0x187443c84e31146 0x1e440b1838b03fe 0x1c643b687a50e42 0xe9444a40b18f52)))))) (q (q (q (q (q (w 0x2274058826f87f6 0x2c60b1813d0dda 0x1bb444e826f0831 0x2c409e81630716) (w 0x1f404c88e68163 0x67c0b4870503ca 0x8c403a800d033a 0xf644448659043e)) (q (w 0x166c376889d0162 0x202c1fa86e91182 0xc4409e816306aa 0x28aa058c61d10f2) (w 0x166c376889d1462 0x4f435480b106be 0x9be4de889482c7 0x91407f81e71165))) (q (q (w 0x1a2c1b783711422 0x1acc39088cd0f22 0x29ec20d88b10f4a 0x22bc29985290de6) (w 0x228c1ed8941039e 0xe2c30e887909c6 0xec442b835f0176 0xe9444a83fb0652)) (q (w 0x1aa405886f706b2 0xf06376889d027a 0x1c8435f81091189 0x28bc3d288af0787) (w 0x228c3798a3102c6 0xe2c30e887909c6 0xca41d888570176 0xd641d2889507f6)))) (q (q (q (w 0xf0443586ed113a 0x1aa405886f706be 0x14e44fc40b1827a 0x1efa09ec0b11152) (w 0x1cbc03c41639186 0x4c427d859c8783 0x20dc3a287fb0d36 0x1d32248c7210e2e)) (q (w 0x1b6450044e38e3e 0x2c445488cf11fe 0x1aec24844fb8dd2 0x22cc3c287870b46) (w 0x7642588a5f0696 0x228c22e88af0736 0xf5c29b852f10ae 0x13bc28c853b0db2))) (q (q (w 0x22a446786e10d4e 0xc8c05d86e90162 0x22c435a86ed113a 0x3fc526449189f6) (w 0x18760ec81310842 0x222443c821905b1 0x291c17d830d0622 0x3a406e886b001a)) (q (w 0x1d143d3861d10ae 0x1e1c39087170f36 0x1bdc379834b0f0a 0x22c435a83230176) (w 0x2c4454844709f6 0x166c1eb8491094a 0x283230ec6ed113a 0x1efc4ef87171012))))) (q (q (q (q (w 0x4e409d846b013e 0x29f4457838508ae 0x117c0068a5504b6 0x225430b80dd1166) (w 0xe3436f887910ae 0x18741c583990736 0x108c35a86a90d3a 0x13ac24e84a5088e)) (q (w 0x10e445186090962 0x2c4454859b0922 0x295209cc4fb1162 0x21e444a861708be) (w 0xe2c1cc838d0dbe 0x46c44a44478d3a 0x108420d8a4d07f6 0x1c8438b879b0f4e))) (q (q (w 0x111c1a587850f0e 0x22bc074886b03a6 0x4e4296852110ae 0x2ec37b86f307ae) (w 0x1ad4376889d0646 0x228c27584fb1162 0x22a42cd84910872 0x1d1a09cc8930162)) (q (w 0x28845244447907e 0xfec451841b0a5a 0x1b7444a887913f2 0x22a41c583a5075e) (w 0x22741ed81d10162 0x10e425544918dda 0x18401f84ad1146 0x20bc16482830cf6)))) (q (q (q (w 0x20fc418877d0eda 0x1e9c3d487ab108e 0xe7c18886450836 0x21e444482590c16) (w 0x246c4d181ff03e2 0x7441ed849106b2 0x3dc4358857001a 0x22a407a80ef01c6)) (q (w 0x227437986f50dee 0x2c42cd81391162 0x1aa405d84fb0dda 0x9662968a488273) (w 0x1792248c52d14e5 0x12ae30384a588ae 0xdc2275c61b0bad 0x24da2cdc1090d7e))) (q (q (w 0x844458461d84b6 0x1c1612282808dc3 0x1da238bc9770edd 0x1a6426f47198486) (w 0x1f5c38fc34d0e37 0x10a451a47218f0e 0x1d1e1cd83508e5f 0xd323a6c2450709)) (q (w 0x1dbe10887638642 0x1df608281010e19 0x1c123c3c69109bd 0x1c1624185f70062) (w 0xca420b88df0b35 0x27ca3e4c39507f6 0xd940868367002a 0x17944f5846d0b8e))))))) (q (q (q (q (q (q (w 0x204c3df880f0a0a 0x211c40187910fc2 0x1f543eb87dd1092 0x17fc2d1842909c2) (w 0x23223eec4570976 0x23222d4c5a90b56 0x17942f082510cba 0x2026301842b0b52)) (q (w 0x14f430f80570901 0x8c23c805a9017 0x23163fe859e906f 0x236e1ae86af09e5) (w 0x106c473c3fb1139 0x13cc357835e91ff 0x144423a85169237 0xe0c17a89788a2f))) (q (q (w 0x12cc2374921870a 0x25de2b8855c9283 0x2ec0a3813710ad 0xe224bcc1c30062) (w 0x13c24c1c3830512 0x131428b49bd8af6 0x22a445786c313bf 0x6c40da85290a46)) (q (w 0x7c02c49f390ae 0x14dc41b861f09e6 0xc841ef834a9403 0x1ad444a878d1112) (w 0x123c1d488030ca2 0x1d2c38088931162 0x3d421f843900b2 0x2ec00f89790322)))) (q (q (q (w 0x7842bd84f109de 0x25dc50086df0716 0x27cc0d781b50126 0x1f22500c53713f2) (w 0x222444e89b9061a 0x224c44a82b50576 0xea4144828f03fa 0x164006848f06ae)) (q (w 0x24c0e180230872 0xa2642b81af0362 0x1e4419183fb0b35 0xea4424889d112a) (w 0x1643a183cd1126 0x7c4bc819101ea 0x7842bd828909ee 0x6cc04986df0716))) (q (q (w 0x27e44f98857035e 0x6c44ef88af0a6e 0x132435786ab036a 0xdca144ca01098e) (w 0x15ec0f0428f8642 0x16400f84f712f3 0x24c14488370c3e 0x25e427742898a6e)) (q (w 0x19444dc834a906f 0x200c38083cd0f1a 0x2ec0c886b50642 0x4d427888930e96) (w 0x7841ca857b06ae 0x10e44588059091e 0x42441b843f0046 0x1b0c4bb8895115e))))) (q (q (q (q (w 0xa2435186a10d8a 0x70c018853713f2 0x6cc0d881b50126 0x6464f98857035e) (w 0x26fa144c6b71471 0xf3444e435787ea 0xd2c1fd83d5106f 0x1adc19080cf0b36)) (q (w 0x1e443c683571126 0x1d0c3a588491006 0x22bc0848395026a 0x1a8c36286c3112a) (w 0x22444e449778162 0xd2c1fd83d5113a 0x200c3c8878d0b36 0x4bc3a1874b1092))) (q (q (w 0x20da4bcc3210212 0x1e341a583d507ae 0x1d2c28b88030d5e 0x33c4bc8137115e) (w 0x224c44a86b70642 0x1b7c1c583af0752 0xc402781e112ee 0x6cc0d881b50386)) (q (w 0x2c44f98857035e 0xd2a41bc1911152 0x1b7a4bbc32307ae 0xf343518337076a) (w 0x7844bb889d07de 0x224c1ce81af0366 0x200c3c6887910ae 0x1adc06781370e96)))) (q (q (q (w 0x215c0e18893073a 0x1f224bcc8790162 0xb64188888907b2 0x227437c88af063a) (w 0x1abc19888950a2e 0xd841af83a50d46 0x25e40f083f5033a 0x16400f8021003a)) (q (w 0x70c018883710f2 0x6c40da807f0126 0x22a44f98857035e 0x203444e45178322) (w 0xd7c1d28331112a 0xe7c18883f506c2 0x1c02406c85703c2 0x25e61ea88378c76))) (q (q (w 0x1c8450385c30abe 0x200c423878d101e 0x84409b874b0e8a 0x2034449839d019e) (w 0x7c01085a30d66 0x21e402c88b31162 0x17ec30f86150c32 0x215c04981c30062)) (q (w 0x25dc44e47218162 0x15a4435819d07de 0x1e343eb84df0abe 0x1d2c3a28803108e) (w 0xe7400f801d026e 0x70c018887900b2 0x33c35b81af0126 0xea431247d790ae)))))) (q (q (q (q (q (w 0x189618f8321112a 0x203609b88f70695 0x225436289090705 0x270a4dcc38b0722) (w 0x1e344bb889d1122 0x20343a583d51006 0x13c31289b9026e 0xc435b80cf0fae)) (q (w 0x6cc0d880930386 0x22bc25d80b110ae 0x27cc39085170a66 0x7823a5c1911152) (w 0xd5e027891306ae 0xd7c3ebc3f503c1 0x21243c883729373 0x4d44598743049a))) (q (q (w 0xe5c08486bf0bea 0x1a8c197889504d6 0x844dc86ad063e 0x21e402c8009003e) (w 0x22bc3a5889306ae 0x1c8428b853308ea 0x70c01881911152 0x27cc42b807f0126)) (q (w 0xd5e1f489c28323 0x186436f8655131d 0x82410888891162 0x1b04459451783fe) (w 0xa0c2fd86050dbe 0x1ea441f876d0a2e 0xf841cc8311148e 0x1b1413745178a7a)))) (q (q (q (w 0xe4c4f2426f8d82 0x9bc36f8383112a 0x7fc1ea83f31112 0xd5c1ae835b113a) (w 0x21ac28b88931226 0x7740a4813d10f2 0x14f402b8147009a 0x24c0e180310322)) (q (w 0x170a0c8c1b30362 0x168c3008a0b14b2 0x4d4510842086af 0x1c861d289188a2f) (w 0x1d2e108860b0505 0x244e29480cf1019 0x4b248cc3af0dbd 0xd72096c34b11ee))) (q (q (w 0x1a8435180b90e7e 0x1f4e3e984869373 0x84444822500b9 0x524435836107c6) (w 0x644049814703ba 0x272444e49bf87aa 0x2e400649c387f6 0x22544c1897d0d42)) (q (w 0x10a4458497d9386 0x22541c688929387 0x22ba4e4c6c51372 0x22cc22f84570a2a) (w 0x1b7c2fd861708de 0x1eb43e0841b1392 0x20043fe8803107e 0x277e45184b10b3e))))) (q (q (q (q (w 0x1b7c35186fd12f9 0x22a436188fa92fb 0x11c422b8429115e 0x1ff441f87c108de) (w 0x22cc22f84b10b3e 0x17ec30d86171162 0x25f44ef49e59146 0x70c018855f13ca)) (q (w 0x6bc0d981b1036a 0x5240a3814b0322 0x26e436f497d8096 0xd2c47984de9373) (w 0x11bc0b1834a93bf 0x180c22b80d30d6e 0x13c445988af1152 0x1b0436189c90962))) (q (q (w 0x224c31286df0d42 0x106a0b1c0311372 0x1eb428285e506ce 0x200c1c687e11026) (w 0x1f1444a84571092 0x11c44c188af0f7a 0x12e435084c51126 0x13c44ac84230d5e)) (q (w 0x12c42d188a909ee 0x279445888b30ad2 0x17ec148861b0c2e 0xc4025897d02c6) (w 0x6cc0d881b50386 0x52c0c888a3035e 0x7744358149028e 0x204e30888b28523)))) (q (q (q (w 0x11bc33c88b10bbe 0x1f04417874b0502 0x1eac41f88310eda 0x12c418884210f52) (w 0x228c3b6c3990bf6 0x12cc03c495990f2 0x167c125810b0e12 0x1e44400836f06e2)) (q (w 0x1e943d688491006 0x22bc1c983fb0836 0x15a42888895113a 0x1a8c357832f0662) (w 0x236c1ae88a9063e 0xc8406987dc8e13 0x22bc45888a9111e 0x175c27988b3112a))) (q (q (w 0x1a8436086c50d86 0x224c4ac86df0d3e 0x3c01080230e12 0x21ac148887900ba) (w 0x52c0a381dd0292 0x24c0e180310252 0x228c0d881b50342 0x64c27a42918322)) (q (w 0x12ec44e88a9079a 0x1f841b8850507f6 0x4d43a188490f22 0x225445784570212) (w 0x1b0436286c31166 0x70c35186a10d3a 0x15ec1f7819c8e13 0x1e441b883fb113a))))))))) (q (q (q (q (q (q (q (q (w 0x42409a87431092 0x1e461cd81af0386 0x260c357857b09e9 0x1c2400e8791112a) (w 0xe6c0d8805f0c4a 0x24c02d801f0046 0x228c148885703c2 0xc40d981af0322)) (q (w 0x131429785108f23 0x1c240da8791115e 0xe6c0d8805f0c4a 0x24c02d801f0046) (w 0x228c148885703c2 0xc40d981af0322 0x1e4635b89128e13 0x18943c887091151))) (q (q (w 0x6c40e180310736 0xa4402f88570366 0xd82312c0930322 0x189444983af07ea) (w 0x17c0f0801f0042 0x644049829100b6 0x16c01083608523 0x64404989bf075e)) (q (w 0x740ce462587aa 0x77415b805b1182 0x222443586ed079e 0xf5c1ef83e1113a) (w 0x6cc04986251126 0x18961ea8191035e 0x24c00f814700b5 0x21ac1f08892828f)))) (q (q (q (w 0x189402f81dd137e 0x6440a380930522 0x22bc35f88948523 0x1abc26289830e13) (w 0x21ac454819309ea 0xe6c40680c7019e 0x8c35c81b30362 0x189442b809300b6)) (q (w 0x19f43468191028e 0x64e01881c30522 0x64e0c987d71125 0x6723ebc3af06c1) (w 0x33c43588a90af6 0x224c1cd880d018e 0x8400e81930fae 0x70c018885700b6))) (q (q (w 0x1a3433e81af0126 0x6440a386250522 0x22cc35e88948327 0xa2c30b83870fbb) (w 0x524435897d02c6 0x18940c9814b03ba 0x228c0d781b30362 0xa4435c8191028e)) (q (w 0x1b7c3b6889282c7 0x1444357835d0327 0x6be35c86bf115e 0x6bc44a87210325) (w 0x224a0c9c8790d72 0x21ac0c983e1137e 0x840a581dd0292 0xa440b1805d00be))))) (q (q (q (q (w 0x6d404981c30062 0x51c45181b30362 0x1b0c483405f8322 0x149c29088a9115e) (w 0x644451805f0a32 0x163202fc1b50362 0x51e28985150996 0x1ef20a4c9670fc9)) (q (w 0x11ac280814b8486 0x1c9a0b1c60308ae 0x20f43db4191907a 0x210438180048327) (w 0x1bc0ef819e835f 0x13042c18500836b 0xe1e15981fc8523 0x130607f85810a21))) (q (q (w 0x1412312c4b10cf5 0x1a2c26f47038976 0x27e028809e8e4f 0xe0c1c08119136d) (w 0x1ede25d84de8edb 0x135634a84d50b8d 0x1f861a6871704f5 0x15462a885530799)) (q (w 0xf223f2c3211421 0x1cca1e4c3cf0d52 0xc40a843cf904a 0x1b1c22d85148d53) (w 0x143c35085148e67 0x145611485da8a1f 0xf2a400c4d509b5 0xcdc412c6ef056e)))) (q (q (q (w 0xd143ce8158907b 0x1c6c1a5479d8176 0x1b2c09083828e37 0x241e37783ca911f) (w 0x23c2489c2b30795 0xc6404048f19092 0x170c34b834c92b3 0x25ee04c897a92cf)) (q (w 0xa4a3cdc8490f35 0xafc169497d8092 0x1c1e3838004857f 0x3ea4c1c69f0bb1) (w 0x1cf24dcc0ab0052 0x1e24dfc00513e2 0x42428143cf879e 0x116c2f749c98976))) (q (q (w 0xccc4d149e58d8e 0x1c8636287209347 0x26aa4a3c057128d 0x26c4f149ab8666) (w 0x268619b89a093c7 0x79a4f8c6511439 0x1af445f41e78a66 0x6de35981b6917f)) (q (w 0x272226ac68309a9 0xf6447049c98a3e 0x1a4e33f869291c3 0x22f24f9c52714d9) (w 0xcdc4ee48bd8d7e 0x27e63598a5a93bb 0x1db20b1c6bb02c5 0xe84481476d874e)))))) (q (q (q (q (q (w 0xd0e1a1879c9207 0x199a3cec4251011 0x1c4c00248098c5a 0x1638880048e27) (w 0x1e2388c73100f1 0x1cd403c472d8e5a 0x29e39c80a680f3 0x7ba398c76103dd)) (q (w 0x1e0c17241ef8ebe 0x121e3e8848685cb 0x18aa39ac81f0c55 0x20e434d462b903a) (w 0x1a6e41d869a8e73 0x29a373c8430dcd 0x21240f740a79092 0xb9642482e483df))) (q (q (w 0x1f0a315c8490c55 0x20c440b475f9062 0x1e0e418882e8ec3 0x1f1239ac8310e69) (w 0x200c3f447c39006 0x1cc642387308f8b 0x1f0239cc8470e71 0x1ec43c047c1907e)) (q (w 0x1dce3d887728f03 0x1dd23a7c8410e9d 0x210439647759082 0x1cae422872a8e5b) (w 0x1ed239dc8450e75 0x211438347b1908a 0x1ed642287ca8e0f 0x12373c8450dcd)))) (q (q (q (w 0x1fd403c40058fea 0x121e3fa848680f3 0x1c4a3b3c7a30ecd 0xbe440447138f46) (w 0x1f2e35f89c88f47 0x27723e8c32911c1 0xf6413747e987d6 0x1fd6364890284df)) (q (w 0x1e72401c99b1311 0x5dc006479d8d7a 0x17cc34f85f682ef 0x205e190836e8be7) (w 0xf4240ec32106e1 0x5ac1e4481f867a 0x5d405c482f8102 0x44e19f84c90226))) (q (q (w 0x5d637881770799 0x5de19283270e15 0x1572418c5af0d61 0x230c3c948398de2) (w 0xc8440e834b1077 0xcfc412848e907f 0xacc483848e904b 0x210e38a87f69083)) (q (w 0xefa422c6a709e1 0xa7c343c36f0d0e 0x9e2423c3290496 0x29ca424c2470402) (w 0x1eb4497856903a6 0x214c18283fb0832 0x1cc2429c84f10a2 0xa8c1b787318d12))))) (q (q (q (q (w 0xca43be82470402 0xe44408897108e 0x4c409b8035007e 0x1ea446e879b088e) (w 0x238620d87a50f4e 0x1084481ca21026d 0x21fc44b8305007e 0x73c44bc8e107f6)) (q (w 0x214e42988e18192 0x1b8c26f856d0fa5 0xefc2a5867f0d22 0x1c4c3be829f077a) (w 0xa7e08080c90652 0x21fa1dec85310f1 0xef42a5c3db07c6 0x1754251844c877b))) (q (q (w 0x18442d688538bae 0x7fc10688671313 0x2844434860f0506 0x1e943d488dd14ee) (w 0xf641fd803f0832 0x216443083050652 0xef442d885f1096 0x1b0436188ac877b)) (q (w 0x19f434588cc90cf 0x21a60e780c906de 0x8341508641058d 0x15b42b284350f9a) (w 0x1a1434c84df09c2 0x6bc12587b310d2 0x324231877d0e16 0x21a22b2c101060a)))) (q (q (q (w 0x23742b2832b048e 0x1e9c465895f0f4a 0x4c409b8039006a 0xc1421087a9088e) (w 0x159647380c9039e 0x9942f788090ba9 0x1334006896903e2 0x265422d81e70d56)) (q (w 0x219c01880ff0c2a 0x4dc0988885110e 0x2374223859b1422 0xfec53787a50f52) (w 0x73c2b2887f0652 0x622132c8570192 0x2026031856d8ad2 0x1a1a2b6c0650ad9))) (q (q (w 0xa7c47782a3049e 0x4dc08288090ada 0x1d5446584470262 0x1e9c3d488dd0f36) (w 0x29bc06481cf0f4a 0x21c4426832907f6 0x21ac231826510da 0xf6442f424f877a)) (q (w 0x2132132c54b10b6 0x215a1dec393072a 0xc3433d454b8a52 0xef42a5824e8adb) (w 0x1acc52e424f84ca 0x93c44a4687841a 0x101414f424f9152 0x111c462429f8efa))))))) (q (q (q (q (q (q (w 0x1df2404c4b1080b 0xdbc4238869848e 0xd419488dd0f36 0x15842c4486d8072) (w 0x12cc3f8859f0b3a 0x2124082877d0e16 0x225c09a80c1019a 0x24bc2cd884703b2)) (q (w 0x23743cd844714ee 0x10643d287a90f5a 0x218419483fb007e 0xe5c28c88e110be) (w 0x1cc2423c30504ca 0x21b412382010546 0x226c19483fb053e 0x4c401a80390212))) (q (q (w 0x1e6c4658447026e 0x10843d287a70f52 0xc141cb80c9039e 0x21940ec87c8853f) (w 0x211c299829f10be 0xa7e18282650a32 0x21a2151c67d0e4d 0xa7c45447278496)) (q (w 0xa7e44a824f10ae 0x221422381090789 0x238453785330f52 0x21fc28c826507f6) (w 0x21f41cb885b0192 0x93c454829f109e 0x167c23484dc853f 0x21d429988730ad2)))) (q (q (q (w 0x111c497859b026e 0x1ea43d688dd1196 0x73c53787a50f4e 0xca428c83bd07f6) (w 0x21bc42c884d0192 0x22a4127829f10e2 0xfc2968a16849f 0x1c9c151836e853f)) (q (w 0x4c401a80390ad2 0x232c29480c9026e 0xca43d288dd0f4e 0xfec53787a9088e) (w 0x19f427042a3839e 0x2654211836f0972 0xe407f84810e4e 0x4dc0988031006a))) (q (q (w 0xef4151446988b6 0x116c23e473190d6 0x215c398889c908f 0x20244f947319152) (w 0x20260e885690a52 0x1f3a127c363049d 0x237450847cf860a 0x764188841e9093)) (q (w 0x213e31d867a909b 0x1c0418284b10c1e 0x22a405888891146 0x21343d5878307ea) (w 0x6ec287485987f6 0x11a405d8199121e 0x764294845b0c2a 0x216445488af1166))))) (q (q (q (q (w 0x232c223859b1422 0x1e943d387a911ba 0xd8c19483fb109a 0x13642cf446987ea) (w 0x183c2588a4b08e2 0x224a42cc529007e 0x215c1de889d08d2 0x76442c88a288d3)) (q (w 0x216e45488af0a66 0x216a430c1d910b1 0x111c3e0892f0b36 0x1e943d487ad11ba) (w 0xfec434c329109a 0x227442b8469077a 0xa8c454424f849e 0xa8e1de885710d6))) (q (q (w 0x3242a58565112d 0x21fc44c8851039e 0xef413282a310be 0x116c42d850e8547) (w 0x664451890f0376 0xfd407881d910b2 0x22a444988af1166 0x1f04497859b1422)) (q (w 0x1ea43d688dd088e 0xef41b187cf0f4a 0x2162234c3fb0652 0x220422387c1125e) (w 0x12140ec87a90f5a 0x1b7436d84b7109a 0x9400e802706c2 0x3c40cf806d00e6)))) (q (q (q (w 0x11a4441887b07ea 0x227442b83fb077a 0x24e2039c24f0546 0x1854382424f895e) (w 0x196c45184ad08b6 0x182c33a88590cf6 0x29dc3e08783125e 0x1eac3d688b1088e)) (q (w 0x107c31d86550f52 0x2c40ec83110e02 0x219c45488af1166 0xfec194859b1422) (w 0x23743d2884c8547 0xa8e1fb82a307f6 0x11a619a80df06b5 0xef41fd88690545))) (q (q (w 0x1cc398889d10ae 0xa8e3af874880e7 0x152e199821f06b1 0x6da2b2c94f08e1) (w 0x74c20d47058c8a 0x1e9c0ec841a8e63 0x1adc067834b1186 0x22a41fd83d70642)) (q (w 0xd2a1dec3bd10ae 0x22a4428c6b7019e 0x1cc1de889c90b3 0xef63b987c680e7) (w 0xc1e18380630591 0x29e25f8101014d 0x216e01f860f0505 0x219e01c81d7026d)))))) (q (q (q (q (q (w 0x27e2012c025033d 0x137a434c60d0852 0x17923c4c7cb0f12 0x21c6126886d8b46) (w 0x90c51388e90f11 0x12ec29487850f1a 0x185436f47898212 0x11aa43dc53310e7)) (q (w 0x174c2f7842308aa 0x19ec33c863b0cb6 0x16b43af878310fb 0x21f62d6887c90ff) (w 0x220e2b085670fa5 0x171a443c4db0e26 0x12c44ba48978852 0x232244cc3090c8a))) (q (q (w 0x175244dc0c501aa 0x199c135862d03e2 0x16b450985ef05ee 0x8cc4ce48ad88b6) (w 0x20b4258887c918b 0xa0c3b88a770f86 0xc4401f852b0c1e 0xd6243ec611073e)) (q (w 0x174a466c3a5065e 0x1334006862d0886 0x9a413389950cce 0x116c50985ef06ee) (w 0x18442d6887b0a66 0xdde466889284d3 0x21f40ff85d50df6 0x16b430882691146)))) (q (q (q (w 0x21ec1d2889284d3 0x21361cf884c90fb 0x289c3e1892f10c1 0xfc30782830ee2) (w 0x228a470c39f0622 0x2202473c8e110fa 0xe94197820d133a 0x22060ff888d1142)) (q (w 0x1f04223839f10c1 0x21863d6892f0f52 0xe7c21083d506ed 0x218443e888086ef) (w 0x239c0ff81d906ee 0x1b7a134c31104d2 0x220630c887d8a66 0x21aa473c8611099))) (q (q (w 0x7fc46683f51012 0x253e449839f11c2 0x2ec0648a3706b5 0x9141c280ff078a) (w 0x1ea42238a7704f6 0xe941cf8311109a 0x10824bac893065e 0x25c43d582e712f2)) (q (w 0x1acc13d876b12c6 0x2c4458824503b2 0xc444ba83f90702 0x224c19783a5073e) (w 0xb9e2fd894f1146 0x9b4005800901f1 0xf1407f838305ea 0xddc51187a9088e))))) (q (q (q (q (w 0x14a41ea83f50176 0x7fc466835d03b2 0x14cc44086df05ce 0xe94197894f1146) (w 0xe7c18882691126 0xb9e1d286de84d3 0x321bbc53f111a 0x11cc2e9488d81be)) (q (w 0x2bc35886f314be 0x88c11b888d01f2 0x16b419788cd06b6 0x2be1d286110dbe) (w 0x21ac064856909b9 0x1bec1fa85d30846 0x21343d388cb015e 0x184436f85190b5a))) (q (q (w 0x2892057c893074a 0x1ac405a800d046e 0x1c841c080b104ce 0x18441bb80af07f2) (w 0x224c19783a50b5a 0xd6c1f9823c815f 0x1c00580a906ba 0x9ec1228937070a)) (q (w 0x1ea453b88b10c16 0xe94197839f109a 0xd6a1bbc3111126 0xf1421080bb07aa) (w 0x1dc44b18a270f56 0x764305847384f6 0xe0445880ff048a 0x2bc1bb83f90e42)))) (q (q (q (w 0xcbc1d2839f11c2 0x2be18882691126 0x9a62d686110ba9 0xdde458820d1111) (w 0x23344ce86fb04d2 0xcbc1d280af03fe 0x181445940af9126 0x1814239484d92ea)) (q (w 0x22cc07f824503b2 0x21341fc87210702 0x224c19783a5073e 0xbd413644738622) (w 0x2a41c18385109b 0x176c2d8844301f2 0xfd41bb86190baa 0x23344ce835d0df6))) (q (q (w 0x253c451847303fe 0x224c1d2832f015e 0x2252057c857112a 0x2be05783778d8a) (w 0x14a4064856909bd 0x2236497883288e7 0x486090858d0a19 0x9b2039c073015d)) (q (w 0x2be1c282f503e2 0x11ca470c2430e85 0x8342e1494f9196 0x8344c085c292eb) (w 0x27264b887be92f3 0x27762d186010b85 0x1e9c4f9c1d90841 0x28064bb83d71186)))))))) (q (q (q (q (q (q (q (w 0x28361ce8a690e95 0x2272509c20912a9 0x1adc1ce83111402 0x4842894a01819e) (w 0x25dc1eb89ae8243 0x23a446989f8943b 0x1a641444a258852 0x203c3c788e9069a)) (q (w 0x1ca515c5c71022 0xd22039c8571402 0x1cc4544a0192a6 0x1ba4326870080e7) (w 0x28be1fc841e945b 0x28c603f807b0639 0x9ec2d082450be1 0x158426f4a358b86))) (q (q (w 0x16942e14a39897a 0x184443f4a438c7a 0x9f652c827c90ff 0xe7c0ec88610841) (w 0x8c41b048618622 0x292632d85f0948f 0x1762039c07310f1 0x10bc3da49d793ae)) (q (w 0x25da217ca430b96 0x6ac0984a4d819e 0x19543804a53838e 0x222452dc8b114ab) (w 0xbfc1fe841894bb 0x71c1ff841a94d3 0x1b1c30988ac94d7 0x137c24a84e08c27)))) (q (q (q (w 0xf0432f87cc915b 0x32536c7070e16 0x29f606f8a7b81e2 0x2a0613d80150501) (w 0x2142398c3db0e61 0x73409b4a838646 0x3fc3a641cd8072 0x2a1618987108e9b)) (q (w 0x1c4c25f80c109c1 0x190c31e85bf0fa6 0x10bc32187b4950f 0x71c20d442f9486) (w 0x1b9445687d2838f 0xa0a371c6910dc6 0xdc2372c0350426 0x9ea393c36f0e4e))) (q (q (w 0x14123e9c201048e 0xd421a48ad8486 0x292e525813709ba 0x4d2544c3350019) (w 0x28420e4c1c9020a 0x188c49c4a8b8652 0x10c410989f8951b 0xa02109c9711196)) (q (w 0x169c38549f986ce 0x1a542f24a8f8f9a 0x2a4e33186789523 0xb7e17182df04f5) (w 0x138254ac5a512e9 0x12bc49d4a97897e 0x24ee33d8675096a 0x5760ae81c50309))))) (q (q (q (q (w 0x24320e2c51f0f6d 0x1d7c3ed47b78622 0xe94197835c921b 0x259628f89649533) (w 0x2a6e08f84cd1329 0x2202173c6c505cd 0x23d409948818d86 0xbdc13548f589c2)) (q (w 0x1b042fa85ef05ef 0x9140ff8278953b 0x2ec54fc3851532 0xe9409a813701fe) (w 0x10041e04aa1865e 0x1aac2794aa38806 0x2a9e21f85d7154b 0xd5c3b486851091))) (q (q (w 0x1c1a554c20d1416 0xd5a555c32b065a 0xd5e10683090c8a 0x40e08381030e19) (w 0x1c2c3e685870e21 0x161e28285070986 0x2ab619783a30709 0x113a54ac6411529)) (q (w 0x1d843ca4aaf8056 0x2be05787209563 0x28ae35982111455 0xdd455584030781) (w 0xa0401c877d06e6 0x23744718963117e 0x93435e87430e92 0x26d41a64ab38622)))) (q (q (q (w 0x28ac34b8695156b 0x28ae359839d0422 0x89419883e506b1 0x2ae60fb82bc956f) (w 0x2aee19f816f0799 0x2ad2489c33d1225 0xd3255ac015002e 0xa2255ec6b5042e)) (q (w 0x230c465834d0036 0x32c55a81370e8a 0x2ae61778ab8957f 0x255421080151205) (w 0xebc55b49038196 0x1b0c29788fa956f 0x2b0e11685d69583 0xe6c20d89531505))) (q (q (w 0x19ec3c187aa9507 0xe6c3c84ac5883a 0x70c0ac479183b2 0x2b26479834a958f) (w 0x3f248cc61f1231 0x3f60ab815503be 0x2b2e20181cb0835 0x2b3656588df102d)) (q (w 0x1082567c6af09e1 0xccc48a4a7994f2 0x236e1ae88db066a 0x3248ac8d90501) (w 0x1b7a568c221046a 0xc4442d4ad38766 0x1bf41ad485b873e 0x2b5e19783a515ab)))))) (q (q (q (q (q (w 0xebc48c86a315a9 0x167c446867a95ab 0x2b6610d800c911b 0x2b6e1418a670269) (w 0x108256ec60d007e 0x1c8246cca0b11b2 0x1f1440c4adf909a 0x284446f841e95c3)) (q (w 0x2b960e8813095c7 0x4c2573c8bf0ef9 0x2232470c50311c2 0x15a4258852703a6) (w 0x2ba64788784911b 0x136a515c0cf1455 0xc1455449819302 0x2bae46188509553))) (q (q (w 0x2bb61b9893d0265 0x2472577c9430bc1 0x232c26f491d83b2 0x23ae19088ea95e3) (w 0xd2a33ac6450ce9 0x34c2108af392a6 0x183c33c4af583a6 0x1e244284af78962)) (q (w 0x113257cc321019e 0x159c44d4afb805a 0x1a2c393489b8ac2 0x8444ee47278d32) (w 0x93e25a824e93bb 0x13c24fdc44113f5 0x8c0aa4afd8ae2 0x1ac257fc0ed09e6)))) (q (q (q (w 0x1a542f04b018b66 0x2c1607481589607 0x19ea583c4c509dd 0x8a41344b098b7e) (w 0x2c3647187bc9617 0x136a587c46b0bc2 0x195458549299252 0x2c461fa835a9617)) (q (w 0x248e11689230ba9 0x2bee1348afb0ba5 0x2c4e2d6848b0c9a 0x223a58ac2251339) (w 0x144c0a386af0382 0xd14141488f8a1e 0x2c5e53b8447026e 0x48c2b880a909e1))) (q (q (w 0x144c56081bf0b1a 0x1ebc58b84209633 0x48a58dc8050ffa 0x144c28681bf0152) (w 0x24fe49f881c963b 0x214a58fc4b10b39 0x1a942ea4b218b62 0x113432984a10e02)) (q (w 0x2c8e118800c8d4b 0x14024e6c3b11399 0x115c23741498292 0x28c0874b258c06) (w 0x14cc30f86de964f 0x2bc657887fa9653 0x1032486c90d08e1 0x185c2fb4b2b85f2))))) (q (q (q (q (w 0x2cb6472841c8bef 0x187c597c5370dbd 0x181433086789663 0x139448486b09667) (w 0x2cd64da835089cb 0x2cde305821104f5 0x2ce617a81b30819 0x1f6a515c4291455)) (q (w 0x160c49c4b3b8ec2 0x5242ca4b3d8b0a 0x24d649a87c68293 0x2cfe36086110dbd) (w 0x2b2c20081db1271 0x136a5a0c4190842 0x186c36f4b439196 0x17044e4846a968b))) (q (q (w 0x2ca63618b289393 0x4d25a3c0e909ed 0xe5c271877313f2 0x2d2622b870293f3) (w 0x16325a5c6bd0212 0x1b0c58c4b4d8a9a 0xf0258cc4c50a5e 0xe5c3934b4f9556)) (q (w 0xdcc34b85e48e4f 0x1fac3f387990ec2 0x2ac42f24b518d7a 0x141434c869506e6) (w 0x424292845716a2 0x1b0443d4ab18d7a 0x9d613a813290f7 0x1c325a9c2430a0d)))) (q (q (q (w 0x166a125c24b048e 0x23e4428493d927a 0x147c0848321019e 0x131429784f091f3) (w 0x2d5e29786de96ab 0x284412686970bc5 0x22c043859c96b3 0x2d7610885ca96b7)) (q (w 0xd2a5afc2070e15 0x5dc3838b618186 0x1c425b1c207042e 0x167c2cc808d035a) (w 0x6c40aa4b6585ba 0xe9c4cf4b6782b2 0x6bc3d98432933f 0x167a24bc49716d3))) (q (q (w 0x249a0bfc17f0302 0x60608d86cb0a62 0x2a3a5b5c6a709e9 0xfe440e4a8f8b4a) (w 0x2a1c25e84e096db 0x2fc1a64a878b7e 0xdca5b7c211064e 0x9d6080832d04ea)) (q (w 0x277a5b8c4411235 0x2ac2ae49df8d6e 0x88c4b6455d899e 0xbc417a81fc92db) (w 0xfc296813696e7 0xdfe4bf837e96eb 0x25fe18883990831 0x1032530ca610e01))))))) (q (q (q (w 0xbac054835b07d2 0x9841c08385037a 0x11d422e4b77865e 0x2ddc14c87f508eb) (w 0xe1430b86df023e 0x267a5bbc261065e 0x1b7c49b81450e7e 0x98419783850c2e)) (q (w 0x267c28587f4933f 0x984197838516ee 0x2023fac6170dbe 0x340de82f90092) (w 0x1ab42da83850702 0x98430b85f70bea 0x22a45328892933f 0x1e9c46588b11146))) (w 0x532c1d3083a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(18,66497856797758229383905413),(47,10805829769),(57,8117522257819062239384),(60,222654191878160),(79,62870636635070971071570060),(83,1022564164152757960321387364371),(87,4990042270533722225070797510451350),(88,2056277),(126,35893456212645044486814573693890527364),(129,26295833830209098598187012),(137,7859155235952030548115),(144,74356981659611562715431095),(150,19275023022122803769221660138811850760),(156,2056341),(158,16845971609),(163,9076770979995400257686),(164,292182262422707962825824403526),(165,2810185),(174,703177749821822150881258446868),(177,255044061096568095640633548868),(186,66195699233428503174332548),(187,218256615301124),(191,12986904188643291930645),(192,968391031162069145),(198,75564874330933331311698069),(200,3252489),(201,3252549),(215,213857293451268),(218,66497856833785376866992273),(219,13134568224771998818340),(221,1826971),(226,102762974726247580644352020),(227,11806195463340117188633),(228,84628054252212832893607944),(230,693273020434064475570141560849),(240,10805805208),(243,1040449724912812182),(247,124825206662251983023669283),(265,1032473428561955796012945801221),(285,1026919682631073957),(289,3383639),(293,16624242828372074685399044),(295,477431043960717342),(298,10846928735012479344649),(300,84627500849882924891447316),(306,102266125385789),(308,129757876101284),(311,1112421546573766688),(314,421996660355358394354938284537504153632787),(318,107900466539568310081847304),(324,102761941677051505598177305),(327,93696104703966975753502742),(328,12618104421207048380486),(335,1477220814649892889),(337,2695449),(338,9076870068534930358374),(351,4746549368930806831902675183091852),(354,49852094148566569341403767552728121356),(367,89464606297072073175277604),(370,124825649438156246720266278),(371,127557845835957),(374,8818588603513530818696),(377,9224448527470463246514),(379,1076460377775333538),(387,742796666782169733297973993489),(417,402930215322636887598932415459718156591125),(427,35062649252997782615466025),(443,2023478),(447,855785096552431766),(451,68311208692245968312369315),(478,2695465),(480,215507366297616),(481,124824800887933254664339481),(482,10330559518033678876692),(484,855787295844155546),(487,220455168622608),(514,1265562078732222496),(535,973128469556367653060500693028),(546,1053968221517553861),(547,3449113),(564,846777897163399315),(569,12544308434414017421337),(570,119311374540937),(579,222658218901580),(584,1585317651268501529),(587,32946327961800136819097604),(594,886400735277397600363541504038),(597,886400735240481588169731809318),(608,9076770979996205047831),(618,107598235323379625314517013),(622,12544200349672429617172),(625,3547417),(626,619044376919502156690873573508),(629,1031448572636504228),(637,2056421),(647,999917878962077846),(650,8707908163811694452905),(651,217895582867772674451313967112),(674,1585317101982449691),(677,846777897163530403),(680,8154447273364238590130),(684,1441185969377255433),(686,9224371956933029175443),(690,97020134343202075430125576),(694,1657384043480219693),(707,3813588059839979251777158209390528901083693060),(717,93694961032856553415655449),(724,3800475185030400983044),(743,8597214179775401468052),(761,1071984270166769830),(763,9076870067983295520934),(777,8523427204579471048872),(782,4990002656452465079386253718388882),(786,1657384043480162352),(789,124826092376219787239112746),(826,13577299091390623776813),(835,107598235332395620796571689),(841,304564685462062108636824903716),(845,129359564235807841105625138),(850,574473397053909700566282698884),(852,7969714099905612644361),(880,125347882672165),(881,1010261835289959055871076425748),(882,732891939054749633958316810245),(883,1769982280635990074),(897,103367511405016791560798230),(898,13134536690777708666916),(899,216056316706820),(900,14362787959),(901,218255339962372),(902,1697253593662491852804),(903,220459195646028),(904,217706389553168),(905,224852409729028),(906,224853215133712),(907,2531625),(908,2810153),(909,56498437090246746967971531993240739860),(910,84930876002923001273434120),(911,56498437090246746967971529794016018452),(912,104465887043734),(915,767547911855336759653988171780),(917,3219725),(918,213858098855952),(919,881448370804924730888380129353),(920,1441185969578901533),(921,8523395679932774949014),(922,128452869835063674763231274),(923,7859159751647963676829),(924,126035018231867610875183154),(925,3219733),(927,99517145063570),(931,93091568025196664184840212),(933,89464237146016167670128648),(934,9076626847213795205143),(935,3186971),(936,3219739),(938,3416349),(940,2466077),(941,3514653),(942,3547421),(943,3481929),(944,3481959),(945,93091568007183366327926804),(947,3350823),(950,74355948493304303560368272),(951,762606126775057608292516044820),(953,3547433),(954,3186987),(955,3219755),(958,16624427273292065200537604),(959,3481901),(960,3547437),(961,3481969),(963,102763233088753752615854100),(964,765082006337250139717530492948),(967,3547445),(968,3136216737648679788552),(972,3547447),(973,3383611),(974,7261357680959358016732692570628114),(976,2324550991755692195856),(977,16040960191),(983,3547457),(984,3219781),(986,216061149134924),(987,11806186453940832542745),(992,3449161),(993,3514697),(994,3514711),(996,26296350451649647502163993),(997,12617996332616766644249),(998,217710416576588),(999,11806195462790361489449),(1000,3800295021801772490784),(1001,732891937394538163725098360867),(1003,846776247090708628),(1004,3449173),(1006,15436529783),(1008,19275915448145364442792380209073258516),(1010,93695551328666912121331753),(1012,9224214310602019152016),(1018,9076838516946374140073),(1024,484618585038254266976980523600410250084373),(1025,70125667436420721076666500),(1028,3136275286092499099673),(1029,905332389907341465),(1030,19275590939496133135402816916963885064),(1033,15638241382),(1035,93696104730989123407880230),(1038,93696104730989123407880214),(1039,9224218816400468500634),(1042,65893984296366659362726035),(1047,57430913249735399829643408),(1048,9224480051571094864050),(1051,137453718962285),(1052,8191345281055680061594),(1053,2548021),(1054,8670825501939333521581),(1055,2393611554060575383796968862171156),(1056,539803519355835673499787436195),(1057,192967377928208),(1058,1130524467246309524),(1059,69823436044572959950012552),(1060,124825391183743613369991209),(1062,1035932928931324066),(1063,1657454961980211248),(1064,93090424327065744601137177),(1065,70126147164364328548991108),(1068,93095109800060466827247641),(1069,1333105624627839001),(1072,382846104527773721),(1075,84628054252205135909519377),(1076,7221379648655332684584615657373716),(1078,108203214755541699464314918),(1080,886400735277397602011667947561),(1081,1108012516423311544),(1085,127008023060664),(1086,1108013066112016568),(1087,8620633217875203497226171107057712),(1088,125908511432888),(1089,224307486367829),(1091,56494542842842836025028943149267042308),(1094,3984965141016653201437),(1095,74356907868122320656064662),(1096,12550824068),(1099,881448370657337264749968695332),(1100,287233524912089307183682232356),(1101,3911128625124571627541),(1110,124825944703176459210506262),(1114,1441185969646010413),(1115,8449599696438547857609),(1116,12986917703841965408285),(1117,1585315452513681437),(1118,103374594954741094082338847),(1119,13208337187768711438383),(1120,15705284765),(1121,3416373),(1122,1031425481885761709),(1123,3449141),(1124,3911115109376611991556),(1125,3416405),(1126,103366375415972),(1127,15705284821),(1128,93091568025198314727579668),(1129,3481957),(1130,2924853),(1131,1042376646644639802874564780068),(1132,2089338271200011277762160132128800),(1133,69218973125745250625945748),(1134,3383607),(1135,2629943),(1136,19608019702233996458672799008914849812),(1137,3383655),(1138,2924865),(1139,382846104661991449),(1140,3514709),(1141,762606126775075623240915656745),(1142,762606125262424593148619890729),(1143,21762362033678585266511876),(1144,124826092412252981700476978),(1145,2793781),(1146,19275591001400993670928665712114434056),(1147,2531609),(1148,215427258723184499366815801352),(1149,9076798002144061595846),(1150,9224480046622621474994),(1151,11806753909693911326752),(1152,131407143526591),(1153,217895582867795201246013628421),(1154,1126029663510429853),(1155,8670825501939333480618),(1156,12282388612),(1157,125906229436562),(1158,103064763441275221303656456),(1159,100065961246871),(1160,99517815996548),(1161,9224227824150619988131),(1162,97020134199069293020495880),(1163,1108009767241474226),(1164,1108004269079306409),(1165,65289853454974268908798100),(1166,1441185968840581145),(1167,1585318751787196445),(1168,74355727132375418508853392),(1169,70126147164348934111248553),(1170,959370087072440467),(1171,9076770979996407218326),(1172,106691983639995675218427972),(1173,1108013065977659545),(1174,1108013065977634969),(1175,3514721),(1176,2892097),(1177,972894631594459205),(1178,1481717266512216096),(1179,609131183648982553635815882898),(1180,3911115109377417396240),(1181,111225160369696797471670302),(1182,84930248840650491899035673),(1183,19607897943394122334570776875350802452),(1184,99135754527523827993419784),(1185,3023207),(1186,2548009),(1187,8449514108801221181593),(1188,3449189),(1189,56826413432934086005203094),(1190,69219378967641615043338372),(1191,15385107021765288370201),(1192,64382716314343088936083592),(1193,2629941),(1194,18135953568272864036257812),(1195,1108011416911683768),(1196,797232803167412382),(1197,1535778056374452256),(1198,846777897163366547),(1199,3416365),(1200,2629933),(1201,3481897),(1202,102762974703728481855021076),(1203,59156893081821415007425470384019111956),(1204,574473094970082794893887996036),(1205,990912329042010260),(1206,1031427681110368419),(1207,6936804533563976655011),(1208,3416421),(1209,3023205),(1210,881448370804924729788666847273),(1211,11363716799401210322964),(1212,844310169626363321541693120553),(1213,12819243169),(1214,55617081717386495296413829),(1215,1441185969645985833),(1216,107900909459610304393134148),(1217,1112518865702125732),(1218,93393799678285097522987044),(1219,19275915559573569058066091576647778324),(1220,8523427202930136350852),(1221,9076626847213192241302),(1222,8560320698775009566884),(1223,1112518865903722660),(1224,2023623),(1225,75564874330933331110420634),(1226,8523368657784919367830),(1227,127557845844151),(1228,127557845967032),(1229,70126147119322284826951816),(1230,828761849185280164),(1231,609136322100229256222283546761),(1232,9224218816401341014189),(1233,101167217877155),(1234,1044961022799356068),(1235,1044961022799421613),(1236,6936791021115491508372),(1237,99517413482644),(1238,1062977070912282820),(1239,1391645273964806176),(1240,70126146975189502417723528),(1241,75564800543957035869487248),(1242,93393799606218706318295060),(1243,824251651749822608),(1244,7822230225905888985237),(1245,56826302738956096757801109),(1246,972894631594533012),(1247,153384153923588),(1248,1022438076189417620),(1249,125350030417989),(1250,972895731307487380),(1251,972895731307487385),(1252,19275996696640531701773554442528407620),(1253,75564800543957036674867354),(1254,1108013065172328601),(1255,1535832480320716832),(1256,8449437547608159887508),(1257,1607844447579144240),(1258,7932955736791659724950),(1259,8707894648065010139300),(1260,8707908163813708046537),(1261,75564800543959785789448349),(1262,107598678076772488548098089),(1263,1866199586675567109017255218135060),(1264,16624685590765539835486228),(1265,114909770907799),(1266,8781695141208057897161),(1267,107900909315477521983488036),(1268,783714856385847440),(1269,99135754527523827993837585),(1270,103367511432038939215175702),(1271,202317388120081),(1272,1058448728380440716),(1273,1441184869865881625),(1274,11363716799401210322980),(1275,213862125879372),(1276,71946574860353840919886549875855400968),(1277,7969952822025367265413),(1278,9076874573783825531058),(1279,8560320698775009304709),(1280,97020576938945859411132452),(1281,120410819035284),(1282,8449437541010284544133),(1283,93090424327065744601022489),(1284,732891635790277066021579030536),(1285,732891636823294734149783724068),(1286,2048741263435771121737145893683208),(1287,117651435364375),(1288,93695551328666912121307177),(1289,148569731631291307133430398996),(1290,74356870835014338048475289),(1291,12101460469257546833928),(1292,574473397570418527482049511557),(1293,93091568020694714965925929),(1294,35061025736855663205941268),(1295,4103783607873481595910314753137267364975902768),(1296,2629913),(1297,2743242137651021540630094605896157284339490836),(1298,8702206000435757133753784281104404),(1299,3514649),(1300,7564011843719496237213),(1301,257522056795314169642618265625),(1302,129207985995964),(1303,1441256887877500960),(1304,11879645343),(1305,74355948497810652570919075),(1306,266417866963184605195681591440115868750430290787508260),(1307,12685058076),(1308,12544308437712955416596),(1309,9076852054136756912326),(1310,1445706063827042336),(1311,93093376058319117262143508),(1312,74356907868128918665355417),(1313,13134604256868827963428),(1314,12544240884268099248148),(1315,6936804533563640938629),(1316,9076843046387410321519),(1317,31060522895136717140375208684317771179810883837972),(1318,93091568137789954746392601),(1319,18135953568269015745560596),(1320,841834289289466078668469641236),(1321,84628312650745602659000340),(1322,1126025815689494701),(1323,74356870862036485904154777),(1324,2924841),(1325,1126020865739563108),(1326,1126020865738965036),(1327,138004280434886),(1328,8707903655265674248380),(1329,12544240880419002884116),(1330,564564738362081292205894795293),(1331,2433305),(1332,11806186455591106764841),(1333,11806186455591106633753),(1334,274849892356353988269101416452),(1335,11806195462790361358361),(1336,74356870835014338048475283),(1337,1585317652275470368),(1338,8449455562006669402260),(1339,3449129),(1340,257509664124904848196626546696),(1341,815240603533222034),(1342,99516675235989),(1343,1950092727538810912),(1344,89464347826477860678582277),(1345,25691961333324426739187737),(1346,1783452393560940574),(1347,462803295029447928875818439001610901422084),(1348,99517816127620),(1349,93695551328668561455898665),(1350,33551713289879779272802320),(1351,3726688208735562776580),(1352,108203214755541698256355366),(1353,911234489537712794963374637102),(1354,107598678072269438676475945),(1355,102762974708232081482350611),(1356,100617461989524),(1357,8523368657784315240595),(1358,70126220951332925597876386),(1359,3300845157807538460593964552411111255259291656),(1360,3300891446510956675530889286982643468933996552),(1361,215508507353104),(1362,1022435876964696212),(1363,70126147119328882098208916),(1364,267426182052018772935702847529),(1365,216057726263300),(1366,9076622342513851834518),(1367,1026932878649893013),(1368,257522661221276436268543426585),(1369,46691242977589218651122265327726174212),(1370,19275591001400993228193310887964123141),(1371,102816485318825),(1372,128654404575399),(1373,9224227824150619857043),(1374,93091014604860055328292869),(1375,19275591001400993228193310888769560581),(1376,122060220833990),(1377,8560320698773868552361),(1378,32644834412684378380828704),(1379,7969822186296535220257),(1380,103065206037019005284663316),(1381,1441184869865938975),(1382,292172589835415292292807049247),(1383,990910679572963476),(1384,125905692565650),(1385,1108013066178863257),(1386,8154433768612200521876),(1387,121508317274260),(1388,815244452360765572),(1389,17281748935912820717339926705188552712),(1390,16783288479585856710620094892066676758),(1391,69519986951416057980797078),(1392,2941271),(1393,255034388509275425107414949920),(1394,84628054252198538839769108),(1395,59485062437019033890833335746499313668),(1396,93394021102272623158116402),(1397,126033652911564389611880473),(1398,19607897928538539447156311339269521416),(1399,111527760786504077349240902),(1400,106691983639995675218427924),(1401,97020576938945859411132436),(1402,287227781001736554211252240413),(1403,1657385140911210537),(1404,287228386387001581259429683225),(1405,584377824763664348872042971336),(1406,986407079945846932),(1407,65289853518022462789566597),(1408,9224480051571229081778),(1409,108203214782563847118676038),(1410,65289853400915678606860424),(1411,990910679707459780),(1412,111225012782220763120140325),(1413,127008962355369),(1414,2941257),(1415,19608344260406572436250161416688418884),(1416,828761849185149076),(1417,8671014676766001889480),(1418,828761849185280169),(1419,573052787643808667111727447779723027095560),(1420,968391031162060952),(1421,58654294902502566496877177377158012936),(1422,609131789255712101706524459157),(1423,1585318751787098144),(1424,70126147101307334280110212),(1425,815246651384152210),(1426,99135717634043377827258376),(1427,10256632915856673923093),(1428,118210990375081),(1429,131404458836126),(1430,1607819155858653216),(1431,1108013065977798840),(1432,1108002619811889321),(1433,13577267552995535872041),(1434,19275591001400993670946697155134652436),(1435,89464237146016167670128678),(1436,105015844069537),(1437,2941269),(1438,3911137633424881598480),(1439,127008962707640),(1440,792313664997619403437076045872),(1441,126034796753829742013726788),(1442,1108011416911544489),(1443,8117540287062857719961),(1444,846786653983304383377491697686),(1445,846782119958074001606855548953),(1446,14967087262),(1447,2029371556979827408900),(1448,849258302821425410887442022422),(1449,124825944730198607066087446),(1450,120960709206164),(1451,1108013066112114872),(1452,59489240650539215899052608955766726697),(1453,1585318751786639369),(1454,881448370804924729786653646889),(1455,14647169687227289714692),(1456,762606125262424593148619759635),(1457,65970911040406812074403659876948811805),(1458,119696643064055728278216736),(1459,7969822189595405746312),(1460,25390246441303525124358148),(1461,1130524467044843668),(1462,93698798207825464135163926),(1463,762606126775057607192198979603),(1464,534854479687616651637969551493),(1465,8338788606713825362083),(1466,84627500849882925092773908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1792481,get4 s1792481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1792481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c431879110b9 0x18d416b83d514ca 0xa5417d86670636 0x28640108049003a) (w 0x17c400687a305f2 0x1ab418f833907f2 0x267c285838506fe 0x14bc3fa82610062)) (q (w 0x21ec30b86df0a6a 0x142c35683848f47 0x98430b85f70be2 0x21762d986669097) (w 0x218e113807b0635 0xce419b800d1656 0x142c1c2837f133f 0xbb4130885d0bea))) (q (q (w 0x9843d182970532 0x142e30b86df1096 0x142c3d1c33b14e1 0x27f4333450b84c2) (w 0xbe41c280b510ba 0x106a05ac33b0702 0x98405a49fd8736 0x90417589589433)) (q (w 0x11d42d682970532 0x6f450c85f70be2 0x2c19d83850702 0x185c36f8261000e) (w 0x24da120c50b0fea 0x17c422e86ad0a7a 0x17de13086170bee 0xa5c14c899f126d)))) (q (q (q (w 0x17d422e84750a7a 0x17dc13082f910ba 0x4923fac6170dbe 0xa5c14c82ed10c6) (w 0x3422e84750a7a 0xdfc35683390bea 0x9042fb87f50702 0x98430b86df0a16)) (q (w 0xa5404a82968483 0x11d61eb8a8285db 0x142e295860d1455 0x17de1cc838d10dd) (w 0x55a3fac00904d9 0x55a42ec153003e 0x99c1c2486380ba 0xa9c388486f8672))) (q (q (w 0xe7c5ba499f8f9a 0x19bc3154a1983b2 0x15c14d4a2b849e 0xfa41ac4a658c3e) (w 0x168c2fe85e294e3 0x2a0e1f883608bc7 0x225444483f31199 0xe6c1ca830d1126)) (q (w 0x2dd61cd88929657 0x215a5bbc6a31339 0x2bc42cc4b2b9656 0x168c2fe85c295e3) (w 0x2dee1ca889496f3 0x2df627880e30019 0x2dfe1bb83911125 0x2e0644983911129))))) (q (q (q (q (w 0x22225c1cb7510ad 0x2cac1128b85861a 0x196c2f94b2b9706 0x2e262518452970f) (w 0x248a045c08b11dd 0x1f5a491c6a30d3e 0xfa41e647d78456 0x267a5c5c6ed0662)) (q (w 0x1acc21a83bf0326 0x18c032867f0d0a 0x11cc26e88bb1172 0x232c497815d0312) (w 0x1e9c3d6879b0eaa 0x12ec28f841d0f4a 0xefe2b480c903b2 0x18fc39a8749025d))) (q (q (w 0x24e447785a90cba 0xeec031806700ca 0x6240af81610772 0x5c0454065830a) (w 0x1fec09784dd0b3e 0x1d5c3aa84470fb2 0xff41c180ff00ca 0x22cc1df83f907fe)) (q (w 0x90444480c90ad2 0xfd41f9889d10d6 0x147c13983d507d2 0x273a032c32f03b2) (w 0x21ac390847307c6 0x222406f80a90d66 0x8b4112800d1162 0x23341ad821b0456)))) (q (q (q (w 0xddc5bd832f00ca 0x2cac231838b03b2 0x2592032c4bb072a 0xf9c1ad40678846) (w 0x2ca403288ae8117 0x2cc445440658716 0xe2c1ca806506ee 0x37e07887d680cb)) (q (w 0x1cfa097c33312dd 0x1ff445d415f924a 0x74c2b48af082c3 0x19603288568773) (w 0xf4a1ddc49f096d 0x1945c143bf8c6a 0x1cd619c8a3280cb 0xc6402482270535))) (q (q (w 0x187619c861c8093 0x14123cdc0311649 0x1a3c34885e515c2 0x7fc1ae468f8d76) (w 0xc6a3ebc5c70176 0x113a4b7c29505da 0x267e27984f10942 0x132439f86af06b9)) (q (w 0x1cbe359872e9467 0x2b12570caef0ce5 0x1ac2562c1d90962 0x1f1434d4aef89a2) (w 0x4ac381469b8a0a 0x206446587c512ca 0x6f41c0412b902a 0x4ac2f247c5870a)))))) (q (q (q (q (q (w 0x10a435985ff0b46 0x10b4464412b88ae 0x168c2524965884e 0x5bc0ce44a58bfe) (w 0x76c2cf4af187d6 0x212c36f4b2b8966 0x2c30e484b8d8a 0x21b62ff886c8c3b)) (q (w 0x298a5abc6c316ad 0x7442b4895b0192 0x2d5455784ee9707 0x2e36244854d155f) (w 0x185c22f8ac10242 0x2d5c262852f0c36 0x19145bc4b8f8d8a 0x136a5c8c6b5042a))) (q (q (w 0x10241c0490d921a 0xa5a5c9c33704be 0x139202dc2ed00b6 0x18cc31685d30892) (w 0x14fc22e85ef1476 0x18b457d44e58b5a 0x16b42f78a3b0916 0x1ab405a89368917)) (q (w 0x2a1a05ac5f50be6 0x16bc4674633840e 0x275e22485d913ae 0x14124bec22712f9) (w 0x2a1e12188e31606 0xd1e1a3868506a1 0xd460e085550b19 0x15562d185ff0b85)))) (q (q (q (w 0x323dbc39f0f6d 0xebc234812f01be 0x28ec0de83be81bf 0x1334091890f13ca) (w 0x143c35586af0d4e 0x1ea420f43bf8a1a 0xf1414c844705f6 0x3fc1fc805503b2)) (q (w 0x1f141c283810102 0x26e40cf49e59726 0x27404d819b0536 0x11fc24f84b70122) (w 0x20408e894a8123 0x2440278055001a 0x1bb42af83ef0e02 0xa2426f886b0846))) (q (q (w 0x134c30f834108e6 0x12ec28f80cf0d6e 0x2e4c09484f90c3a 0x17f42e340558752) (w 0x5c45886970123 0x23bc11481ff157e 0xbec18188890536 0x9cc4fe841f07be)) (q (w 0xc40ec85290d6e 0xfe420580810106 0x4dc07f81070706 0x1ebc27188d30262) (w 0x118402a87df0fb6 0x14a423184f90976 0x279413088b31726 0x33c19b83a90d8a))))) (q (q (q (q (w 0x76430f812900ca 0x15443e88ae80ab 0x15636283a90c3e 0x23bc19d800f0019) (w 0xb7404487350706 0x11d450e8a6b07f2 0x1ea41eb80cf04e6 0x3fc35b8a4d118e)) (q (w 0x20343c68a270262 0xc8c0ec83d7149a 0xea43628055113a 0x1adc094806508c6) (w 0x22ba02ac529019e 0x4a40328af91652 0x47602a88950d6e 0x1c0418b82cb105d))) (q (q (w 0x9142af829505da 0x23744658373038a 0xfe43a1874503fe 0x1e2449f83c5069a) (w 0x2ca445786bf0212 0x21ac44e88890162 0xf541f083d707be 0x19430f81d9023a)) (q (w 0x14a406786b70252 0x15602a88950642 0x16a08ec6711455 0x180c02dcab1048a) (w 0x22cc1bb898d1146 0x27fc36188af0d82 0xa56094861b0d3e 0x230c28286830695)))) (q (q (q (w 0x4c43a187450486 0x2ac2165c4570a4a 0x542e342ed8c0e 0x1c440c88041085a) (w 0x21c0ab81270342 0x6860e181290062 0x1ad421682170b8d 0x1440938156885b)) (q (w 0x934176447f80f6 0x87c1f1888885db 0x1b441ea86a306b2 0x343688924893f) (w 0xf541f08893093e 0x1ea410688d6893f 0xe2c1d7842110f2 0x7fc1c988d88c3b))) (q (q (w 0x1874097835910f2 0xddc35181d3061a 0x222445886c11166 0xd64006821f0446) (w 0x127c35186d1124a 0x2884098461d90d6 0x228c17688568d07 0x20be29b853b101b)) (q (w 0x1a842788ad5133d 0x215c077835d045a 0x21e4367830d0f92 0x222444e81d304de) (w 0xddc35183f307d2 0x21ac24f86c3115e 0x2a4230ec6d10c3a 0x2d443ca85050ec2))))))) (q (q (q (q (q (q (w 0x1ad41ab47c986e6 0x1a041a4487d871e 0x1dac47188c30bca 0xc2422b827b0ed2) (w 0x21f445886191146 0xe3c12683210412 0x15dc278487d8bf6 0x340ba848f01ba)) (q (w 0xfb41e582b3056e 0x235e34e86a10d46 0x267c368805312a1 0x18c415c85d50102) (w 0x13cc27884a1091e 0x5d411c80dd0226 0x235c350869f001a 0x224c43c838f105e))) (q (q (w 0x1b0445986c3115e 0x1a7435183cb06ee 0x12842b8848e8227 0x128635084f309e2) (w 0xaec25080bb12a9 0x1a7435183cb0226 0xc1410481d301fe 0x227446b888910fa)) (q (w 0xdcc084885707f6 0x93440b83f90642 0x224c43c838f105e 0x22bc435849f0c3a) (w 0xddc36088b30d86 0xe3c4aa41138d72 0xb143ac818691b3 0x1de41e9806302b6)))) (q (q (q (w 0x1c1c38582bb0782 0x18e34e86a303d2 0x1ad447587171415 0x18c11c85d51162) (w 0x13c4250855f0dfe 0x44c46c80bb01a2 0x2224104830510fa 0x10041fd889d11ae)) (q (w 0x42c084885703a6 0x205c1b983f9021a 0x127c35c86a10d3e 0x20bc126832110d6) (w 0x18744498879071e 0x1b0445986c3115e 0x12ac451406386ee 0x1a0435a88b1087e))) (q (q (w 0x1484258846a8227 0x10fc2fd88a308ae 0x7fc45886510baa 0x23b41a488eb1112) (w 0x13cc25084230226 0x127c35c86a10d3e 0x20bc126832110d6 0x18744498879071e)) (q (w 0x1b0445986c3115e 0x1d7c3c988c306ee 0x8e603187950ec2 0x22c444486551305) (w 0x7fc10882090226 0x8e405d83470696 0x1e4c3ca88c30ec2 0x21e4126838f00c6))))) (q (q (q (q (w 0x22bc36088b30d72 0xc84435849f0d86 0x18e1bb861d1126 0x11ac0e9830d1269) (w 0x222422b85210c06 0x195421188a30962 0x186c2ea85d7131a 0x22cc34f86b51162)) (q (w 0x44e36188af0d82 0x8e6258860308d5 0x108c45184570a42 0x1a7c30d85d7131a) (w 0x1b0c45786c11166 0x23fa1e9c78d0f86 0x18ec38083ed03a6 0xddc34e85fd0b82))) (q (q (w 0x13b436088b30b46 0x1ea43c588d30846 0xd2c1e988b1118e 0x187444983210226) (w 0x127c03180bb06ee 0x148c57244a190d6 0x21459e44ab8212 0x109c32e81890b2e)) (q (w 0x2c9423585e10342 0x12c422b8521117e 0x157c40588a30bfa 0x14ec06e83b309de) (w 0x222425084ab10ae 0xf4c45885a3042a 0x1d6c3e1892f11a6 0x1e343c588e3144e)))) (q (q (q (w 0x1a84089834b0f0a 0x1b0445986c50d72 0x127c4c886c3115e 0x1874449832110d6) (w 0x2ec031827306ee 0x224c1bb838d03fe 0x235c44e40858c3a 0xc341fc83fb1112)) (q (w 0x1ea40e989e10836 0x12ac42b853b118e 0x2141a3878d144e 0x2ec30e8893093e) (w 0xddc36188af10d6 0xddc30e8893071a 0x224c1c68346810b 0x2e04255411386ee))) (q (q (w 0x74c2908a728343 0x2421e9c43f1146 0xf4c45885a30d6a 0x13cc27884230abe) (w 0x234c0d088570a76 0x1e343c58a27125e 0xddc36286a10226 0x1b0c45786c11166)) (q (w 0x26c24140919126 0x187c02b81591006 0x1ff41e941138766 0x115c29082390f82) (w 0x157c08988a3133e 0x14ec27984f10846 0x22bc36088b30d42 0x18c43589910d86)))))) (q (q (q (q (q (w 0x1ad445843d3810a 0x230c30f898d0696 0x2443a288a303fe 0x74406381a10596) (w 0xf4c42b81091702 0x22cc36286b90d3e 0x127c36188af0d82 0x1874449832110d6)) (q (w 0x18e042806306ee 0x21624189e302a9 0x20fa02fc05f03c5 0x1b4414a409187f6) (w 0x215c0068b81043a 0x1b1407a80e901c2 0x1b3c27841d180c6 0x18c14ac6a10af6))) (q (q (w 0x10fc27941d183a2 0x1a8c1d7835c87a7 0x18c35089bc893f 0x2222250c8a30a6e) (w 0x91410a81fd0566 0x23744618373069a 0xfec3a18745113a 0x148c0ec893f0262)) (q (w 0x2ec35c86a30d3e 0x38400688a300ca 0x3d444986b50642 0x215c08481d11162) (w 0x22bc03184a101d2 0x242255c3770d86 0x1a8c0c6409187ae 0x234c5c8418d8d3a)))) (q (q (q (w 0x8641a688890f16 0xc8435a84ab03fe 0x3844498065001a 0x128405d80f501d2) (w 0x1b0445983771146 0x12860e888b100c6 0xec32086490b0d 0x234c0998555085a)) (q (w 0x2e042928243144e 0x1e143c6878b0212 0x2ec074834f10ae 0x1ad42ff84570b46) (w 0xfec1bb434f9126 0xd2441d859a885b 0x267a255c8931702 0x161e350853b01d2))) (q (q (w 0x1ad41ee842d0955 0x86c10c88931112 0x22c436188af0d8a 0x1284231858710ae) (w 0xddc194806303a2 0x1b3c4cf43dd83fe 0xf7400680e1085b 0x74425084630d42)) (q (w 0x2e0402d43dd80c6 0x267c24f86d30dae 0x22bc1bb86c50d42 0x22cc45885ff0d86) (w 0x118c2c388570d82 0x16e03181d10942 0x224c5c086b50121 0xf7402d80bb01ea))))) (q (q (q (q (w 0x22c436286b9113a 0x118c2c388570212 0x22bc03181d10942 0xd3a048c3770d86) (w 0xacc444821507be 0x7a4122825303fa 0x2e0400683211562 0x16c07a80e11126)) (q (w 0x1b1435c86a30d3e 0x17fc36188af06ee 0x215c36088b31162 0x74425084630b0e) (w 0x2db202dc09100c6 0x7cc3c2818d11ba 0x3419086b5069a 0x3d407088931702))) (q (q (w 0x22c436286b90176 0x118c2c388570212 0x22bc03181d10942 0x7fc04883770d86) (w 0x1284231842d00b6 0x26f202dc6a103a2 0xddc3508397105e 0x1b0c45786c11166)) (q (w 0x18c07a805b10f2 0x6361d88b108123 0x8ec07a809110ae 0x74602d80630d46) (w 0x8ee03180e90529 0x11ec240809700b1 0x20bc4518619087e 0x8ec42b839705da)))) (q (q (q (w 0x1b04459837703a2 0x21e44c886c3115e 0x38414a405980b6 0x1640318221001a) (w 0xa5607489bc83a3 0x32c24b434f8a76 0x1dbc5b785c70b86 0xdcc3c988c312e2)) (q (w 0x8fc19086b503d2 0xe5c45881ff1126 0xadc1e841e990f2 0x87c2bd8b7c847f) (w 0xe5c176882f03d2 0x180411d88570212 0x1640e888b10b46 0x1b0c45786b90d42))) (q (q (w 0x21e4126806309a6 0x1b04459837700b6 0x171c05d893280b3 0x1e4c46189710ede) (w 0xc8435a821106e6 0xe5c41780911126 0x22bc35c86a10212 0x168c1bb824d0d86)) (q (w 0x22cc02d88790c02 0xd3c42b40918d82 0x24603186a10122 0x20320e8c2ed1145) (w 0xe2c36a83b1131a 0x1a8c34f80f506ba 0x22bc36088b306ee 0x16c43c80630d86)))))))) (q (q (q (q (q (q (q (w 0x7a604888b100b2 0x8ee34f86191319 0x228c176829510ad 0x224c1c7882f0476) (w 0x16404888b103d2 0x1a84031805b10f2 0x22bc36088b306ee 0xe3c17640598d86)) (q (w 0x3dc076889310ae 0x186c369887909e6 0x1a7c11d85d71146 0x1b0445983770d42) (w 0x16422486c3115e 0x13cc1c7882e80b7 0x8dc01488791126 0x1a84224805b045e))) (q (q (w 0x22bc36088b306ee 0x13ca02dc0590d86 0x16401680290d9e 0x11040e840638d42) (w 0xec443c84f310ae 0xd7424f838b0dae 0xddc35086a301ee 0x1b0c45786c11166)) (q (w 0x1dba048c06300b2 0x110446184f30176 0xbb41b988a30f26 0x16435c86a10212) (w 0x16c45886b50642 0x224c1c7882f049a 0x22cc36188af0122 0x21b20e8c3770d82)))) (q (q (q (w 0x228c403845711c6 0x13cc21184410b8e 0x20bc0e8885701da 0x934300838f0422) (w 0x22bc1bb86b90d42 0x22cc2d180590d86 0x24444986b50d82 0x49a0e8c05b1162)) (q (w 0x12c1d98aff16ce 0x1b0c36286a101da 0x1b3414b41e9800e 0x9140e8887900c6) (w 0x16c45885ff1562 0x22cc1bb86c3115e 0x130c386423b8d82 0x228c368823a869f))) (q (q (w 0x1a8427984410046 0x74443c81e910ae 0x1d0c0d0423b80b2 0x684151846e87bb) (w 0x1c1c1e084b30076 0x141c28281ad0986 0x1494558825304a2 0x68608484570bfe)) (q (w 0x684451861f0901 0xf7446e8243103a 0x3cc015801f10d6 0x215c084823b0176) (w 0xddc36286b903d2 0x1b0c45786c11166 0x224c02c800f1322 0x21e402d88b10122))))) (q (q (q (q (w 0xa8c09a401f83a2 0x68625981d708de 0x141c28281ad069d 0x8ee46e8243103a) (w 0x4cc0e480bf0e19 0xc40d0823b0e86 0x9141298251052e 0x115c2ff8ab10212)) (q (w 0x14dc29d88a310ae 0x7c28c86d30dae 0x1b0445983770d72 0x16400786c3115e) (w 0x224c031805b1162 0x7e0e888790122 0x2dfc42b853b03d1 0x2440e88879003e))) (q (q (w 0x2d0c3df401f80b2 0x14141b2886c80b3 0x16e22b824311c6 0x1382031c38d06ed) (w 0x16c3ea88070fae 0x22c435985a30852 0x1ae435185fb0c36 0x12ec36088b306ee)) (q (w 0x7c454851d0716 0x171a048c6c3115e 0x168c2ff805b100e 0x6860ff822d1162) (w 0x1f5402d88531161 0xd7405d80eb09c2 0x1ae4351869f0342 0x12ec36088b306ee)))) (q (q (q (w 0x22a428e84630716 0x24436188af003e 0x1acc49188b080b7 0x22c20d0c01f1152) (w 0x16c21184291586 0x22a434f80910342 0x18c449838b003e 0xba404e831a80b7)) (q (w 0x17545328359059e 0x1a8c34f822d128e 0x8ac1ae40918c3e 0x7264b481a181d6) (w 0x187c02b84830122 0x18c449805b1146 0xe2c00f89910d46 0x16c1c9887880b7))) (q (q (w 0x9c202dc85706ee 0x12c502829b05d2 0x16a048c00900c7 0x914436405b8d9e) (w 0x7a634f885283a3 0x934018829710f1 0x1d7c436846d048a 0x13843ea87db11c6)) (q (w 0x22c435985ff0852 0xd7405d80eb03d2 0x12ec1bb86b90d46 0x1b0445984570762) (w 0x7c45488a30a3a 0x55211dc6c3115e 0x138407f80310176 0x1f0c474850508da)))))) (q (q (q (q (q (w 0x171c403880f0486 0x1acc2d185ff0852 0x94628e84570976 0x108407f81c302a5) (w 0x29dc12187a90a0a 0xc141ea827b0ed2 0x93430380db06b6 0x8cc43c800d1112)) (q (w 0x22c41168223046e 0x147411d81ff04a2 0x1ae435188a308ae 0x12ec36088b306ee) (w 0x1b0c457801f1152 0x215c1d886cf00b6 0x10840188ac68477 0x9c63b487a504f2))) (q (q (w 0xdd41fd83e91139 0x9c446e815301fe 0x212138c3b107aa 0x29dc1f382790062) (w 0x108413787a9113a 0xd6c1ea82710386 0x222412680db060a 0x8dc1198879001a)) (q (w 0x1ae4351822d0446 0x264436088b306ee 0x215c1d886cf00b6 0x1cc2042c1ff0476) (w 0xfec50888dd0f4a 0xfa444e8a370652 0x8ac02b896884df 0x1a8c137835a84e3)))) (q (q (q (w 0x16c36088b306ee 0x2222137c8570762 0x1acc006821f06ae 0x36c01488b11152) (w 0x214138887904de 0x264436088b306ee 0x215c367805b003e 0xfec42440858476)) (q (w 0x9fc44e87690652 0x9be300824d07d2 0x9bc106899d1111 0x9be45889690062) (w 0x9c634f86fb0ba9 0x25a402b826f10f1 0xd741ac80eb04e2 0xddc351823b010a))) (q (q (w 0x7c4c886c11166 0x1b3c42b83b100b6 0x179459d84e0810b 0x12ec22b851d0852) (w 0x21211dc5a30d66 0xd145a040858d9a 0x190c336858309c2 0x58c3d788cb0c7a)) (q (w 0x1f1c3df89c9161e 0x1adc25d82390962 0x17fc2d1851d08ae 0x1ae436782510852) (w 0x16c36088b306ee 0x215c1d980851126 0x1b0c457801f1152 0x1b1404881e884df))))) (q (q (q (q (w 0x8e2048c3b30d82 0x238c3e182910f3a 0x7a63c2878d0486 0x1adc19083df0692) (w 0x8a4444851d08ae 0x8bc10e800d0142 0x9bc458809103fe 0x1b0445986b908c6)) (q (w 0xddc02d86c3115e 0x7c45480851126 0x55a048c6cd10ae 0x12dc089809b0152) (w 0x127402b853d0766 0x15c24180071016 0x26c23f41138a7a 0x12741d98113096e))) (q (q (w 0x202c29e80570906 0x1b1436680911146 0x24642b89910d86 0x19bc2ca87151105) (w 0x9ec32e84fd0626 0x8442f185e5117e 0x205428d86050b46 0xdcc08687fb0ed6)) (q (w 0x44e190824d0f26 0x2a12137c31104f5 0x123c2a0893b0602 0x222421d863b0c9e) (w 0x83c2eb85d50e16 0x9bc0ff82030412 0x43408581131162 0x1e4c3b5882b06e6)))) (q (q (q (w 0x1b0c45786b90d3e 0xc8402d801f1152 0xddc12680851126 0x22cc04888790c0a) (w 0x2222089c6cd0d82 0x8242ea82718caa 0x214449869f03fe 0x56214dc09110f2)) (q (w 0x2ec241899b0136 0xa6c13f834d0062 0xc8402d88571322 0x22a404288930d6e) (w 0x18141bb824d003e 0x1b04459809110f2 0xa8e08988c30d9a 0xa8c458821104dd))) (q (q (w 0x934042889300b6 0x24443c860506ee 0x1652151c6c11166 0x179433584d909fa) (w 0x1dbc2e185e30b8e 0x93435b85a30422 0x26ca167c51b0c0a 0xf7c52e889d0316)) (q (w 0x54c43581df13ea 0xd341ea80bb01a6 0xb3c458829b0692 0x238c497837301fe) (w 0xa8c3b4877111ba 0x1b3408988c312e2 0x22bc35c869d0d46 0xc8402d88570d86))))))) (q (q (q (q (q (q (w 0x22a404288930d6e 0x24443c824d003e 0x44e36088b306ee 0x62e50483bd08dd) (w 0x55405d81e90699 0x1adc258818b0062 0x115c3e4810b01fe 0x1474302824d0642)) (q (w 0xa6e38b834883d3 0x9343c5896304dd 0x250c2f342a38c0a 0x1c4431d86610cee) (w 0x108c01e82770bb2 0x1ae434f8239142e 0x9de25881ff0c0a 0x1e7432e888309b5))) (q (q (w 0x238c46582910bce 0x9dc3de87bf0486 0x181412684bb0d72 0x1adc13bc51d08ae) (w 0x80c3858713021a 0xc8422b87c90216 0x83c28e8605049a 0x215c02d88a303d2)) (q (w 0x1b0c457801f1152 0x1ae41bb86c11166 0x24443c80851126 0x44c45181e90dc2) (w 0x1b0445983770d72 0x7c45486c3115e 0x214449805b10ae 0x9da089c09110f2)))) (q (q (q (w 0x83c458870b0e26 0x22a435b82110406 0x1f24085810d003e 0x215c29e88a308ae) (w 0x93404288930642 0x24443c860500b6 0x1ae436088b30a32 0x7a61bb86c3115e)) (q (w 0x22241fc82af0795 0xf5c1ef8ae3113a 0x77c0ee80810622 0x34c0a7886b0386) (w 0xd3401883d50176 0x7a4151818b0692 0x115c25887c901fe 0x44c28c853d1146))) (q (q (w 0x22bc35c869d0d46 0xc8402d88570d86 0x22a404288930d6e 0x18141bb824d003e) (w 0x1b04459809110f2 0x232c033405b8da2 0xdcc45887930bae 0x1ae434f824d0422)) (q (w 0x22bc08486c11166 0x1adc19081ff0d86 0x22a406783770722 0x23ba033c05b003e) (w 0x94c042c1ad010e 0xdcc3e58b4b0262 0x237412184e30b36 0xa2400a87d50fbe))))) (q (q (q (q (w 0x147c08484bb11ea 0x33c1c886b70642 0x4c404281328123 0x1f7c12184e30f96) (w 0xe4428f81090faa 0x1b5c14b4085819e 0x5d424741138902 0x1c0432882b30cb2)) (q (w 0x157c1db889d0796 0x1a8c1fc8085038a 0x1b0c45783770d3a 0x7c45480cf0d6e) (w 0x23c41e183d500b6 0x13c09988f90e86 0x91412981130062 0x42425d89910d72))) (q (q (w 0xc8436188af0a3e 0x33c1bb83910d6e 0x21e402d801f1152 0x1a7c2eb88b10b46) (w 0x21645186c11166 0xc424086d700a9 0x2224451808515da 0x175c45882150852)) (q (w 0x21e404884230036 0x22cc35c869f00ce 0x147c08489910d82 0xc840ff86c3115e) (w 0x22a406783770722 0x228a033c05b003e 0x24430f861b1386 0x1864458408590f2)))) (q (q (q (w 0x21417682111146 0xddc35c839100ce 0x1b0c45786c11166 0x19e02d801f1152) (w 0x19c44981ff16ed 0x21610688890da2 0x2ec0648a3706bd 0x224c00f88a90d46)) (q (w 0x2460ff805b00ce 0x9d41ba87071545 0x1f543ef88dd09c6 0xe5c47a84e10072) (w 0xd62089c2010416 0x224c35183f50da2 0x2aca0bac1ff00ce 0x73c08981310d02))) (q (q (w 0x222410582010c0a 0x2440ba886b134e 0x21445885d70846 0x1ae434f824d072e) (w 0x42425d86c11166 0x22bc02d851f06ee 0x7fc00f88a90d86 0x21636680671126)) (q (w 0xca41fd893d0261 0x21ac5bd889d039e 0x2ec08483f507d2 0xebc048c359093e) (w 0x21443c81ff0d46 0x16c28f80671126 0x1b141bb86c3115e 0x242033c01f1152)))))) (q (q (q (q (q (w 0x22bc28f86c50d46 0x16c00f88a90d86 0x37a042c3af06ee 0x253c3a2409187ea) (w 0x21ac06481cf0262 0x8b445886b30122 0x147c08484bb010a 0x7c45486c3115e)) (q (w 0x2161bb805b072a 0x94c0438ab511dd 0x2d2c098813314a6 0x90c51383730f96) (w 0xd343c2878d11ba 0x224c19086b7019e 0x22cc35c8879010a 0x147c08484bb0d82))) (q (q (w 0x7c45486c3115e 0xddc02d839500ce 0x1e5c51383c4810b 0xe5400f88a90212) (w 0xddc36188af00b6 0x37e01a8b4e810f 0x44e1ca813310ce 0x9fa06fc03901bd)) (q (w 0x1d244b180df0c0a 0xdd420084030226 0x93428f808706e6 0xe5436088b3010a) (w 0x1b0c457810900ce 0xddc00f88a900b6 0x299c13c40878d72 0x37c18781d5026a)))) (q (q (q (w 0x2aac20084030782 0x44e1ca837306ea 0x258c099c60504dd 0x21c06681130f2a) (w 0x22a428f81090d72 0x2141268067003e 0x1b0c457805b072a 0x7e1bb86c11166)) (q (w 0x9b202dc6b306ad 0xf7c52e406783ee 0x1b2c3d1408587aa 0x44e3658a40810f) (w 0x1cba0bac3a90481 0xc644be418b8bfe 0x29e19680a683ab 0x1dba0f4c6b71499))) (q (q (w 0x1ad44754241871e 0x9be1808b3284a7 0x17a13ac3a91095 0xcf4420405f8126) (w 0x486365812084ef 0x2c8213cc6b715f1 0x14ac5c1427f8012 0xb3e35d8a868547)) (q (w 0x2b8a174c67f0dc5 0xe6c48142ed8726 0xc4e06a8ab48603 0x2d6218cc6b7157d) (w 0xe4449f431b8d7a 0xd3e3528450868b 0x4aa1b2c6b70e3d 0x1aec128412b8a4a))))) (q (q (q (q (w 0xdde307889884a3 0x2bd21cac6b3085d 0xe7458b43b787c2 0xb2e35d82ca877b) (w 0x5d21e1c6c51541 0x30405341758d92 0x3061cd81e8814f 0x94a0f4c6b50481)) (q (w 0x185c13a4241871e 0x9d635a89dc84a7 0xc4a13cc39104f1 0x1aec09543138d6e) (w 0xdde10683768257 0x122a1c7c6b7076d 0x14e455243918d82 0x174a1dbc9d9087e))) (q (q (w 0x5cc41c43dd8d56 0x12ec28d89de885b 0x672217c56901a6 0x914524443b82e6) (w 0x267c003812288a3 0x131447d8b1d037e 0x16d410c83868247 0x29640db4387867a)) (q (w 0x83c101870a88ff 0x125e073808a8917 0xe040fe82f10819 0x1d0408842f18f8a) (w 0x18c4483449d879e 0x1bc40b983cc893f 0x12ae377881e8943 0x4d21b2c8cb06c9)))) (q (q (q (w 0x66a0ebc1d70072 0xaec25544b382e6 0x141e05d8b548987 0x1496359842906ed) (w 0xd322c3c0cf09bd 0x165e0678abd0c66 0x272a2e9c537116d 0xfac0b986f11122)) (q (w 0x195437587008bcf 0x3440bb461d87ee 0x67404780768c63 0xf44a040778332) (w 0x1c1c1888a808c67 0x254c120466b8782 0x117233bc3930832 0x255234ec5350a7a))) (q (q (w 0x228234fc0c7039e 0x123a350c60b0c1e 0x194424746578cae 0x1b3638086a58cb2) (w 0xfac37686cf8af6 0x18e2368c0090bce 0x103c5b982f905a2 0x12ac37781b90fd2)) (q (w 0x1d4037848f0b6e 0x242f383eb067a 0x131422e42d18566 0xbe635882f30bf2) (w 0x21da2dbc64f0cad 0x215a2fcc6a10c12 0x195e45188791432 0x88611085b705ad))))))))) (q (q (q (q (q (q (q (q (w 0x121423e861508c1 0xe1e12e83868b6f 0xfac03a82d104ed 0x2c9a13bc0090bce) (w 0x208432542d1937e 0xeac50a4487890e 0x14cc423464b8d8a 0x229c47388768d43)) (q (w 0x228a369c8551142 0x21e445488570a16 0x192c35086d31126 0x19a436286b109a2) (w 0x114c2478639081e 0x179c110800b0afa 0x7d40f886d10012 0xf440dc83f9043e))) (q (q (w 0xbac18e809d012a 0xb5c10c833d0796 0xacc13b82d50dda 0xfac376870107d6) (w 0x138447981e8812b 0x1a5c344836e813b 0x179c35280948373 0x23dc09840958012)) (q (w 0xdd4346836c8443 0xace4a28a0a84ef 0x4c216ac95311a1 0xebc097431d8352) (w 0xf2c0b5840e86db 0xaec25586390cca 0x1c042a7857d091e 0xdbe2da833d0d4e)))) (q (q (q (w 0xdd63e28b930101 0x12ae5ab8b2f08b9 0x24dc179c2f306dd 0x2664358869d0a12) (w 0xcf400586ed07de 0x97430b85f50be2 0x1da1b7c6c10b6a 0x142624481730a9e)) (q (w 0xfbc376833d05e5 0x16d419e86ed0d62 0xdbc1d482f38d82 0x1b0412e86170be2) (w 0xe341a4436f8b6a 0xf9c1b6454f8642 0x187c31288a28bcf 0x24aa31cc1f512de))) (q (q (w 0x46c04f84d1051a 0x2dd425681c310ae 0x7c20c867b083a 0x18e435881fd0752) (w 0xa7403083d102e6 0x1e0441682c70592 0x85440889490f5e 0xdd41868b910c8a)) (q (w 0xfe4449888907be 0xea45c983850702 0x1bb42f3833d0016 0x96c2fe801f07de) (w 0x2e4410a89e6813f 0xf7c35a8321071a 0x22544498889051b 0xdbc45985e7013e))))) (q (q (q (q (w 0x3ec29e8ad2813f 0x123c47e850904fe 0x1ac42ea86530c9a 0x22c42d8821d0c36) (w 0x2c00f8095013e 0x1bb42f3833d0012 0x12c44e9409f87de 0x25c1dd40fb8c12)) (q (w 0x25e5c4847b12d2 0x27d21b7c575091d 0x9d6108827511aa 0xdd61828209058d) (w 0x1c42284c24d04ed 0xd6a2f3c0430322 0x1b2c52b463987d2 0xcbc1d1835a8ccb))) (q (q (w 0x1b4610483468cd3 0x7ba0fbc1f704d5 0x3ac1b041ef8b4e 0x1b56264800c8da7) (w 0x173c36bc223046e 0xec429d892d11b6 0x2c6c58f45cf81de 0xc441ce860f007e)) (q (w 0x39c33446e183b2 0x18c631883468dc7 0x672378c55f106d 0x14dc55346ff80e2) (w 0x1c7e38987ba8e2f 0x1cbe0ed83150841 0x10623acc3df1169 0xfd4371476f87f6)))) (q (q (q (w 0x1de600b88ee8dc7 0x19ca3c0c3ed0e01 0xea44cb467392e6 0x1b041d9892a8f27) (w 0x10a414447978c2e 0x1e8e19b83848f3b 0x25dc098889d01fe 0x138c3c786b90cfa)) (q (w 0x19f450084208f77 0x1bb438047c98d1a 0xf8457987b68f97 0xe74346867d018e) (w 0x19f414d82828faf 0x182c4ba429b8d1a 0x200e344867d0c8a 0x1392216c4cb0859))) (q (q (w 0x184459f8b57165e 0x2ec211898689cb 0x1a3433e8b5509de 0x202e29784c50d12) (w 0x2d5a406c6170f25 0x28b451d481f8c2e 0x9c0ce48218b5a 0x25c02784810056)) (q (w 0x116c1df81bb1042 0x26bc428404f87de 0x2d204bc3df061a 0x13c205ac52f0956) (w 0x2c7a1dfc4ef0056 0xf12260c1310982 0x13da1e2c0cf0736 0x123a2e4c5c90846)))))) (q (q (q (q (q (w 0x1964435882182e6 0x1bb438088890ca2 0x20de2be886a905f 0x222441cc83d091d) (w 0xf344178551106e 0xf841eb889d0dda 0x227419b83d507be 0x3cc006483f87ae)) (q (w 0x15ec417819d01c2 0x228a420c86b012a 0x24c0158847890a 0x66c0ce850b0136) (w 0x20bc52e86dd0db6 0x28fa424c86b0dda 0x123c3ef89f10f1e 0x157c41b85750b0e))) (q (q (w 0x21ac345868d0cfa 0x24c423484b819e 0x66c28584530136 0x212436e86db0cb2) (w 0x2954380882f14ba 0x210445485291096 0x21e4435808100de 0xe2c4d0883f0816)) (q (w 0x1bb41f083df07aa 0xf7c44483d7113a 0x114e0948341076a 0x65c0cf855302f5) (w 0x10a422a89c882f7 0x228c51d86090962 0xf3431d804f0d5a 0x14a4425882f0e02)))) (q (q (q (w 0x89c42089f11152 0x19f455d800d00e2 0x22bc09486890d72 0x22c430b83870d7e) (w 0x1af445988891616 0x13e43586ed112a 0x103c0e081bd0a21 0x5bc26683d1055e)) (q (w 0xabc2074553867e 0x66c4bd81b305a6 0x22a4294884b105e 0x3403882271082) (w 0x1ae436e804f0aa6 0xe1c35f88af0716 0x1af445983df1112 0x227437683a9112a))) (q (q (w 0xf8443583d507ae 0x15ec42c404f88a6 0x1e9c1fb8a5d1186 0x1f24210886b0422) (w 0x1a340ec83110fae 0x13c1c5819b8582 0x211445442d390f2 0xe1e05881390dea)) (q (w 0x113a169c2d30dba 0x1c041df84ef0cb2 0x106a229c3f70af6 0x289c3d4813106d6) (w 0x23441b5c78d118e 0x14b4229886b018e 0x2c64262845b1146 0x13c1c581290cfa))))) (q (q (q (q (w 0x2c2c36e86bf115e 0xea444a86bd1166 0xdaa229c2d303b2 0x22a406788510a52) (w 0xe2c34681d908a6 0xb4c1d48895009e 0x1f22169c6dd070e 0x21e4104830503b2)) (q (w 0xb4c444804f0716 0xd2c37c850686d7 0x22c446185ad0baa 0x22a40ff82150f4e) (w 0xc3404b87c90842 0xe2c346867d03b2 0x1b6c1698889009e 0x1afc45786bd1166))) (q (q (w 0x13e1b583a9112a 0xb4e21f83dd0ba5 0xdae18882110f91 0x48e26281230a25) (w 0x16da1eec0ff124d 0x14ac3ce44538846 0x824182829a89df 0x14ae18689f28a0f)) (q (w 0x22bc435857b1015 0xe7410886bb0fae 0x185443c88b11166 0x22a459785fb0c32) (w 0xd322a9c04f0d72 0x2143d382111186 0x1bc1fc884b123a 0x22740cd87e9107e)))) (q (q (q (w 0x25c4358a1d1112 0x2c40ec87d70622 0x1a3433e8879073a 0x154c37ac529019e) (w 0x297c10880848aa7 0x13fc4598adb0a2e 0x12ac5ab88af0d76 0x213a255c39d0d72)) (q (w 0xf541de8701105a 0x141c0cd8888877b 0x12ac36c8387077a 0x183c258886b0af6) (w 0x7643eb83110dc2 0xe74454803f0a5a 0x13c43c86f51146 0x1aec457419b8aa6))) (q (q (w 0x9141fc837e873b 0x283445843bd81fe 0x14bc4e28b3f0176 0x22c443f87488957) (w 0x22a4067850b0cae 0x14b430784b10956 0x21ec43588a3007e 0x22cc45787d70622)) (q (w 0x225435e86bf03b2 0x13c09486b910f2 0x98405a419b8336 0x1aec459880d0c2e) (w 0x1ae45988b8f115e 0x2d60cd804f0252 0x1afc459881f115d 0x13c05a88950d7a))))))) (q (q (q (q (q (q (w 0x1f7c27740b58336 0x98458587bb1162 0x212255c0cf0d16 0x1ff4428859f0abe) (w 0xa243ef87d90f1e 0x195411485db0846 0x14a4345868d0b76 0x1f2a27fc1d90162)) (q (w 0x141e44e863b0abe 0xfdc060818b0b3e 0x21ac3c788d30ffa 0xa8c3ef87db0fb2) (w 0x62e0ec852909de 0x62c458861b09fd 0x25c44484ab1166 0x228c5ba81d90962))) (q (q (w 0xd04345868d00aa 0xc0c421418b8a52 0x2c7c4f981ab0b12 0x289c49787a9078a) (w 0xec3c688c70ac2 0x19f43c8834b13be 0x14a4067868b0d1a 0x13c0c5403b83b2)) (q (w 0x62e05a88a90336 0x115431d855f14c1 0x1ff423585c10b3e 0x1f6c3ec875f11a6) (w 0x22c427784290c12 0xf5444486df1616 0x12c401d80970c2e 0x1af435f81d91166)))) (q (q (q (w 0x2e0402a88951146 0x1a2434686b90cfa 0x66c02783410d16 0x62c05a88a90a52) (w 0x13e1ce88b28077 0x13ba02ac1a90269 0x142c45440b591e6 0x21e20c5c8791162)) (q (w 0x16220cdc8a30c3e 0x13be38384ab8fde 0x13da0c5c18b1145 0x16c435844418882) (w 0x142e1f783cc89ff 0x6740d8808f03c9 0x18ec4e441b18332 0xf5c42f45538846))) (q (q (w 0xeac42b465787c2 0x14ec27246bf8076 0xec42b44e5967e 0x14f434e83908deb) (w 0x2cfc30884e50dea 0x220422f888e89cb 0x215c02785350236 0xec35c84e50d72)) (q (w 0x6d43f444e58d7e 0x222444e80e90af6 0xf841ef83d710d6 0x192a3cec3d5070e) (w 0x60457f85eb1212 0x14ec3ce4181898a 0x1dcc1a1834c8f77 0x10a42e388110f1e))))) (q (q (q (q (w 0x1b7c30a889f0687 0x1a2434686b90cfa 0x182c10883110732 0x2ec2af81b48faf) (w 0x1e3c474834d09b6 0x10a42e38811101e 0x1f5c28c853d113e 0x227437687e903be)) (q (w 0x8443058865110a 0xe641f083df07ae 0x19f445288751156 0xf5434586890d1a) (w 0x18541a188a28faf 0x1a3435c867d0dbe 0x84418883990d12 0xb7c54643438c16))) (q (q (w 0x19ec0e585670ac2 0x20b420f84db15ee 0x25243d7877311d2 0x10a42e38811101e) (w 0xd0c29e88a30962 0x1fa41fc808303be 0x21ac444889d107e 0x2c418882110c16)) (q (w 0xf841ef83d70a36 0x21e445488b10732 0x139434586890cfa 0xb7e35f86f50f76) (w 0x17ac3d183d71139 0x14d408d86df111e 0x1bd43dd82df0fae 0xb7e27286bf0d72)))) (q (q (q (w 0x74c0188b0510d5 0x8443e4829b0386 0x21e445883990622 0x1ae429d86df0bf6) (w 0x10a417085e68687 0x1ea459b85c712fe 0x76c189896311a6 0xa6c3c588c70396)) (q (w 0x84430583490f92 0x22bc1cc851b0622 0xd0c43c88a91162 0x1a2c344868d0cfa) (w 0x139416f86f50076 0x19144e4429b8d7e 0x228c292888885bf 0xfdc43c88a91162))) (q (q (w 0x3940aa801d033a 0x1f42a6885d03c6 0x6ec0e0840d0b1a 0x1abc484851115fe) (w 0x17ac325837f0f46 0x46c43d86df111e 0x1ae437a829b0a6a 0x1fa200ec4e50d7e)) (q (w 0x77c3f441c18dda 0xf5c4358889113a 0x14d41c383e107be 0xa6e01d8857009e) (w 0x21e4458839906d5 0x11dc0ab81c30536 0x46c36f888f0c42 0x7442b804f0a6a)))))) (q (q (q (q (q (w 0x1afc01d86b909ca 0x46c0c08b56803b 0xa6e30688968303 0xa6a170c455170d) (w 0xe0214dc6890cfa 0x17d42f986ad1202 0x215c406869d0627 0x1ae4027861704c2)) (q (w 0x187c22f404f8752 0x223c3c983438c2e 0x1bd429a836b8236 0xea401d86b9009e) (w 0x1f425b401d803a 0x1204333843d009f 0x16cc2da800d0906 0x17cc2fa81170286))) (q (q (w 0x79e29a845b03ce 0x12de1f081d30f91 0x20b423582e115ed 0xa6c40789490f86) (w 0xdba170c5270852 0x153c5898085106e 0x1dac05d88c3138a 0x12dc13d87e110d6)) (q (w 0x16ec1c3868d0cfa 0x824138826889cb 0x2c4c247427183fe 0x21441b857b0aea) (w 0x2bdc41a87af12fe 0x9141b485f10cb6 0x9c425b84e510d6 0x16b430988a30c1e)))) (q (q (q (w 0xe1c44a86b90b76 0xec42b87090a6a 0x11ea138c8790622 0x9ac41b845b009e) (w 0x10a404a87cb1146 0x227444484230c76 0x171c2e188a907aa 0x271412089f51006)) (q (w 0x1dac05d88c312e2 0x19f41228b370fc2 0x182c44a86890d1a 0x22c410884b710d6) (w 0x14d443c831104e2 0x17dc01d88570e12 0x271c17088a886d3 0xda40f388a30962))) (q (q (w 0x84430584b710d6 0x17dc18882711162 0x14d435c86df10f2 0x9c601d88570e12) (w 0x27d426d85070cf5 0xfdc3c788e9105a 0x2224408880f1292 0x149c21485250536)) (q (w 0x12dc43589c71152 0x228c10883110962 0x17ec30886151162 0x9c429a868b0cfa) (w 0x1c2401d885710f2 0x1b7a138c7dd0bee 0x14d413883b30c2e 0x1c2401d88570d72))))) (q (q (q (q (w 0x2bda00ec01d0fba 0x14c040403b8622 0xa6e498842084e3 0x78a170c8310889) (w 0x1b4017436980fa 0x96c4d8406d845e 0x99e13385f488f7 0x2d1a25bc0e50019)) (q (w 0x114401d44e58af6 0x183c4b1878304f6 0xc0c20c44518622 0x8a44d245078802) (w 0x170e32785d88b67 0x39402381df02a1 0x179e32c82d8808f 0x321dcc0d30771))) (q (q (w 0x14c608d853115fe 0x322f5c01d1125 0x99a2fbc0e301ee 0x1ba458042678b6a) (w 0xd74115899e8c97 0x19f610f8b228c9f 0x1a260a681df1241 0x67c017857d0895)) (q (w 0x1a361828a128d17 0x5bc268864b091d 0x6d40cb85750afa 0x12da35cc06f03be) (w 0x2543f486b901b2 0x12de37683370d92 0x287a1c8c6110721 0x1e0c2d0827b048a)))) (q (q (q (w 0x1e2c47887c312c6 0x27d434987850f1a 0x12dc44e832307ae 0x84421485251112) (w 0xc44258860f1162 0xe6445186c90722 0x22bc45484bb0d6e 0x14644498879096f)) (q (w 0x1ae629d869d0a7a 0x22241c885251161 0x21e445488a307ee 0x1a7429e86b90d7f) (w 0x10a459a46b98a76 0x22c237ac6b70422 0xf8406986f50722 0x22a443583990976))) (q (q (w 0x146443c88af1146 0x1ae429d869d0a7a 0xc4a35cc5351126 0x984364869d0c2e) (w 0x1ff45394313874e 0xc4c35c46f58fb2 0x10a44948a728627 0x12ec0e985690d66)) (q (w 0x228c454886b1162 0xe4429a8519115e 0x1b8c29e869d0a76 0x53c010805c8d73) (w 0xc4a3ddc07b0366 0x200452243138d72 0x1ae621489711196 0x21a42d285a71135)))))))) (q (q (q (q (w 0x21ba35cc5c70d72 0x84435c47c98d92 0x1ae621489711196 0x2952318c6310691) (w 0x122c31847d787da 0x7560ea800c8917 0x1f7606d80eb0019 0xd72334c3e90cd2)) (q (w 0x19a420687bb8f76 0x1fbe1d1832f0706 0x1062400c3050841 0x222a401c3df060a) (w 0xbbc1e546578cae 0xdd2405c40906fe 0xbbc033437587be 0x19e19b83cb0702))) (q (q (w 0x1adc46188cb0e35 0xee635b83b88e37 0x123c4588ad113e1 0x1f8c2ba857d0d72) (w 0x45409f8703036a 0x1bc136838501fe 0x181c22b8519012a 0x20435b88791166)) (q (w 0x19c204833713b6 0x1e8a0dac0b107de 0x1c0c13d80ff048a 0x1e943d4824314ee) (w 0xc1410488030813 0x19c1fc81b51112 0x181c22b851907de 0x19e05888791166)))) (q (q (q (w 0x1f8c2f2874d0e05 0x10bc38d8697102a 0x21ac1f0856901a6 0x115c28c833700ce) (w 0x19e43c88b30c0e 0x83c062842514d9 0x8e401d85850406 0xa441a489770c66)) (q (w 0x230c3e087830a02 0x1e9c3d487ab0486 0x181c22b84bb0f4a 0x6d61eb83230d6e) (w 0x58c2af842914b9 0x2c422b84bb0292 0x1a3c34d41638962 0x2c9c38385ab0492))) (q (q (w 0x164c4ef80d5018a 0xf041e7874102c6 0x1064210872f07fe 0xfdc18881b514d2) (w 0x181c22b84bb1112 0xc8c217886b0d6e 0xef43e7416387ae 0x258c3d4870304f6)) (q (w 0x1e143c588c70486 0x58c1828a1b0412 0x1adc303845706c6 0x22a4033889d02c7) (w 0x14f429d88af1146 0x22cc1d585350d8a 0xc4c28c812910f2 0xcf)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,222653386473476),(14,974901),(15,247),(18,66497856797758229383905413),(29,202317522083881),(35,7969700589106730508421),(36,8560118007651766509701),(39,14027423919),(42,693273020692386448246155976712),(44,99438428722307900170190916),(45,31133566480216348921536553),(47,10805805193),(49,38552277399003555494190392799889924229),(50,110512261234745),(51,65590977979113468380774453),(54,567035781593571926162277466245),(57,8117522257819062239384),(59,544755279439118144216222564484),(60,222654191878160),(66,1126020859833065525),(67,968375087236694163),(69,6899911045416557453460),(72,12148088989),(74,102815948365981),(75,25691739940865396493778969),(78,19275854680154388589284063401807781908),(79,102815679930525),(83,15237393441090730926099),(87,4990042270533722225070797510451350),(88,2056277),(90,93393246190384046278090777),(96,1387155418434150425),(111,16624611794784794387357705),(125,1607844447377760304),(126,35893456212645044486814573693890527364),(129,26295833830209098598187012),(137,7969961829224420925593),(142,8376937253299728877187483606269982),(144,8043753311868471001271),(145,4990037328446152376214733440073880),(149,255046176679849920945669324825),(150,19275023022122803769221660138811850760),(151,846777897163497635),(153,10920936393186751070244),(156,2056341),(158,16845971609),(163,9076770979995400257686),(164,292182262422707962825824403526),(165,2810185),(174,703177749821822150881258446868),(175,7859159753297432486053),(176,1891560227174875165),(177,16809309508121441893555984021585463938806742065176),(186,127005875314844),(187,218256615301124),(189,465521675725584822268471689356),(191,12986904188643291930645),(192,69823436044575707588124825),(197,8412670170694995583001),(198,815249399626277012),(200,3252489),(201,3252549),(205,15636955176),(208,6789217068525546578053),(215,213857293451268),(216,66497856761726133494538388),(219,13134568224771998818340),(220,11437427216151650689062),(221,1826971),(224,842273747243344016),(226,102762974726247580644352020),(227,11806195463340117188633),(228,2587196816441640435037269049812718331286986888),(230,693273020434064475570141560849),(232,108205022599511317783584838),(234,55616971036922052904894609),(235,84628054252205135909535761),(240,10805805208),(243,609136625549308890229534671001),(244,11363649243207575085076),(247,124825317342716425280978979),(251,819750801170038951),(265,1032473428561955796012945801221),(272,93392766444406249623830548),(284,12101528031498496163908),(285,2393581855892634958362446972370964),(287,75566534542408513138040986),(288,11363649245956488470569),(289,3383639),(293,16624242828372074685399044),(295,477431043960717342),(296,4381456082568430915963916080717860),(297,1071983719337091241),(298,10846928735012479344649),(300,84627500849882924891447316),(306,102266125385789),(307,9076843046385531412643),(308,129757876101284),(311,1657381293090267177),(312,905319193217540233),(314,287234733911821993950197489705),(315,11437260579666835849238),(316,3210116307782828728345),(318,107900466539568310081847304),(319,8560320691077555454115),(324,102761941677051505598177305),(326,463926290647785517),(327,93696104703966975753502742),(328,12618104421207048380486),(330,972894631594533017),(333,1589803657569108000),(335,1477220814649892889),(337,3726625152843020214297),(338,9076870068534930358374),(345,770029838001856142396757450788),(351,4746549368930806831902675183091852),(354,49852094148566569341403767552728121356),(357,140210792006645278705231408419003181482004),(359,1022571721747150195846537592854),(360,133707801219200537496513560580),(361,8707908163813305393353),(362,97020576938945859545374740),(367,19275915559573569796043951912545452077),(368,619044377030187124733630783666),(370,124825649438156246720266278),(371,127557845835957),(372,123322977940653436698058772),(374,31132127499067311750717472),(376,4990032367617907754331259444428963),(377,8818584101563640602781),(379,1076460377775333538),(380,340323245489311922302230157686614540042406),(384,26598581879527857667121157),(387,742796666782169733297973993489),(393,1040450823216373878),(396,1785062519713071088108514704564229),(397,7261870194180952373618037546737705),(398,693273020692386448246155976724),(417,15637995689),(418,2393542229418190921537392270819348),(419,11363464596172608667668),(423,70125519857963984970088580),(424,14967005375),(427,35062649252997782615466025),(434,8458527403595487221965543755251732),(436,96218073251996),(437,74356907868114624007446681),(438,103366241099939),(439,128657693180061),(442,11068532862125565362217),(443,4280099528799718580265),(447,855785096552431766),(451,2056408),(455,3136198723250170495005),(456,1040457422232682694),(458,118790096327347690239860772),(462,14362271847),(475,71335183677954748685951124),(476,3468384249359351848989),(477,15906513040),(479,990910679573217413),(480,215507366297616),(481,402940849126372731157098446741605405892616),(482,1261054628464893974),(484,855787295844155546),(487,220455168622608),(489,8449581680390569533588),(494,9076770979996407218199),(514,1265562078732222496),(516,1967908370609378699985964655860920329774327384955142086692),(534,8191345281056015605917),(535,26297272793357482698620957),(541,66499000599488434212601996),(544,8117540287063193190533),(546,1053968221517553861),(547,3449113),(552,8620633218177509288537029830058020),(553,7969957324525482868805),(564,846777897163399315),(569,12544308434414017421337),(570,3136225748146670796825),(573,70126146975197199200444552),(575,10957852424074271727652),(579,4021867644610805334060),(581,8052879218774975582900206776328210),(584,1585317651268501529),(587,6899911045416557453465),(590,25993897577256564964868112),(591,8744815141316982169778),(592,8080529691580627828893),(594,108203214751036999385817126),(597,1765463286772056094),(601,66499000599488434414002316),(603,21102816357293835523474906299912032798577565016105),(608,3925312312070483527227605993349111687795646484),(609,1058449279075770522),(618,107598235323379625314517013),(622,12544200349672429617172),(625,3547417),(626,972894630655008921),(629,1031448572636504228),(631,28715309017108972283510788),(637,2056421),(639,9224480048271284650147),(643,1441184869865938991),(644,93695551328666912121233430),(645,9224227823600260063386),(647,999917878962077846),(650,8707908163811694452905),(651,217895582867772674451313967112),(658,454910296507916329),(661,1441184869865857049),(664,532378599941069271115811201170),(674,1585317101982449691),(677,846777897163530403),(679,11363716799950899028004),(680,8154447273364238590130),(681,39382375297053577026050709941140398150),(682,107598678076772488548261924),(684,1441185969377255433),(686,9224371956933029175443),(690,97020134343202075430125576),(694,1657384043480219693),(707,841834288957424684241984593945),(715,462835196643343445052078199819952470769689),(717,93694961032856553415655449),(724,3800475185030400983044),(729,1044961022799356073),(731,7969957324525483360392),(737,8671001163216125796516),(740,59155108477396037443650163092941979684),(743,1108011416710193305),(745,1031445275242807497),(753,13208400242012121243686),(755,7564011843719496237196),(757,1474679),(761,1071984270166769830),(763,117110136389781),(764,1026930677478400073),(777,8523427204579471048872),(782,1031445275645157533),(786,1657384043480162352),(789,124826092376219787239112746),(792,983017482760617136584497856541),(793,99135754527523827993616401),(796,842274297536200852),(805,1108014716453273778),(807,37887379407770423859198230295972487316),(811,837768497206894650),(818,7932955736791659724953),(820,842273747780255897),(821,49183545353303855630857280292451926032),(825,1607845547359404112),(826,13577299091390623776813),(827,30527664611780744414887977),(830,99517413499026),(833,97019543903250137147949076),(835,107598235332395620796571689),(836,609132090306431249115688149142),(837,310372747230731614706197250087580339339397),(838,18135953568271215104360468),(841,304564685462062108636824903716),(846,14564253849),(847,18135953568272864036233241),(848,8523364150336397279368),(850,15906586797),(852,7969714099905612644361),(860,8458052038247658723656529607041065),(863,69823288403060877499367581),(870,1126020867752951981),(871,9224353938684148818077),(872,93089501971846010809688084),(873,6936804533563036999813),(874,117112149655684),(875,1031441426817654949),(880,3468384242760335826969),(881,100617461932185),(882,732891939054749633958316810245),(883,1769982280635990074),(888,137451570831453),(890,1535778056374394912),(895,66497856833785376934101125),(897,103367511405016791560798230),(898,13134536690777708666916),(899,216056316706820),(900,14362787959),(901,218255339962372),(902,1697253593662491852804),(903,220459195646028),(904,217706389553168),(905,224852409729028),(906,224853215133712),(907,8560320691627378376852),(908,2810153),(909,1032469801304868081667202785300),(910,84930876002923001273434120),(911,179772432990212),(912,104465887043734),(915,767547911855336759653988171780),(917,3219725),(918,213858098855952),(919,175925887434769),(920,1441185969578901533),(921,8523395679932774949014),(922,9076653869361651851427),(923,7859159751647963676829),(924,126035018231867610875183154),(925,3219733),(927,99517145063570),(931,93091568025196664184840212),(933,89464237146016167670128648),(935,3186971),(936,3219739),(938,3416349),(940,1441185969377550381),(941,3514653),(942,3547421),(943,3481929),(944,3481959),(945,93091568007183366327926804),(947,3350823),(950,74355948493304303560368272),(951,11806186455591106830384),(953,3547433),(954,3186987),(955,3219755),(956,21763210610933072167829513),(958,16624427273292065200537604),(959,3481901),(960,1126029663980183725),(961,3481969),(963,102763233088753752615854100),(964,765082006337250139717530492948),(967,3547445),(968,3136216737648679788552),(969,127557845835945),(971,127007888580761),(972,3547447),(973,99136972080194934712959049),(974,7969952807178738311221),(976,2324550991755692195856),(977,9076640358562769715350),(983,3547457),(984,3219781),(986,216061149134924),(987,1441184868859093017),(989,33234574290473839209801235964479324308),(992,3449161),(993,3514697),(994,9076626847213796245663),(996,1040432681274597526),(997,129757137567931),(998,217710416576588),(999,11806195462790361489449),(1000,3800295021801772490784),(1001,732891937394538163725098360867),(1003,1126025815689486509),(1004,3449173),(1006,99516675203221),(1008,19275915448145364442792380209073258516),(1010,93695551328666912121331753),(1012,9224214310602019152016),(1015,40877817805447658117887230596145660052),(1018,1035923583082487941),(1024,11806186453941101076512),(1025,11806195461140892721193),(1028,3136275286092499099673),(1029,619026846056123071536842530966),(1030,127008090022057),(1033,15638241382),(1035,93696104730989123407880230),(1038,93696104730989123407880214),(1040,1053954475541373083),(1042,65893984296366659362726035),(1051,14832738332),(1052,65893984296366659362807981),(1053,2548021),(1054,8670825501939333521581),(1058,1130524467246309524),(1062,1035932928931324066),(1064,93090424327065744601137177),(1065,70126147164364328548991108),(1069,1333105624627839001),(1070,7969822190145161576581),(1072,382846104527773721),(1073,4381495706021261492624337459609732),(1078,108203214751036998446268454),(1080,886400735277397602011667947561),(1081,1108012516423311544),(1085,127008023060664),(1088,125908511432888),(1089,224307486367829),(1091,56494542842842836025028943149267042308),(1094,3984965141016653201437),(1095,74356907868122320656064662),(1096,12550824068),(1110,124825944703176459210506262),(1116,12986917703841965408285),(1117,1585315452513681437),(1118,103374594954741094082338847),(1119,13208337187768711438383),(1120,15705284765),(1121,3416373),(1122,1031425481885761709),(1123,3449141),(1124,3911115109376611991556),(1125,3416405),(1126,103366375415972),(1127,15705284821),(1128,93091568025198314727579668),(1129,3481957),(1134,3383607),(1135,2629943),(1136,19608019702233996458672799008914849812),(1137,3383655),(1138,2924865),(1139,382846104661991449),(1140,3514709),(1142,762606125262424593148619890729),(1143,21762362033678585266511876),(1144,124826092412252981700476978),(1154,1126029663510429853),(1156,12282388612),(1157,125906229436562),(1158,19275915537287626663686616996913905672),(1159,100065961246871),(1160,99517815996548),(1161,9224227824150619988131),(1162,97020134199069293020495880),(1163,1108009767241474226),(1164,1108004269079306409),(1165,65289853454974268908798100),(1166,1441185968840581145),(1167,1585318751787196445),(1168,74355727132375418508853392),(1170,959370087072440467),(1171,9076770979996407218326),(1173,1108013065977659545),(1174,1108013065977634969),(1175,3514721),(1176,2892097),(1179,609131183648982553635815882898),(1180,3911115109377417396240),(1190,69219378967641615043338372),(1193,2629941),(1194,18135953568272864036257812),(1195,1108011416911683768),(1196,797232803167412382),(1197,1535778056374452256),(1198,846777897163366547),(1199,3416365),(1200,2629933),(1201,3481897),(1202,32040260867454665727688722),(1203,59156893081821415007425470384019111956),(1204,574473094970082794893887996036),(1205,990912329042010260),(1206,1031427681110368419),(1208,3416421),(1210,881448370804924729788666847273),(1211,11363716799401210322964),(1212,844310169626363321541693120553),(1213,12819243169),(1215,1441185969645985833),(1216,107900909459610304393134148),(1218,93393799678285097522987044),(1220,8523427202930136350852),(1221,9076626847213192241302),(1223,1112518865903722660),(1224,2023623),(1225,75564874330933331110420634),(1226,8523368657784919367830),(1228,127557845967032),(1230,828761849185280164),(1231,68916741670855888258367620),(1233,101167217877155),(1236,6936791021115491508372),(1237,99517413482644),(1238,1062977070912282820),(1241,75564800543957035869487248),(1242,93393799606218706318295060),(1243,824251651749822608),(1245,56826302738956096757801109),(1248,1022438076189417620),(1251,972895731307487385),(1252,19275996696640531701773554442528407620),(1254,1108013065172328601),(1255,1535832480320716832),(1256,8449437547608159887508),(1258,7932955736791659724950),(1259,8707894644216182374533),(1260,8707908163813708046537),(1261,75564800543959785789448349),(1263,1866199586675567109017255218135060),(1264,16624685590765539835486228),(1265,114909770907799),(1268,783714856385847440),(1269,99135754527523827993837585),(1270,103367511432038939215175702),(1271,202317388120081),(1272,1058448728380440716),(1273,1441184869865881625),(1274,11363716799401210322980),(1275,213862125879372),(1276,71946574860353840919886549875855400968),(1277,7969952822025367265413),(1278,11806195463339915870233),(1279,8560320698775009304709),(1281,120410819035284),(1282,8449437541010284544133),(1283,93090424327065744601022489),(1285,732891636823294734149783724068),(1287,117651435364375),(1288,93695551328666912121307177),(1290,74356870835014338048475289),(1291,12101460469257546833928),(1292,1261048030589820948),(1294,35061025736855663205941268),(1297,2743242137651021540630094605896157284339490836),(1298,8702206000435757133753784281104404),(1299,3514649),(1300,7564011843719496237213),(1302,129207985995964),(1303,1441256887877500960),(1304,11879645343),(1305,7859263336088862007444),(1306,266417866963184605195681591440115868750430290787508260),(1307,12685058076),(1308,12544308437712955416596),(1309,9076852054136756912326),(1310,1445706063827042336),(1313,13134604256868827963428),(1315,6936804533563640938629),(1317,31060522895136717140375208684317771179810883837972),(1319,18135953568269015745560596),(1320,841834289289466078668469641236),(1321,84628312650745602659000340),(1322,1126025815689494701),(1325,1126020865739563108),(1326,1126020865738965036),(1328,8707903655265674248380),(1329,12544240880419002884116),(1335,11806195462790361358361),(1336,842274297536200868),(1337,1585317652275470368),(1338,8449455562006669402260),(1339,3449129),(1340,257509664124904848196626546696),(1341,815240603533222034),(1342,99516675235989),(1343,1950092727538810912),(1345,6789217065776431997076),(1348,99517816127620),(1349,93695551328668561455898665),(1351,3726688208735562776580),(1353,911234489537712794963374637102),(1354,107598678072269438676475945),(1355,102762974708232081482350611),(1356,100617461989524),(1357,8523368657784315240595),(1358,70126220951332925597876386),(1359,3300845157807538460593964552411111255259291656),(1364,267426182052018772935702847529),(1366,9076622342513851834518),(1367,564567156804174040833103331528),(1371,102816485318825),(1372,128654404575399),(1373,9224227824150619857043),(1374,93091014604860055328292869),(1376,122060220833990),(1378,32644834381159180989235225),(1380,103065206037019005284663316),(1381,1441184869865938975),(1382,292172589835415292292807049247),(1383,990910679572963476),(1384,125905692565650),(1387,121508317274260),(1388,815244452360765572),(1390,16783288479585856710620094892066676758),(1391,69519986951416057980797078),(1392,292187098716354298092433571910),(1395,59485062437019033890833335746499313668),(1396,93394021102272623158116402),(1397,126033652911564389611880473),(1399,619044376919506660841263349906),(1400,66497819940297229112336524),(1403,1657385140911210537),(1406,986407079945846932),(1411,990910679707459780),(1412,111225012782220763120140325),(1414,2941257),(1415,19608344260406572436250161416688418884),(1418,828761849185280169),(1420,968391031162060952),(1422,609131789255712101706524459157),(1423,1585318751787098144),(1425,815246651384152210),(1428,118210990375081),(1429,1585317652275470353),(1430,1607819155858653216),(1431,1108013065977798840),(1432,1108002619811889321),(1435,89464237146016167670128678),(1436,105015844069537),(1438,3911137633424881598480),(1439,127008962707640),(1442,1108011416911544489),(1444,846786653983304383377491697686),(1446,14967087262),(1449,124825944730198607066087446),(1450,120960709206164),(1451,127557778972856),(1453,1585318751786639369),(1454,881448370804924729786653646889),(1455,14647169687227289714692),(1456,762606125262424593148619759635),(1457,65970911040406812074403659876948811805),(1458,119696643064055728278216736),(1459,7969822189595405746312),(1460,25390246441303525124358148),(1461,1130524467044843668),(1464,534854479687616651637969551493),(1466,12080062489),(1468,13134604257418516668452),(1469,12214280217),(1470,66498890031626628634001540),(1474,1409073),(1477,104466155479194),(1478,564568063609223720946582044872),(1480,1603338098971156525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1792481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e033839910f1 0x914381871904f5 0xfe41c1838101fe 0xc1410484091006) (w 0xe0a0dac3370732 0x80e19b87a3109a 0x27d2033c0671125 0x7c4334420f95d2)) (q (w 0xd6c1ac813f155a 0xef61d1832f07d2 0x10a41ffc9810b8d 0xbd43f744098b46) (w 0x16ae08a8721155a 0x32347c84d1559 0x16ae11b82230b56 0x2a640ff84091162))) (q (q (w 0x21e445186070d8a 0x2224182841c8d37 0x1f7c4d183f90f5e 0x4fc26f800d0e42) (w 0x1a6c05d80db01d6 0x14f443c83a30a32 0x22a429a88af0976 0xef444e83db0a76)) (q (w 0x1a6e371886b0d8a 0x16ae36285ab1531 0x17941828a7f1035 0x268c1fc82451112) (w 0x4fc0068721155a 0x22c42d580db01d6 0xe8c34d86810d66 0x228c22b88790c0e)))) (q (q (q (w 0x22a429a88af0a7a 0xef444e83db0a76 0x15a4371886b0d8a 0x22a4371886b03a6) (w 0xc4c03388b30a76 0x1034175829880cf 0xdfa14cc33706f2 0x7fc14b42eb936e)) (q (w 0x1440ef814e86f3 0x10321bfc9e900a3 0xbaa1b4c1b306d2 0x14434481dd0532) (w 0x256214cc3a7029e 0x86610c8293062e 0x272411386451111 0x168c21484b10526))) (q (q (w 0xbac458800d12f6 0x17ec30d833b04be 0xa64344837f03ba 0x14f44518519029e) (w 0x1b144c5853b1152 0x11b20a7c3a700a2 0x17fc21484a5161a 0x2e435588531162)) (q (w 0xa14145808102d2 0xcec1c2824504be 0x53c018804b001a 0x14ec454851900a2) (w 0x262c29e88a308ae 0x137a0a7c3a70d8a 0x74c06985690dea 0x8e20b4c6b70976))))) (q (q (q (q (w 0x97e30d88b10852 0x1b4142c4230471 0x28141be837b0eda 0x1b141d3847b001a) (w 0x9141bc406d822a 0x17fc21484a50b8e 0x97c03688b10b46 0x1f9c4b8875f0ec2)) (q (w 0x3fc0a287030fc6 0x22a41d38519029e 0x14f445184570a76 0x5164c5800c80db) (w 0x1b409f80e501b2 0x146435b816910d6 0x14f4451853b1152 0x21aa0a7c3a70d8a))) (q (q (w 0x102403681698ad2 0x8b445886b30bfe 0x228c28c8a9903fe 0x14ec45484bb0a7a) (w 0x512036c14f1126 0x1b406d80eb027e 0x22bc362814f1126 0x19c1d388b30a6a)) (q (w 0x1fd402e40678626 0x7741a881510712 0x143c357807f00f6 0x1b2c22f8113028e) (w 0xf7c400406d8236 0x51637689b28227 0x1c1a0a3c5b10bad 0x1aa20a7c73d0492)))) (q (q (q (w 0x211438042498386 0x2482145c57b07ee 0x46c0aa81530126 0x24c04042998d96) (w 0xcdc0aa81531016 0xbae02689088127 0x46c036829902aa 0x9c453880fc80db)) (q (w 0x98c0f8840b0102 0xe0c22f800b0012 0x46c44782030f46 0x1b4207ec3370d96) (w 0x18ec5ae420387be 0x9c61ed865684c7 0xa640aa82eb08bd 0xbae365811b111e))) (q (q (w 0xc4e245832716c1 0x321a8c3510799 0xd1a1bcc11b0f92 0x156c268437b92a6) (w 0x102635883d1079b 0x242da81f306f2 0xfa437683590016 0xe8c19786c90cd2)) (q (w 0xa643e487dc8817 0xa661d1832f0236 0x1b141d5811b111d 0x13942e687008917) (w 0x134637683ef0af6 0x123a287c0e90515 0x128c17c837d093e 0x27043e58093098e)))))) (q (q (q (q (q (w 0x15ec27289db09e2 0x1bb4495861501d2 0xfbc36283ab066e 0xbe625684528127) (w 0x23340fa81f30811 0xfa437680fd0016 0x1b141d5840b0cd2 0x146c48f41f5865e)) (q (w 0x56423c805c8813 0xe04206836900fa 0x132400681f10f8a 0xd7427b84f1005a) (w 0xb9c0778ad70c72 0x1b8c36283ab065e 0x83e191820e8817 0x114e08a80d902a9))) (q (q (w 0x12c251c9091241 0xe9c0aa815300a2 0x374298405181d2 0x46c17584c51316) (w 0xdaa298c3a70d96 0xb421b5c3a70d8a 0x140427081ab0146 0x1efc12188cb0e06)) (q (w 0x11b410382170f7a 0x12ec28e842904a2 0x115c2ff86b50252 0x36c08a81548357) (w 0xbc41e381fc85a3 0x7f612d87350b62 0x2b62178c6b314a1 0x686077835d0342)))) (q (q (q (w 0x86c11686d5133d 0x15c02580ef06ba 0x86c16881a08437 0x17920d0c32f074e) (w 0x43e2d4810f029e 0x157c05883f714b9 0x11f4451414f9112 0x167c22a8465095a)) (q (w 0x56407f81c30a0a 0x128a10dc42302aa 0xbac0ab80e503be 0xf1e36283ab0236) (w 0x1c0c12187f914e5 0x18f4127446588ae 0x186446988b116ba 0x12b426d84830fb6))) (q (q (w 0x12ec35b859f0436 0x160c2c281590386 0x86e0aa80ff13da 0x2cdc23ec5df0cf1) (w 0x12b430c88b10622 0x136c21185b70902 0x1ffc3b988cb0f06 0x141410d88050ff6)) (q (w 0x22bc25d86b70732 0x167a10dc15501fe 0x232c3fc84db05f2 0x1b7a17cc7e30486) (w 0xbe410d44a38bf6 0x20423282db1146 0x2d9c07f81c303be 0x128c35b815502b2))))) (q (q (q (q (w 0x86e457851b0976 0x227404a82031111 0x343ef878f12ee 0x86c05d80e509be) (w 0x146c25d86b70732 0x6d40a74203915e 0x115c0b185bb113a 0xe6436288a30c42)) (q (w 0x58e28d88b310f2 0x2274380863b04e9 0x6d61cc87e907ee 0x222408988e51721) (w 0xe640e181df036a 0xf7c04a88888227 0x6d650e8955113a 0x1d2c1ca87250085))) (q (q (w 0x1f8c3b989710426 0x76c2c989ed0fd6 0x39407f800d036a 0x44c0ac81570176) (w 0x118c30c88b10422 0x2c436f831102c6 0x146c101855f0ac2 0x114c1e388af08c2)) (q (w 0x128c35b83990252 0xeac36288791166 0x277c25e8588836b 0x1e843fb8323085e) (w 0xc3c17f81ad0e2a 0x1fec210841b123e 0x74c1cc871b0f4e 0x80e2b480d307c2)))) (q (q (q (w 0x3f444e83111439 0x34c101851b115e 0xd8c0da886b03a6 0x21e41cc83ab00ce) (w 0x34e45488930d6e 0x168c1ff40fd8dc6 0x16dc45884230d66 0x12ec23288a30c32)) (q (w 0x7fc07f89e3115e 0x2a640aa815905d6 0x19c17388b30946 0x15a40e986c50756) (w 0x7d41b441b590d6 0x46c109c72102ae 0x3fc109421b8756 0x15a40e988b308ca))) (q (q (w 0x3f410d88af10d6 0x22a403383ab01a6 0x19144bc84de8427 0x22c444486b30b46) (w 0x84c45186191346 0x6d405d80eb001a 0xb9c43c88b30946 0x12ec435856905a2)) (q (w 0x34c07e821b115e 0x22a403383ab0d8a 0x3f410d88af0a36 0x34e03388a901a6) (w 0x46c1bc80e502a9 0x1afc25b40fd88a6 0x21cc43c889308ba 0x34c07e86c50237))))))) (q (q (q (q (q (q (w 0x22bc28d80670756 0x22a41d5806701fa 0x116c24540fd81a6 0x146c29388af1146) (w 0x84e101886a836b 0x21e41b1889301fa 0x19c45480d3036a 0x15a44ad84da81fb)) (q (w 0x12ec258842903a6 0x1b8c45788a310d6 0x3f417382990c2a 0x2cfc45886b3036a) (w 0x19c45483ab01a6 0x117c23b899881a7 0x43a07ec3ab0916 0x232c28284df018a))) (q (q (w 0x16142c1824311c6 0x1ef43df84250856 0x12c450b890d0292 0x228c22b86df02c6) (w 0x22cc25183630252 0x1adc1d586c510f2 0x2222087c4bb0a36 0x27d45c8889d0382)) (q (w 0x1d2c3b588c312e2 0x186445883110422 0x43c02986df0732 0xeac36288b30062) (w 0x84c35b887900ce 0x224c07e88af0a36 0x21e403388a906c6 0x11dc22f405381a6)))) (q (q (q (w 0x1ec0fa840c81fb 0x2ab442e82f500ba 0x228c23280ff0e42 0x17c1d586c51166) (w 0x1b8c435856903a6 0x3f424588af0a36 0x19c069805305ce 0xfe453f405d9152)) (q (w 0x7c44ba83811022 0xfcc444823d0c8a 0xcbc3628a9906b6 0x43e43c83111162) (w 0x4ec26f89cf0e41 0x168c1ed810f0176 0x22c444e83110d66 0x174026861903ea))) (q (q (w 0x122c457851b0976 0x21ac0e9856901fa 0x128c02982e70dc6 0x22a41d586c51166) (w 0x14e069887900ce 0x1ae421487bf08d9 0x115422d88a30c1a 0x22c435981b50916)) (q (w 0x21ac08d83ab167e 0x1b141b188930406 0x34c01888790756 0x19c4548053036a) (w 0x10a42b4890c80bb 0x228c43584bb0962 0x17ec30a86e3115e 0x1acc02e82e70532))))) (q (q (q (q (w 0x14c59f81b51162 0xeac03380d30062 0x1d9c12a40539152 0x198425284db1106) (w 0x2c3c47188cb0c7a 0x12c43de87bf1392 0x94421486df04be 0xd8c0d585ff08ae)) (q (w 0x2d1445885a30d66 0x146c45983ab0d8a 0x20341b588af0976 0x176454806700a6) (w 0x9cc02e819b0dbd 0x19c02983ab0d8a 0x115c16f888880bb 0x122c4578b150962))) (q (q (w 0x117c2fd85270852 0xcbc48c82e71146 0x1acc2d1805d1126 0x2d1440688b11166) (w 0x22a41d586c500a6 0x52c11c405380ce 0x139425c84230a0a 0x17622b8521052a)) (q (w 0x19c0aa80d381fe 0x3f61d5805301d2 0x4f445886b50225 0x3f445186190af6) (w 0x1b14495889302b2 0x14c07480670756 0x134459c815281fb 0x188407f8383070a)))) (q (q (q (w 0x24ac14a805d0d5e 0x3a445986c50756 0x3a403688af1146 0x17603383ab00a6) (w 0x3f402e847909c9 0x19c074806d115e 0x14c1d5892b10f2 0x2cf202ec8b30d8a)) (q (w 0x9bc58f88bb0c46 0x24bc3198af70cf6 0x1eac3d687c10f06 0xc4425884210f52) (w 0x1b622b852103a6 0x228c22f848b115e 0x24ac2fd80670732 0x22cc36280530756))) (q (q (w 0x2da207ec86b07c2 0x2de42e383250c86 0x30c46189710692 0x29e44aa87a70026) (w 0x168c35a82110842 0x118c30c88b10622 0x21ac0e983e101fa 0xe6426988b300ba)) (q (w 0xeac49585fb10f2 0x4e44986c500a6 0x1e2c14588d304c5 0x22741bb89f51112) (w 0x3a427280930846 0x185445185fb0732 0x84435a86c51256 0x1761d58b3f1162)))))) (q (q (q (q (q (w 0x290c45c88bb0f99 0x230c4b8892f0626 0x74c21087a70f5a 0x1484188805d10d6) (w 0x1e7445186b50422 0x60430a88b1115e 0x24ac2fd8013167e 0x224c1cc83ab0d8a)) (q (w 0x102c43c805300ce 0x142009c05300ce 0xe9c495819b01a6 0xa12028c2730d8a) (w 0x3440c802f0f86 0xa4c122825b10da 0x267c01684f280bb 0x155433685e08127))) (q (q (w 0x25c43b0841d0187 0x1fac3f187e70f5e 0x12e41c0850507f2 0x7fc14380930d5e) (w 0x78c047809900ba 0x5645b380ff022a 0x14842fd8b3102aa 0x1ad4139819b08ae)) (q (w 0x1e745a288b10b46 0x21ac0e981a11126 0x1b141d3892b00a2 0x20344598531115e) (w 0x17603380530026 0x1ef425c80ff1159 0x17c237899f02a6 0x2cc402e80310096)))) (q (q (q (w 0x115c29085fb168a 0x144139819b0962 0x22bc36283a71256 0x4c40688b30a62) (w 0x2e4202ec06700a6 0x8644448b85165a 0x262c3e283f90276 0x3412d83390e6a)) (q (w 0x74c02e80dd01da 0x22bc3ce805110d6 0x203429888b11166 0x68444986c5168a) (w 0x19c0298013074e 0x146038868a8027 0x14e32d82450be5 0x262202ec2e304ad))) (q (q (w 0x2a742fa800903e2 0xcc448b405f8b5a 0x17bc0f882f680cf 0x6cc207408f8bea) (w 0x37638f845881a7 0x17a07ec3310c71 0x3f202fc6c10c22 0x934252410f8762)) (q (w 0x46e07286fe8227 0x26540dd86af06a1 0x8c41af413b8e66 0x52616a841a827b) (w 0x35426c8a8f0b8d 0x52e10881e9018a 0x22a0b1c4bf13bd 0x1b6c242408b8662))))) (q (q (q (q (w 0x22a0c0c9f1005a 0x79a045c0e70762 0x686361887b0c2a 0x1c411a89f1091d) (w 0xfbc52a85750afa 0x60424741ab8dda 0x67c0ac857d0aea 0x16642ca81c3095a)) (q (w 0x13403880e507de 0x196432888208303 0x6042af87010236 0x123a08dc6ed07de) (w 0x60619f816f047e 0x65c0cc807506dd 0xf4415b82af01a6 0x36419f816f1576))) (q (q (w 0x9aa069c6ed07de 0x1204004843d009e 0x17a027c9690906 0x26c012405f88ba) (w 0x16dc2eb86f90776 0x394221804d135a 0x2732012c6110b5a 0xec41ad409b8c2a)) (q (w 0x39c0c640d981ce 0x65e29386b8831b 0x2720d9c331092d 0x27635b80d50862) (w 0x29ca0dac0eb148d 0x16423541c18a4e 0x3202cc6090852 0x6ec35784cd1326)))) (q (q (q (w 0x50c0268733132a 0x68443d845b009e 0x50e37686150c26 0x9a20e1c4d503d1) (w 0x1b040478a3b0c9a 0x1ce20f1c6110b5a 0xc8446189710386 0x70e30085a30422)) (q (w 0x245a0f3c32d0495 0x18644ec41f5867a 0x7d62da81f48407 0xa5428784c70d49) (w 0x43e077810e8427 0x86614a86af0319 0x18644ec86f909ed 0x172a10dc6ab087e))) (q (q (w 0x171a11ac5c50d02 0xf7c476423d92e2 0x1954114898e84a3 0x112a12acb450c36) (w 0x20459483170bce 0x55401781df024e 0x3940388b6702b2 0xfdc1d982550096)) (q (w 0x77e12e85f4824f 0x45c36f83430a25 0x45e1d986c3099a 0x191418680fb0e09) (w 0x1c3212ac21501f7 0x354102830b05fa 0x1e94468854f0832 0xf7c1c686b70f0a)))))))) (q (q (q (q (q (q (q (w 0x112c18b8a28840b 0x2a5a0a6c14d06fe 0x14212dc6b7018a 0x12c038802f029a) (w 0x24c420e402f844e 0x2af20a6c30d14e6 0x3140b1425d81aa 0x12c113805082c7)) (q (w 0x10c44da825c8097 0x314102405181aa 0x1e143d288d11596 0x16bc32685d481ab) (w 0xbe072802e840b 0x49a12fc34f0bb5 0x2540068127844e 0x1b0436f4117822e))) (q (q (w 0x12c42b642638c2e 0xba137c6090c8a 0xbe072804b0282 0x1aa025c3431331) (w 0x61c06884930586 0x1d4c3948167030a 0x23431883cf0e5a 0x18c2046c59f16ca)) (q (w 0x3461e0871116c6 0x16342448571155d 0x2b044938b45037e 0x12c26286c31652) (w 0xd74116864e8097 0x61e2638afc8283 0x18e30d83b300c5 0x2401782270722)))) (q (q (q (w 0x9d61fb869d0a7a 0x186c32a822904bd 0xcd406d835c84bf 0x91c06e870281b7) (w 0x14c45940dd86ce 0x1b64089827b0076 0x65c40a876b1056 0x21e42fc83110422)) (q (w 0x1a7401788af1146 0x1adc1c685350a7a 0x92a017c8b11152 0x107c40b81cb03b6) (w 0x14e1c687af0f32 0x190c089c5610295 0x1adc21481b709b6 0x182c10881e909aa))) (q (q (w 0x22cc07f813a8297 0x92a0dbc7e5103a 0x9ec20f8559034a 0x23744b187a50506) (w 0x228c08d81b70f2a 0x1f7c40288110296 0xe340f480c500a6 0x2c43058311001e)) (q (w 0x6960d588b10422 0xa0c20f80ff0491 0x23744b187a9103a 0x6943c2878b118e) (w 0x182c18880e5071a 0x6960d588b10422 0x22cc01e81a11145 0x9ec50582450496))))) (q (q (q (q (w 0x12aa0dbc60b0506 0x22cc0e185470dce 0x290c451811b0286 0x1dc44b88197125e) (w 0x22a435b88950ed6 0x22c443c82110c16 0x50e27c889d0356 0x228c3c68a250f15)) (q (w 0x22cc06281a103d2 0x9ec50581b7048a 0x6941fc84030286 0x2254017800f071a) (w 0x844454860b0622 0x22740d588b110f2 0x185422d804e8287 0x135c11e404f8342))) (q (q (w 0x168c50587e10ed6 0x13402788b3049a 0xc840a185271146 0x225401786b7071a) (w 0x844454860b0622 0x22740d588b110f2 0x50e1598a10809f 0x20416d824f1525)) (q (w 0x3fc0a8804703ba 0x1ee441184590e06 0x46c2c28583072a 0x290c0a588a3009a) (w 0x1fac4028811106a 0x7a406280530fbe 0x182c072800f0d6e 0xc4410881430a36)))) (q (q (q (w 0xc841c681ab1162 0x42c2ac824a808f 0x207440b88bd0506 0x237412189630f52) (w 0x11c3c2878b118e 0x182c188800f071a 0x146c0d588b10422 0x9ec01e824a808f)) (q (w 0x1adc0cb876b0506 0x13f408d403d8422 0x238c497837310e2 0x282c3b4877111ba) (w 0x159c0894053849a 0x1adc3f182f912e2 0x93c4118a928217 0x46c089c583072a))) (q (q (w 0x25c4497882d1486 0x146c3b5877114ee 0x46c06e827a8237 0x228c02680530216) (w 0xc840f480c5007a 0x844305800f0d6e 0x12ec28d81ab1162 0x44c281404d915e)) (q (w 0x9ec5058a4306ce 0x90c4b188d30f06 0x105402687850f16 0x12ec02384030802) (w 0x84402788af0a36 0x49c43c83110c16 0x340d588b1005e 0x222444e809501a6)))))) (q (q (q (q (q (w 0xf841ef83d710d6 0x4c44a838d07aa 0x22ca023c8a90d6e 0x22c446e805f0fca) (w 0xc444bf86770f4a 0x13643c8895071a 0x22cc027c24d0265 0x14e43c889500be)) (q (w 0x10a4306825b0079 0x258c02988b1013a 0x8243c6878b11d2 0xe34190830504a2) (w 0x12ec45186b7112a 0xf643c88a9115e 0x25400681ab005d 0xfbc55d803d1112))) (q (q (w 0xfe420183fb113a 0x14f428c80b1009a 0x14d4457842f10d6 0x225419088a9071a) (w 0xa5c3cd88b2805f 0x854458861b0722 0x1f04122854f03fe 0x1e9c3d488171186)) (q (w 0xe3406a875911ba 0x228c25888a90d6e 0xe441178062807b 0x13412a88b0809b) (w 0xfbc04f8abb001a 0xf41fc83fb113a 0x228c34e85190162 0x22bc217886b0a7a)))) (q (q (q (w 0xc84454838d0a6a 0xf601783b3112a 0x136069809f0019 0x169c474825b110d) (w 0x1a4c107878d0b4a 0xe3419080510a9e 0x188c44140538d6e 0x168c02c8b0f1392)) (q (w 0x10a425884bb08ae 0x16d40ef405f8c12 0x1bc44e440638c2e 0x12ec22b85a300b2) (w 0x19e202cc6090852 0x23743c1881700ba 0xe3420c87a50f56 0x95c56683c080bb))) (q (q (w 0xe3402e8303062a 0x14383876507f6 0x22cc031800d0142 0x2274029820700b2) (w 0x1442148609009a 0xfdc13a825f1162 0x9cc258803d1112 0x12ec217886b005e)) (q (w 0x14f434e88af1146 0xe3419085190a6a 0x1adc058801f112a 0x191c03440059152) (w 0xa0c33d82c5006e 0xbe258860f0fa6 0xf2c2f882bb1571 0x94006833d05e6))))) (q (q (q (q (w 0x13c45986130b5a 0x2aec01788a30c32 0x1ca43bd889d07de 0x1cb403c83f907f6) (w 0x1cbc3ac8acb0a0e 0xc1400f8895071a 0x5f443c88890412 0xdd43bd82ac804b)) (q (w 0x91c03c83fb152a 0x182c3228acb0a0e 0xc1459b872f0eb2 0x1e2c469877f12c6) (w 0xc8412888c70f52 0xe3c435402f871a 0x1ea401788b1004a 0x231c4b1877f0f06))) (q (q (w 0x222418282510f16 0x2c444a838d0642 0x92a012c8790d6e 0x9ec1418acb006e) (w 0x24bc4b187a91656 0x153c3c6878b118e 0xde3078311071a 0x2d9c04c82b10101)) (q (w 0x8c16c82d702b2 0x1b6c226802701ca 0xdc0ff85d50bb2 0xc84451852702c6) (w 0x16ec0a786b7071a 0x8e2d782c11152 0x231c44e87a90edd 0x7fc568854f0302)))) (q (q (q (w 0x16bc01186190baa 0x195441b8575091e 0x5f435b838d14aa 0x22a405883f70622) (w 0x198c01d80428047 0x343918827001e 0x34c04a872d00f2 0x13c3a58a430e5e)) (q (w 0x234c3c187a9113a 0x100c20083fb12c6 0x182c33b878b118e 0x8c45882410422) (w 0x22541c681290622 0xe3a011c8a90d6e 0x94011886b0622 0x22541c6832110f2))) (q (q (w 0x26142a740239152 0x205c23e846a804b 0x1eac46e87c10f06 0xe3420c87a50f52) (w 0x1042b28aca804f 0x1c2c38387250e22 0x314564825a806f 0xc5401b403b8d6e)) (q (w 0x227201bc4b10606 0x9c43583fb022e 0x17c4578037071e 0x85c01d82070e26) (w 0x168c1468889004a 0x22cc29384b10852 0x98c45885fb0336 0x9cc1d98b450dbe))))))) (q (q (q (q (q (q (w 0x1adc02380050046 0xe3419081291152 0x1600f8013112a 0x21ac011c2131111) (w 0x9a01bc3e107be 0xfbc459889d07f6 0x12c4307852103c6 0x1114451845d145a)) (q (w 0x21e41888895087e 0x9e45784230af6 0x9a017c6b5005d 0x3a427289c7030e) (w 0x86c1e940278a76 0x18442d684511146 0x1eac53b804f1166 0x278421080bb0f52))) (q (q (w 0x22c4013886b03a6 0x22541c68209005e 0x21e4188853b003e 0x18442d68450804f) (w 0xbe00f804f1166 0x1b41b983dd115d 0x9a4459845f049a 0x118c307802f03fe)) (q (w 0x1e9446e87ab003e 0x74c21087a914ee 0x3b44a6402f8622 0x186421f89d9076e) (w 0x22c432a802f1146 0x10843d388c30482 0x2224011886b03a6 0xe341908311004e)))) (q (q (q (w 0x21e429d8037112a 0x13942a9850e8047 0x153c5848238804f 0x1eac46187c10f06) (w 0xe3421087a70f52 0x24e2017c6b50962 0x234c45e82911486 0x1e2c21388dd0486)) (q (w 0xe342a780250f0a 0x1e92012c6b50a42 0x2b2c086858516a6 0x1043e1846e8077) (w 0x1c4406881910f1a 0xc5401282170076 0x21ac0e9802f0606 0x1ad41468889004e))) (q (q (w 0x168c29084570962 0x22bc2fd819b1162 0x12c4958b451166 0x8c13983b30f2e) (w 0x7c002853b006e 0x4c44a8129071a 0x246c36b84f2800b 0x1b4c0064023887e)) (q (w 0xeb4097895d0e7e 0x55429e88a2804b 0x23741b880ff01f6 0x22c43e787a5004f) (w 0x8c411b80211112 0xccc0ff83fb001a 0x3641b0889d063e 0x25741c980e70116))))) (q (q (q (q (w 0x8dc1b0402f8762 0xde4b6800d01d6 0x8c43d280271111 0xfec00687310042) (w 0x7fc44e831f0666 0xe4c1b080fd06b6 0xec44ae80371162 0x22ca010c02f10d6)) (q (w 0x298c50588a30136 0x1e9c3d488cb14ee 0x7fc18283e30842 0xccc4d183591112) (w 0x8405d80eb001a 0x7c017886b03a6 0x257401b88b10726 0x26c45140218762))) (q (q (w 0x22cc3d6892f0382 0xc141fd87d1082e 0x222444e81d30ad2 0xfd41f983e910d6) (w 0x7c1c9802107aa 0x228c29e89188043 0x10743d6892f0382 0xc340e9856907f6)) (q (w 0xfa44358889113a 0x941ea83f507e6 0x8600f802110f2 0xccc04989fb0019) (w 0x25741b0835b0d5e 0x7fc11a402781de 0x1e9c1ae8971005f 0x191420e84230d5e)))) (q (q (q (w 0x22245c284f709e2 0x74c01383f30dfa 0x21ac1fd83db1162 0x8642fd889d0b9e) (w 0x14ec49680ef021e 0x7c1d880211152 0x4c44a80051126 0x4e0738a82800b)) (q (w 0xfc4009895d0cf9 0x861d98b448027 0x9e24a849b0469 0xd9201bc32702c5) (w 0x25c44b3403b9186 0x182c20f87a71186 0x1964380403d8622 0x12bc2cf40418afa))) (q (q (w 0x5cc41c40438ace 0x1bb402083370a16 0x12e2ba84b2808f 0x1e4a01dc55f0075) (w 0x254c3a3404d8c3e 0xe6c1828209082e 0xd601a813680a3 0x1c02029c61b0409)) (q (w 0xe941ad40598ca6 0x2b7c043405d865e 0x1f40f2405f8152 0x1b62ba842c80d3) (w 0x21e30d86550a29 0x2c52045c67f0f0d 0xd6a049c32f0742 0x107a04ec32f0742)))))) (q (q (q (q (q (w 0x27e18a84b5147a 0x32050c5330275 0x2ac466802903e6 0x1a0c20f40ab80ba) (w 0x1662be805881a3 0xd2069c7550e89 0x8cc1ac4035819a 0xcc453840cd87ca)) (q (w 0x1a9415a82d681ab 0x3660ca85751182 0x1d435384cf0301 0x5bc0d88af10172) (w 0x2e62ff823a80eb 0x37601480a901f1 0xfa406a895d1215 0x39e186867481cb))) (q (q (w 0x15c35189910391 0x123a074c61f1232 0x216a076c1810dde 0x196c51a40f988fe) (w 0xc4410680e70c8a 0x1ea453b87a712e2 0x39e30587ab0f06 0x214207dc51d05e1)) (q (w 0x232c2cb40fd8642 0x18bc2dc410b9186 0x73c06480d0821b 0x44e3658a1481a3) (w 0x45e0e780c90261 0x268c4ce895d1645 0x6600c806a8237 0x314093c3270695)))) (q (q (q (w 0x4ce17781f6818b 0x18a0a1c6c904cd 0x7440b40638d82 0x54600e881c8297) (w 0xb4a0aac5750c39 0xfac07641598c32 0x58e0be827081db 0x276a0c0c53913f5)) (q (w 0x14ec10c4195866e 0x12e1f7804a832f 0x312020c3f70081 0x1adc2c340c58d6e) (w 0x2e635d80b88343 0x13a0d2c3371015 0xfbc023404f8726 0x3661fb80d8808f))) (q (q (w 0xd120dbc6cb111d 0xf8434f41c3803a 0x72e1ef868c8393 0x142074c53d01d1) (w 0x6f43dd405187be 0x77619c81fc837b 0x332046c2dd0119 0xe6c0e440cd8662)) (q (w 0x72e1cc81ca8393 0x1b82074c3ad01d1 0x76c04f41df8a5a 0x76e10e81dc813f) (w 0x58c1d1832f0235 0x46e0be83d504ca 0x74c20e89310381 0x7761ed81638ad2))))) (q (q (q (q (w 0xcbc5c580ab0795 0xf32055c3e90dda 0x83407c40b7816e 0x7a61d089d481f3) (w 0x7de31b81fb0b71 0x4bc08f80290019 0xe840f4835906b6 0x3ac11b835c83d3)) (q (w 0x13c4357835a83fb 0x81607a857b07ea 0x1d42bc857301d9 0xb6016800c8413) (w 0x1e02107c6ed0fad 0x2e3409042138dda 0x86629784c51582 0x106a10dc3bf16f9))) (q (q (w 0xe6c0e780c706f6 0x8be079819e843b 0x73c06383e10291 0x242427f41498736) (w 0x15342ab83bf001a 0x249c5608121023e 0x1cda090c6c5098a 0x72211dc33107ce)) (q (w 0x2c620e4c30d042a 0x14bc1da8b3f08be 0x52635a8148847b 0x2d625d80b50181) (w 0x243c0df8b4d0361 0x116c4ca850d163a 0x6fe10887468363 0x17a00cc72b0031)))) (q (q (q (w 0xb1a02fc3a50016 0x24da120c9f312c2 0x91e362832f08d2 0x92637683e90e01) (w 0x92e19783a30cc9 0x6740cc806f0289 0x516377823e80df 0x66601481f10019)) (q (w 0x8fe078823706bd 0x4d209ec0f10279 0x424110424f8e3a 0x68c0d488e08443) (w 0x9560d1831c84a3 0x6120d6c1ad04a1 0x7043bc42518ad2 0x1a4434a811c84af))) (q (q (w 0x2c7c477801709c2 0x28e409b85890b3a 0x11200bc3cf0fe6 0x16241548b1f0002) (w 0x64409b8a39002e 0x1dec1e787f30e22 0x7940bd400180f2 0x182c106827a823b)) (q (w 0x7e40058aee82f7 0x45c06982508323 0x67a069c1d90192 0x16e4358406980d2) (w 0x27bc378859e833f 0x1a415e41f9896a 0x73425a840480d3 0xe6c1888016839b))))))))) (q (q (q (q (q (q (q (q (w 0x289c3c286b7019e 0x7643c6892f11d2 0x61888000802f 0x1e7c3d3817715d5) (w 0x1e84203872f0066 0x18a447840338736 0x1ddc00184bf0556 0x1c5424e801705d2)) (q (w 0x25c04488e90782 0xc8c50e87850f1a 0x1adc00e80330182 0xe6c09b813104aa) (w 0x1cbc0004003819e 0x14a40ec852b13e6 0x22241868a1c8003 0xce1f783f7113a))) (q (q (w 0x1d144f982dd0005 0xe29481d90f4e 0x5de0e780c90309 0x8fc12086451161) (w 0xadc0068889170a 0xd7c24781ff03e6 0x2e2c55d818f0afa 0xfa41e5829d0aa2)) (q (w 0x1edc12b41f38662 0x1fec09b84dd0e5e 0x1d5422387d90f4e 0x3240bbc1770eae) (w 0x56c2af81f310d6 0x100c44e8b8b0492 0x2dec44a83fb0802 0x14a40ec80b107f2)))) (q (q (q (w 0x22c430d85da8493 0x2a64258802b0546 0x2ca439f800d1146 0x21ac0f080730e6a) (w 0x134c094870107ea 0xe94055801f0162 0x172015c721023e 0xac37e88cd0332)) (q (w 0xe943908381023e 0xfe400f8249065e 0x16c458402b915e 0x21e42f8823f1166) (w 0x1b6c444826b001a 0xaec15c86370e7e 0xd7c1ad82b70c6a 0x15f455d818f091e))) (q (q (w 0xf2c5c58895003e 0x16e19885510162 0x5e41188a3105b1 0x14cc28884cd001a) (w 0x244c43c88091146 0xf8c2538889156e 0x6ec02d886b0afe 0x2e2c1988551121e)) (q (w 0x4a444a83fb113a 0x1c0420888af09a6 0xfe4058802b07aa 0x47c0cc4179803e) (w 0x1c84466805d0702 0x7c0bc832f074a 0x22bc1fc802b07aa 0x2e141f6889c8057))))) (q (q (q (q (w 0x1e9c00189f307f6 0xcc43585690e36 0x224c35b80cf16ea 0x20bcc52903b2) (w 0x3f43c2878d11d2 0xc12a83fb0802 0x1c6c3d387450ff6 0x14a40bc87010abe)) (q (w 0x1adc0678b750162 0x62a0bcc02b1126 0x1abc11385110a66 0xb5c48781bb0d46) (w 0x1c40d583c90796 0x123c006883d056e 0x15f42ba8abb1226 0x1c044358889113a))) (q (q (w 0xf541f083df07ae 0x4a4015889302f2 0x22bc05883f909a6 0x3541d788788057) (w 0x2e1412081ff041a 0x16432c88b11112 0xf2c24f848f053a 0x22740bcc3310942)) (q (w 0xfe45bd889507f6 0x62e37d863b0162 0x63e23481f114f5 0xe94466805d0702) (w 0x21ac0c58199865e 0x7c01586fb07f2 0x2e2c0ad81768317 0xfec2008403113a)))) (q (q (q (w 0x7641fc8b7b112a 0x5de2b480c90a52 0xcbc05581e900e5 0x62c0be81e102ee) (w 0x22bc1fc84d30252 0x1ce01586f90df6 0x5de1d7873f01a9 0xd5c45180a11165)) (q (w 0x1acc0bb887901f2 0x16432c88b11112 0x128424f890f091e 0x22745c583311576) (w 0xfe4094889507f6 0x21ac0cc863b0162 0x1442050c01f07f2 0x123c06a84cb0dba))) (q (q (w 0x19640dd890f059a 0xcc41e5849f0156 0xf8c44e88891716 0x104400f80a107b6) (w 0x2c41fc812900e6 0x1ce01586fb115e 0x23a449787a90001 0x1e143c688c7144e)) (q (w 0xfec200840301fa 0x224c35b80cf16ea 0x164458400180e6 0x1284444848f042a) (w 0xc7c24f8169008e 0x3045038851113a 0x225400188c30e36 0x1bec05883f90002)))))) (q (q (q (q (q (w 0x224c0678b750056 0xf12000c52900e6 0x1c2c3be80a70e86 0x289c1b383c48007) (w 0x1d8c3c2878d03de 0x1d440b28003040e 0xa7404187110782 0xc842c583c903ca)) (q (w 0x5cc02584010806 0x3c038854100da 0x11c006848f112a 0x244c32886591576) (w 0x2144358889113a 0x41f083df07ae 0x224c5ba80cf0d6e 0xac37d86f900e6))) (q (q (w 0x22bc05883f90252 0x2741d089ba8003 0x6440064003865e 0x17412384690052) (w 0x225419783a5119a 0x7cc2ba889d07f6 0x134c09483f50e02 0x7c27c80b107f2)) (q (w 0xb743d0400f8002 0x1e9c191872f13e6 0x1c042af871b13be 0x1adc13c81ad0066) (w 0x3c44985eb019e 0x147c25d80b103b2 0x18ec0bc400f8002 0x1740c782468053)))) (q (q (q (w 0x22541d2802b919a 0x4a4014889d07f6 0x2ae2014c86b07f2 0x4941c483cb093e) (w 0x2aec0ca8337008e 0x53c05a88ee8097 0xc6404b80890622 0xc8c50e89df0f22)) (q (w 0x2254025889d07fa 0x33c35b8279035a 0x76401488930bd6 0xfe4094800f0df6) (w 0x147c25d84f90162 0x3e435801f0002 0x21e4001c3f50005 0x3c1cf8b7516f6))) (q (q (w 0x424069400f90d6 0x2e2c055815b112a 0x3c000851f07f2 0x233406e805c8053) (w 0x22741fd88950e42 0xfe426981290052 0x1082025c00f02fa 0x160c3c7875d011a)) (q (w 0x1f7c3d387fb0646 0x1c6c4ef83b9035a 0x17ac35b81a1006e 0x428f84bb1126) (w 0xde2b480c9039e 0x1ea407f8447022d 0x222444a852b0e42 0x12c44e83f307f6))))) (q (q (q (q (w 0x147c1fc80370052 0x2d12014c00f0002 0x91409588b10a7e 0x1941c088b31146) (w 0x2dec43c832f02ea 0xa41c5839f16ea 0x4a400f800f02fa 0x427c83f909a6)) (q (w 0x4f42548068801f 0x34380848f01e2 0x19c02d863703f6 0x2dc0b9816b0796) (w 0x227455d8b8b0662 0xfe4269889507f6 0xfe40cc80b1003e 0x19ea014c86b003e))) (q (q (w 0x68414485910b7a 0x1d24465810b0f06 0xf14470834d0e8a 0x42419087891162) (w 0x2aec00688950356 0x222444e8913008e 0x33c35b83df07ae 0x21ac01488930bd6)) (q (w 0x13e405883f90252 0xf54000851f0976 0x3c20a84130822 0x60c00c83c08053) (w 0x157c02184dd039a 0x56c06484150e02 0x222455b88791716 0x10041ea80b107c6)))) (q (q (q (w 0x1d1446587550806 0x42408b84470ffa 0xf6c44e80ab112a 0xa41fc83e11126) (w 0x3c20880010a3e 0x35436d85f28033 0x6432a82cd021a 0x1d0c121870308aa)) (q (w 0xadc0848667022e 0x1c240998067055e 0x244c05b83cb112a 0x2e2c19880ab156e) (w 0xf8c44e88931112 0x7c01483db07c2 0x13e405883f909a6 0x10441ea80010a3e))) (q (q (w 0x245420b4001801e 0x198401c866a801f 0x3c196832b020a 0x181450885090636) (w 0x3e1888001049a 0x22f413b81d703cd 0x1a1a00cc1090b36 0x11d444e40298c0a)) (q (w 0x7644fe40378002 0x16e41d814a8097 0x1904150865f0c55 0x1ed403584350b4a) (w 0x23bc392872b0f62 0x22c2a48011008a 0x294c04f81c109ba 0x9440c4891f026e))))))) (q (q (q (q (q (q (w 0x1d543d280c90ad2 0x1ea422387a71196 0x106c3d6892f0086 0x4629481d90002) (w 0x197402284670bd1 0x98404088b30106 0x6540d28725048a 0x232438383a9070a)) (q (w 0x5444a80ff0512 0xc7c34b8699064a 0xf1409b80331472 0x214450380c501fa) (w 0x7406786b7006e 0x4443580911126 0x238c00f82730162 0x1e9c46588c30f4a))) (q (q (w 0x24bc02187a9088e 0x764000841b0f5a 0x36438040118a52 0x23c54e865106be) (w 0x6c435586af1476 0x1c9c239886b002b 0x39c44483f303f2 0x14cc45886b30c16)) (q (w 0x22bc309861508b6 0x225400780191166 0x90c46e801f0252 0x1e9c46587a511c6) (w 0x24bc3d5878314ee 0x1ea422380350f5a 0x76429480010836 0x4443c88611146)))) (q (q (q (w 0x17c006400f8162 0x268c4ce805d0462 0x22cc014888907e6 0x21e4440887b1162) (w 0xaa019c3a5065e 0xb92015c3a507ea 0x27dc0b382a70cbe 0x292c3d9874f0e5a)) (q (w 0x69c05286b3048a 0x45c45c84731446 0x3242b482510812 0x22bc25d802b10d6) (w 0xe941e180390066 0x7c094800f065e 0x25c446587550f4a 0x1ea453b84470f4e))) (q (q (w 0x106c3d6892f0086 0xc4429481d90002 0x4443c88611146 0xfb42af8a5a801f) (w 0x1c6c0df88890dda 0x33c35b8051006e 0x4443c800f1126 0x14a420d87a71186)) (q (w 0x228a007c00103b2 0x46048886b02c6 0x4201bc6451119 0x1940498889061a) (w 0xe7c5ba8b7b10f2 0x3e0008129001e 0x5bc2668145033d 0xe45734011812a))))) (q (q (q (q (w 0x14240dc82810656 0xc44126860505da 0x4619f80108073 0x1c443b1825d16bd) (w 0xc8435b8303002e 0x40e18101020a 0x5e0ec8529019e 0x28e458f81eb09dd)) (q (w 0x232c497814b0ec6 0x1e9c3d688dd1186 0x70a021c6b70f4a 0x130c51d40518212) (w 0x4ec355890f153a 0x185422d85330362 0xe400c88b3115e 0x3c1ea8129112a))) (q (q (w 0x237447388a3003e 0x29dc3d288e30486 0x107c3d48447006a 0x14a443c83110002) (w 0xcc015405f83b2 0x1e9c4b8805f0057 0xc44473841f1146 0x2c4048887903b2)) (q (w 0x22ca02fc0010252 0x42401c88af0d42 0x29dc3d288e311ba 0x4188841f0f52) (w 0x22c435981c480cb 0xe9401980cd115e 0xc42568065112a 0xd409b859f0846)))) (q (q (q (w 0x25c4223892f09ba 0x1e9c3d487ad1196 0xc44451841f01a2 0x455b887911ce) (w 0xf8c44480c9039e 0x21ac2b48529001e 0x116c00a403380be 0x22bc45985330c2a)) (q (w 0x4a444a80190072 0x228c00f83d91112 0x238c12188dd11ce 0x111c01a8a770f4a) (w 0xf54188841f0f52 0x2c429481d90002 0xf6c435809110f2 0xac0078033113a))) (q (q (w 0x228c20f87a712e2 0x21e40ec88e70622 0x21ac00081290122 0x3c019889d07b6) (w 0x6ac076800c802b 0xd3200cc09502aa 0xaa410381ed00b6 0xc0c00b80790ef6)) (q (w 0x6445886b7062a 0x22241eb889d0082 0x414028832107be 0x33c0ec80010386) (w 0x2c41f0886b0a52 0x5e00a8893001e 0x1c8c2c48b5b0089 0x10c38581af0fe2)))))) (q (q (q (q (q (w 0x97451c8137040e 0x232c223892f0ec6 0x1e9c3d487ad1186 0x4040828017083e) (w 0x419081c300a2 0x14a40ec86b7019e 0x2c402080191162 0xf7c44483d7113a)) (q (w 0x5444983e110d6 0x1b640244017801e 0x4422f800d036e 0x10400c80951652) (w 0x1e8c13080b10fd2 0x752008c3a9003e 0x254008811f06fa 0x11c05887e90752))) (q (q (w 0x123c2ae80748023 0x1f2c0248651001a 0x71407d855f0336 0x4a400888af0b1e) (w 0x10400c88b1012a 0x65419b88790752 0x1c52008c0b10fd2 0x167c2ce888314a6)) (q (w 0x14a40ec83030cde 0x1f643fe87e90106 0x6445885e30cba 0x238c122801d0082) (w 0x1e8c13088b30faa 0x1f7c27183c501fe 0x21ac06786b70022 0xf5c44e801f07c2)))) (q (q (q (w 0x5c44a88790752 0x224c05883df1112 0x107c00783d5002a 0x225400887df0f5e) (w 0x1adc0678001002e 0x22240ec83d7113a 0xf541f0886b07be 0x4600780151126)) (q (w 0x18ec3d3803b0f95 0x844188803d083e 0x14a400c88b10022 0xf54000804103b2) (w 0x21ac05886b7019e 0x22741ef888907c2 0x3c00a889307ae 0x4610b8b5e8003))) (q (q (w 0x29f444483e310d5 0x233402e836d044a 0xe7c5ba8b7b10f2 0x600783d50002) (w 0x3e20d88df02a1 0x130200ac22111a1 0xfec00740178a5a 0x2d141a181228033)) (q (w 0x14bc1d7891916ae 0x5e49780168057 0x822019c5730875 0x6201ac3eb067e) (w 0x8a402940398212 0xf620181c68077 0x121a021c1a300a9 0x11633c867b0c46))))) (q (q (q (q (w 0x267a023c3fb1515 0xd2024c53b1662 0xc240bd403581c2 0x14e2978b0680a3) (w 0x8629a86c30041 0x22a402ac00110ad 0xcbc1d089d080b7 0x74c1f1842080bf)) (q (w 0x2ec34b85c880cb 0x26a034c3470692 0xccc4d4406b8d82 0x1ce19780ae80db) (w 0x8d203ac1211631 0x1e632482c90932 0x502040c439091d 0x2242041c33501c6))) (q (q (w 0x5cc0ce806f00e2 0x21642e886280df 0x226100820b1191 0x1c5a045c0bf024d) (w 0x280c247408d8c32 0x25e5168449011f 0x108204dc071045d 0xe0a04ec1d307c2)) (q (w 0xcbc00581150d1e 0x3dc1b0400b8746 0x29542228b6a813f 0x1da050ca2d02aa) (w 0x272052c09702e6 0xfdc367409d8622 0x2ae1fb8904814f 0x2af2057c29b14e5)))) (q (q (q (w 0x16bc2e140b18196 0x177422f40b58466 0x3062d688b2816f 0x9b2062c5ef1165) (w 0x1b2445940c98bba 0x33636388b28197 0x22ca067c5b51165 0x116c45940d18bda)) (q (w 0x3664ca88b281a7 0x22ca06eca9b1165 0x26b445940e7967e 0x3c651d88b281db) (w 0x22ca07cc1751165 0x94c45940fb94c2 0x4060a188b281fb 0x22ca082c64b1165))) (q (q (w 0xe44459410b8f92 0x45e0f188b2821b 0x22ca031c0631165 0x1ac459411f83ea) (w 0x1ce2ee807280d7 0x2a090c5dd03ed 0xfec176400b8bba 0x14ec0a941238652)) (q (w 0x49e4b285c0824b 0x33626280cd0d61 0x4ae32685af0405 0x1ac2099c3ef1209) (w 0x32e06780cb0672 0x2962b884890149 0x4de1d1832f03f9 0xec4362811500e5)))))))) (q (q (q (q (w 0xccc01684f280e7 0x14ec1ad83610d5e 0x4561d8895d01de 0x255a042c1190109) (w 0xe841ae413b8a7a 0x1a74073413d865e 0x158c49c40e7821a 0x24bc12a84911176)) (q (w 0x8741a3878d144e 0xc5429681d9018e 0x9c49c410d8606 0x124402581a90a86) (w 0x234c3d48131163e 0x1e2c4638a27125e 0x14b40ec83470f1a 0x2722013c303062a))) (q (q (w 0x124459e84950936 0x12e258852d163e 0x1fec47189710185 0x22bc22b804b0ff2) (w 0x15ec01380bb16aa 0x76400e810d10d6 0x1ad418183150c06 0x197433940278b46)) (q (w 0x12c4013863d1486 0x2c62013c6b50c06 0x197457040c38432 0x49a086c5a30c7a) (w 0x25c4148866d0116 0x1fec12182cf0f1e 0x43402587f9100a 0x30c45784570206)))) (q (q (q (w 0x168c0138207042e 0x76400e85bb0d6a 0x118c05b88570a5a 0xc0c18a86030962) (w 0x19740b08938804f 0x8e458781070f82 0x14b400e84570596 0x12e06386030962)) (q (w 0x12c457852f00e9 0x15c4107889d0646 0x108c222886b0a82 0xec04380ab0b42) (w 0x186c27d86550b66 0xc0c43c80271162 0x76402d83150622 0x9e23180b710ae))) (q (q (w 0x1ad450e80c70add 0x1c3c022889d0fda 0x126c32e85430426 0x19ec33c8b1f0c76) (w 0x1eac3d68783125e 0x9c05784210abe 0x16c0ec84d31112 0x180c25888570a5a)) (w 0x4f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,696345),(1,100617462030493),(2,1253494),(5,74355690229874573739974759),(7,18740564065547416613683222),(8,1787984580960362514),(9,828761848849604761),(10,19275591006346104293335960376427356180),(11,583971069606190492941495433760641724391444),(12,18136064262251954607226902),(14,974901),(15,247),(16,125908511170713),(17,69218973125754596944683156),(18,103366241099929),(19,45942981503430854711877676),(20,13134545706773861736489),(21,74356870965618177687756952),(22,108312969625746),(23,13134824933800324931652),(25,66196547783655892404306060),(26,7859155243648880410771),(27,31435797935129351594287133),(28,215419702899918419787054841881),(30,11806186453941772083225),(32,137452712206493),(33,84628054283738580041015304),(35,11437445228900892729385),(36,4990037327539273413441589819375748),(38,118760746180777),(39,1333122118241820708),(40,10920927385987764789286),(41,120960709206212),(42,1245269),(44,1126025814682861725),(45,1736856),(46,103366375415956),(47,1031424932129874068),(49,108862993883238),(50,1441182670305730589),(51,1108009767241474229),(52,3969951909772648927337439565006468876316614692),(53,110513066549350),(54,846776247359135892),(55,66499000599488435286417556),(57,55315034725419424976887911),(59,544755279439118144216222564484),(60,7221280614359363798183568682098724),(64,1053962173867958469),(65,534854480019712089810678390931),(66,4381495706021814930979194659872912),(68,32039854976019254292553746),(69,93091568025198314593132563),(70,1031441426146427028),(71,1053959424484868244),(72,12148088989),(73,100617462063273),(74,102815948365981),(75,69219120699708835888267397),(77,66498779238551853317988485),(78,1441182670641242141),(79,7859159753297432445061),(80,69219120699700038788685972),(82,567042734540487821797209907348),(83,1126019767905656989),(85,1126029663510306973),(87,27808540806889205804695584),(88,93091014604860055328333829),(90,1058471819668267181),(91,13423403111),(92,31133566489239492302782484),(96,15369789542),(97,8412683688642851946648),(98,9076870068534930620518),(100,783718705347706983),(101,1126015367845797990),(102,9224389968582357172326),(103,15235047526),(104,131406874861670),(105,118210990497894),(106,102816686710948),(108,7969961829224621981798),(109,828761848245592211),(110,7969961824275611672678),(111,16624611794784794387357705),(114,1031427131354554521),(115,8449563658843489247334),(116,8412670171245624762521),(118,1062977070777794662),(120,9076852054136421138534),(124,100616656617574),(125,8707854114019230580838),(126,1071974921096470630),(128,1044943977483362406),(130,1108014715043725414),(133,828762947690086502),(135,117110539198617),(137,7932928714643804045465),(138,117110606307481),(139,1031433178534183014),(141,837770146273009693),(142,3813553566939491038209859935928460),(143,1108000969604751462),(144,125359560679527),(145,3800295021801973817376),(146,7859141725702904266900),(149,129207985938633),(150,19275023022122803769221660138811850760),(151,846777897163497635),(153,1126029663510421661),(155,1031424932129742981),(156,2056341),(157,1108011415904911513),(158,824258248953856148),(163,1044961020786016419),(164,3726521556306353168409),(166,27808540806890305584734240),(172,1062975420906512585),(174,703177749821822150881258446868),(175,7859159753297432486053),(177,3136275289392309207069),(191,12986904188643291930645),(192,959382182840967301),(195,120411020501140),(198,99517748977817),(201,3252549),(203,117110136348825),(217,842274297536028825),(218,6936804533563640979589),(221,1826971),(222,4056954869442607325415189937070228),(223,762606126775075621590708461588),(224,1585317652074143776),(228,454892702442692633),(229,238715522013986836),(232,108205022599511317783584838),(237,74357387366366950144155811),(238,3136275289392242098205),(239,423378500704346137),(258,972894629849899165),(269,8117540287063797440674),(282,13134568226422339960868),(285,959369537115160733),(286,567041525614722247615321538712),(289,3383639),(293,968378385771700377),(295,17281748935912820717348933904443293704),(300,84627500849882924891447316),(311,202316918104109),(315,11437260579666835849238),(318,107900466539568310081847304),(319,8560320691077555454115),(327,93696104703966975753502742),(335,1477220814649892889),(338,9076870068534930358374),(351,4746549368930806831902675183091852),(368,619044377030187124733630783666),(384,26598581879527857667121157),(387,742796666782169733297973993489),(427,35062649252997782615466025),(451,2056408),(462,14362271847),(478,9076775468200858394777),(479,990910679573217413),(480,215507366297616),(544,8117540287063193190533),(546,1053968221517553861),(547,3449113),(573,70126146975197199200444552),(584,1585317651268501529),(625,3547417),(629,1031448572636504228),(637,2056421),(651,217895582867772674451313967112),(658,454910296507916329),(661,1441184869865857049),(674,1585317101982449691),(677,846777897163530403),(679,11363716799950899028004),(717,93694961032856553415655449),(729,1044961022799356073),(743,1108011416710193305),(745,1031445275242807497),(763,117110136389781),(786,1657384043480162352),(818,7932955736791659724953),(826,13577299091390623776813),(870,1126020867752951981),(874,117112149655684),(881,100617461932185),(882,732891939054749633958316810245),(899,216056316706820),(900,14362787959),(904,217706389553168),(912,104465887043734),(918,213858098855952),(922,9076653869361651851427),(923,7859159751647963676829),(925,3219733),(927,99517145063570),(938,3416349),(941,3514653),(953,3547433),(954,3186987),(958,16624427273292065200537604),(961,3481969),(967,3547445),(983,3547457),(992,3449161),(994,9076626847213796245663),(998,217710416576588),(999,11806195462790361489449),(1006,99516675203221),(1033,15638241382),(1042,65893984296366659362726035),(1069,1333105624627839001),(1119,13208337187768711438383),(1121,3416373),(1122,1031425481885761709),(1123,3449141),(1126,103366375415972),(1127,15705284821),(1128,93091568025198314727579668),(1129,3481957),(1134,3383607),(1135,2629943),(1137,3383655),(1143,21762362033678585266511876),(1154,1126029663510429853),(1159,100065961246871),(1160,99517815996548),(1161,9224227824150619988131),(1166,1441185968840581145),(1168,74355727132375418508853392),(1170,959370087072440467),(1175,3514721),(1180,3911115109377417396240),(1194,18135953568272864036257812),(1198,846777897163366547),(1199,3416365),(1205,990912329042010260),(1208,3416421),(1231,68916741670855888258367620),(1233,101167217877155),(1237,99517413482644),(1248,1022438076189417620),(1259,8707894644216182374533),(1269,99135754527523827993837585),(1273,1441184869865881625),(1276,71946574860353840919886549875855400968),(1278,11806195463339915870233),(1279,8560320698775009304709),(1281,120410819035284),(1287,117651435364375),(1292,1261048030589820948),(1302,129207985995964),(1303,1441256887877500960),(1305,7859263336088862007444),(1307,12685058076),(1319,18135953568269015745560596),(1335,11806195462790361358361),(1338,8449455562006669402260),(1339,3449129),(1348,99517816127620),(1356,100617461989524),(1359,3300845157807538460593964552411111255259291656),(1364,267426182052018772935702847529),(1376,122060220833990),(1378,32644834381159180989235225),(1383,990910679572963476),(1390,16783288479585856710620094892066676758),(1420,968391031162060952),(1423,1585318751787098144),(1431,1108013065977798840),(1432,1108002619811889321),(1438,3911137633424881598480),(1442,1108011416911544489),(1444,846786653983304383377491697686),(1450,120960709206164),(1460,25390246441303525124358148),(1464,534854479687616651637969551493),(1466,12080062489),(1468,13134604257418516668452),(1469,12214280217),(1474,1409073),(1480,1603338098971156525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1792481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x10dc22b89eb1679 0x1f345608193115e 0x18fc33085810a86 0x19ec33c8b1f0c8e) (w 0x1f043c1892f1722 0x1ea43d587ad12e2 0x14ac05783010f4e 0x12c43018027061a)) (q (w 0x2dd4231852d016e 0x76402d84d30682 0x9e00e800510ae 0xee09588cf02b1) (w 0x194c2e984c7091d 0xee095803b0df2 0x12bc00d820716d1 0x1ad433d85c116f2))) (q (q (w 0x2252022c5fd0b46 0x6fc4688879009a 0x18ec055886b018e 0x2e440458889008a) (w 0x1eac46189710f06 0x76426984210f4e 0x1ad44518537070e 0x15142b18184808b)) (q (w 0x1e3449c875b125e 0x31c0a488d10806 0x18f433880ab10d6 0x1ad40ec863b0c86) (w 0x4b2025c303062a 0x23bc383877d017e 0xf400d82070782 0x234c3d485c116f2)))) (q (q (q (w 0x168c35a878b118e 0x3a00dc3210bfa 0x81c388877d0806 0x22c2a780b10022) (w 0x2254190804b0036 0xc441818879009a 0x1ad40228b85062a 0x2dd41c3803b1162)) (q (w 0x14dc42b81d90682 0x1402d80271146 0x3cc037400f803a 0xd4328848f001a) (w 0x4cc2bd8041012a 0x222444e886b0dda 0xf541ef83d707c2 0x1402d800f0023))) (q (q (w 0x4402d400f803a 0x5a008c01d000a 0x1ea43d688a3088e 0x27f407f852f01b2) (w 0xe41fd8019115e 0x47c065889d112a 0x22c200bc01f03b2 0x21e40ff821509d6)) (q (w 0x22245c281cb12aa 0x5c26384e9014e 0x3cc070800d019e 0xd045ba80bb0272) (w 0x40408b401983b2 0xec409845d00c6 0x1a429b88a28037 0x1e0c10a864504de))))) (q (q (q (q (w 0x1e9c3d588c312e2 0x2222013c6b50a56 0x6c4588027014e 0x3ea01ac57b10ae) (w 0x1bcc37b853708ba 0x14dc227403d870e 0xd4244896b1406 0x15ec5aa803d0036)) (q (w 0x113c06080f0806b 0x2252020c489091a 0xcfc19d889d0072 0x222401388b08073) (w 0x10401c80a705c2 0x13c429b86d908ba 0xd400684c909ea 0x22bc00f885703b2))) (q (q (w 0x16c2bd8b55007a 0x3c431680ec806b 0x304224845d018a 0xafa020c03b1026) (w 0xb408e807d0132 0xcc0ce8a0302da 0x194403880a70136 0x9c44483f70156)) (q (w 0x1c00480411162 0x645aa803d006a 0x215c1a08b750af6 0x7c00e800500b6) (w 0x293a003c011001e 0x225407c88790422 0x21ac06386b5002a 0x132401c86b08013)))) (q (q (q (w 0x215c00d8041001a 0x304457801f00b6 0x148c00488b109f6 0x2642b81d9115e) (w 0xfec2af814d1111 0x8f444e8b550b66 0xcec19f80ad112a 0x228c29681d900b6)) (q (w 0x1be4076401590ae 0x5400683bf0892 0xec40980c1019a 0x16c2978387098a) (w 0xbec11382d8802b 0x2744f9806110f2 0x231c3ad87a90312 0x41418f834b0f1a))) (q (q (w 0x15c437c86fd091e 0x7641df855f0aee 0x3644cf4019818e 0x6e26280ad0166) (w 0x14bc06980dd1631 0x1e3c4688894804f 0x2c7c43c880501fa 0x2a4288858103be)) (q (w 0x30c4cf852d01a2 0x6c35880271146 0x7244448019001a 0x5c00a88b10d6a) (w 0x24262852f070e 0x2dd4003886b018e 0x16c42b81d90682 0x3c00f801d000a)))))) (q (q (q (q (q (w 0x15ec05040078022 0x3e1c98aa88013 0x36a004c0090149 0x7c40644011845a) (w 0x10cc0c987cc802b 0x28b402c848e802f 0xc3430480368033 0x22a429288788037)) (q (w 0xd72013c1970122 0x13dc3578423005e 0x3bc29d86fd09e2 0x25c400d88a9022a) (w 0x9bc013882b10d6 0x22c445186090c8a 0xd840ee8a368037 0x227411b80eb07f6))) (q (q (w 0xccc198800d112a 0x2d22013c335065e 0x199407f88af073a 0x39444e402d8706) (w 0x90c016889507f6 0x58c0e083f90ff2 0x21ac1f181d30ad2 0x22a42938027031a)) (q (w 0x9e186801f0b9e 0x34016c9a31111 0x7c5a2800b004e 0xfe40b1400b826e) (w 0xd7409f8721061a 0x46c2e788a91146 0x7c1de86e310d6 0x9e19788c51112)))) (q (q (q (w 0x88c11680730019 0x228c0058027026e 0x2e00f85cf01ce 0x1f3a013c07b0109) (w 0xe4c1fd804711be 0xdcc20180de805f 0x42019c39304ee 0x1c240024011875a)) (q (w 0x27fc00640218042 0x3bc1ae86ad0666 0xd6008822d075a 0x3413f805708f5) (w 0xeb401a8021026e 0x4630d8011045a 0x441f9801b1111 0xccc0068181004a))) (q (q (w 0xeb451980db06ba 0x7c024402181de 0x3bc51980210456 0x6a010c011075a) (w 0x8400880e9075a 0x861f988888023 0x154008c0250022 0xfa40af80d4804b)) (q (w 0x1cfc04f800c806b 0xaa01bc925025e 0x23742cd88af003e 0xfec1948a6f0f4a) (w 0xd41fa889d10d6 0x22a45bd8895006e 0xebc0088857004a 0x9400180f8804b))))) (q (q (q (q (w 0xc343228ac48007 0x1cd445183f90c12 0x38c006801f1662 0x22a401b83d501ee) (w 0xe8400888570002 0xae01280931112 0x115c47181d10701 0x22bc1ce882907f2)) (q (w 0x19142978625158a 0x228c0418609061a 0xf54197801f1662 0xc0498889006e) (w 0x4f439f83a11466 0x445480250056 0x76a001c01110ae 0x3dc071800d003e))) (q (q (w 0xdc00188b100be 0x941d080011152 0x62001c01110ae 0x2627d83ef0012) (w 0x2a7a008c01d051d 0x6644a832f074a 0x2ec5aa88af0212 0x3fc2238a771432)) (q (w 0xf8c03285170f52 0xc141cf803f003e 0x764296800310f2 0x42453b8018803b) (w 0x108428b87a901fe 0xc43c839f003e 0x7fc56e88b08033 0x225411d80090212)))) (q (q (q (w 0xf541ec805d113a 0x3d45aa88af0032 0x14b40ec801d10d6 0x21e4182839f007e) (w 0x1b454440098006 0x233c05a84ed14ea 0x19541f989d70e02 0x4a00cc23309f6)) (q (w 0x74c42b886b0762 0x152c006401383b2 0x35a00ec95d036a 0x28c088873d0e76) (w 0x215c1d8801a804b 0x149445480090037 0x16ec1f986fd1112 0x26003889308c6))) (q (q (w 0x4543b9885b10ad 0x9bc10688a9106a 0x13f4012402b8a4a 0x167402189f902fe) (w 0x286409a86e5053e 0x1f04497891d0842 0x20cc3d784e30ee6 0x12c43048835105a)) (q (w 0xe7c296803f0622 0x7fc54c8894804b 0x286442d89f90176 0x1ebc2718773123a) (w 0xd6296803f0622 0x14c56e84fd115d 0x167421185bf0abe 0x201414f84710922))))))) (q (q (q (q (q (q (w 0x9433d80350f8e 0x215c01f852d073e 0x12c430484d3022a 0xac44480130622) (w 0xec400e40259126 0xac444802500b6 0x2600380091126 0xc003c0071125)) (q (w 0x25a012c00910f2 0x4ec005402b81ee 0x9f2005c6c50746 0xb43008029041a) (w 0x55c06480310622 0x91443c853d00d6 0x22bc05c810a8053 0x6f429a80bb0fba))) (q (q (w 0x1fc01488a3004e 0x1ec08c89210e42 0xcbc36287c5048a 0x9e1d1800b1162) (w 0x9c45480ef0249 0x1ec08c86c51242 0x228a013c3a3065e 0x1435d806b0012)) (q (w 0x21e400588af1162 0x10341f488cc800b 0x92c08982f5002a 0xe8c197806b000a) (w 0x944514005804e 0x16002800b1162 0x2340118353165d 0x23a004c6190a6e)))) (q (q (q (w 0x1cda005c57b145a 0x11142e881711222 0x3d4015800b00ee 0x24142bd8a2d00b2) (w 0x20427a400b89f6 0x5635386e90dd6 0x8e2cf85430b39 0xe7c0ec8311015d)) (q (w 0x148c12740278a5a 0x42418880130066 0xe5c12686bd115e 0x1a1450783728053) (w 0x23741cb86bd06ae 0x283c008402b849a 0xac44480291126 0x93445f88dd072e))) (q (q (w 0x46471860b0b46 0xa62bd80f509ed 0xf42016c3090ce9 0xc619880670242) (w 0x2222019c2311111 0x26ac4444035843e 0xe64128888806f 0x222201dc9131111)) (q (w 0x64444403d8d9a 0x7600e88888033 0x2a009c0131111 0x17dc220400b8582) (w 0xfe29b821b0daa 0xce07b803316e1 0x29dc01c87a9145d 0x7fc091804f113a))))) (q (q (q (q (w 0x15dc467835f020a 0x1b54006803f066a 0x1740c38037112a 0x215c1cf8013003e) (w 0xc43c8311022a 0x9445185370066 0xde01080191162 0x107c28880110f49)) (q (w 0xc41fc890f0376 0x33c091889d0076 0xe7c009801f0d62 0x21e4188811510ae) (w 0x225419983870006 0x38c0068035119a 0x228c29b8033006e 0x8400c88b1004a))) (q (q (w 0x131c273803c801b 0x14dc1c38037001a 0x6445880251146 0x8400e400d8042) (w 0x36006805b0762 0x222002c0051129 0x5741564011817a 0x1dd439680bd0ac6)) (q (w 0x189c3d98b69002e 0xc1c21982e303da 0x8d4028802d058e 0x191413786e500f2) (w 0xf8c000820d0c16 0x1e9c4b8895f0eaa 0x1eac3c187a914ee 0x6184839f00ca)))) (q (q (q (w 0x2cbc2fb8355028d 0x2630c8009087e 0x8c2b5863f0021 0x14b4312825910b6) (w 0x228c30784b1004e 0x24bc00088b10012 0x1eb42238a770f06 0xf8c03287a90f56)) (q (w 0x16c0068309003e 0xc43c839f0252 0xfd4005400183b2 0xac1524009801a) (w 0x8d431681f1100e 0x108c04086db06be 0x61c4e08acf120a 0x5401f8029040a))) (q (q (w 0x2d5445188950a6e 0xfd42bd802500ba 0x22c4106860b0c8a 0x443580f50012) (w 0x7c001887900b6 0x2ba000c129001a 0x21ac1f181d30ad2 0x149c017889d0366)) (q (w 0x173c45180e71152 0x34184801f0276 0x21e400283930762 0x2600088570006) (w 0x3400480010035 0x227408788a88017 0x3c1ab83fb0d66 0x22c4322800b00d6)))))) (w 0x215c00283930012 0xc43c800d0002 0xe 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h63 h124 h126 h128
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u122 := (R u126 (R u124 (R u121 Z2973 121) 124) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u32 := (R (R (R Z4078 u63 63) u96 96) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u48 := (R (R (R Z4152 u63 63) u112 112) u127 127)
  have u56 := (R (R (R Z4164 u63 63) u120 120) u127 127)
  have good : Claims4 f s1792481 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,Z865,(R u32 Z1558 32),Z2651⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4005,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z995,Z1868,(R u57 Z2916 57)⟩,⟨Z496,(R u56 Z1189 56),Z2191,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z671,Z1389,Z2382,Z3534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R (R u32 Z1632 32) u64 64),(R Z2696 u120 120)⟩,⟨⟨Z387,Z4108,Z387,Z387⟩,Z1027,(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨Z538,(R u57 Z1239 57),(R u48 Z2228 48),Z3341⟩,⟨Z705,Z1422,Z2488,Z3610⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3866,(R Z162 u3 3),(R Z162 u3 3)⟩,Z915,Z1753,Z2760⟩,⟨Z444,Z1076,(R u57 Z2076 57),(R u124 (R u121 Z3027 121) 124)⟩,⟨Z579,Z1288,Z2276,Z3427⟩,⟨(R u71 Z751 71),Z1470,Z2562,Z3654⟩⟩,⟨⟨⟨Z247,Z3968,Z247,Z247⟩,Z952,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u56 Z2813 56)⟩,⟨Z473,(R u7 Z1146 7),Z2141,Z3105⟩,⟨Z609,(R Z1340 u122 122),(R u48 Z2330 48),Z3479⟩,⟨(R (R Z807 u96 96) u112 112),(R u32 Z1512 32),Z2615,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z875,Z1590,(R u56 Z2659 56)⟩,⟨⟨(R u7 Z340 7),(R (R Z4016 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1004,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨Z503,(R u56 Z1195 56),Z2198,Z3320⟩,⟨Z678,Z1393,(R (R Z2408 u39 39) u63 63),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,Z1726,(R u37 Z2719 37)⟩,⟨⟨(R u65 Z415 65),(R (R Z4139 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1044 u5 5),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨Z546,(R u57 Z1248 57),(R u48 Z2236 48),Z3372⟩,⟨(R u7 Z722 7),(R u124 Z1429 124),(R u57 Z2499 57),Z3616⟩⟩,⟨⟨⟨Z179,Z3881,Z179,Z179⟩,Z921,Z1758,Z2772⟩,⟨Z453,Z1102,(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨Z589,Z1310,(R u37 Z2291 37),Z3436⟩,⟨(R u48 Z765 48),Z1494,Z2566,Z3661⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3975,(R Z269 u5 5),(R Z269 u5 5)⟩,Z961,Z1831,(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,⟨Z479,(R u71 Z1161 71),Z2152,(R u126 (R u121 Z3136 121) 126)⟩,⟨Z626,Z1359,(R u48 Z2342 48),Z3508⟩,⟨Z811,(R u126 Z1533 126),Z2620,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,(R u32 Z1607 32),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z364 71),Z4028,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1012,Z1905,(R u57 Z2924 57)⟩,⟨(R Z519 u3 3),(R u56 (R u32 Z1200 32) 56),Z2219,Z3325⟩,⟨Z690,Z1397,(R u48 Z2437 48),Z3572⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,Z907,Z1732,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),(R (R Z4157 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1053,(R u56 (R u48 Z2028 48) 56),(R (R u121 Z2945 121) u122 122)⟩,⟨Z569,(R u121 Z1268 121),Z2253,Z3385⟩,⟨(R u71 Z736 71),(R u124 Z1436 124),(R u121 Z2523 121),Z3620⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,Z932,(R Z1762 u97 97),(R u126 Z2788 126)⟩,⟨Z457,Z1121,(R Z2112 u97 97),(R u128 (R u124 Z3085 124) 128)⟩,⟨Z594,Z1314,(R u101 Z2310 101),Z3443⟩,⟨(R u48 Z771 48),Z1498,Z2586,Z3668⟩⟩,⟨⟨⟨Z290,Z3983,Z290,Z290⟩,(R Z969 u67 67),Z1844,(R u56 Z2875 56)⟩,⟨Z483,(R u71 Z1169 71),(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨Z632,Z1364,(R u126 Z2361 126),Z3514⟩,⟨(R u65 Z840 65),Z1543,Z2642,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,Z891,(R (R u32 Z1628 32) u64 64),(R u124 Z2687 124)⟩,⟨⟨(R u71 Z368 71),Z4056,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1021,(R u37 Z1912 37),(R u57 Z2928 57)⟩,⟨Z525,Z1220,Z2223,Z3333⟩,⟨Z701,(R u32 Z1405 32),(R (R u48 Z2458 48) u64 64),Z3579⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,Z911,Z1749,Z2748⟩,⟨Z436,Z1064,Z2064,Z2999⟩,⟨Z573,(R u121 Z1276 121),Z2264,Z3401⟩,⟨(R u71 Z745 71),Z1461,(R Z2537 u97 97),Z3644⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3960,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z943 u3 3),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u126 Z2799 126)⟩,⟨Z467,Z1128,Z2135,(R u128 (R u124 Z3095 124) 128)⟩,⟨Z598,(R Z1336 u122 122),(R u101 Z2317 101),Z3455⟩,⟨(R u48 (R u32 Z777 32) 48),(R u32 Z1502 32),(R Z2592 u122 122),Z3710⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z3998 u63 63) u127 127),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z991,Z1860,(R (R u56 Z2884 56) u64 64)⟩,⟨Z488,(R u71 Z1175 71),Z2170,(R u128 (R u126 Z3198 126) 128)⟩,⟨(R Z647 u69 69),Z1378,Z2373,Z3521⟩,⟨(R u65 Z853 65),Z1553,Z2646,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,Z866,(R u32 Z1559 32),(R u56 Z2653 56)⟩,⟨⟨Z334,Z4008,Z334,Z334⟩,Z996,Z1869,(R u57 Z2917 57)⟩,⟨Z497,(R u56 (R u32 Z1191 32) 56),Z2193,Z3317⟩,⟨Z674,Z1390,(R u48 Z2383 48),Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1712,(R u37 Z2703 37)⟩,⟨⟨(R u1 Z389 1),(R (R Z4113 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1028,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨(R Z540 u67 67),(R u57 Z1242 57),(R u48 Z2230 48),Z3351⟩,⟨(R u7 Z713 7),Z1423,(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3867,(R Z163 u3 3),(R Z163 u3 3)⟩,Z916,Z1754,(R u56 Z2765 56)⟩,⟨Z446,Z1088,(R u57 Z2080 57),(R u124 (R u121 Z3028 121) 124)⟩,⟨Z580,Z1300,(R u37 Z2278 37),Z3432⟩,⟨Z758,Z1471,Z2563,Z3656⟩⟩,⟨⟨⟨Z261,Z3971,Z261,Z261⟩,Z954,Z1818,(R (R Z2832 u39 39) u63 63)⟩,⟨Z476,(R u7 Z1148 7),Z2143,(R u57 Z3123 57)⟩,⟨Z618,Z1341,(R u48 Z2333 48),Z3498⟩,⟨(R (R Z808 u96 96) u112 112),(R u32 Z1514 32),Z2616,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,Z1591,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z341 7),Z4018,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1006,(R u101 Z1892 101),(R u57 Z2921 57)⟩,⟨Z509,(R u32 Z1196 32),Z2205,Z3321⟩,⟨Z682,Z1394,Z2421,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,Z1727,Z2722⟩,⟨⟨(R u65 Z418 65),Z4141,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1046 u5 5),Z1957,(R u121 Z2942 121)⟩,⟨Z549,(R u57 Z1250 57),Z2238,Z3373⟩,⟨(R u7 Z723 7),(R u124 Z1430 124),(R u57 Z2503 57),Z3617⟩⟩,⟨⟨⟨Z181,Z3939,Z181,Z181⟩,Z922,(R Z1759 u97 97),(R Z2778 u62 62)⟩,⟨Z454,Z1106,(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨Z590,Z1311,(R u37 Z2296 37),Z3437⟩,⟨(R u48 (R u32 Z768 32) 48),Z1495,Z2567,Z3663⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3979 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z964 u67 67),Z1839,(R u56 Z2862 56)⟩,⟨Z480,(R u71 Z1163 71),Z2158,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z628,Z1360,(R u48 Z2344 48),Z3509⟩,⟨(R u1 Z814 1),Z1534,Z2630,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,(R u32 Z1608 32),Z2676⟩,⟨⟨(R u71 Z365 71),(R (R Z4033 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1017,(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨Z520,(R u56 Z1201 56),Z2220,Z3327⟩,⟨Z694,(R u32 Z1399 32),(R u48 Z2439 48),Z3574⟩⟩,⟨⟨⟨Z152,Z3831,Z152,Z152⟩,Z908,(R Z1734 u33 33),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z427 65),(R (R Z4161 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1054,(R u48 Z2029 48),(R u57 Z2954 57)⟩,⟨Z570,(R u121 Z1270 121),(R u124 Z2257 124),Z3386⟩,⟨(R u71 Z739 71),(R u124 Z1440 124),(R u121 Z2525 121),Z3632⟩⟩,⟨⟨⟨Z185,Z3948,Z185,Z185⟩,Z935,(R Z1763 u97 97),(R u126 Z2796 126)⟩,⟨Z459,Z1123,Z2117,(R u124 Z3086 124)⟩,⟨Z595,Z1325,(R u101 Z2311 101),Z3446⟩,⟨(R u48 (R u32 Z774 32) 48),Z1499,(R Z2588 u122 122),Z3670⟩⟩,⟨⟨⟨Z291,Z3987,Z291,Z291⟩,Z970,Z1846,(R (R u56 Z2880 56) u64 64)⟩,⟨Z484,(R u71 Z1171 71),(R Z2167 u122 122),(R u128 (R u126 Z3186 126) 128)⟩,⟨Z635,Z1365,Z2362,Z3515⟩,⟨(R u65 Z843 65),(R u126 Z1544 126),Z2643,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,(R (R u32 Z1629 32) u64 64),(R u124 Z2688 124)⟩,⟨⟨(R u71 Z369 71),Z4057,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1022,(R u37 Z1913 37),(R u57 Z2929 57)⟩,⟨Z529,(R (R Z1232 u96 96) u120 120),(R u48 Z2224 48),Z3335⟩,⟨Z702,(R u32 Z1406 32),(R (R u48 Z2459 48) u64 64),Z3589⟩⟩,⟨⟨⟨Z159,Z3840,Z159,Z159⟩,Z912,Z1750,Z2753⟩,⟨Z440,Z1067,(R u57 Z2067 57),(R u57 Z3013 57)⟩,⟨Z574,(R u121 Z1277 121),(R u124 Z2265 124),Z3413⟩,⟨(R u71 Z746 71),Z1463,Z2541,Z3651⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3961,(R Z189 u67 67),(R Z189 u67 67)⟩,Z945,Z1799,Z2806⟩,⟨Z469,Z1129,Z2138,(R u128 (R u124 Z3096 124) 128)⟩,⟨Z599,(R Z1337 u122 122),(R u101 Z2320 101),Z3456⟩,⟨(R u48 (R u32 Z778 32) 48),(R u32 Z1503 32),(R Z2593 u122 122),Z3712⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3999,(R u71 Z320 71),(R u71 Z320 71)⟩,Z992,Z1865,(R (R u56 Z2885 56) u64 64)⟩,⟨Z490,Z1182,Z2183,(R u128 (R u126 Z3199 126) 128)⟩,⟨(R Z651 u69 69),Z1381,(R u126 Z2374 126),Z3524⟩,⟨(R u65 Z856 65),(R u32 Z1554 32),Z2647,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3764,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z869,Z1564,(R u56 Z2654 56)⟩,⟨⟨(R u7 Z335 7),Z4009,(R u7 Z335 7),(R u7 Z335 7)⟩,Z999,Z1870,(R u57 Z2918 57)⟩,⟨Z499,(R u32 Z1193 32),Z2194,Z3318⟩,⟨Z675,Z1391,(R u48 Z2389 48),Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,Z1723,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z398 1),Z4132,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1032,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨(R Z541 u67 67),(R u57 Z1244 57),Z2232,Z3352⟩,⟨(R u7 Z714 7),(R u124 Z1424 124),(R u57 Z2493 57),Z3614⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3868,(R Z164 u3 3),(R Z164 u3 3)⟩,Z917,Z1755,(R u56 Z2766 56)⟩,⟨Z450,Z1097,(R u121 Z2093 121),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z581,Z1305,(R u37 Z2285 37),Z3433⟩,⟨Z759,Z1472,Z2564,Z3658⟩⟩,⟨⟨⟨Z264,Z3972,Z264,Z264⟩,Z956,Z1819,Z2845⟩,⟨Z477,Z1151,Z2145,(R u57 Z3124 57)⟩,⟨(R Z623 u5 5),Z1349,Z2336,Z3505⟩,⟨(R (R Z809 u96 96) u112 112),Z1531,Z2618,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3780,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z877,(R (R Z1603 u96 96) u127 127),Z2663⟩,⟨⟨(R u7 Z344 7),Z4022,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1009,(R u101 Z1901 101),(R u57 Z2922 57)⟩,⟨Z512,(R u56 (R u32 Z1197 32) 56),Z2217,Z3322⟩,⟨Z684,(R u32 Z1395 32),(R (R (R Z2432 u103 103) u112 112) u127 127),Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,Z1728,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z421 65),Z4142,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1049 u5 5),Z2011,(R u121 Z2943 121)⟩,⟨Z567,(R u57 Z1251 57),(R u48 Z2241 48),Z3382⟩,⟨(R u7 Z725 7),Z1434,(R u121 Z2516 121),Z3618⟩⟩,⟨⟨⟨Z182,Z3940,Z182,Z182⟩,Z926,(R Z1760 u97 97),(R u126 Z2784 126)⟩,⟨Z455,Z1109,(R u121 Z2106 121),(R u128 (R u124 Z3083 124) 128)⟩,⟨Z591,Z1312,(R u101 Z2304 101),Z3439⟩,⟨Z769,Z1496,Z2579,Z3665⟩⟩,⟨⟨⟨Z284,Z3980,Z284,Z284⟩,(R Z966 u67 67),Z1842,(R u56 Z2863 56)⟩,⟨Z481,(R u71 Z1165 71),Z2161,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z629,Z1362,Z2347,Z3510⟩,⟨(R u1 Z823 1),(R u126 Z1535 126),Z2632,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,(R u32 Z1609 32),(R u124 Z2681 124)⟩,⟨⟨(R u71 Z366 71),(R (R Z4049 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1018,(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨Z522,(R u56 (R u32 Z1202 32) 56),Z2221,Z3328⟩,⟨Z696,(R u32 Z1400 32),(R (R u48 Z2456 48) u64 64),Z3577⟩⟩,⟨⟨⟨Z155,Z3832,Z155,Z155⟩,Z909,(R Z1735 u33 33),(R u101 Z2742 101)⟩,⟨(R u65 Z428 65),Z1056,(R u56 (R u48 Z2031 48) 56),(R u57 Z2955 57)⟩,⟨Z571,(R u121 Z1271 121),(R u124 Z2259 124),Z3388⟩,⟨(R u71 Z740 71),(R Z1441 u96 96),(R u121 Z2529 121),Z3633⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,(R Z938 u3 3),Z1765,(R u126 Z2797 126)⟩,⟨Z460,Z1126,Z2126,(R u124 Z3087 124)⟩,⟨Z596,Z1328,(R u101 Z2313 101),Z3452⟩,⟨(R u32 Z775 32),Z1500,(R Z2589 u122 122),Z3707⟩⟩,⟨⟨⟨Z293,Z3991,Z293,Z293⟩,Z973,Z1853,(R (R u56 Z2881 56) u64 64)⟩,⟨Z485,(R u71 Z1172 71),(R Z2168 u122 122),(R u128 (R u126 Z3187 126) 128)⟩,⟨Z637,Z1366,(R u126 Z2365 126),Z3517⟩,⟨(R u65 Z847 65),(R u126 Z1545 126),Z2644,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,(R (R u32 Z1630 32) u64 64),Z2689⟩,⟨⟨(R u71 Z370 71),(R (R Z4064 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨Z531,(R (R Z1233 u96 96) u120 120),Z2225,Z3337⟩,⟨Z703,Z1408,(R (R u48 Z2460 48) u64 64),Z3591⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,Z913,Z1751,(R u56 Z2754 56)⟩,⟨Z441,(R Z1072 u69 69),(R u57 Z2070 57),(R u57 Z3014 57)⟩,⟨Z575,(R u121 Z1279 121),(R u124 Z2269 124),Z3424⟩,⟨(R u71 Z748 71),Z1468,Z2557,Z3652⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3962,(R Z190 u67 67),(R Z190 u67 67)⟩,Z947,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2807 56)⟩,⟨Z470,(R u7 Z1137 7),Z2139,(R u128 (R u124 Z3097 124) 128)⟩,⟨Z602,(R Z1338 u122 122),Z2325,Z3458⟩,⟨Z785,Z1505,Z2594,Z3713⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4000,(R u71 Z321 71),(R u71 Z321 71)⟩,Z993,Z1866,(R u57 Z2914 57)⟩,⟨Z491,(R u32 Z1184 32),Z2188,(R u128 (R u126 Z3200 126) 128)⟩,⟨Z652,Z1384,(R u126 Z2375 126),Z3528⟩,⟨Z859,(R u32 Z1555 32),(R u56 Z2648 56),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,(R Z1579 u63 63),Z2657⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1000,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2919 57)⟩,⟨Z500,Z1194,Z2195,Z3319⟩,⟨Z676,Z1392,Z2395,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,Z1724,(R u37 Z2716 37)⟩,⟨⟨Z410,Z4134,Z410,Z410⟩,Z1038,(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨(R Z545 u67 67),(R u57 Z1245 57),(R u48 Z2234 48),Z3353⟩,⟨(R u7 Z720 7),Z1428,(R u57 Z2497 57),Z3615⟩⟩,⟨⟨⟨Z178,Z3875,Z178,Z178⟩,Z919,Z1756,(R u56 Z2769 56)⟩,⟨Z452,Z1098,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨Z583,Z1309,(R u37 Z2290 37),Z3434⟩,⟨(R u32 Z764 32),Z1475,Z2565,Z3660⟩⟩,⟨⟨⟨Z267,Z3974,Z267,Z267⟩,Z958,Z1822,(R (R (R Z2856 u103 103) u120 120) u127 127)⟩,⟨Z478,(R u71 Z1158 71),Z2150,(R (R Z3129 u62 62) u63 63)⟩,⟨(R Z625 u5 5),Z1358,(R u48 Z2340 48),Z3506⟩,⟨(R (R Z810 u96 96) u112 112),Z1532,Z2619,Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,Z878,(R (R Z1604 u96 96) u127 127),(R u56 Z2666 56)⟩,⟨⟨(R u71 Z362 71),Z4025,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1010,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2923 57)⟩,⟨(R Z514 u3 3),(R u32 Z1199 32),Z2218,Z3324⟩,⟨Z685,Z1396,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3570⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,Z906,Z1729,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z422 65),(R (R Z4146 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1051,(R u56 (R u48 Z2025 48) 56),(R u121 Z2944 121)⟩,⟨Z568,(R u121 Z1265 121),(R u124 Z2252 124),Z3384⟩,⟨(R u71 Z733 71),(R u124 Z1435 124),(R u121 Z2519 121),Z3619⟩⟩,⟨⟨⟨Z183,Z3941,Z183,Z183⟩,Z928,(R Z1761 u97 97),Z2786⟩,⟨Z456,Z1117,(R u121 Z2109 121),(R u128 (R u124 Z3084 124) 128)⟩,⟨Z593,Z1313,(R u101 Z2307 101),Z3441⟩,⟨(R u32 Z770 32),Z1497,Z2583,Z3666⟩⟩,⟨⟨⟨Z287,Z3982,Z287,Z287⟩,(R Z967 u67 67),Z1843,(R u56 Z2869 56)⟩,⟨Z482,(R u71 Z1167 71),(R Z2164 u122 122),(R u121 Z3149 121)⟩,⟨Z631,Z1363,(R Z2354 u62 62),Z3512⟩,⟨Z833,(R u126 Z1536 126),Z2641,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,Z884,(R u32 Z1627 32),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z367 71),Z4053,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1020,(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨Z523,Z1209,Z2222,Z3331⟩,⟨Z699,Z1402,(R u48 Z2457 48),Z3578⟩⟩,⟨⟨⟨Z157,Z3833,Z157,Z157⟩,Z910,(R Z1737 u33 33),(R u101 Z2745 101)⟩,⟨(R u65 Z431 65),Z1058,(R (R (R Z2061 u103 103) u112 112) u120 120),(R u57 Z2956 57)⟩,⟨Z572,(R u121 Z1274 121),(R u124 Z2263 124),Z3390⟩,⟨(R u71 Z742 71),Z1451,(R u121 Z2532 121),Z3635⟩⟩,⟨⟨⟨Z187,(R (R Z3959 u63 63) u127 127),Z187,Z187⟩,(R Z940 u3 3),Z1773,Z2798⟩,⟨Z465,Z1127,Z2132,(R u124 Z3088 124)⟩,⟨Z597,Z1331,(R u101 Z2316 101),Z3454⟩,⟨(R u48 Z776 48),(R u32 Z1501 32),(R Z2591 u122 122),Z3708⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3993,(R Z296 u69 69),(R Z296 u69 69)⟩,Z982,Z1854,(R u56 Z2882 56)⟩,⟨Z486,(R u71 Z1174 71),(R Z2169 u122 122),(R u128 (R u126 Z3188 126) 128)⟩,⟨Z644,Z1375,(R u126 Z2372 126),Z3519⟩,⟨(R u65 Z849 65),(R u126 Z1546 126),Z2645,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,(R (R u32 Z1631 32) u64 64),(R u124 Z2693 124)⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,Z1025,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨Z535,Z1235,Z2227,Z3339⟩,⟨Z704,(R u32 Z1411 32),(R (R u48 Z2461 48) u64 64),Z3609⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,Z914,Z1752,(R u56 Z2757 56)⟩,⟨Z443,(R Z1075 u69 69),(R u57 Z2074 57),(R u57 Z3015 57)⟩,⟨Z576,(R u121 Z1280 121),(R Z2271 u112 112),Z3425⟩,⟨(R u71 Z749 71),Z1469,Z2560,Z3653⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3964,(R Z192 u67 67),(R Z192 u67 67)⟩,Z948,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2810 56)⟩,⟨Z472,(R u7 Z1139 7),Z2140,(R u124 (R Z3102 u122 122) 124)⟩,⟨Z605,(R Z1339 u122 122),Z2329,Z3477⟩,⟨Z795,(R u32 Z1511 32),Z2613,Z3715⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4001,(R u71 Z330 71),(R u71 Z330 71)⟩,Z994,Z1867,(R u57 Z2915 57)⟩,⟨Z493,(R u32 Z1187 32),Z2189,(R u126 Z3204 126)⟩,⟨Z664,Z1388,(R Z2377 u112 112),Z3531⟩,⟨Z864,(R u32 Z1556 32),Z2650,Z3761⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
