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
private def s1789934 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1736788) (lf 155653) (lf 155653)) (lf 125905424130211) (lf 1613893) (lf 59930565189677)) (node (lf 1187857) (lf 32438613270563) (lf 13758931085) (lf 7852564533)) (node (lf 10256632915856673923090) (lf 3959840787) (lf 729173) (lf 3244303)) (node (lf 8117414157133615939724) (lf 3825541145) (lf 15504023779) (lf 3342673))) (node (node (lf 9463472261) (lf 1368103) (lf 125908377182341) (lf 15906480301)) (node (lf 1812127763) (lf 59926672416781) (lf 6107619411) (lf 16577781943)) (node (lf 84628054252200188107210760) (lf 93091568025196665124454420) (lf 1794139) (lf 3277083)) (node (lf 14966579355) (lf 138001394393243) (lf 9003074085041039229124) (lf 3391845))) (node (node (lf 40134926016521) (lf 26940786663461) (lf 44535120437257) (lf 958515)) (node (lf 46732801155093) (lf 11879702699) (lf 102762974726248130400518164) (lf 2056429)) (node (lf 7969714099905612644488) (lf 93694038668630720082395158) (lf 6241820749) (lf 3424565)) (node (lf 270353) (lf 4094009373) (lf 9076843046387410583718) (lf 3424633))) (node (node (lf 900812294652559497) (lf 128104447402121) (lf 8560262142083443769480) (lf 2056439)) (node (lf 99516071190661) (lf 97318524526761) (lf 119311441748167) (lf 3326211)) (node (lf 981886983952629915) (lf 31339772813353) (lf 6376054815) (lf 3195205)) (node (lf 8338730055520019054755) (lf 4228309023) (lf 15638257865) (lf 1376296)))) (node (node (node (lf 1335429) (lf 99517413531813) (lf 46734143692805) (lf 1941739)) (node (lf 5435957257) (lf 102816082665643) (lf 1712209) (lf 2007221)) (node (lf 100615582834835) (lf 12148170899) (lf 5973385241) (lf 3178773)) (node (lf 2214846487) (lf 101716973658265) (lf 15504007331) (lf 3490133))) (node (node (lf 10000375941) (lf 56628003282983) (lf 1630279) (lf 16040911023)) (node (lf 7748434236364146507923) (lf 130303739125925) (lf 14295916691) (lf 1693418338862694456)) (node (lf 88520954929289) (lf 103916265447573) (lf 6376087579) (lf 3359011)) (node (lf 1318945) (lf 9224227824150620029082) (lf 9003074083391570215076) (lf 3178861))) (node (node (lf 84122371432581) (lf 26940786647049) (lf 99135754527527676485861384) (lf 974899)) (node (lf 46732801122309) (lf 16040452267) (lf 121510330671253) (lf 1941725)) (node (lf 7969822190145161560200) (lf 93696104730989123407757334) (lf 12839352759550854397980) (lf 3359031)) (node (lf 725166411895472272) (lf 12685107373) (lf 57731273498697) (lf 3539321))) (node (node (lf 95118293082253) (lf 128105521160357) (lf 1794253) (lf 2056419)) (node (lf 117108525670533) (lf 11879686313) (lf 9076770979996205891734) (lf 3482023)) (node (lf 51131384602653) (lf 466999) (lf 6376104017) (lf 3342663)) (node (lf 55528088969251) (lf 105015911309471) (lf 15638241449) (lf 116559775957036)))) (node (node (node (lf 872488965) (lf 125906229469349) (lf 11953940561512800755716) (lf 15906726061)) (node (lf 10805715085) (lf 129205167055019) (lf 14027432137) (lf 2023543)) (node (lf 118209782161559) (lf 12550824099) (lf 5973286937) (lf 3211543)) (node (lf 6375596055) (lf 101716906541208) (lf 59930162520133) (lf 3162463))) (node (node (lf 13221666949) (lf 100617059377319) (lf 179227241136199) (lf 1941681)) (node (lf 46730922074131) (lf 8707709974640019669132) (lf 1744981) (lf 2056315)) (node (lf 119309428007063) (lf 6936804533563976614036) (lf 14832853147) (lf 3408169)) (node (lf 18143888220177) (lf 1548349) (lf 108203214782563847118798886) (lf 3211631))) (node (node (lf 110512261111941) (lf 89464347826477860678582308) (lf 119310502125705) (lf 811059)) (node (lf 99516071190675) (lf 1450033) (lf 9002984002601856041108) (lf 3162371)) (node (lf 87421711769747) (lf 7010591510958326464662) (lf 14832804045) (lf 3350935)) (node (lf 88521156264080) (lf 12685058205) (lf 57731273269289) (lf 3383707))) (node (node (lf 918820095555379332) (lf 6789194545579406164104) (lf 5436448837) (lf 1859763)) (node (lf 1237015) (lf 3691421747) (lf 5973401685) (lf 3178761)) (node (lf 85837127663781805736230924) (lf 3825639465) (lf 1585318751787155488) (lf 3195211)) (node (lf 55528357437477) (lf 4228358193) (lf 7315742763) (lf 1409068)))) (node (node (node (lf 1409392645) (lf 125905692565637) (lf 125908377215173) (lf 1941677)) (node (lf 14027071633) (lf 1053944579064422562) (lf 1728595) (lf 7986798679)) (node (lf 963857191877664914) (lf 93089501971846011145191444) (lf 119311307448473) (lf 3408153)) (node (lf 12819112095) (lf 94905178124558541550665770) (lf 107598382910851810972958756) (lf 3408225))) (node (node (lf 22541666164741) (lf 127005875364007) (lf 15436792007) (lf 974965)) (node (lf 15944596496389) (lf 4228259887) (lf 102762974726248130400632900) (lf 2056411)) (node (lf 101715631349897) (lf 9002857884217955877012) (lf 1810525) (lf 3391789)) (node (lf 270365) (lf 33539064504365) (lf 127008828350631) (lf 3391859))) (node (node (lf 110512261243017) (lf 92919941079177) (lf 128107668906121) (lf 2056437)) (node (lf 117110136283283) (lf 26941055115281) (lf 103367511432038939215151174) (lf 3227907)) (node (lf 120409073885339) (lf 9076653869361651826838) (lf 995415378645057692) (lf 3506497)) (node (lf 87650737709102135901454371) (lf 4228341815) (lf 7047028777) (lf 102265050841116))) (node (node (lf 1302673) (lf 8560118009301034123400) (lf 6241755205) (lf 958565)) (node (lf 30238650343447) (lf 3959873587) (lf 729175) (lf 3178765)) (node (lf 121508719763613) (lf 3825639449) (lf 7181475939) (lf 3342667)) (node (lf 55528894341157) (lf 1441185969646010416) (lf 16040943787) (lf 1523770))))) (node (node (node (node (node (lf 286739) (lf 1753174) (lf 286739) (lf 286739)) (lf 99517413499043) (lf 46734412161093) (lf 59930162339885)) (node (lf 1140957193) (lf 58827831861283) (lf 14832738445) (lf 7852433461)) (node (lf 10256777031044749778962) (lf 12282405043) (lf 5973385241) (lf 3260687)) (node (lf 8117414155484147122316) (lf 101717107974313) (lf 15772459235) (lf 3375445))) (node (node (lf 10000343173) (lf 30239321546787) (lf 954875284611965060) (lf 201218077835310)) (node (lf 82814444134824463330082835) (lf 90673421238059478307602444) (lf 5839151123) (lf 16577650871)) (node (lf 84628054252200188107194376) (lf 93091568025198314593222676) (lf 6376104027) (lf 3391773)) (node (lf 12819095703) (lf 105015911211163) (lf 9003074085041039229092) (lf 3457381))) (node (node (lf 40134926082057) (lf 57727112241189) (lf 99135754527527676485877828) (lf 1007735)) (node (lf 29139004465157) (lf 12819243183) (lf 121510599237843) (lf 2056413)) (node (lf 7969822190145161576596) (lf 93696104730989123407855654) (lf 6241820701) (lf 3473717)) (node (lf 88521357631641) (lf 103916399665325) (lf 9076870068535266164902) (lf 3449251))) (node (node (lf 1155085) (lf 101716705222821) (lf 8560262142083443753096) (lf 2023651)) (node (lf 117108257235077) (lf 11879702701) (lf 9076798002144061571270) (lf 3350935)) (node (lf 981886983952621714) (lf 3825655861) (lf 1576312102422495262) (lf 3227973)) (node (lf 1351717) (lf 34638576148511) (lf 15638257833) (lf 98967589650476)))) (node (node (node (lf 1335443) (lf 95119098552453) (lf 55531042086981) (lf 15906726061)) (node (lf 3288604689) (lf 102815948431523) (lf 5436448841) (lf 16443547861)) (node (lf 118207768879251) (lf 12550856883) (lf 729161) (lf 3227925)) (node (lf 4228128799) (lf 101717040857256) (lf 15772442787) (lf 3539285))) (node (node (lf 11074117765) (lf 56628540153895) (lf 56630687899719) (lf 1958125)) (node (lf 1220629) (lf 130303739076749) (lf 14698602707) (lf 13872483031964266987576)) (node (lf 119307817394327) (lf 101716973625493) (lf 14967087323) (lf 3391779)) (node (lf 2214846489) (lf 9224227824150619963546) (lf 9003074085041038983332) (lf 3244397))) (node (node (lf 92918464454789) (lf 57727112224777) (lf 110514274869385) (lf 1007715)) (node (lf 83417800140907063963435012) (lf 12819226791) (lf 9003002018649834406084) (lf 1941693)) (node (lf 1269787) (lf 100617327796375) (lf 14832853205) (lf 3522871)) (node (lf 88521290514584) (lf 12685107357) (lf 57731273498665) (lf 3187075))) (node (node (lf 95118293049477) (lf 128104447385737) (lf 1925339) (lf 2056403)) (node (lf 117110136348821) (lf 11879686289) (lf 9076798002144061472918) (lf 3514795)) (node (lf 85837127537679366701088780) (lf 31339772715033) (lf 1585318752055656528) (lf 3457353)) (node (lf 29140078338083) (lf 105015844126878) (lf 128108474212521) (lf 117659287601196)))) (node (node (node (lf 1409359877) (lf 125905424130181) (lf 117111747322053) (lf 1941733)) (node (lf 10805715081) (lf 129205167022243) (lf 114912724066449) (lf 974951)) (node (lf 100615985488019) (lf 12550824083) (lf 119311441764553) (lf 3277079)) (node (lf 6375858207) (lf 1531963) (lf 55531981545509) (lf 3277151))) (node (node (lf 13221798021) (lf 127005875314855) (lf 127008023060679) (lf 1908945)) (node (lf 29139004465171) (lf 8707709976289488437388) (lf 51132995625029) (lf 8255266875)) (node (lf 88520954912905) (lf 9002857885867424759972) (lf 14967070931) (lf 3457321)) (node (lf 2214830105) (lf 4094124085) (lf 108203214755541699262988326) (lf 3285391))) (node (node (lf 92919001391241) (lf 89464347826474012186542088) (lf 128106595147913) (lf 679987)) (node (lf 117108257235091) (lf 3288719405) (lf 9003002017000365523092) (lf 3187075)) (node (lf 102815008792731) (lf 9076653869361651925158) (lf 121510330736797) (lf 3375425)) (node (lf 1335331) (lf 12684992669) (lf 7047258185) (lf 117657945423896))) (node (node (lf 918828891648401540) (lf 8560118009301034123428) (lf 6241787981) (lf 1728691)) (node (lf 17044108140563) (lf 3959857203) (lf 5973401685) (lf 3211529)) (node (lf 103914654638235) (lf 3825639449) (lf 1585317652275527712) (lf 3244363)) (node (lf 29139809902597) (lf 4228358177) (lf 109412288176133265261609002) (lf 102266661453876)))) (node (node (node (lf 2483200005) (lf 125906229436549) (lf 117111478853765) (lf 15906480301)) (node (lf 7674638256168252833928) (lf 1417261) (lf 5839167571) (lf 7986798647)) (node (lf 1253401) (lf 93091568025198314593337380) (lf 119311374647496) (lf 3424537)) (node (lf 14966595743) (lf 94905178124558541550665754) (lf 107598678058756990325784612) (lf 3440993))) (node (node (lf 40133852209157) (lf 819750800968704162) (lf 1646665) (lf 1007733)) (node (lf 29139004497941) (lf 4228243495) (lf 102762089264516544363790356) (lf 2056379)) (node (lf 119307817394313) (lf 9002857885867424645268) (lf 6241869909) (lf 3522861)) (node (lf 2214797329) (lf 33539064504349) (lf 9076870068535266394310) (lf 3252619))) (node (node (lf 756688309946753156) (lf 128104447402149) (lf 7969930299079227113608) (lf 2007267)) (node (lf 86321931657349) (lf 3288702993) (lf 103367511432038939215151126) (lf 3252619)) (node (lf 102815008776339) (lf 9076653868811560468630) (lf 1826911) (lf 3522881)) (node (lf 11208532131) (lf 4228341807) (lf 15638257893) (lf 125354795368476))) (node (node (lf 1433745) (lf 8560118009301034107016) (lf 7315497029) (lf 958549)) (node (lf 47832447000599) (lf 3691405347) (lf 5973401625) (lf 3195149)) (node (lf 121506572181645) (lf 3825541145) (lf 6778806307) (lf 3178833)) (node (lf 55528357404677) (lf 1441185969646010400) (lf 15772442795) (lf 125357748158536))))) (node (node (node (node (node (lf 141839281831940) (lf 1867876) (lf 141839281831940) (lf 141839281831940)) (lf 125905692565667) (lf 55530505183301) (lf 1639370194860736556)) (node (lf 2214731785) (lf 10994736874783114616866) (lf 15906480269) (lf 2007269)) (node (lf 10256777044239291965458) (lf 12550840499) (lf 5973385289) (lf 3326223)) (node (lf 8117414157133615890572) (lf 101717107974297) (lf 15369789603) (lf 3391829))) (node (node (lf 11074084997) (lf 56627600613411) (lf 1026932878649892996) (lf 201218077802542)) (node (lf 10134659219) (lf 97318390292645) (lf 14430150867) (lf 1693418338862825560)) (node (lf 101715094462613) (lf 101716973740181) (lf 6376087635) (lf 3440925)) (node (lf 14966579351) (lf 7010609527555859234970) (lf 8707908163813707907236) (lf 3359079))) (node (node (lf 9740205143287027277828) (lf 26940786663433) (lf 99135754527523827993837576) (lf 974947)) (node (lf 46731190509573) (lf 11745452199) (lf 119311307530389) (lf 2056381)) (node (lf 7969822186296669536392) (lf 93696104730989123407855638) (lf 6241755165) (lf 3506485)) (node (lf 88521223381137) (lf 12685107381) (lf 1908841) (lf 3473785))) (node (node (lf 9887797121270329483268) (lf 128104984289445) (lf 745549) (lf 2023635)) (node (lf 117110136316053) (lf 11879702697) (lf 8191327264458147414166) (lf 3416479)) (node (lf 1286173) (lf 3825655849) (lf 14967062686) (lf 3211591)) (node (lf 24741763391523) (lf 11732412989545260630046) (lf 128108608430249) (lf 102266124582956)))) (node (node (node (lf 10872832132) (lf 125905692598437) (lf 55531042021381) (lf 15906726117)) (node (lf 5436219409) (lf 129204227498147) (lf 5436416017) (lf 16443547829)) (node (lf 100615985504407) (lf 12282388643) (lf 5973286937) (lf 3277077)) (node (lf 2080595991) (lf 101717040857240) (lf 1876069) (lf 3359063))) (node (node (lf 13221601413) (lf 100616656707747) (lf 179226167279687) (lf 1958065)) (node (lf 15944596496403) (lf 8707709976289488486564) (lf 14430134419) (lf 1693418338057388088)) (node (lf 101715094462601) (lf 134702591025301) (lf 14832853203) (lf 3457315)) (node (lf 2214846489) (lf 9224218816401005428890) (lf 1892455) (lf 3309933))) (node (node (lf 92919001325701) (lf 57727649128457) (lf 119311039013063) (lf 1007699)) (node (lf 83418980732527781374738436) (lf 16040452263) (lf 8117540287063797563540) (lf 1810621)) (node (lf 50031738724379) (lf 105015642742935) (lf 121510733455517) (lf 3359035)) (node (lf 88521290514576) (lf 103915996946589) (lf 7047274569) (lf 3219847))) (node (node (lf 112710479093893) (lf 101716705222793) (lf 15705260236) (lf 2056371)) (node (lf 117110136283269) (lf 11879653521) (lf 9076798001593970114710) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 3825655849) (lf 12986931216839938277408) (lf 3490121)) (node (lf 55528357404707) (lf 105015575691422) (lf 15638012073) (lf 125355869110316)))) (node (node (node (lf 2483101701) (lf 99517413499013) (lf 125907840344261) (lf 15906676909)) (node (lf 11879456905) (lf 1053937981860438178) (lf 14027432081) (lf 974935)) (node (lf 118209782145171) (lf 1482805) (lf 119311441764505) (lf 3326231)) (node (lf 10805829787) (lf 67624193466427) (lf 107598678076773038304280644) (lf 3318163))) (node (node (lf 7231862348606289805445) (lf 100617059360931) (lf 14362935495) (lf 1908913)) (node (lf 46731190509587) (lf 1433647) (lf 46734814781461) (lf 8255135803)) (node (lf 101715094446217) (lf 9002857885867424759956) (lf 14967070875) (lf 3522857)) (node (lf 2214830105) (lf 4094124077) (lf 108203214782563847118569510) (lf 3482023))) (node (node (lf 110511187435657) (lf 89464347826477860678582280) (lf 119310502109321) (lf 111830139851395718072385586)) (node (lf 99516339626131) (lf 3288719401) (lf 9003002018649834291348) (lf 3195139)) (node (lf 102814874558611) (lf 9076653869361651925142) (lf 14832803997) (lf 3408193)) (node (lf 2617548835) (lf 851282596235411612) (lf 7047258153) (lf 1245208))) (node (node (lf 385055) (lf 8560081976655523119240) (lf 7315529805) (lf 9224480056518695862450)) (node (lf 30238247673875) (lf 3557187619) (lf 48934106603545) (lf 3227913)) (node (lf 121506840682651) (lf 466997) (lf 1859683) (lf 3260747)) (node (lf 55528894308389) (lf 4094042145) (lf 15906726059) (lf 1474612)))) (node (node (node (lf 4630683653) (lf 8412490009117514285188) (lf 125907571875973) (lf 15906676941)) (node (lf 1204243) (lf 33538393350181) (lf 6107603027) (lf 7986667575)) (node (lf 84628054252200188107210772) (lf 93091568025198314593337364) (lf 119311374549144) (lf 3490073)) (node (lf 10671579287) (lf 94905178115550791936065562) (lf 107598678076773038304034852) (lf 3490145))) (node (node (lf 40134925950981) (lf 1035923583082487970) (lf 44535120453701) (lf 958563)) (node (lf 46731190542357) (lf 7449468967) (lf 102762974726248130400632852) (lf 16846250171)) (node (lf 119309428072601) (lf 1499191) (lf 6241869853) (lf 3178801)) (node (lf 2214797329) (lf 4094074925) (lf 9076870068535266394278) (lf 3375481))) (node (node (lf 900803498022609028) (lf 128104984289447) (lf 8560226109437932765320) (lf 2007251)) (node (lf 99516339658901) (lf 3288670225) (lf 103367511405016791359471638) (lf 3260675)) (node (lf 120409073868947) (lf 1515577) (lf 6376087639) (lf 3547567)) (node (lf 11476967587) (lf 4228341791) (lf 128108608659657) (lf 1277980))) (node (node (lf 1433759) (lf 1400875) (lf 14027432133) (lf 958517)) (node (lf 47832446984211) (lf 3691405331) (lf 5973401625) (lf 3162383)) (node (lf 6936696433977169445004) (lf 466985) (lf 7181492323) (lf 3211601)) (node (lf 95119098552483) (lf 1441185969377509408) (lf 9224444023324234498218) (lf 1638472))))) (node (node (node (node (node (lf 1204357) (lf 1884262) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 55531042054213) (lf 15906726117)) (node (lf 3288473609) (lf 96218878664867) (lf 8707854109071898083468) (lf 2007253)) (node (lf 87421443301523) (lf 12148170915) (lf 48933972287513) (lf 3391763)) (node (lf 1302559) (lf 101717107875993) (lf 15772475619) (lf 3473749))) (node (node (lf 13221568645) (lf 30239724216359) (lf 1026937276964839556) (lf 16040943847)) (node (lf 10403111059) (lf 103915460059301) (lf 14698586323) (lf 1693418338862825528)) (node (lf 119307280507029) (lf 103916265447589) (lf 8255168603) (lf 3522845)) (node (lf 14966841503) (lf 9224227824150620029098) (lf 9003056068993060733092) (lf 3359083))) (node (node (lf 9740205152083120300036) (lf 57727112241161) (lf 99135754527527676485877768) (lf 974931)) (node (lf 46732801187861) (lf 12819226795) (lf 121510330785941) (lf 2007229)) (node (lf 7969822190145161576584) (lf 93696104703966975552176150) (lf 51132995575837) (lf 3522869)) (node (lf 725166411895472272) (lf 103916399599773) (lf 7047274597) (lf 3506553))) (node (node (lf 95117487743109) (lf 101716168319113) (lf 181426532859980) (lf 2023603)) (node (lf 99516339626117) (lf 97318390276241) (lf 9076798002144061571222) (lf 3449251)) (node (lf 33537319477269) (lf 3825655833) (lf 14967029918) (lf 3227975)) (node (lf 29139809902627) (lf 105015911309487) (lf 15638241481) (lf 109962706092076)))) (node (node (node (lf 1089541) (lf 99517145063557) (lf 11953868503918762827780) (lf 130307900350637)) (node (lf 9731940489) (lf 129205167038635) (lf 1513254010118275088) (lf 16443416757)) (node (lf 118208171548823) (lf 12282388627) (lf 729113) (lf 3162391)) (node (lf 4228112407) (lf 101717040758936) (lf 57731139264549) (lf 3195229))) (node (node (lf 11074183301) (lf 127004935774371) (lf 179227241021511) (lf 1941737)) (node (lf 29138736029715) (lf 8707709976289488486540) (lf 14698569875) (lf 1693417238545760312)) (node (lf 119307280507017) (lf 103915996881045) (lf 16846135515) (lf 3506467)) (node (lf 270367) (lf 9224227823600260169882) (lf 108203214782563847118798918) (lf 3162479))) (node (node (lf 110511187370117) (lf 89462576903014139050622984) (lf 128107668906183) (lf 811091)) (node (lf 86321931657363) (lf 16040583343) (lf 9003002018649834406036) (lf 1126034063100707004)) (node (lf 10404369013426501148690) (lf 135801968320663) (lf 14832853149) (lf 3277119)) (node (lf 88521290481808) (lf 12685058221) (lf 7047274537) (lf 3416479))) (node (node (lf 112711552966797) (lf 128105521160329) (lf 1679437) (lf 1859795)) (node (lf 7822122132367603810436) (lf 1466419) (lf 1777753) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 3825655833) (lf 1585318752055656480) (lf 3162443)) (node (lf 29140078370853) (lf 4228358201) (lf 1925227) (lf 126455380754476)))) (node (node (node (lf 4630585349) (lf 125906229502117) (lf 112713432342661) (lf 1941709)) (node (lf 11879587985) (lf 1053944579064430763) (lf 14027399313) (lf 974903)) (node (lf 118209782210711) (lf 33538661720085) (lf 119311441666201) (lf 3375385)) (node (lf 10805829783) (lf 33539064422427) (lf 107598678076773038304280612) (lf 3342687))) (node (node (lf 1122313) (lf 127005875298467) (lf 15436677319) (lf 1071986469257216176)) (node (lf 46732801122323) (lf 3288719399) (lf 51132995510293) (lf 2056427)) (node (lf 119309428007061) (lf 9002839869819446395028) (lf 9224371956933029675162) (lf 3195179)) (node (lf 2214830097) (lf 4094124061) (lf 128108608413863) (lf 3359091))) (node (node (lf 110512261177481) (lf 89464347826477860678565896) (lf 128106595131529) (lf 2023669)) (node (lf 117108525670547) (lf 3288703017) (lf 1761367) (lf 3219847)) (node (lf 120407060603027) (lf 9076626847213796245654) (lf 14832738461) (lf 3440961)) (node (lf 6644080675) (lf 1564735) (lf 57731139051561) (lf 94568469331996))) (node (node (lf 148437157003280) (lf 8560118005452542083208) (lf 5436448781) (lf 2007157)) (node (lf 47830433718291) (lf 3557187603) (lf 5973401673) (lf 3326217)) (node (lf 121506572230805) (lf 3825639465) (lf 6913040483) (lf 3293515)) (node (lf 55528088969221) (lf 11806195463340117327904) (lf 16040943843) (lf 1490998)))) (node (node (node (lf 4630814725) (lf 8412526037914533249156) (lf 125908377247941) (lf 15906676909)) (node (lf 1543675923) (lf 26941055082509) (lf 5704933395) (lf 16577781975)) (node (lf 84628054252196339615170568) (lf 93091568007182266614972436) (lf 119311240331416) (lf 3522841)) (node (lf 12819095707) (lf 94905178124557991190806554) (lf 130307497435301) (lf 3514795))) (node (node (lf 22541666230281) (lf 1384489) (lf 40136939708425) (lf 958547)) (node (lf 46730922074117) (lf 7449600047) (lf 102762974708232082422267924) (lf 16846119099)) (node (lf 6789122479188201341064) (lf 34638307581975) (lf 51133398294557) (lf 3391797)) (node (lf 270361) (lf 4094074909) (lf 8781695141208057757862) (lf 3408249))) (node (node (lf 900812294115631236) (lf 101716168335497) (lf 8560262138234951729288) (lf 2007219)) (node (lf 117108525703317) (lf 11215841098488869093392) (lf 103367511432038939215052822) (lf 3285391)) (node (lf 981871590655615122) (lf 3825655861) (lf 6376087583) (lf 3178821)) (node (lf 11476983971) (lf 4228309039) (lf 128108608659625) (lf 98967321215016))) (node (node (lf 11678236816) (lf 32438747504683) (lf 14832738501) (lf 7852564565)) (node (lf 47832447049751) (lf 3959840803) (lf 5973385289) (lf 3211535)) (node (lf 8117414157133615939732) (lf 466969) (lf 6913024035) (lf 3244369)) (node (lf 99517145063587) (lf 1441184869865881632) (lf 1941613) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a404c4190995 0x15ba3e9c4f90a1e 0xd12405c53d0aba 0x15841f084db0ca6) (w 0x155c23640ff81fe 0x1302407c54f101b 0x3225dc4bb0c7e 0xccc19a820f01a2)) (q (w 0x8cc13c48118712 0x83c00648138bc6 0xe8c157481583fe 0x1f2c39e43a3878e) (w 0x1f3c39f48178dfa 0x1efa40dc7bf1033 0x1b9c3a0481d8f9e 0x1b643dd87728e83))) (q (q (w 0x1e1240fc00508ce 0x208e3aa88218f9e 0x152c412c55108d9 0x20a6376875a904f) (w 0x1e8a415c2f10639 0x1d0e3a1882d8f6a 0x20be00286db0db1 0x1dc36a87cd0dfd)) (q (w 0x1f0c3ab4831800a 0xfec41ac7c11067 0x205241cc6ab106f 0x2c10e483b8212) (w 0x140441c483d800e 0x1f443a448398cf6 0xd0c420c753107f 0xd9416b822b07ee)))) (q (q (q (w 0x1f443d248438d36 0x21160dc88388f4b 0x9c2423c83f0f79 0x20ee18183571076) (w 0xacc15781dd0531 0x212e37587889093 0x12f2426c1f50635 0x85c2d148239046)) (q (w 0x1bb43e4484f8c2a 0x214e0fc831a90a3 0xc6a42ac0690135 0x1b8c382485783de) (w 0x1a415946e380ee 0x216e075833890b3 0x1d1242ec7b70ca9 0x1f3c38c485f9096))) (q (q (w 0x129427148618e7e 0x2196376874690c7 0x1682433c61d08d9 0x21a6360846d083e) (w 0x21a2435c5550d9d 0x21a633486b70d72 0x32436c30f0019 0x21c606c886f81da)) (q (w 0x21ce103821b0019 0xc2443ac3070019 0x21e6254800c90ef 0x168a43dc7c30f81) (w 0x21fe108887d8bd2 0xccc19a80d91029 0x220e1bd83fc9103 0x22162a181b90add))))) (q (q (q (q (w 0xcd23a5c6ed0e95 0x13a2443c30901b2 0x1e7c3ce4889894a 0xd5c0d181188f3b) (w 0x1f343b8488b86a6 0x223603b84670dfe 0x1c3a421c3d91085 0x219a387c75f0f96)) (q (w 0x12a405448678c1a 0x2246069800c911f 0x224e33c85c70d4d 0x16a244ac8210f7d) (w 0x1f3439b4897882a 0x146406981448e6f 0x226e40c87549133 0x1aaa44ec877066d))) (q (q (w 0x34419a489f912a 0x1f3c39c48a18612 0x150c28084c08e73 0x1d6c42886a68983) (w 0xcd4068887290a3 0x126c25f48a38666 0x1342453c4f3114b 0x1a2c33785851122)) (q (w 0x117c23e84269123 0x7fc199442788c2 0x20461c4881108fb 0x227e280889f0981) (w 0x1e82454c7cf0f41 0x1bb4393481d903a 0x22ae0cc807e8e4f 0xc341a848ad8586)))) (q (q (q (w 0x22c600688af845a 0x1e1a1acc66706b1 0x166a459c7a30f6a 0x171c2cd47438e86) (w 0xd8c18f48b58aee 0x8b413848b785e2 0x22de33e88b69173 0x22ee116830d06ad)) (q (w 0x22f640a832f111d 0xffa45fc85107fd 0x1a7c27448c1906a 0x22f419b48c38866) (w 0xe2434780e51102 0x231637487c4917b 0xcca463c7a30d4e 0x9da464c689079e))) (q (q (w 0x19ac36748cb8466 0x233e30985a2919b 0xce2468c7cf0e45 0x23561e788d38406) (w 0xffa46bc5810b41 0x80413b489b9136 0x236e163807e91b3 0x237618983110019)) (q (w 0x1fa46fc28b0559 0x8b41ab48e18462 0x9e40ed827a91c7 0x1f92473c5ed11cb) (w 0x22d2474c3bd0766 0x13e435448eb918e 0x1adc35c846c91db 0xccc06a881491df)))))) (q (q (q (q (q (w 0xd42479c33511e3 0x236a47ac23107ce 0x236e1d483ad0332 0x8c41a848f7832a) (w 0x23ee25284ce91f3 0x37c47ec5550d0e 0xf5c35d83a891ff 0x240e14583ac9203)) (q (w 0x241633d85010d51 0x22da436c30d10d9 0x171435248b790ca 0x23e618188f8920f) (w 0xda4484c8c10d51 0x84419b490b8d2e 0x243e1f383a6921b 0x23ce1e8868911e5))) (q (q (w 0x119a488c2110671 0x55444749138ee2 0x245e21984ec922b 0x1b3a48cc6a306a9) (w 0x10642d0491b8cd2 0x243e144890e923b 0x247e0a983e90751 0x139a490c90f00fe)) (q (w 0x155447d49238932 0x24962ec86ae91f7 0x197c32c80691241 0x1abc2e98804924f) (w 0x24ae24d84da9253 0x6860d085350ac9 0x72e0e5807903a1 0x165a0e8c7cd0da9)))) (q (q (q (w 0xc6a29ac6790aee 0x19f4496c2f30766 0x44421984e8925f 0x195425985949263) (w 0x1b4c3b784668967 0x209c20984ca9267 0x13c20d845e926b 0x24e607184d0926f)) (q (w 0x10cc49dc2330b81 0x181c2c185a0927b 0xb96172807e927f 0x11b24a0c4a70995) (w 0x251635c8943883e 0x169a4a3c4cb0d6e 0x25262c084190bba 0x251a4a5c4a709a5))) (q (q (w 0x81400649478cd6 0x1f2c384494d8432 0x33600280cd0da2 0xf9438187b30e9d) (w 0x62c03b43e580ee 0xffc1fc80850576 0x1e363e8878c8e9f 0xc6a4a5c54b1295)) (q (w 0x1744129494f9036 0x8ac12849518456 0x197c19d49538b96 0x206c18e43318662) (w 0x255607d88028677 0x255e34d822b0685 0x1a7c21985dd0b81 0x18e435749598b02))))) (q (q (q (q (w 0x256e28886ad8d5a 0xc0c4aec11106ad 0x257e3fb87f50faa 0x257a4b0c50b0d59) (w 0xd741b4837f06ea 0xf641ad87f692bf 0x258e16b83f907ae 0xac24b2c2f310ad)) (q (w 0x25924b3c3c9051e 0x25403f49658772 0x205413b82730586 0xfdc419871a812b) (w 0xd4c07883d7023a 0x10742d3483386ae 0x201c40287fd0b02 0x17142e785d50bb2))) (q (q (w 0x1f541c287f692d3 0xffc1fc81b307b2 0x1ab43e086e70eae 0x25b63cf871c92d7) (w 0x25c608e896f8f8e 0x25bc08f49738d5a 0x25be021851112b6 0x20124bac19d02c5)) (q (w 0x25de2e285d50b46 0x200428481bf12e5 0x25e64bb80ab01d6 0x104c4b984ef0995) (w 0x25e43ee80ef0366 0x25dc4b787fd0012 0x25ca4bcc0ab0faa 0x1f7440081b30a12)))) (q (q (q (w 0x25e400680e701da 0x2ac1c187e112ee 0x4943ea80f106ba 0x19ac334832d0656) (w 0xcb605286c311de 0xab416281df0531 0xb5c1eb87f106b6 0xe3c4b583fb05a2)) (q (w 0x8fc3368661076e 0x1ab43e086e70eae 0xd7432c866912ee 0x25e635d87f90d6e) (w 0x196420985130995 0x46c4bc497b8cd6 0x19a44bb897301e2 0xaca4bbc35d0cb2))) (q (q (w 0xb443f8897980de 0x25f61fd83fd076a 0xed413e82b10fe1 0x194c0a5839b073e) (w 0x100424084bf0302 0x119c36f87748303 0x1dd61da83f88dbf 0x25fe06e81bf0fa9)) (q (w 0x260633e833b0d5d 0x230a4c1c22d06a5 0x1a5c40387f70222 0xa424349858d26) (w 0x18742d14029882e 0x17142c781e3100a 0x1d1432a86a50642 0x1b9437587b70f7e))))))) (q (q (q (q (q (q (w 0x1e0c3c287890dde 0x23bc35886690cb2 0x19f435d87f905e6 0x19ac32c8934882f) (w 0x20122c7c8ef0d6e 0x24222c9c5930b52 0x185c47747838352 0x7e443e8804926b)) (q (w 0x215c18d87e103c6 0xe7243ec6690cb2 0x60c158814b04fa 0x78c3f8898780de) (w 0x1d3439f831b10fa 0x1ef43df86ef0dca 0x23bc35883750d52 0x1a0c35d87f905e6))) (q (q (w 0x1b1436084f30d2a 0x1aec3fc83b30d86 0x78c20085929313 0x1e1432a831f114e) (w 0x1bbc37287b70e7e 0x196435487bd0f7e 0x1a5434186b10cd2 0x2ac1ba849b09e6)) (q (w 0x1aec3fc82f31312 0x150c25e45938d82 0xeec06384171313 0x13cc24d85930fba) (w 0x1a0c35d87f90d2a 0xcee19d86a8882f 0x20142c9c4150b41 0xdd4280833a9317)))) (q (q (q (w 0xeec063868305e6 0x1ff24c6c6bb0ff2 0x142428287d5130a 0x191c4c4898f89de) (w 0x1d143758789131a 0xbcc3358375063a 0xeec20b88030d06 0x263606386bb0ff2)) (q (w 0x1aaa4c8c43709d9 0x264e34985050b9a 0x26363fa898d0fb9 0x1cfc37287bf0d5d) (w 0x168c0f1892f132b 0x1aec3fc86690cb2 0x24ba4cbc3750d06 0x18b42de47438e86))) (q (q (w 0xf4c03782330566 0x7e40fa87f10fc2 0x2014203874303c6 0x19a433086c1132e) (w 0x1a0c47786bb0ff2 0x12fa4cbc50506ea 0x1e243ea89998182 0x1d141ab86eb070e)) (q (w 0x1004006892f022a 0x8cc100821303c6 0x1f8430e85a30b42 0x265c2e985d9100a) (w 0x19b433486610cb2 0x1a0c47786bb0ff2 0x141420b880306ea 0x7d42f187e08e8b))))) (q (q (q (q (w 0x176c40284070e86 0x1a5c3fb87450b8a 0x1aec3fc86450c8e 0x1d163fe83750d06) (w 0x168a3c4c3d3130d 0x1f8440289878bbe 0x1e243f8885703f2 0xc740f180ab126a)) (q (w 0x1b943a6873f125a 0x19643de87bf0dde 0xbcc47786b10cd2 0x1fe41d986b7101e) (w 0x24d61ba86a90d76 0x24d24cbc1e3063d 0x26343fa86830e8a 0x1fc23a2c7fd0a0a))) (q (q (w 0x78c055878910fa 0x1b041d9892d063a 0x1bbc372874d0e7e 0x201c4c987bd0f7e) (w 0x23bc35887fd0e8a 0x1a0c35d87f905e6 0x263440787f506ea 0x17ac2d147458d6e)) (q (w 0x7e43f088050f13 0x78c334865910ae 0x614168878290fb 0x1fc41e9806f0566) (w 0x1f5428b898510fa 0xc740f180ab0182 0xbcc477866b125a 0x105c40183750d06)))) (q (q (q (w 0x1fe41d986b7101e 0x19643c447838d76 0x24f43fb47898cd2 0x19843498697100e) (w 0x24d6354887d8cd2 0x1aac49ec693100d 0x24d649a85c50bca 0x1ab42e285d51315)) (q (w 0x1b943df89350fc2 0x19a432c87830e7e 0x200c1ba868311de 0x1d144c687f5082e) (w 0x105e28088ef0c2e 0x48a3a2c8971009 0x225e28387838086 0xd4a3c1c1b50f05))) (q (q (w 0x4441aa493587ae 0x262e20384ba930b 0x262a452c4071149 0x193c25f498b89fe) (w 0x150c4c5498d8b36 0x25d605389749337 0x267628181bf0239 0x1cc24cfc11109d1)) (q (w 0x1e844c649a19152 0x1a924d1c67f0f0a 0x1a924d2c4bf0c8e 0x1ba43d1859b0c8a) (w 0x1b943df89a50f0e 0x2ac33f81e31346 0x1aac322859a934f 0xf3c3f8837d03e2)))))) (q (q (q (q (q (w 0x26ae1ae86ac9353 0x26b633686590666 0x1aac3c38647097d 0x26a43d1837d0dd2) (w 0x1e1e33f8417135a 0x1bc3d1c89f0fb9 0x23241ae86350566 0x7c432387f1079e)) (q (w 0x1b943c289a3097e 0x185c4d387870f7e 0x105c477866d0fc2 0x1e1e05585c50cfe) (w 0x178c21b851f09d1 0xe6244fc66b0cc2 0x3c444f427d84fa 0x1bbc1ec8749068a))) (q (q (w 0xd741c187bd0fee 0x196419989a51022 0x12c435d87f90cda 0x229c4018787082e) (w 0x1e1425f86470ca6 0x227e33f85c50156 0x7b44d2c601103d 0x227c1e787f103f6)) (q (w 0x194c24e849f0966 0x12fc25d86470c9e 0x1e143d087b91346 0x105c477846f0d62) (w 0x1ee605585c50cfe 0x227e03c807b07d5 0x201a4d3c67f0d49 0x17144d386930bc6)))) (q (q (q (w 0x1e1c3dc86e50f7e 0xdbc34b86aa8f73 0x1f541ab87bf0fee 0x268c40880a50dca) (w 0xcac197881504b6 0x2ac3c387b903c6 0x105c33686610cb2 0x9423c3c5c50cfe)) (q (w 0xb5c1da82570e9e 0x1b5c3d486ff0c0a 0x119c3b787710da6 0x193c2bc84b90a76) (w 0x1d5c399859b0b3a 0x1b9c37487850f42 0x1efc3e087c50dca 0x78c13487e11356))) (q (q (w 0x196419a833906ba 0x11bc35d87f90cda 0x171433f841711de 0x6cc1fd474f8f0e) (w 0x1fdc3ea83d90ee3 0xb5c3f083830712 0xec42e287b992d6 0xf3c3f883d10fba)) (q (w 0x25ae3e086e70eae 0x1b6c3b9c77308cd 0x1425c86d90a7e 0x2d432785790af6) (w 0x19fc4d1859b018a 0x1fda36dc7a10f0a 0xe0c35589a98d2e 0x1f841ae896b135f))))) (q (q (q (q (w 0x1b6c0f181f1066e 0x1aec3fc866d0cb2 0x171433f88ef08de 0xf3c3f883d10fba) (w 0xd744d7496b882e 0x78c0f883370fc2 0x1ee24d7c66d0cb2 0x19b432c833706ba)) (q (w 0xec42e286bb0ff2 0xf3c3f883d10fba 0x25ac3728755082e 0x141421d87870e9e) (w 0x25743ea47b9880e 0x10c11087f71006 0x95c12886970d2a 0x19841be82d70d56))) (q (q (w 0x171435649b18cda 0x20ec3fb49b38a0a 0x26cc1bf83690faa 0x1f84135826504b6) (w 0x26bc3dc83271362 0x25ac37287310f7e 0x1e1c3a783cf0fe2 0x105c33085c50a0a)) (q (w 0x96e203867f0876 0xd54054819f02c1 0x198419788150212 0x23cc35d86b90cd6) (w 0x58633686591022 0x201c401822f12bd 0x3443498695001a 0x58419b89a701c2)))) (q (q (q (w 0xdfc1b487d50fee 0x105c33686610cb2 0x12ca132c50506ba 0x194c24e849f134a) (w 0x7ec0f686470c9e 0x1fc40fdc4bf0976 0x78c19b88c90156 0x1edc3c287a10db6)) (q (w 0x1ef43df86ef0dca 0xd7447987dd04ca 0x11bc358866d0cb2 0x101c33f841711de) (w 0x7ec36d42658a0a 0x1b943db87850f42 0x19fc3de87bf0dde 0x45408b809483f7))) (q (q (w 0x200c119835706a6 0x1a5c34a88070fee 0x1fc40fd86ab1326 0xcdc46487dd0156) (w 0x19b4330865911e6 0x105c477846f0d62 0x141412d84070cfe 0xedc3b8426b84ca)) (q (w 0x1f740df897c864f 0x193c25985ff064e 0x2ac19484bf0976 0x23bc35d87f90d62) (w 0x1e843c2867f082e 0x1fc405e81fa8967 0xce41e883cf0fba 0x1b9c3db87570966)))))))) (q (q (q (q (q (q (q (w 0x1efc3e086ef0dca 0x1a5c1ec86ab0f7a 0xe243fb87d505f2 0x19b432c826b0706) (w 0x11bc35d87f90d62 0x101c33f841711de 0xd5a0fdc2650a0a 0x8cc1c1826b822a)) (q (w 0x1a5440387f71006 0x198435589930d2e 0x20e2259c5050cda 0x1fdc1da83d9037e) (w 0x23cc40883830faa 0x166c3ee864507a2 0x1efc37287a10db6 0x82440a87f10966))) (q (q (w 0x196413281fb03c6 0x11bc35d87f90cda 0x101c33f841711de 0xf406541fb8a0a) (w 0x1b4c2148709088a 0x88404f876f0b82 0x14ec1a1834508ce 0x19841c783d90236)) (q (w 0x1f8412d83150cd2 0x1fe417c833d03f6 0x1ef437787490d76 0x15e43e286e90ed6) (w 0x193c25c88b5100e 0x196419a87850b36 0xf444d180ab0cda 0x11bc36d87dd082e)))) (q (q (q (w 0x1b943d0840711de 0x19fc34b86ab0f7e 0x1e8a132c1e30a0a 0xce4055838f01ba) (w 0x19b432c86c50666 0x1a5c132867f082e 0x9960fd8407067a 0xf443ea80bd0fb9)) (q (w 0x2ac19b8339070a 0x12ce20b866d0cb2 0x191c2cd88b3097d 0x1b943df86ab0c8a) (w 0x1702369c67f1346 0x94c22282210852 0x22d43ea88070086 0x12cc19a81e3070a))) (q (q (w 0x19a433086590156 0x96c20384170cda 0x9943fb81fb0fc2 0x1efc37287a10d8a) (w 0x1f14374876b0e66 0x141433f858d1252 0x48c0d5810484b7 0x1b5c021896f0e22)) (q (w 0x141c286d50faa 0x7a40fb849f0666 0x268c25f88a703c6 0x1bac3c2871d04b6) (w 0x24a43df87c70dca 0x196413287f70d8a 0x19fc2c684170cda 0x7ec3f08505080e))))) (q (q (q (q (w 0x174c0fd87e106fa 0x19b432c88a283f7 0x99605e878284b7 0x1b5e1be88c11249) (w 0x95a36dc5db0b45 0x1f543f8804305ae 0xccc12d81e3042e 0x1f72384c66d0cb2)) (q (w 0x6a40d983d70302 0x12cc196812306b6 0x78c11085a90672 0x198432c825704aa) (w 0x1fe4358866d0cd2 0x1b0c477861d0d76 0x1e143de86ef0e9a 0x1bac38e87bf0dca))) (q (q (w 0x1ccc384838f0f8e 0x19ec49287c50dd2 0x201436285d90a0a 0x10c11f841703f6) (w 0x12042d441818faa 0xb5c3f882170566 0x1cc6334865905a2 0x3743a7c2170671)) (q (w 0xedc1da87dd0fe2 0xe143fb83d907f2 0x1ccc38487310302 0x1f1437386e90eae) (w 0x19642ec89250f82 0x105c35d87f90cda 0x23bc0fd88050c3a 0x606282867b0d8a)))) (q (q (q (w 0x19640c0887f0fc1 0x201430e84170cd2 0x1f820c0c8ef03f6 0x96c10887d506f6) (w 0x1b140c0835d0666 0x19b432c81fb100a 0x225425e4181882e 0x7ee34a849b0d56)) (q (w 0xb24077800b0531 0x25e415686370052 0xba440883390d86 0x19b432c83cf0412) (w 0x105c25886bb0d6e 0x17b447784910c2e 0x207a014c1810ffa 0xe6424e849f0502))) (q (q (w 0x1a5c3a687b70caa 0x10342c882f907b2 0x1ef436987f70dde 0xccc4d680ab0706) (w 0x1ac433686590672 0x23bc33d841708de 0x180435d87f9076a 0x5c212dc0290fe2)) (q (w 0x200c43e89090542 0x1f740d9854303f6 0x1c8c33d80ab01aa 0xa0635687bf0dca) (w 0xcd41ec83830fed 0x1d5c14081bf07f6 0x205435687c10dce 0x196440887d504b6)))))) (q (q (q (q (q (w 0x1ff42f684170cda 0xa43f883b50302 0x1ab212dc6bb0ff2 0xa660dc82819182) (w 0x164634a887d1005 0xe0c32ac23306a5 0x1c261eb83d90fee 0x14d40df8839100e)) (q (w 0x1b14408825b0faa 0x1aac3df86e50f42 0xa43f883b50b22 0x19b433086590bda) (w 0x1ff420b86bb0ff2 0x1c2212dc67b0302 0x2042384c66d0cc2 0xfec0df87d50d8a))) (q (q (w 0x1aa43e086e70eae 0x19ec20b866d0cb2 0xed40c087fd0b22 0x1aec3fc80290fe2) (w 0x171c40387090053 0x1aec3fc825b0b8a 0xb0c1f5425b882e 0xd4c1388709821a)) (q (w 0x384006822d06ae 0x58402c833701a2 0xda41bf87f70faa 0x19b4330865906ba) (w 0x6043fe84170d76 0xd5c384835282c3 0x1aec3368661045a 0xa5e16082968e13)))) (q (q (q (w 0x171c37787bd0d55 0x8bc1a188070e92 0x1a5c14b81e10442 0x1c243fb82f907b2) (w 0x1fe435b866d0cd2 0x211c35542978d76 0x1a6c17c83d90686 0x8b42e288070fee)) (q (w 0x9c413d8221045e 0x344070800d052e 0x20441c483cf066e 0x1fe4336865900b2) (w 0x6043fe84170d76 0x58412d81e30cf6 0x1bbc3de86a8845f 0xf6434b83430e92))) (q (q (w 0x1b14199429785f2 0x88414b87f70706 0x1aec3fc866d0cb2 0x96c0f1867b082e) (w 0x14407742c182c2 0x23cc19b8271014a 0x198432c838306ae 0x1ff420b84b10cda)) (q (w 0x17b401440ef8302 0xa60b081810ffa 0xa2384c62112f1 0x3bc3fb802987b2) (w 0x78c35d87f90582 0x3be117816104b6 0xa635d80290ff1 0x20cc12e85911211))))) (q (q (q (q (w 0xccc3ee83b10366 0x1fdc1c184b311e6 0x1f5407782d10052 0x196412d81e3045e) (w 0x1ff420b866d0cc2 0xa60b0867b0302 0x3be30e82110f11 0x3bc40285010051)) (q (w 0x23bc20b81810ffa 0x10542f385a08053 0x19a432c80ef8c3a 0x5860c087fd11de) (w 0x1dc3bd87cb0df9 0xfec2b983dd091e 0xb7416a87570f36 0x150c0dc82990dce))) (q (q (w 0x20142ea89ab0f82 0x604477846f02c2 0xdf435d87f9076e 0x1fda0b0c0290fc2) (w 0xf5c117c3d906aa 0x1d5c00683fb014a 0x1f043f886e70406 0x6e414c86ad05ae)) (q (w 0xdf41db866d0cc2 0x1f8435d87f9005e 0x19640b083350052 0x164a12dc4170cda) (w 0x17142ea88050c3a 0x1ff447786690cb2 0x97601487e10302 0x96e12e850104b5)))) (q (q (q (w 0x1f72160c6e90e65 0x20c212dc6c504b6 0x2840c68039007e 0xe6c4ce812304fe) (w 0x1b9c3a6871b0732 0xfdc3a987570dde 0x20cc3fb82f907b2 0x1ac433686610a06)) (q (w 0x6fc16b83b506f6 0x74c10181db0fe2 0x374073800d0faa 0x196419a80ab01aa) (w 0x1f8435d87f90cda 0x105c12d83d10052 0x9fc12e89aa84ff 0x140c3ab86e70f82))) (q (q (w 0x97434b86a68733 0x105c1c287f70cf6 0x1f521fbc27f06ba 0x1b9c3e083f70732) (w 0x231439943998eae 0x142412886ad082b 0x16843ea85c50967 0x76c3fb821d070a)) (q (w 0xfe44b183d90442 0x1bc03689750fe2 0x6140bf84850902 0x19b433486610cb2) (w 0x23bc35d87f90d72 0x203c0f180290fc2 0xd7412d83d10d6e 0xe6420b827f0656))))))) (q (q (q (q (q (q (w 0x16440d483fe8b23 0xe6613f835d0732 0x1f54110825d0965 0xf643fb838506b6) (w 0x1f84336866107ae 0x25d41ae81e30052 0xed43f8806f0306 0xcac47787f90732)) (q (w 0x203c20b83d104fe 0x1aec35c825b0d6e 0x97428486ae8967 0x1b9c3e083f70faa) (w 0x6a425983fd0eae 0x1bc40281850cfe 0xe641da87f1042e 0x203c47786bb0ff2))) (q (q (w 0xd7412d83d10d6e 0xe6620b827f0656 0x1fdc403822b052d 0xb1c31b835b0bc2) (w 0x19ec4ba82c50592 0x60c42482af0a02 0x1fc430b849100de 0xcac1cc82d105ae)) (q (w 0x203c1e8827f06ba 0x1adc336866104b6 0x23bc35d87f90d72 0x1f840c087fd082e) (w 0x14040b0425b8052 0xb5c3f889790fba 0xa43f088ef05a2 0x96c36283330d82)))) (q (q (q (w 0x9fe20b866d0cb2 0xf643e4874b12ad 0x201c353829785f2 0x494461898f0fee) (w 0x13cc3ea8803070a 0xdf433d84ef0a12 0x1fe44bf897c8733 0x96c19c88ef0d76)) (q (w 0xfde20b866d0cb2 0x1d12248c06f0561 0x94424887f103e2 0xf5c1ad822103be) (w 0x1d5c399832d07ee 0x1b9c374800d071e 0x1f1406a80dd01ce 0x58435687dd0f82))) (q (q (w 0xccc19c827f0732 0x198432c86c10d8a 0x1fe4336866b0cd2 0x1ff420b88ef0d76) (w 0x1f841be825b0302 0x134a014c25d0052 0x19ac32c84cb026e 0x201430b85a082c3)) (q (w 0x19a432c85c50ba6 0x107c402418191de 0x200447785d30302 0x3ac19a41818052) (w 0x19f44a786aa84b7 0x1f841bb86aa84bb 0x200c1ab8695045a 0x19b43308515024e))))) (q (q (q (q (w 0x38c069800d0cfa 0x7841eb827c84ff 0x1f843fb822d06a6 0xc841bb836303c6) (w 0x1b943a6873f063a 0x19843de87bf0dde 0xbcc358866d0cd2 0x14642c7427d8cfa)) (q (w 0xcd2190c0291002 0xb5c36b432d81ca 0x9fc13e800c8733 0x134c05580e301a6) (w 0x9f633586590996 0x1ff213fc6ff00ed 0xfde27785110b1e 0x21ca20bc6ed0e3d))) (q (q (w 0xde44c0449181b2 0x34c3ee87d50776 0x12ce17980ab01ae 0x1f841dc83771301) (w 0x344a682010fe2 0x12443fa82f30966 0x134c277802f0156 0x107c4a385a90b8a)) (q (w 0x19ac334865910d2 0x209c47786bb0ff2 0x1b0435b80291002 0x1ff44bd8802883f) (w 0x260419d81810d2a 0xa4400882711de 0x1aec3fc82f30d6e 0x124620f88050d02)))) (q (q (q (w 0xc8413e81810ff9 0xd8c1bc87f70faa 0x1aec3fc849106ba 0x1adc41384cb09de) (w 0x196401488010cd6 0x12ce4ca831e84fb 0x1fe405583b304f9 0x142c248427d8d76)) (q (w 0x2ac06f87dd0776 0x104c3fe86bb0ff2 0xa440088ef04fa 0x14441d989808923) (w 0xbcc05584910faa 0x1ff40c086bb0ff2 0x23bc3fa827d0826 0x1fd41ba80291002))) (q (q (w 0xe0444087e08303 0x9f6336865906ba 0x3ac3ee80ab0f05 0x1abc3e386eb0e3a) (w 0x19b444087e10baa 0x3943ea827d0cb2 0xa440086c50302 0x124620f88050cf2)) (q (w 0x1fdc0da80fb12e5 0x1ff44bd88031116 0x209c47786610922 0x3ac3ee80ab0d6e) (w 0x76c07287d504fa 0x3b406c800d0666 0x1b1444087e10baa 0xa4400866d0302)))))) (q (q (q (q (q (w 0x124620f88050cb2 0xfde01483f71001 0x163e3fb83d9064d 0x1f843e183830eae) (w 0x6d435489770f82 0x23bc4bd88030d2a 0x1b0c36086bb0ff2 0xfdc20f88050cf2)) (q (w 0xa440086c504fa 0x163e1c1858e8b23 0x1c7c2c787830fc1 0x1f243e1875d0eae) (w 0x16443fe89290f82 0xfdc13e84910656 0x107c40280ab0cf2 0x1f7436286bb0ff2))) (q (q (w 0x60407287d501d6 0x1c6a0c0c0291002 0x205c03b427d8f86 0xfde21585b28657) (w 0x124607d869d0689 0xc7c2c7c6530979 0x1f722c8c73f0f0a 0xbc418f45938366)) (q (w 0x20c2358c1f50d5f 0x207a36bc0f901ea 0x9c2372c57d0afe 0x115c02e46e783c6) (w 0x197426a4457804e 0x30409144cd899a 0x2ec09144d586f2 0x19cc26846e986f2)))) (q (q (q (w 0x2012375c68f066e 0xf443ee46ed8bd2 0x1bac377c801017a 0x155426646eb8662) (w 0x2ec40087dd0dff 0x48c37587f509aa 0x2332375c1a906fe 0x1a1c2aa84d30c5e)) (q (w 0x200c07d87f68e37 0x199425283570e47 0x1fe2398c0f10ce6 0x1cfe1fd873387b2) (w 0x1c6c0bc868709a5 0x20043ee87d50e62 0xde426a86e90242 0x264238dc7d50352))) (q (q (w 0x1cc419b85e30cce 0x147c28e819b0d1e 0xcc43ea81790392 0x1cc4269417981e2) (w 0x4840bc86ef0d1e 0xcc40d487d50246 0x1bac38d87f506fe 0x184012826f04c2)) (q (w 0x115c01b87d500ba 0x13a439141798126 0x98616b82808393 0x199c33983030391) (w 0x1f741e886890672 0x48c26a80bd0fea 0x1f841c0812101e2 0xce20e4c1a90faa))))) (q (q (q (q (w 0x9be34784d10ce6 0x72440086ff0395 0x114c2f6805b004a 0x115c01b817908b2) (w 0xdfc09141798126 0x1f540bc81c98156 0x1f520bcc1a9006e 0x7260d480370392)) (q (w 0xd5412c8657066d 0x114e03f819906a2 0x2a222bc37f0fa9 0x195c332833502e6) (w 0x8c40e3809506ae 0x24c229807d11f2 0x139c22884ec812b 0x71e32b865d02e7))) (q (q (w 0xcdc40a84ad0151 0x73c0cd8195038e 0x2543fb80fb1006 0x25604980f10faa) (w 0x1294272844b09a1 0x114641b86a8838f 0xce4229c3d10395 0x48404a82670d12)) (q (w 0x17402d887708ae 0x24c0d480370faa 0xaca04ac1c902f2 0xed43f884578c32) (w 0x1f0c3ab81a907f6 0x1ff42e986ab0f82 0x1a5c028826d0cf2 0x1fdc1c7880507b2)))) (q (q (q (w 0xc1418185a70ff2 0x9c01283390ce2 0x18da136c35d0042 0x114c13644598bf2) (w 0x2540e481790d12 0x5e4229833082f3 0x2560e48095004a 0x22aa0bcc689066d)) (q (w 0x7261ab83550596 0xd52136c48d088d 0x219c2d444538ce6 0x19bc25484a710e6) (w 0x14de2a585368dd7 0xf3c14c82d70fe1 0x1f7419a86ef8762 0x13c0e187e110ee))) (q (q (w 0x1a2404a80590266 0x1ab43e4875d0e3e 0x1c6e05980048dff 0x1b644c0801b03ce) (w 0x1fe43dd82f3125a 0x1fc403b83c90e02 0xa6416b82dd05aa 0x1640e187e10fba)) (q (w 0x1c8e1d8867d030e 0x1f843fb80511161 0x1fe41fd896507b2 0x223c1e983cb0fe2) (w 0x135437488010fba 0xdc1d887230faa 0x1f043e187570352 0x1f243ae87470e3e))))))))) (q (q (q (q (q (q (q (q (w 0x65c0ca81990d5a 0x1cc637f87f50cfa 0x200c2528513099d 0x3445787f701f6) (w 0x15540c1802100b6 0x1ba440087dd111e 0xdc3ea812109aa 0x6640cb80930352)) (q (w 0x179c2d24745832a 0x201440084191122 0x78c0fa80c70c32 0x259449689810fe2) (w 0xea41df87f905e6 0x70c19087e10fba 0x1d1402c813b009e 0x1d743a3871f0e62))) (q (q (w 0x6540cc86ad0f92 0x1cc637f87f50cfa 0x2ac09981230fa9 0x134a3a2c1a9006e) (w 0x19cc22ac4cf08aa 0x1f7434385550e62 0x1d1426a86e91002 0x1fd43e4875d0e3e)) (q (w 0x6a401b86ff0d5a 0x21b401384d28ed7 0x20043ee87f70aaa 0x1fd406080bb01f6) (w 0x1d1404a81230242 0x1ab43e4875d0e3e 0x199c33981731006 0x66c0d480370cbe)))) (q (q (q (w 0x11523b7c7d5032e 0xe3412f835b0cca 0x1f7434385550722 0x1fd406080bb1002) (w 0x6a401b80950246 0x11563ea8199032e 0x11523b8c7c70d59 0x1dc43cf871d0e8a)) (q (w 0x11563ea876b0ede 0xea432b822f0ff1 0xfec19081330e62 0x6a43e087c30eae) (w 0x1c8c0e187dd077e 0x1ab43e4875d0e8e 0x1fd40cb81950332 0x8be22a81390dfe))) (q (q (w 0x21b446e87330fed 0x1f0c3ab83fb045e 0x1ab43fa87c1077e 0x70c09c87dd0dfe) (w 0x8be0d48455009e 0x1f5402c837d0fc1 0x1a84403445586fe 0x21b42e783550dff)) (q (w 0x16402781390fc2 0x25a2391c199032e 0x175401288050d0a 0xd6a02dc7e100b6) (w 0xd4212fc35504be 0x184c2d1826704b2 0x1a8440385c7100a 0x171412f86630cae))))) (q (q (q (q (w 0x1c8c02d805110da 0x1c8e0cc81970126 0x1f443a483d90921 0x200c07d81210e2e) (w 0x19cc46e81730ff2 0x6a401b82ef0cce 0x1aa20b9c1970336 0x1cc638e879f0f8e)) (q (w 0x1ba634b867d0dd2 0x1aa4075867b1001 0x23cc1e882670672 0x1c743cf87c70396) (w 0x5cc34b8689012a 0x1f54049805b00a2 0x115411787230fee 0x1a1c28988fa80b7))) (q (q (w 0x3ec400880302e7 0x1c7c3a2812109aa 0x1f7435487c90eba 0x16c3fa867d0dd2) (w 0x1a5c0d480370faa 0x115411787230fee 0x126c461880280b7 0x1f3c3c284b90932)) (q (w 0x19ec2a186a90f7e 0x168420084191002 0x201c34286130b02 0x1f742ea85cf100a) (w 0x16409d81c30fc2 0x1c8c3fb869700b6 0x11540cb822f0b8a 0x200c34381c680b7)))) (q (q (q (w 0x4cc28084f91002 0x16c27781970336 0x8be28787d4838f 0x266202dc05b038e) (w 0xecc18e41c78d06 0x17fc367426785e6 0x48c430831c88ab 0xc141e183388dd3)) (q (w 0x140c06086e88e3b 0x1d1642083fa8e47 0x199c0548815066d 0x1fda3a4c6650cae) (w 0x1dae348869704be 0x119a04ac7310129 0x155426947318ef2 0x19cc40087dd0edf))) (q (q (w 0x1dac39180bb0cbe 0xde43748023004e 0xdc3ea805d00c2 0x6640cb80930352) (w 0x18e402d87fd0a16 0x114c27346e98c92 0x65c0cd813b0272 0xecc37444538332)) (q (w 0xc2c18187f90fea 0x1fdc22980610ed6 0x1a4434a86971006 0x16c0cc81970126) (w 0x1fc4147880e80c3 0xeac0e583bd0306 0xec40ca81990cda 0x23da229c3b30ff2)))))) (q (q (q (q (q (w 0x8c01084530d76 0xec402d809300ba 0x1f72229c3b30ff2 0x114e22981c3077e) (w 0x943f8820900bd 0x4e43ee83310782 0x16c04981330386 0x155440046e98762)) (q (w 0x840c180950cf6 0x1740e5837f0046 0x65404986e90faa 0x18402d87fd0a16) (w 0x114e22987f50762 0x201440086eb0edd 0x25433b86790cf6 0x1334252851c812b))) (q (q (w 0x1a1c2aa851d89a6 0x1c7c26a88010dd3 0x19f435487c90eba 0x8c01380950fea) (w 0x1f5402e81cb06fe 0x142c04981a9006e 0x176030805b0ffa 0x25630c86cd0565)) (q (w 0x5c41e780c70fe9 0x122c30c80650566 0x133440085430ae6 0x1bf43e586f9012a) (w 0x1fc403b879b0e4a 0xb5c16e82d50f86 0x1ab414c87c105a2 0x1343f0837d0bb2)))) (q (q (q (w 0x3c01280270042 0x163c19d4095830e 0x1efc3e78785018e 0x2272375c67b0d52) (w 0x30c38d471f8d12 0xbc4006833b03a6 0xe4c46e83e5111e 0x1cf416f829b07aa)) (q (w 0x1bf43dd87cb0db2 0xae424680770e02 0x1e6c1fd83ff0ae6 0x1bac400867d0eae) (w 0x9ca1eac7dd0fea 0x1fc40ef81f90dda 0xc6c3fc83c9075e 0x343fb82f107b2))) (q (q (w 0x199433584a904be 0x200434384cf0ce6 0xb441ea83fb0a86 0x1d1c48487c30eb6) (w 0x1aa43e087c90eba 0x1f7438f87f50cfa 0xd443fb46d9847e 0x1d1c18d82ef05e2)) (q (w 0x19f435487c90eba 0x174c1ec88388ddb 0x1fe440288010fee 0xf1410888bd06a2) (w 0x96437687f510ee 0x204212cc6d903c6 0x1fe236cc68910ee 0x32376c3d91202))))) (q (q (q (q (w 0x97c45786650152 0x2002376c6ed0fee 0x19cc19d84cf018e 0xfec37682ef0cbe) (w 0x1aa43e087c30eae 0x96436c87f50cfa 0x1d2412f42598fba 0xda43fa87f710ee)) (q (w 0x101c402425f86ea 0x1fd425c871f0422 0x209c40086eb0936 0x14e42b184670bde) (w 0x1aa43df87cf0f0a 0x205425684e68db3 0x1bb238dc7490e3e 0x1fd41ea831b05de))) (q (q (w 0x200c0b7829f0e36 0xb7c36c880b0a52 0x1f2c3cb87790e7a 0x1dc38286fd0ea2) (w 0x15bc2b9848b091a 0x1d743cd87250e8e 0x1aa43e087c90f86 0x14e43ee825f047e)) (q (w 0x21dc45e43d58572 0x19ec33e88010fea 0x1aa41ea88368a53 0x97c12c85291212) (w 0x4e43ee809500be 0x17409d81330386 0x6a4285806108a6 0x65c0cd81870126)))) (q (q (q (w 0x16c3fe81950332 0x176241807080b7 0x1c8a030c85f0979 0x12ac2b240958d06) (w 0x12e2099c4e909d6 0x1eec37a4139912a 0x96607884dc8277 0x1212fc7bb0ec5)) (q (w 0x6121eac7cb0da2 0x1362229c069038a 0x24ea294c4a10aba 0x9e2368c6570cb6) (w 0x78202bc2ed00ae 0x84c2d146d98516 0x17e414a46ed8d0a 0x3c42ad84e68deb))) (q (q (w 0x1c6e24d84dc8e0b 0x16962d5865b0b49 0x23822d5c78d0f79 0x1c7e1aa8353021a) (w 0x139a391c49b0979 0x12d42cd473d8216 0x4e435444b58c9e 0x97209cc49b09e6)) (q (w 0xd8c34b85d503ea 0x1a40be436385e2 0x1d6e24b88548e93 0x14be29785310751) (w 0x1fb23b1c2f112ad 0x19b41d2476b83ea 0x1ecc38143a58756 0x1fbc4ac87ec8757))))))) (q (q (q (q (q (q (w 0x1dbe01b81408e07 0x13aa3b8c0f10285 0xd0a3bcc69f0866 0x199427547838442) (w 0x10f426c44e589ca 0x12d425c44eb8ad6 0x185630a85a48f0f 0x19243238061063d)) (q (w 0x16443e787bf0d52 0xa3c1d340618182 0x1e2618585918d7a 0x1e5e18583c70b21) (w 0x1823d0c7bf120d 0x163c18e40618a12 0x1d743e787470f0a 0xd522c7c7c90f7e))) (q (q (w 0x1d6a3a3c6a3022e 0x1af41d3475b80aa 0x1e8e14583a68f0b 0x1fa3dbc0b71061) (w 0x2172171c2eb05c6 0x176435547b98fa2 0x1f0e2c281e08f83 0x1d323f7c0971159)) (q (w 0x20b42ce474d8fa2 0x12c13848118f8a 0x1b5636a80048097 0x74600281d10e21) (w 0x1c4c1d5c3ab00ed 0x1a7c21985ba902f 0x16c62bb85b0905b 0x221a164c2c90de9)))) (q (q (q (w 0x1a1c4a546f58d1e 0x20de34589489067 0x22d241dc68d109d 0xc1c46a48418cf2) (w 0x215618588f4909f 0x24ba42ec30b121d 0x19ec4c9485f86ea 0x14d62e3853490c3)) (q (w 0x24da433c61112cd 0x129c29b48698a32 0x15e2f680568a6f 0x1302439c6931125) (w 0x142426a44c18cf6 0x12d631f84b489ab 0x249a31fc3b51085 0x13cc0fd4843878e))) (q (q (w 0x99627f826483f7 0x3fa2c7c6830b1d 0xc2c49040ff8d3a 0xcee33e833a90ef) (w 0x1c7a43ec67f1319 0x19e43a1471f870e 0x13ae27b84ea8e87 0x12370c6e10009)) (q (w 0x1c0403b40058dba 0x1de37e80768dbb 0x762051c7070145 0x1cb40ec46fd8e56) (w 0x1c1e39481d88e03 0x119a0ecc72f03b1 0x1e9c2f944678eee 0x1c1e3e887068be7))))) (q (q (q (q (w 0x1c022f9c7d10be5 0x1e7c3b647018f6a 0x28e3e780a28e53 0x1cea37ec7cf0df9) (w 0x1d7439a472b8eba 0x1cbe3e587908e5b 0x1da39ac7cb0f5d 0x1f3437d40778f96)) (q (w 0x1cee3e687608df7 0x1b523aec7cd0f1d 0x1f3448946d58f9a 0x1d9e3dd87668ec3) (w 0x12385c7bb0e15 0x1e5423340058f66 0x1bde3a886f688cf 0x1b8238ac7510e29))) (q (q (w 0x1a2442746e18ea2 0x14de35c85368ea3 0x7ea31fc2f90c7d 0xf1c43b41fb8cf6) (w 0x1d0e1ba87428edb 0xabc3bbc60b08d9 0x1e460ae800c8f1f 0x16fe2df86630b85)) (q (w 0x343c883130759 0xbc41a147958d7e 0x1e9e17883448f3f 0x1ebe32f867309a5) (w 0x1e543d9c3110759 0x2a23cac5310d7e 0xc4c254810702b6 0x1ed634585a882b7)))) (q (q (q (w 0xea23ddc57b0f71 0x323c8c6bf0f22 0x20ba3e5c93d046e 0x20223e6c2f505ee) (w 0x1a7c21b47cf8d16 0x1ff23e8c4e509ce 0x200a288c7d50a22 0x1644236480989f2)) (q (w 0xa2c11e45918626 0xd5433086a1074e 0x9c2427c30b06a2 0xf9c03f805305ce) (w 0x198c1ab8353021a 0xa2c0fe822d03c2 0xf1c42c46638616 0x196433584ce90ef))) (q (q (w 0x22060f8825690ff 0x221e11382230dad 0xd0a445c55b1245 0xb5c3ba488f910e) (w 0xc1c10183328eeb 0x1a0c060831c9123 0x227624f84bc9127 0x48a451c61708d9)) (q (w 0x21f2453c03f037a 0x16ca455c5d7080e 0x1a6c11585cb0aee 0x79c0f987b6915b) (w 0x22c6203859a8f6f 0x22ce05b80c9103d 0x8f245ac4010b35 0x2f44c448bd8596)))))) (q (q (q (q (q (w 0x159427148c18a06 0x7c42cb4117822e 0x1c64410898a918b 0x99605e854304ca) (w 0x233624789330ef5 0x226a08bc11709d1 0x1daa44dc2670766 0x3c41ad476b83de)) (q (w 0x183436748d58442 0x8842de48ef8d6e 0x23ce2cb82510aea 0x23d624e853b0979) (w 0xcc247bc48f0ae1 0x246c2d448f9842a 0x15ec25a87b891f7 0x1042487c2ff03d2))) (q (q (w 0x127c25e84bf08f2 0x1dc13f875f0daa 0x246e06082669227 0x248624e85230979) (w 0x248e0d581910239 0x249e16e81bb07f9 0x24be30f86850d9d 0x226a49bc7f1100a)) (q (w 0xbcc0df8095049a 0xf6c1fc40958766 0x41408f489b85aa 0x1c4c20880010072) (w 0x24ee03b83ab0ebe 0x6ae0d583dd07f5 0xbcc1d980951301 0x1fd41c085090cf6)))) (q (q (q (w 0x25406087f4812b 0x5a60b484bc812b 0x11e625e8479097d 0x1ee407b82ff105d) (w 0x10442b885790ac6 0x12fc23c8761091e 0xf64447494791ea 0x194c24d849f020a)) (q (w 0x251c3598760911f 0x1e4c389888f08f2 0xeac36e875f0ef6 0x20fc47a807704fe) (w 0x225c4ce87bd037e 0x1f2420b81230072 0x1aa43e3879d037e 0x223e28483810cf6))) (q (q (w 0x251e16a83db07f9 0x1f2441481bf111e 0x14241c0867b0d52 0xbfc3dd8410911f) (w 0x1cc449986e10ebe 0x1acc141839e8f77 0x1df4417876105fe 0x15bc2a0848f0efe)) (q (w 0x3cc0c680390ae2 0x474091818f0322 0x1e7444781ad112e 0x1f243e3874d082e) (w 0x23d41c086a90f7a 0x15c21cfc67b0a12 0x1dec3c9848f0ac6 0x223e4a380770756))))) (q (q (q (q (w 0x1f243e388290f3a 0x123c3ce8570928f 0x1cbc3be87590ac6 0xf6c3af873b07fa) (w 0x1754126893b0822 0x225c09189470d5a 0x1cbe0df83810a12 0x1f1c3cd8925111d)) (q (w 0x1cbc4b6827d0eb2 0x6fc1c085090cf6 0x1d643cd888e8e5f 0x1024091896d04fa) (w 0xe040df872f0072 0x12fc34b869511ea 0x14241cf864708f2 0x97c208472f8cf6))) (q (q (w 0x123c2ff877f0b2e 0xec412685710d9e 0x225c09189230492 0x22a43ce83fd07f6) (w 0x1efc3e38829082e 0x762447c1ad0f92 0x15c41ea879d0506 0x248c079824b048e)) (q (w 0x7660d6899d0246 0xf541cb81910145 0x1e6c14183fb0ae2 0x25b413e85f30eb2) (w 0x123c0ec87170e32 0x1cd4499877d0c4a 0x1b3c3af873b0bfe 0x1f742ea83d10822)))) (q (q (q (w 0x19ec44786ad124a 0xf7403a80290d12 0x1d62848381035a 0x1dd41fd83b1126d) (w 0x1034091896d0eb2 0xe041ee80750072 0x1cbc0d685090052 0x1a4c25f88c108f2)) (q (w 0x192432186450c8e 0x142433d88f5073e 0x28e1da893680eb 0x48c12683ff0762) (w 0x1f1c35685d5037e 0x1e2c4258829082e 0xa41c0850900ea 0xf3c1e887d680eb))) (q (q (w 0x11cc23884ba83b3 0xffc1e880a2848f 0x191c46082dd0fba 0x1f1c35686a90baa) (w 0x1c644b688210eb2 0x142433d81bd114e 0x25403a80290702 0xcc4181838e80eb)) (q (w 0x6143ed40a38672 0x1faa125c2170556 0x165c12587e70e06 0x17fc32286950d26) (w 0x243c49b424b83c6 0x884021824b0daa 0x9fc0f1825104ae 0xe541ee86cf0146)))))))) (q (q (q (q (q (q (q (w 0xff41d883b507b6 0x2ac344867b0502 0xa405f80b1017a 0x1f2439688290f7a) (w 0xe0435687bf1152 0x165c49b424b8a12 0xe5e34486cf0bfe 0x15ca1cfc1d9126d)) (q (w 0x102c203877f091e 0x243c2ce882f096e 0xe5c322864b073e 0x1b3c05185ff03c6) (w 0x1e7412582d703b2 0x1ef43df87c71152 0x1a241c0867b0d5a 0x2fc0148509037e))) (q (q (w 0x92e05580bd0162 0xe7a1cbc3b5073d 0x18c2ff81e30546 0xf440c286cf0146) (w 0xffc3aa87390fba 0xb5c1cf45f38d12 0x28a1cbc3970be6 0x95c14081e30762)) (q (w 0x1f2401f82dd0e5a 0xe5c2ea86ad0496 0x2ac3448381037e 0x92e2848029017a) (w 0x16ca1cbc55f0add 0x92c03a439f8afe 0x39c0064075812a 0xfea125c0d5012b)))) (q (q (q (w 0x18961db85f38372 0x1f52321c1e304a1 0x7a42cb407580ea 0x1d603a87f88c97) (w 0x24aa381c6130fd9 0xb6412b47178d2a 0x1d603a880085b3 0x9521f1c3e30689)) (q (w 0x102c302425591aa 0xd2397c59b0506 0x11e4398473580d6 0x11e632686b30d6a) (w 0x16a2326c5e70845 0x95409046b38b0a 0xd0c443834484ab 0x79411182508d6b))) (q (q (w 0x1ce64b886a883cb 0x19d23acc69f122d 0x1d43f044ab8956 0x16042ee85a280eb) (w 0x192e2bd864a8f37 0x1ee23edc3090019 0x119c3d641d783ae 0x1fae17c89568fcf)) (q (w 0x1fb613f81e70da9 0x208420681f710f9 0x1cdc13f484b9152 0x1dcc2bd882e8e6f) (w 0x221e32785b290fb 0xf8e17c80f907c5 0x15ba447c5790b29 0x23120c4c1890322))))) (q (q (q (q (w 0x160441d41918af2 0x1c8e27a872291ab 0x3561e680d50671 0x243e08a84ad1185) (w 0x8ea48bc5851075 0x19bc26842cd859a 0x10642d3893b8cb6 0xbf436a45a78d16)) (q (w 0x444444494785f6 0x128c40f49498d46 0xe141ab44a18942 0x18040c8494b8606) (w 0xe405c81228323 0x474382856e8173 0x9fa382c96d0f3a 0x1fb24a6c0650df6))) (q (q (w 0x100422d47ed83e6 0xb9617682e492b3 0xea2176c1df0529 0x1e8a4afc31302aa) (w 0xb1417647a38622 0xf840d783fa85db 0x6600c806492c7 0x13424b3c4f90531)) (q (w 0x17a446749698a32 0x25164a284d2919f 0x25ae23684211065 0x17024b7c50b0531) (w 0x7fc00649718b02 0x25f60da811c92ef 0x12f2441c1bf1105 0xbc4426497f9042)))) (q (q (q (w 0x14ec2a088b2909b 0x24e620d89389167 0x19d24c6c54b099d 0xb44138498f8b0e) (w 0x8244644991806e 0x19cc0d387469327 0x13a627284e90266 0x168a3a3c1ef04ad)) (q (w 0x1b3a4cac6cf0cd2 0x8dc1ad49998c5e 0x1a9a4d1c30d0d42 0x27c08049a586d2) (w 0x1e664bf8798934f 0x9da4bfc2cf07d5 0xc8a4d5c023005e 0x20dc26681e30156))) (q (q (w 0x78c30a49ad8832 0x1f34057831c8c2b 0x26be13f86dd0daa 0x26c62b0855d1119) (w 0x9061a182410635 0xfe24d9c0df0999 0x20a4432874b0482 0x12e2120c2f106ca)) (q (w 0x20c23a5c4010932 0x137a4dac2270446 0x207435549b78856 0x221e44384d89373) (w 0x26ee34985cf0d4d 0x21604480850ae1 0x252248ec68b1239 0xba44bc49498866)))))) (q (q (q (q (q (w 0x189c2c385bc85d3 0x189c2c3882c937b 0x270630b86ce937f 0x176c46a49c38aae) (w 0x160434285a091ab 0x19442cd49c58bb6 0x2cc18e49c78636 0x7d44a786a69393)) (q (w 0x272e32286510baa 0x15bc04681930db9 0xb924e6c2b90ae6 0x9e40a48145032e) (w 0x5124e7c3870466 0xf924e8c149032e 0x192435449d3810e 0x1d5c40c887b063a))) (q (q (w 0xe1c46549d58eaa 0x14042a186ea9197 0x165a375c3bf06ea 0x1d7c20749d7903a) (w 0x1054355475f87aa 0x145444449d984a2 0x21f24edc1110d46 0x275c355487d8af2)) (q (w 0x16524ebc6490ca2 0x9ba25fc4bf0c9e 0xb2c0f0441b8836 0x143409149dd858e) (w 0x10cc2e1450d8086 0x8f22e1c69f0bca 0xd424efc23b0d42 0x804006435186b2)))) (q (q (q (w 0xc3c13542138426 0xd661b983fa84d7 0x8f24f0c30d0019 0x8c0a349e38012) (w 0x17c0a340238286 0xc3411b8356828f 0x37c28c84cc93cb 0x4660ce8118899b)) (q (w 0x6760df837b0a19 0x15ba1bdc3730fe9 0xb1c14a47998f32 0xd9e1b387f6852b) (w 0x1aec18283c50751 0x11f6183847c93cf 0x1e624f4c6f51029 0x4023ccc1b90a86))) (q (q (w 0x32405b84110e1e 0x1a0c25e84b90312 0x29e05381188823 0x260a08cc23306ad) (w 0x9413c470f861a 0x11fc212498384e6 0xcda4f5c4d1099e 0x12a625488150ce6)) (q (w 0x27b61ab81a306a5 0xfde2e4857707ed 0x17261e381550305 0x27be24681c10ae5) (w 0x27c6256811509d9 0x8cc2df862d04e5 0x27d633984e293e7 0x133c01880a50019))))) (q (q (q (q (w 0xf9c1a940a58996 0x25c24fbc30b0462 0x160c41349718bbe 0x23ee21085a911f6) (w 0x147a025c20b0095 0x27e627684e9094a 0x11ac3c882950759 0x574189800b000e)) (q (w 0xc64320832282bb 0x69c2998564852b 0x121c0ba815e8633 0xa9415483a90136) (w 0x1c0198025054e 0x18fc3fc406780ce 0x26e1e783c50fe2 0x20c20bac7450f3d))) (q (q (w 0x30c05981e705ba 0x3ec27d897c854b 0x16e02d81cc854f 0x332154c41909a1) (w 0xa3c1d643238026 0x13ee107833688d7 0xef43f8453381c2 0x1d160ef823c8c7f)) (q (w 0xf6c3c8c1c10db9 0x324bec3f907fe 0x6140bf806b02aa 0x34c0ad49fb878e) (w 0x1c0e30c870282b7 0x2712477c68511dd 0x17844df49c58c26 0x27c635189f0937f)))) (q (q (q (w 0x26a2135c6a304d5 0x13cc38b47cb8f96 0x35618480d48e2f 0x1b6a467c685119d) (w 0x1a8c4cf46db8b02 0x12e173804a933f 0x246a0aec6bf02b9 0xd84358491b8d06)) (q (w 0x23b634a88ec8d63 0x2652426c6811099 0x186c17449958d0a 0x269634b89a485d3) (w 0x16a498c5171261 0x19ec09c405b8126 0x198e1c386628273 0x275208bc6a3022d))) (q (q (w 0x19bc05249d58cfa 0x190632089d6814b 0x11e247dc68511f5 0x19fc25f44798c76) (w 0x18ee2f189ce897f 0x246a1b5c36b0d69 0x1a0435846b586e6 0xd861b0884c8d63)) (q (w 0x4e2426c6a31261 0x196c05241398d2a 0x196e0fc87f0814b 0x246e2ff86190b2e) (w 0x247420c85191275 0x182c31385fc923b 0x5640c1460b851e 0x24ee1f889529263))))))) (q (w 0x1b62440c5d71101 0x1b66188858903fa 0x19e42bb89b91189 0x7cc0f3882e939f) (w 0x78416383ea93af 0xf0c9ed06a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220454363217924),(12,9887797121270665052173),(17,7969822190145161576581),(20,2056277),(37,6789181034780523896965),(43,905324691513983121),(45,10805805193),(46,995381289220677764),(48,35062243352570566833111065),(51,22838394147670992534588661047346903572227323732101),(58,8117522257819062239384),(59,213858098855952),(66,1585318751786639369),(74,815240603533222034),(77,6973684468023304724512),(81,73751411787507996986376340),(82,8375812720143709257879),(83,117658147291287),(92,693273020434064477219677478917),(102,25388696716618210033680388),(106,9002826354621578190995),(119,1099004218328064201),(127,103374594954741094082338847),(139,8043753311868471001271),(140,74357461130824696754151574),(153,9076770979995400257686),(156,414379000178704440),(157,3252489),(163,4381495706021261492624337459609732),(173,959369535638675603),(174,986391685037916307),(176,9261256434031359631513),(180,6896306493930186499708921265233940),(185,968391031363182740),(186,292172589835415292292807049248),(188,828761849185206420),(192,2056341),(196,1585317652275126295),(200,107598678072269438676475945),(206,1261048030589820948),(208,1826971),(213,11806186455591106633753),(227,102761941677051505598177305),(228,74355727132375418508853392),(229,10805805208),(232,153384153923588),(235,1022575349041176417292066791459),(236,103915995889692),(240,4990032367617907754331259444428963),(242,732891937394538163725098360867),(253,3837337146331765342228),(265,125905424130194),(279,1245273),(288,1072091741612741830889848610857),(291,12544182333624384331796),(293,99516675235989),(298,221519075162676594288500897901043367037336191871688712),(300,103368729025234195102449734),(301,73752334156245677089636509),(302,292185284589556928975141748772),(303,3252549),(304,31435318207184098411487264),(306,30528513220555479160430617),(307,11363716799401210322964),(309,968375087236694163),(310,99135754527523827993419784),(311,65289853454974268908798100),(318,3449113),(319,215507366297616),(320,3837319117087902662688),(330,11363464596172608667668),(331,13909308934777972645929),(332,3837319117087902662685),(338,131236455202825711055676874773),(339,84628017358724685340286996),(340,73752924578172770226610324),(352,3481897),(356,131403183644834),(358,1076460377775333538),(364,732891937394493123879929782280),(369,11879686302),(370,11879653534),(372,7564011842069960360093),(374,128654404575399),(396,14967005375),(400,16845971609),(401,25388696716618210033680393),(403,11806195462790361358361),(405,167678610489360),(406,73752334156245677089636505),(408,846777897163456660),(413,35666558575835301059903508),(424,855785096552431766),(428,11806195463339915870233),(432,11363649245956488470569),(433,3726638652645578285097),(435,12214280217),(437,6287839149721668752245907385352196),(445,12080062489),(459,12986922209090927329311),(460,35062095724576980114677792),(463,108203214755541697383677987),(465,584365431650461100515561529484),(466,855787295844155546),(469,220455168622608),(490,213857293451268),(497,93696104717478324525588505),(498,2324550991755692195856),(507,108203214751036999385817126),(520,32156827284091849081804559023561856849843480363031),(522,3088681),(523,3547417),(525,534854479687616651637969551493),(527,2056421),(531,574473094970082794893887996036),(552,35667591719607517365862432),(553,66497856833785376866992273),(554,1126034062026702957),(555,846773498580074636),(556,8707921676260649337003),(563,222658218901580),(565,75566534542408513138040986),(572,123322977940653436698058772),(574,9002857885867424686243),(584,93694961032856553415655449),(592,3911101602428839280644),(596,73752334259828468519084180),(597,75566940623001157109473458),(601,287233524432397391827566886932),(602,107598235323379625314517013),(605,12544200349672429617172),(607,7221379650771543236786418746949652),(608,1531270607113789460),(614,8117526769666905841817),(618,10330559516384881221640),(626,999917878962077846),(628,74356907868122320656064662),(629,7140254967139039270233881480601669),(637,73751264213560905203613829),(646,84627500849882925092773908),(648,13423018073),(654,73752592523261496807063700),(660,12618104421207048380486),(663,8154447273364238590130),(665,73751264213560905203654789),(666,1603340847884836900),(667,122060489269402),(711,933434598162037659675272847380),(712,65893984296366659362726035),(713,10469253145),(722,1062977070777794724),(723,70126147119328882098208916),(725,3088727),(728,108203214782563847118823462),(735,1071984270166769830),(737,8781690628810659405990),(740,66497819940297229112336524),(761,1441185969646010397),(773,9224430509775969018029),(778,1044961020786090021),(786,1441185969578901533),(797,69823435900436328175796360),(799,11543224373),(800,32644834507274263938359332),(801,89466598545432033873960998),(805,107598678076773038303813667),(806,8597214179225243263108),(810,74357461157846844609806505),(813,94564778418213),(817,6899906537418279641241),(854,206715166064696),(855,93091568007183366327926804),(856,11363649243207575085076),(857,9003074083389556687011),(858,1387155418434150425),(872,9039949558238112309417),(873,257522056795314166894040481812),(874,216056316706820),(875,16624427273292065200537604),(876,8523238030303229690019),(877,1099008066954502308),(878,217706389553168),(879,220459195646028),(880,224852409729028),(881,224853215133712),(882,3800475185030400983044),(883,6789194545579405934629),(884,7859213803088419946644),(885,64876890726429),(886,8707908163813707686021),(887,57128423166568654879137821),(890,959370087072440467),(891,3350793),(893,3219725),(894,126034132481866612198375459),(895,16577388646),(896,128451984121095870547787811),(897,15905620012),(898,583965419778733641543896270535980684091412),(899,124825206662251983023669283),(900,7564011843719496237213),(901,3252501),(903,9076653869361651851427),(906,3350807),(907,1540282755446382614),(909,103367511405016791560798230),(910,9002853380617992962196),(911,74355948493304303560368272),(913,102762974726247580644352020),(915,3547421),(916,3514697),(917,3547437),(918,3547433),(919,33253131939832510932431732117450266018616617238563),(920,224307486343244),(921,12482764855),(922,59243748473242993550229637),(923,164380075606032),(924,292188911366997745268137574420),(925,3219781),(926,74357129233564152391475347),(927,11806753909693911326752),(928,3449141),(929,31435797993673398709297188),(930,1035923583283822759),(931,732891937394529156525843619848),(932,56825896815999337094086801),(933,102766480080515489721942101),(934,3383611),(935,73752924452054386326478996),(936,99517413482644),(940,8523395679382683590806),(941,60755016468759768793817233),(942,3219805),(943,25390246441303525124358148),(944,216061149134924),(945,93695551328666912121331753),(947,3252551),(949,1026915276597567525),(950,9224214310602019152016),(951,7969714099905612644361),(952,7969822190145161560087),(953,217710416576588),(954,11806195462790361489449),(955,130306759295149),(956,8523395679932774949014),(961,93697912764113224678694962),(962,8670825501939333480618),(963,484618585038254266976980523600410250084373),(964,8670825501939333521581),(966,3383639),(967,65893984287352862098669708),(968,217706389577758),(970,8154447272264659714180),(971,8670825501389309190301),(972,35062317153073605418131476),(973,9003074084491283210404),(974,3514721),(975,93696104730989123407880230),(976,1873625546010558552),(977,9224227824150619988131),(978,3383655),(979,93696104730989123407880214),(983,990909029164671124),(985,9224218816400468500634),(986,8707894651364685938852),(987,210465826642909663278395465744),(988,124826092412252981700476978),(989,37726371519693595086924356438105571789191977779204),(992,113643380997842478062567465),(993,8449410519962276364451),(997,91819019894903),(998,218256615301124),(999,8449599696438547857609),(1000,8191327264458147430550),(1001,14362542169),(1005,99517816127620),(1011,200667986346060),(1013,93695551328668561455898665),(1014,16019964395016545544323088),(1015,12819243169),(1028,1753177),(1029,12986917703841965408285),(1030,128657693294749),(1031,15705284765),(1032,113945538629749841471242276),(1033,8523224525002375504008),(1034,99517145063570),(1035,153384959328272),(1036,3416373),(1037,3088693),(1038,3088741),(1039,3911115109376611991556),(1040,3416405),(1041,97020577083078641820778516),(1042,128657693294805),(1043,15705284821),(1044,3547457),(1045,93091568025198314727579668),(1046,8781695141208057897161),(1047,218255339962372),(1048,1697253593662491852804),(1049,120410819035284),(1050,3088705),(1051,1040457422299799716),(1052,35667148984238949454512160),(1053,1044961022799421613),(1054,1026915284316102803),(1055,3383607),(1056,1603338098971279396),(1057,9039746869864923635853),(1058,35667148984238949454512157),(1059,3088695),(1060,584378427639960483573290868876),(1061,1032473428561955796012945801221),(1062,8523364151435908800665),(1063,3854123346672659976590779779186838),(1064,1445720359357448248),(1065,762606126775075623240781414445),(1066,6899911046515867852950),(1067,762606125262424593148619890729),(1068,71333560125763489279221905),(1069,73752334156244027620753565),(1070,9224218816401341014189),(1071,169328750534692),(1072,1693410090444988472),(1073,9076798002144061595846),(1074,3547445),(1075,1058448728380440716),(1076,8560248627436069265541),(1077,9224471044920522014877),(1078,12282388612),(1079,959366237305086098),(1080,117110136389781),(1081,206715099062328),(1082,99517815996548),(1083,71333523232275341860118673),(1084,117112149655684),(1085,3449209),(1086,3726688208735562776580),(1087,1130524467246309524),(1088,732891031327367254858969456648),(1089,1441185968840581145),(1090,1585318751787196445),(1091,59489889687644719326842747075712040998),(1092,9076770979996407218326),(1093,9076770979992178516051),(1094,3911115109377417396240),(1095,107598678076774687773073476),(1096,9002857885867424719011),(1097,93090424327065744601137177),(1098,3088725),(1099,693272114366956623696335413268),(1100,64382716314343088936083592),(1101,11806186455591106764841),(1102,102762974726248130400124947),(1103,12819316881),(1104,9002857885867424555155),(1105,15906717914),(1106,841834289289466078668469641236),(1107,84628054252205135909519377),(1108,3416421),(1109,7221379648655332684584615657373716),(1110,13208332683067693391913),(1111,7010591510957722460310),(1112,881448370657337264749968695332),(1113,3911128625124571627541),(1114,107601666485341776270606372),(1115,1950088878778253332),(1116,55617340003330373889319048),(1117,9076626847213192241302),(1118,1035932928931324066),(1119,35667591791664011623661600),(1120,12544308434414017421337),(1121,8523368657784919367830),(1122,881448370804924729788666847273),(1123,1607849945942786104),(1124,828761849185280164),(1125,70126220757662197494259848),(1126,3911115112128210075664),(1127,125909249368228),(1128,3416349),(1129,73751411787513495148585108),(1130,127008962420909),(1131,9003074085041173471428),(1132,70126146975189502417723528),(1133,75564800543957035869487248),(1134,12550824068),(1135,71333560175304735051776163),(1136,824251651749822608),(1137,74355727132375419045830806),(1138,8560118009301034098824),(1139,7416419876731041898632),(1140,102266124607541),(1141,292188911957505262745366757412),(1142,206715971362872),(1143,129207985995964),(1144,604171565474004530247530422421),(1145,266417866963184605195681591440115868750430290787508260),(1146,12544308437712955416596),(1147,871611340894139586790537035792),(1148,6936804533563640938629),(1149,8707894644216182374533),(1150,972895731307487380),(1151,972895731307487385),(1152,846779546229489727),(1153,75564800543957036674867354),(1154,206716105564216),(1155,1693481560915738712),(1156,35667591719606417585733664),(1157,4280040974856864792608),(1158,73752924434039987816964244),(1159,8523368657784315240595),(1160,73752924452054386326446228),(1161,3791284591385592259336257910984269128706162692),(1162,64382199778489626327679123),(1163,1044961019779457187),(1164,7932955736791659724950),(1165,107603142224867673034735669),(1166,71335183677954748685951124),(1167,75564800543959785789448349),(1168,102762974739760578751537172),(1169,84628312650745602659000340),(1170,13872474009369768820777),(1171,11806195461140087250961),(1172,13872978427922203877432),(1173,103367511432038939215175702),(1174,11363716799401210322980),(1175,1126025815689494701),(1176,66499000599488434212601996),(1177,213862125879372),(1178,9076626847213796245567),(1179,1126020865738965036),(1180,73752444949314405024342149),(1181,6003848288856688743598056951586852),(1182,1884279),(1183,1099007517265797316),(1184,9003002020299303198916),(1185,1053968221517553861),(1186,621519652830365062150330400916),(1187,216057726263300),(1188,69823436044575708728975513),(1189,9076622342513851834518),(1190,22971287871307612950732804),(1191,113945538413550667857018916),(1192,732891635790277066021579030536),(1193,732891636823294734149783724068),(1194,117651435364375),(1195,93695551328666912121307177),(1196,7969930299079226622021),(1197,1693410639395356697),(1198,74356870835014338048475289),(1199,9224227824150619857043),(1200,206715165941816),(1201,1441184869865938975),(1202,93091568020694714965925929),(1203,3837314613488275292189),(1204,73752334255334215747051668),(1205,8634107667922417778821),(1206,3514649),(1207,3837251563093492105245),(1208,9076838541686392299686),(1209,31435318189156504420139028),(1210,119859250946199),(1211,815244452360765572),(1212,71334187369106840803901597),(1213,9261256435132012273865),(1214,119695462328303879402684446),(1215,131404458836126),(1216,31435318207184098948431892),(1217,8560118009301034123397),(1218,74356870862036485904154777),(1219,73753182900152593737392292),(1220,102762974708232082421948436),(1221,12544240884268099248148),(1222,9002997515050207035540),(1223,75566940623006105717063858),(1224,6789163018732611969033),(1225,828761849185280169),(1226,8707908163813305188516),(1227,93093376058319117262143508),(1228,1126034062899380412),(1229,12544240880419002884116),(1230,10330559518033678876692),(1231,7969961829224420925593),(1232,2924841),(1233,1040435979809480854),(1234,206715971502135),(1235,10256632915856673923093),(1236,1491063),(1237,8560118005452541960325),(1238,419266262150191034576079185642356696612917),(1239,419247151069618309790499173073435807055876),(1240,3911137633424881598480),(1241,8117540287062857719961),(1242,16624242828372074685399044),(1243,846786653983331405525145952278),(1244,13171506757163304026168),(1245,1693417238478389289),(1246,1108014716520554662),(1247,129208120172745),(1248,1126034062026842300),(1249,1126034061020070045),(1250,15504023748),(1251,59156893081820205970776774724108591140),(1252,762606125262424593148619759635),(1253,35062575457016487612948521),(1254,119696643064055728278216736),(1255,2393591759715254546336641207083049),(1256,7969822189595405746312),(1257,19042721724464280809750537),(1258,11843206045077848104980),(1259,1787958191875989522),(1260,2393611566755329507414853835604004),(1261,968391031162069145),(1262,8338788606713825362083),(1263,1112484776747786402),(1264,100617327624324),(1265,1035923583082487941),(1266,9076838516946373992598),(1267,104466155479194),(1268,7859159753297432486053),(1269,604183655912936430039030988932),(1270,9076626847213796245663),(1271,1585317652275470353),(1272,999917328065290387),(1273,70126220825224439517225124),(1274,9076798002144061472947),(1275,9076640358562769789097),(1276,4990022472862896026862774559899798),(1277,66497819940299978696794260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1789934,get4 s1789934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1789934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4124b0c37d12c1 0x1cf24fec3ab0e26 0x17d43c2473d895a 0x1afc0ac83a88beb) (w 0x1ece35e87b28f0b 0x16a42d1847f0c99 0x101c28284be8c9b 0x27fe24c84bc897f)) (q (w 0x212a500c0b11139 0x30425e4a03817e 0x19f4320831e940b 0x1afc46e89028c83) (w 0x1f3246ec3c702b2 0x24403947cd8186 0x9b2481c17f0306 0x186c3c740418082))) (q (q (w 0x18843bb426d855e 0xb3c15585fc8c37 0x67c3b683ed13ba 0x11b42c587b30d7a) (w 0xf1c188806f00d2 0xaae145800911ba 0x2446e82e304d9 0xe9c1d6819f0556)) (q (w 0x9b6188828b078e 0x269a155c81d1081 0x1aec13641d183a2 0x1944322834284db) (w 0xd243248340859f 0xd2606e83308683 0x1fa3bbc18f0239 0xc6a3c7c9ed13ee)))) (q (q (q (w 0x11b23d9c2f106be 0x3d41a3481d8a9e 0xdfc1fc42fd85fa 0x171c463853491bb) (w 0x21ec35448c78cf2 0x101c40886aa93ef 0x8ac1a048118a0a 0x1a3410b871c8683)) (q (w 0x28261e28334940f 0x18922f9c3bf0be5 0x1a8c4c24a0b87b2 0xc0c1c28334930b) (w 0x96e347825a941b 0x8ea507c211119d 0x15ec383423b83be 0x284607083308e0f))) (q (q (w 0x284e103821b10f1 0x1a2450ac0dd1419 0x59e0b38168942f 0x19020b4c7cd0529) (w 0xeec4c0464183ea 0x17a1bbc37705e6 0x1152010c17d0042 0x1a3c42d43bb8a72)) (q (w 0x1d3e346874e88ab 0x60a1e6c3cd1429 0x75441847cd80d6 0x2856370876890b7) (w 0xfe250cc36f0921 0x285a50dc36907b2 0xecc1fd4a1787a2 0x287e20381c6943b))))) (q (q (q (q (w 0x218c08b852b0149 0x19bc21985131186 0xc2c1ab40a58b12 0x288e30c86ce9443) (w 0x11ce2b784730ae1 0x166a512c5870c15 0x14e436749a19342 0x1f3e28987ce944f)) (q (w 0x182e2c386bd0c15 0xc62658031099d 0x1b462f284330da1 0x28a606083731339) (w 0x58a515c1a109cd 0x28b60be81850a62 0x1f3a517c4a708d9 0x21fc40047cf894a))) (q (q (w 0x28c601481810d86 0x148e2b985230ac5 0x26ba283c507143d 0xd2c2e04a338572) (w 0x1a1c25280a50cea 0x78c3cd4a358866 0x201418f86850c26 0x25cc38c85d51032)) (q (w 0x28d440080c11452 0x1a4431c85e11462 0x200c49e89a90c92 0x6fc08d822f0d2a) (w 0x1a4421984e901e2 0x1a54401893d1352 0x200447e87dc8f37 0x67426a80ab0176)))) (q (q (q (w 0x258402187c9082e 0x200c3cd87fd0bb2 0x12aa3cdc1bf0d2a 0x3bc20e846d10da) (w 0x26fc34289c50b02 0x7d42ea84b28957 0x2012259c6490c72 0x30401484b30956)) (q (w 0x26a434885131002 0x23f634a8803127a 0x41429081870ac9 0x1d7438a856f0a92) (w 0x27e43b287690ab6 0x111424584290862 0x12c437484010892 0x2ec05787dd01e2))) (q (q (w 0x1e740ce81210156 0x1f243e384170e52 0x147c2ec89610086 0x6fc3cd88fd0ffa) (w 0x26a408d8691045e 0x1a5440186970d26 0x46c18a83910fc2 0x41612683fe815f)) (q (w 0xc342a580310019 0x10cc33a890f022e 0x1a1c25280a50a26 0x17642ea87fa8063) (w 0x45e2568674814b 0x233c376886d0426 0x160420f86850c26 0x24f44d486910bbe)))))) (q (q (q (q (q (w 0x67634a8803015e 0x7e43ee83d30fe1 0xec44c0831b0176 0x1b3a218c6490c72) (w 0x178c48d89bd104e 0x1a1c11986450c72 0x26a401887fd0ba6 0x1a4449e86951006)) (q (w 0x1efc43288a90862 0x1ff449485d30f92 0x2bc34886390062 0x1a54401893d1352) (w 0x46c117819d100a 0x212432d87428063 0x100431686290ba6 0x14742de84810ffa))) (q (q (w 0x178c3fc846d12f6 0x1b0436186c50302 0x19a435d86b70d72 0x191434886870062) (w 0x2bc49e89a90466 0x67440286951006 0x265c13a40318236 0x3438c80511032)) (q (w 0x18e407881151452 0x14606080af0c92 0x1f741e5854f0d9d 0x69c3cc897f0aca) (w 0x1443ac835b0ab6 0x191c31c862d0c56 0x19bc36885c30182 0x10cc2e085890ce2)))) (q (q (q (w 0x26a411986951006 0x200401485e30d22 0x2bc08d822f0062 0x22542834051927a) (w 0x200402887fd1252 0x18e40ce88050062 0xc608d822f0c8e 0x73a028c3cb0751)) (q (w 0x5fc0c181970122 0x8cc4c1886c8123 0x65e30685a8815f 0x1f620cec19307c9) (w 0x2232117c3bf0766 0xde401844318bde 0x1554229876c8063 0x1f743f887f901be))) (q (q (w 0x28c41df83bd0766 0x175c45844498762 0x9c228ec6450c72 0x8c0a287ef005e) (w 0x1fbc09f4549809a 0xd441ab80af1356 0x16f602683870466 0x1fa2e1c1c50291)) (q (w 0x1542e145d780aa 0x18b603d81cc8b87 0x1702337c22d11b1 0x36c00646c3846e) (w 0x1b4600780448d8b 0x1ba617581c50eb5 0x26ca376c2dd12f9 0xb9440947158aaa))))) (q (q (q (q (w 0x1d0e28a88fe8e33 0xfea39ac0db0e69 0x7d428e475b87ae 0x108410c87b48ebb) (w 0xe1c11983508843 0x1d763ae88048ed3 0xd5a3ccc86d06ad 0x45a3cdc26b13c2)) (q (w 0xcc08bc00d10da 0x2714342841f0db6 0x25823ecc5810c26 0x206c42b47ef8bb2) (w 0x1fc42858925077a 0x1b6c25582050ffa 0x184c342841f0fb2 0x26a432486910c72))) (q (q (w 0x12ae1ba86951006 0x8cc3ccc5bd0f31 0x12ac3f047fb870e 0x44434885db0ff6) (w 0x1f5434a88031352 0x253c49444ab8062 0x1f743fe83bf0a16 0x18e425288ff109a)) (q (w 0xc43ea89a90c92 0x1fee1ba86951006 0x1fc4409c6e90ed9 0xef43fc87fd1037) (w 0x1f7418d885f0a3a 0x1efc06388651152 0xa435684b30f92 0x18e43fd88010a02)))) (q (q (q (w 0xc43ea89a90c92 0x20140fa85d506ea 0x8cc2f18798818f 0x1a4406387e1070e) (w 0x1a5440189a90222 0x31e25580310faa 0x8cc2f185bd0f35 0x1702255c111070e)) (q (w 0xc3411b867509c2 0x16042ed86850fb2 0x22a4014875d0967 0x1ff42ec86ad0f7e) (w 0x13bc28a85171002 0xdd425587e1018e 0xc43ea89a90d22 0x45a018c6951006))) (q (q (w 0x187c2d482050432 0x12ca063c0290d0a 0x183c3da41178052 0x12ce0e281408957) (w 0x55405444e181b6 0x16a6471800c8a3b 0x1fd4018c0311279 0x94019845c8b7b)) (q (w 0x183e2c486c288bb 0x78231cc6b7131d 0x8cc181858903fe 0x28ac05441e18706) (w 0x192618784ad022a 0x1fc410182150019 0x1a460f1825705ae 0x45405481a113e1))))))) (q (q (q (q (q (q (w 0x7140e446c3895a 0xd6a3ccc13d0ebb 0x1e6e350823907ce 0x1ed618581091229) (w 0x1b123ecc15502f9 0x18e423647fb819e 0x1d76095875c8c73 0x1c664f6812f0e31)) (q (w 0x178c2e0867106ae 0x22c61c382330d42 0x66409f802500bd 0x1a24504402580f2) (w 0x23c3ec800c91b3 0x23e1f4807f0092 0xfac03c819f0041 0x4fc11c8237011e))) (q (q (w 0x1a843ae835706aa 0x108c01986da8043 0x262a047c9c50c26 0x101c45488210f0e) (w 0x15e42bd88b28847 0x1e1e2cd84231156 0x11b42ab806d0309 0x1f8a036c6b90d6e)) (q (w 0x1f6647487f3076a 0x27923f9c22113b1 0x7d43c348ab8d42 0x1e1e20388a91042) (w 0x1e1c40286a1022d 0xdd42ec86a90f7e 0x13bc3fa87e10ffa 0x45e258851b0cf6)))) (q (q (q (w 0x1f7e1ba837d0fbd 0x22ce3f889650ff1 0xf4c1e587f50fc2 0x1f7c35487c910ca) (w 0x289423648e38cf6 0x1fa4229854f0aae 0x228a3f4c6bb00fe 0x1b3c0ac88e98c12)) (q (w 0x23f6343855502fe 0x4f4098879b0fd2 0xc2c35d891f026e 0x1fec18580208263) (w 0x23f428d47e99156 0x1d743f48111024e 0x1aec18586a10262 0x1dac4e585968263))) (q (q (w 0x18643098703014a 0x1a1c33e86cf0bfe 0x120421240a58aaa 0x1ae403681611286) (w 0x155406f81850d6e 0xb5c0f782a280db 0x1b436780a50bfe 0x37c09e818500c6)) (q (w 0x5fa031c5550d0e 0x1ae43ae802112ea 0x2012010c6a10cda 0x17fc315861311e6) (w 0x1b3c4cc82d703de 0x1f8435086bb0262 0x4c640086870aaa 0x259403180210149))))) (q (q (q (q (w 0x22a409887f90766 0x1efc432872b0e5a 0x37c2aa86a90f92 0x1ff4400867d0bb2) (w 0x1f7c27787f50fc2 0x19f44594021822e 0x1aa43e488650fc2 0xf2c3fa84ef0cfa)) (q (w 0x863ef802107a6 0x18e2031c2bb07c9 0x1a1c2a585510986 0x4c616b89d8822f) (w 0x45c0b0ca230fe1 0x6e440083990d0e 0x1ff43ee86eb077e 0x1aec277867d0fc2))) (q (q (w 0x271423f808e822f 0xb5c4b742a3925e 0xc2c08b87f48987 0xa9208bc0210d42) (w 0x99c152c96f07ba 0x1764312892d1136 0x19f43fe87dd0ff2 0x20a443287e1045e)) (q (w 0x13bc33e86a90f92 0x1cae41a86248c73 0x1f7c08b86390fe9 0x6e41cc41178042) (w 0x5a60b4831a8c73 0x1ff43ee86390fe1 0xec427783c90fc2 0x226c15246398cfa)))) (q (q (q (w 0x176449683770c4a 0x1f843fe87dd0ff2 0x1f2441488650c72 0x1f7c277867d0d52) (w 0x1fd408b83b10042 0xc8440d87f88043 0x45e01083b3077a 0xaec3788045049d)) (q (w 0xbdc1f280c907aa 0x215c1fc829505ea 0xa964b282d703de 0x99a1bbc3211025) (w 0x1fe4496889b0f6e 0x70415287f106ee 0x10ec19e811b035e 0x1eda1eac8010cfa))) (q (q (w 0x1fe4496826707ba 0xb5c3f886e90eda 0x24241fd82dd05aa 0x1f84190880107aa) (w 0x20a40108519022e 0x1aa43e4872d10ca 0x45e3ef84ef0cfa 0x45c3ee86eb1001)) (q (w 0x863fa80210a32 0x2ce17b80b30675 0x3208bc9d702d1 0x1db4025c1090096) (w 0x1fc435d8a210db2 0x1a841d983bd0ff2 0xf5601083870466 0xfe416885e3015d)))))) (q (q (q (q (q (w 0x4443b4835707ae 0x20a41c382330d42 0x13bc33e86a90f92 0xbbc49a40af86ea) (w 0x78c168831b07f2 0x1642f288cb04f2 0x17961c382330d42 0x15e41ed87370509)) (q (w 0x1d343dc839b073a 0x2bc21a88b0850b 0x21941ea80af8bca 0xdd435487c91052) (w 0x1fd401084ef0cfa 0x1b64025878e8737 0x8bc3eb830b1442 0x8cc35083bf077a))) (q (q (w 0x20a443280af070e 0x19f41ba86a90f92 0x841cd87f509de 0x32025ca170043) (w 0x8be06880af81c2 0xe6e34483c5141a 0x8bc012c025066d 0xd54344839b07d6)) (q (w 0x22ac11c83850606 0x1a8408885171296 0x28321cec021070a 0xf5611783fb0762) (w 0xdf431cc2d707fd 0x22ac1eb83d48db3 0xe1418186a106aa 0x1b643f843d58d12)))) (q (q (q (w 0x283439bc3b1079e 0xdf434483d5024e 0x1f2441487dd0372 0x1ff428c880087ab) (w 0x1ab447685d90cf6 0x1f84401837d07aa 0xe74025802109de 0x8cc38c894a8097)) (q (w 0x8418183850096 0xb1411e40218d42 0xfe2025c35b074e 0x5fa1cec3bd05ae) (w 0x77c1d343d58a9e 0x187c35941df86b6 0x184c2f385a28d67 0x5543a4807e8e33))) (q (q (w 0x195c3308a228e93 0x4fc0368a228e9b 0x1e640c2806b00be 0x14641e984530e9a) (w 0x114e2aa868701be 0xf5c025c1df0095 0x1f844b2839d0ff2 0x19d43a580c683bf)) (q (w 0x153c2ab846d0b06 0x77c3f889370a72 0x201434280290d46 0xacc31a85a283bf) (w 0x78c30f806b0b47 0x1fe44b2885f0fe2 0xc3c186830b001a 0x201434281df0ce2))))) (q (q (q (q (w 0x20043fe88e30f0e 0x201c2e785150a2e 0x219441487e10042 0x1aa43df88210f92) (w 0x1f7c27787f50cfa 0x70411483e483bf 0x7bc36c8251035e 0xef416b8965073a)) (q (w 0x1e42114c5cf0cfa 0x20e405b89d7035e 0xecc133885f1136 0x173c374876d0ff2) (w 0x219439682290fe2 0x19f435487c91052 0x6121f2c321067a 0x1a40ac8137101a))) (q (q (w 0x1443cb884f038a 0x1461e9885d0eda 0x2dc4eb86ed0db9 0x99c42f83dd07b6) (w 0xf5c02887f90766 0x146c400832107ca 0x1cb411487f108a6 0x1aa43e4882910ca)) (q (w 0x8440384ef0cfa 0x168a028c33d0fc2 0x78c0fa88050c3e 0x343fc806b10be) (w 0x197c187830d0616 0x77c1e980510ce2 0x219439682290fe2 0x19f435487c91052)))) (q (q (q (w 0x1f84010880709de 0x14619e87df0fea 0x1ff42b0818f136d 0x145428c86dd1006) (w 0xfec40082dd05aa 0x1bac05981171212 0x1443ee81b9077e 0x1f243c6882910ca)) (q (w 0x201c33e86a90f7a 0x8427787f50fc2 0xa1c3e140518fbe 0x3403f8805046a) (w 0x1ac03481e303ea 0x4de3fc8a2d10be 0x27ec2aa86e90a35 0x77e35d876d04da))) (q (q (w 0x28b409b806b13c1 0x8a43f883d303be 0x1f2441488650e5a 0x1f84403867d0d52) (w 0x84277833d0fea 0x43408481110fbe 0x4ae028812b024e 0x10ac36e856109bd)) (q (w 0x1e3443287fd022e 0x1f2416e82d50a32 0x1aa414c88010f7a 0x173c1df86eb0166) (w 0x201c40187dd0cfa 0x13bc09587f50fc2 0x44407887df0042 0x184c367405180a2)))))))) (q (q (q (q (q (q (q (w 0xaca09bc6850257 0x76c1cd41df85c6 0xcd419981271296 0x1a241c28303078a) (w 0x69c1d683ea846b 0x196432e84ed0342 0x1d1411e81db0666 0x252c1aa84370596)) (q (w 0xe1418181110a2e 0xa1e347832c834f 0x762196c8bd1295 0x20e41fc81b905ae) (w 0x69c1aa83b107ae 0xe1418186a30222 0x1ab43e4882900a2 0x1f842e784ef06fa))) (q (q (w 0xcd20d3c021100e 0x150c25e80ab0e6e 0x1a2450b87dd0372 0x126c33d83850606) (w 0x1440d381d99006 0x1efc41087c91052 0x173c277837d0d5a 0x69e01088070fc2)) (q (w 0xf3c3ee84c30fe1 0x1ff41d8837d142e 0x1a3c28c80e5066a 0xc0c2e781a71002) (w 0x201c3f08051070a 0x13400640518042 0x1b0c11681a7827e 0x1a8c1c383570eba)))) (q (q (q (w 0x1a8c2d443578222 0xe6e06780db13c2 0x1aa21f2c8e106a1 0x1b0a229c7170b56) (w 0x71409f44c3861e 0x70c0d345a380a6 0xe1c2d188af07ca 0x69c1f4807e834f)) (q (w 0x168c42a87b5034f 0x1fa2d4c38701be 0x168c09f85ab8386 0xd4232cc04d01b6) (w 0x3741ab46c38442 0x38419b43578606 0x1cde11083f68ddb 0x844337822f066d))) (q (q (w 0x19ec33c87ff0bd6 0x16418183870cee 0x9dc41087a08bd7 0x168c2d5466f897a) (w 0x168c42a81a68e97 0x8c413841a7870e 0x13432c82e10416 0x1d361c3800d0fb2)) (q (w 0x18b60cc862d07d5 0x1f40d4875b07c9 0x1d340268659027e 0x130c2d181a7001a) (w 0xe1c35181111176 0xdd437587dd0736 0x69e08883870fea 0x3440a865d0dd9))))) (q (q (q (q (w 0x22142ad89f109da 0x69c18183570fba 0x1f243e388290f3a 0x1ff433d85cd0d4a) (w 0x145c45d8801086e 0x13bc35181110a2a 0x28720d3c807070e 0x21541f287f907ae)) (q (w 0x4fc0d4874b0386 0x1c7a1abc3870b46 0xd341a5845d092e 0xe1c172827904f6) (w 0xd2e2f6810d00b2 0x198c13882e107d5 0xd36116838703fa 0xef41fc82d111cd))) (q (q (w 0x1c3c1eb834d0fe2 0x4241c3834b001a 0xd2e02c8357021a 0xd362f682e504f1) (w 0x9c417082e700fd 0xd3c1a641fd83fa 0xe1c1ab810d0696 0x15c03f434b80b2)) (q (w 0x8b4457885507d2 0x33c133800d0ff2 0xd2c055812701b6 0x12c4375851b0fba) (w 0x1440d38439070e 0x1f2443288290042 0x19f427783750d52 0x3340ea85b280af)))) (q (q (q (w 0x27c26e41278dca 0x7c093834b8946 0x111c496826708e2 0x16a401b87f9088a) (w 0x200408d816506ae 0x15840e841278856 0xc7426c84dd0186 0x16cc328864f0afe)) (q (w 0xfec1eb83510442 0x1f740dc83bf0166 0xe1c19e811b024e 0x1f2443288290f4a) (w 0x14a42e687c70e52 0x1aa43de878d0856 0x972093c67d06ea 0xdd40f1820b0c7e))) (q (q (w 0xd36172827083a3 0x341de81fd0fe1 0xd340f181d104ba 0x194c32785b30442) (w 0x424086812f09ba 0x17343d2838701e2 0x200428c87fd0856 0x1aa43de878d100e)) (q (w 0x4be277867d06ea 0x6e41df875b115d 0x38c06987dd001a 0x1ff4097812701be) (w 0x20a402b88010a32 0x19f41ba86a90f92 0x200c403838709de 0x15e0108051034e)))))) (q (q (q (q (q (w 0x18043b087b10c45 0x166c29a82bd080a 0x22a429483f70b5e 0x1ef43df878d0f4a) (w 0x201433c85770d4a 0x78c10482110fe2 0x10ac34780e5066e 0x13bc3fe851b0b9a)) (q (w 0x8d4316412f9006 0x1fd41818a1706aa 0x746028838700ae 0x202c23b86011199) (w 0x1e740b785350ae6 0x1f1c04087271152 0x1a940e687c90f7e 0x2a42e3814b032a))) (q (q (w 0x84440a87f1100a 0xcdc1d881e30412 0x74432b8665066a 0x6a450b87dd0a86) (w 0x10ec40184ef027e 0x14642f5880100b2 0x201c0d38303025e 0x15c3fa83870042)) (q (w 0x20540bc41d180a2 0xe1c18181d10212 0x74602880570fea 0x342a1822d0cdd) (w 0x37407088150fba 0x126c0e880ab01a2 0x146402c88010bd6 0x15c3fa8303025e)))) (q (q (q (w 0x200c403838709de 0x860108051034e 0x17a028c5430fb9 0xc640a0835b13c6) (w 0x19cc03e80790386 0x10dc4cf813309ca 0x18e202bc1110d46 0x1aec46d412f877a)) (q (w 0x1c4411286d4834f 0x1fc2eb84b283a3 0x139a0fec3e907ce 0x19ac35f807d0aca) (w 0xc2c0254235847a 0xaf616e86dc8097 0x4bc12b81a90edd 0x12a1a6c2d703de))) (q (q (w 0x15c0fe835b046a 0xf1c136830b0d46 0xd3e0d48140846b 0xa5417a82f70645) (w 0xb5c0f7885704ae 0xaa634582a88647 0xe6e35d86870ce9 0x5021f2c3c10db1)) (q (w 0x14ac22585650336 0x10dc27384cf09a2 0xfde3518889094a 0x1d7a202c1f510bd) (w 0x4441fb444588f6 0xf4c43f86ce87ef 0x722225c6870aaa 0x24e0a281430126))))) (q (q (q (q (w 0x1d1a22ec6a30222 0x13c436447b85ae 0x1a241e28332892f 0x51424b84368967) (w 0x1a8c08884e908ba 0x45c17b89c8892f 0xa8e34282a2822f 0xe6a274c3190751)) (q (w 0xd6c44484a50b72 0x13b6350830b0222 0xdf416e81c11211 0x126c27581388a57) (w 0x37c30c844a89d7 0x168e05582948897 0x22122d4c3c90fc5 0x33c0a244f189e2))) (q (q (w 0x22ec36245af8212 0x16e61c38111092e 0xb9443488e50019 0x16e2172c0590bda) (w 0x16e61c38497019e 0x1da445d85490019 0x1a841c3811104d6 0x84c46545498466)) (q (w 0x38c00642138bbe 0x1a8c2dc45df9132 0x17ae445856e8b73 0x188e06881090289) (w 0x2ba316c67f1149 0xe1c08884971176 0xcdc2998976815f 0x27aa299c0e50d1e)))) (q (q (q (w 0xcdc0ff821110f2 0x16402680e50d1e 0x7fc311853283ff 0x1fe231cc303070e) (w 0x1966006826704da 0x15c05580db019e 0x19be10c873480af 0xf7441c441d883a)) (q (w 0x1b540d4827f0d8b 0x7cc05580b70282 0x217c133852b1136 0x74c13687f90766) (w 0x1aa43e488651052 0x1f74280867b06fa 0x1bb640385cf0dd6 0x1fe2388c0cf0c91))) (q (q (w 0x8d4202c805080a 0x1bb400680db083a 0x8a43f880570222 0xcf43968829100e) (w 0x1f2443286eb0fba 0x1f841be85010d52 0x6bc362471f8cf6 0x7cc05b86d504fe)) (q (w 0x217c133852b1136 0x343fc81d30766 0x1c7c09a804f046a 0x1f7408880570e22) (w 0x8a43f885cf0dd6 0x21943968829100e 0x19ec1be86a90f92 0x15e19e87e10a02))))))) (q (q (q (q (q (q (w 0x140409c85690885 0x4040e885b28887 0xa449b41018dca 0xcec25e83b10a72) (w 0x102408082f7016e 0x1c6c2b084430806 0x10ac3c3852909b2 0x20843de87a50f1a)) (q (w 0x173c3e387290f7e 0x219439688290452 0x19ec1be86a90f92 0x20c2080c49b0a02) (w 0x226c0f980b70ac2 0x217c13387170a56 0x1bb43fc80f10766 0x1ef43c681d304da))) (q (q (w 0x1aa43e488651052 0x1f74280867b06fa 0xf4c49b41d18dd6 0x100e3f885390052) (w 0x15cc25c848912b1 0x33c0a081a90806 0x163420e800d0212 0x1f1c3ce87bf1042)) (q (w 0xddc3fc44098fe2 0x102440281f5125a 0x1fc437587dd03a2 0x219439688290452) (w 0x19ec1be86a90f92 0x1ff424d84390a02 0x1f8440388030202 0x10420e8c11b067a)))) (q (q (q (w 0x1e34495856b08e2 0x1e743df88210f7a 0x217a1bbc49b0f8e 0x1db43fc85e70c2a) (w 0x12e4204c4010052 0x19ec280858d0806 0x7f41ad44118fe2 0x94c3fc82210616)) (q (w 0x104440281f5125a 0xdc09a812d00aa 0x126c08087fd03a2 0x8408d80571006) (w 0x1bac3ee87bf1042 0x20a440382290b9e 0x1aa43e488650e5a 0x1f84280867b06fa))) (q (q (w 0x36c32c4057867a 0x4b624b87110156 0x104220ec1090019 0xf9c2eb44118936) (w 0x88418589ed06a6 0x7d449682530ff2 0x1ff402a8411100a 0x200c0e88101006e)) (q (w 0x8408d8057025a 0x1bac3ee87bf1042 0x201c11487f10b9e 0x1f24432872d1052) (w 0x140433d837d0d52 0x9fa02bc33d0fc2 0x1b5425c83770ac2 0x7d40f980b70806))))) (q (q (q (q (w 0x99c295889b03ce 0x1db43fc83b310be 0x126c08087fd00aa 0x1984351880303a2) (w 0x201c11487f100ae 0x20a4010833d0236 0x20843e4872d10ca 0x1f841be86a90f7e)) (q (w 0x1bac3ee85010cf6 0x6a42f584b880af 0x36c33781410802 0x1f1c3ce87bf1042) (w 0x2ac0e181408203 0x1fe44ee826707d6 0x3413689a3040a 0x1fc4201810110da))) (q (q (w 0x21941be867b0a02 0x160408886a10f92 0x168c1a64101900a 0x31a096c3bd03de) (w 0x227c4d14027804e 0x9c006805f04da 0x160409687f10202 0x1ff42ec8787100a)) (q (w 0x1f841be867b0a02 0x1f2439688651052 0x9e08886a10f7e 0x3402780db0281) (w 0x4cc18c81c31346 0x9c3bc8433109a 0x9e35081110e22 0x31e35085db0c1d)))) (q (q (q (w 0x1fc11c85db0b81 0x4240a081c3038a 0x100433780c7001a 0x100c0fd81390156) (w 0x20142c086a10fe2 0x6bc03182508203 0x4bc0f7839d0a56 0x40416b83bd12ca)) (q (w 0x1ff421a85d90f0e 0x219441487bf067a 0xdf435487c90e5a 0x1bac3ee85010cf6) (w 0x3c41a740639006 0x10a4244871b0ae6 0x1004055845f08c6 0x100c2ee8139097a))) (q (q (w 0x20843de878d100a 0x1aa43e3879d0f7e 0x40624d85010cf6 0x5043cd84e10b55) (w 0x16ea096c0db0616 0x204c03f86690c52 0x137421485e10dd2 0x1e3428080f1021a)) (q (w 0x4ce24d86a10f7a 0x7f4054866b0751 0x4b400680cf02aa 0xc2c13683c70266) (w 0x4040fa892d0ff2 0x1aa43e488650fe2 0x1f74280867b06fa 0x6bc15241018dd6)))))) (q (q (q (q (q (w 0x4b61de812f0a56 0x46c031843b0202 0x1cb44328829067a 0x19ec1be86a90f92) (w 0x1db2031c8030a02 0x226c3f64101883e 0x4be1be83b310be 0x71402487490019)) (q (w 0xf1c080807b00f2 0x2ac05b812f0ff2 0x27bc27584bd0ac2 0x1e343f88403018e) (w 0x1f2443288290f7a 0x1f743e3879d1042 0x1e1c402849b0dd6 0x14041be86a90f7e))) (q (q (w 0x176423d867b0bb2 0x1f2439687fd086a 0x140433d837d0d52 0x4e2024c0371006) (w 0x1fc440284030812 0xd6c09a81fc818f 0x88418581331442 0x7d449682530ff2)) (q (w 0x843f880c70baa 0x1aa43e4872d10ca 0x1f74280867b06fa 0x15401b86a10dd6) (w 0x18c024843b025a 0x1f7402b80271006 0x8419e811b0dd6 0x1f2439688651052)))) (q (q (q (w 0x19ec3f0837d0d52 0x116c3fe40278a02 0x2ac4ff40498912 0x1a8c088845d09ce) (w 0x22142ad81d900ab 0x20a450b87dd0a86 0x1e743df88210f92 0x1f841be86a90f8e)) (q (w 0xe1418185010cf6 0x10a421e804880af 0x3c40d484dd0ae6 0x12620081450292) (w 0x8401380570fe9 0x12f40558048804f 0x20843de878d0272 0x1aa43e3879d0f7e))) (q (q (w 0x12624d85010cf6 0x1fe413881e310bd 0x15e118876d05c2 0xef413c82d11211) (w 0x1ff402b87f10bda 0x137403f842b0462 0x274407881a9038a 0x1e341c383570292)) (q (w 0x1f2443288290f7a 0xa5202bc3750d52 0x4dc1de880503f2 0x1fe433183cb0fe2) (w 0x2ac06d8267001a 0x12429c802900ae 0x1f2443283870b5e 0x140433d83750d52))))) (q (q (q (q (w 0x16e4401849b100e 0x8401386eb0fba 0x1d2c15a83aa8093 0x2ac4d381430e26) (w 0x3c42b4848d097a 0x136438d84470ac2 0x1643fe85cd0856 0x200c24d8049006e)) (q (w 0xcf408d88070b72 0x1f7401383870042 0x20843de878d0dd6 0x1aa43e387290f7e) (w 0x126280867b06ea 0x179202bc0210c75 0x1fe43fe86630c7e 0x36c133862d001a))) (q (q (w 0x84c40280570156 0x1bac3ee83870b5e 0x20843e488651052 0x19ec1ba86a90f7e) (w 0x1242a488030a02 0x27ca02bc021004e 0x21f42cd85e303c6 0x2dc06485410a76)) (q (w 0x174c203862d0272 0x1ff421a8971100a 0x1524401805700b2 0x22a402486a10466) (w 0xdd435487bf1042 0xe1c33d85010042 0x78420e4049804e 0x1a84119878f1296)))) (q (q (q (w 0x285c3fa4057900e 0x2be35180ae80c7 0x188c40a830302f1 0x1fd40138021070e) (w 0x241c13b40c78092 0x34410822d0f7e 0x31c05580e1097a 0x140405788030936)) (q (w 0x18c3ee85430cf6 0x841c38623102a 0x2be02487f5004e 0x205405785e31195) (w 0x1243fa83870c46 0x1dc2057c021004e 0x10ac25e871b0156 0x156c02a88030936))) (q (q (w 0x1e34410879d0ade 0x1a943de87bf0f8e 0x15c33d85010b9a 0x14c02c805b0ffa) (w 0x6e42a180af009a 0x1fd418180630fba 0x8401383870092 0x8422540279002)) (q (w 0x20a411487f1004e 0x26ec3e488650e5a 0xcf41b8867d0093 0x15840c784de80a7) (w 0xfec08b82d50dba 0x1f740dc83bf07fe 0x200c215804100a6 0x1ff421b850b13b6))))))))) (q (q (q (q (q (q (q (q (w 0x1ef43c685cf004e 0x1ca43e488651052 0x19f440389bb0f8e 0x1a2c202405386e2) (w 0x1fc406f83f7046a 0x219439688290452 0x19f440389bb0f92 0x44419e87e106e2)) (q (w 0xd6c144874480ab 0x1fe435f830b075e 0x1b740c383dd0aca 0x45c16e82d507ae) (w 0x6e41df83ff07f6 0x139c0d080550fba 0x1fc43518111094a 0x219439688290452))) (q (q (w 0x19f440389bb0f92 0x15619e87e106e2 0xdc433e8049100d 0x158447b4049867a) (w 0x27343bf86dd0a8a 0xfec08b852b05aa 0x1f740dc83bf07fe 0x20a4029843b0092)) (q (w 0x1f1c3ce87c910ca 0xdc433e88071376 0x8402a88091006 0x1fc2024c7e1004e) (w 0x46c22483230896 0x59433e83710962 0x1cb443287fd0bb2 0x19f440486a90f92)))) (q (q (q (w 0x14e010802706e2 0x111202ac5551359 0x165c17a82f7003a 0x272c12e82950b36) (w 0x15440285d503ea 0x22a422480530876 0x1aa43e487bf10ca 0x12c401088ff1012)) (q (w 0x14e33e8371004e 0x1b741ee84ed0ff1 0x21941fd811707ae 0x14ac3e482d51052) (w 0x142c2ec896112de 0x19f41b889490ffa 0x1b3a02ac3bf0372 0x15e30c83c90d76))) (q (q (w 0x14e41ee87f90d0e 0xfec08b89cd0dba 0x20a4432879d0fe2 0x1f243e382d505ae) (w 0x202435489090a56 0xdc40dc83bf00aa 0x14c3ee40558cfa 0x9c010804900aa)) (q (w 0x1fc2024c7f50fc2 0xdf43774053879e 0x181c51784d080ab 0x24742c0841901de) (w 0x17543fe8807100a 0x1542e285d90b9e 0x11744048a170fba 0xc0c072868f066a))))) (q (q (q (q (w 0x843f08049070a 0x7540664049804e 0xcec18d85b30036 0x1374329864f0946) (w 0x1734215812701e2 0x1ef43d2878d0236 0xdd447687c910ca 0x274417240558cfa)) (q (w 0x1543fe80590b5e 0x16e440188090872 0x1fd41c384b1100e 0x15606f81650c72) (w 0x1fc420081f9138d 0xdd433e844b0e2a 0x10d44b888050ba6 0x219445485e50ffa))) (q (q (w 0x23b43e487bf1052 0x1a8411985491006 0xdd433e844900aa 0x9c02486390fea) (w 0x20bc4e640558042 0x16cc29c80c303aa 0x193c267833b0636 0x3c426e84990ca6)) (q (w 0x2cc4b784b1024e 0x1ef43d2878d0856 0xfec3e3879d10ca 0x142c35287c91052) (w 0xefc0dc85cd0cfa 0x16e31c87f506ea 0x343298259115d 0x2ac06980e30676)))) (q (q (q (w 0x1cdc4024063870e 0x197c32b868b06a6 0xfec1eb806300b6 0x10ac3c687a51052) (w 0x1a9440187bd0f92 0x10dc28585cd13b6 0xdd433e83870ffa 0x18e43fa83bf0372)) (q (w 0x22ec2ef405b900e 0xe1c3518111092e 0x17b4230406380b2 0x5244e881cd0132) (w 0x22e204cc059070e 0x38c14a800d03c6 0x219404c80ab01a6 0x23b448487c905a2))) (q (q (w 0x18c40188090872 0x19f41c3805b00b2 0x1f741df81b906ea 0x12431c87f500aa) (w 0xc6a02dc021004e 0x34177804d0dce 0x1da438783530212 0x20a443283fb07ae)) (q (w 0x23b448487c905a2 0x8cc2a488031012 0x6e41df805b0d42 0x19f41ba80550fba) (w 0x12431c87f5070e 0x1472010c021004e 0x8ac0984027895a 0x218420382aa8093)))))) (q (q (q (q (q (w 0x16e1e7874e80ab 0x212a031ca270add 0x1b7409d80450026 0x95c0d781c1044e) (w 0x175433d83fd13b2 0xd1407e89b48027 0x103425c40458686 0x16ec0ed82cc8133)) (q (w 0x5641ea40af8b82 0x1438680ca818f 0x7a40fb849f000b 0x2084211898b0972) (w 0x6641f640cd880e 0x3be50a842e81c7 0x2362013c10b004d 0xc4c0134101860a))) (q (q (w 0xb60168424804f 0xb4093c83308d9 0x61409b84850c12 0xe2c1e8806d0d9e) (w 0x1a1c06f8519027a 0x1aec511406d8aaa 0x23bc3358944825b 0x872097c687026e)) (q (w 0xc1c3d780331446 0x96c198812f0cda 0x4c62aa868707a2 0x4ce16e81b707f9) (w 0x4d6182822f11b1 0x4ee33e83bf08a1 0x27d2013c0cf004d 0x1f9c30241418cce)))) (q (q (q (w 0x1604057871882f3 0x2be219869f0bba 0x13a20d7c0db0f99 0x1de446181a10ce6) (w 0x2be34280ae836f 0xce20e2c2d70c85 0xcc22f41d1842a 0xb6c1fe41d5884e)) (q (w 0x1cc0be41d98382 0x1ce1f680e300f2 0x237a0f3c4010d65 0x8ac2d841ef8406) (w 0x864433846c83f3 0x24bc2a7855700d6 0x11b20fec6bb0796 0x80e189815508d6))) (q (q (w 0x5f40bf806f1039 0xeb4147828901c6 0x33c189815512be 0x1e1a067c6bb0796) (w 0x38447c40e389fe 0x57e0cf815e82fb 0x227201ac04f0069 0x40a027c683016e)) (q (w 0x5e2102c49b093e 0xc441cd417988ea 0x57c1d642138b12 0x211c3b1415f874e) (w 0x166431e859c8433 0x17442158886843b 0x8644dd422789ee 0x8a61de88568433))))) (q (q (q (q (w 0xfea118c6790d4d 0x1f4211ac1b90782 0x12b4085814500b2 0x31a0a2c38901a2) (w 0x2342b940c78796 0x40a11cc1c107fa 0x10340024103902e 0x194c17d84bd0972)) (q (w 0x19ec2e98422800b 0x161446742598a02 0x5642a781ae84bb 0x274404b81cc835f) (w 0xa7c03241cd8292 0x5b40b780c308ee 0x1dc39086f9029e 0x273404681690756))) (q (q (w 0x155409640658ae6 0x7fc0858874825b 0x3940a48143009a 0x66c2b2404d8712) (w 0x53e1c485328293 0x9c421b85b704f5 0x4a41078939039a 0xc1c0a084e7001a)) (q (w 0x5240a2814f0cce 0x23fc267854b009a 0xe240728687094a 0x4a634784a8809b) (w 0x219c15682e700e1 0x1c630883c9051e 0x51634384a71319 0x52629c83c91445)))) (q (q (q (w 0xcda0a7c583032d 0x40a0b4c30901a2 0x8641a383e107be 0x13c4f788070456) (w 0x38c40284030546 0x135c28b87fd0bb2 0x1ef441f80290236 0x1f1c3ce87bf1042)) (q (w 0x219411487f107a6 0xbc428086a90f92 0x843fb835f0cfa 0x13e40086eb0fba) (w 0x20140fa893b06c1 0x9b4067800d03fa 0x1fc410c83d90ff2 0xd7c33e82f10452))) (q (q (w 0xb7400941038fee 0x20a43df82f1008a 0x20fc07f87c90e5a 0x140435487bd0f1a) (w 0x1160fa835f0cfa 0xcfc11180ef0e35 0x2dc02283f113b2 0x20142ea81f50d62)) (q (w 0x33c006800f03fa 0x46c1d987f904da 0x8a43f887bd0f1a 0x2194396810305e2) (w 0xd7c28086a90f92 0x1bac3ee867d0fee 0x1ecc1ef87b6808b 0x904295833b032f))))))) (q (q (q (q (q (q (w 0x146c07f843b008a 0x20fc178804f1006 0x1f2443287bd0f1a 0xd7c40085010d52) (w 0x13e33e80210fee 0x2141d3855b0281 0xfc44da828904ae 0xd1c03f83d707c2)) (q (w 0x6dc078810f0f4e 0x1ff405b84330b86 0x17540fa80e30d62 0x3c06d81fd100a) (w 0x1fe41368027001a 0x20fc3df80290766 0x1f1c3ce872d0f7a 0x219411487f107a6))) (q (q (w 0xbc428086a90f92 0x1bac3ee835f0cfa 0xcec4b18196801f 0x20a417882410a56) (w 0x140435487c910ca 0x2012042c67d06be 0x342ec80e303fa 0x200c13680cf008a)) (q (w 0x2141d9800f0ff2 0x1fc40818807009e 0x1efc432872d0452 0x1bac35487dd0f92) (w 0xd7c17888010a02 0xe2c3f0867d0fee 0x1fe2007c3150042 0xefc1d987dd025a)))) (q (q (q (w 0x1f72022c6870762 0x1fe408b83c9014a 0xf7c1ec86dd083e 0xd8c120852b100a) (w 0x3fc11487f1008a 0x20fc3c688651152 0x200c3de87c90f7e 0x13bc28a85190d52)) (q (w 0x843fb835f05e2 0x13e00787e10cfa 0x1161de80450fe1 0x20644d282430f65) (w 0x9040ba87550f92 0x6e433e835f0be6 0xffc08b82bc810b 0x2012052c82910ca))) (q (q (w 0x1ff440385d5015e 0x1f243f789bb134a 0x2141f083df014a 0xd7c47f87dd0372) (w 0x2163f0867d0fee 0x1b7422581170fb9 0x3fc11483df0fe2 0x20fc3c688650482)) (q (w 0x23b429587bd0f92 0x11404288031012 0xbc43f0800f009e 0x19f401087f706be) (w 0x6bc174846c801f 0x82c027c06b10ce 0x1fe413680cf001a 0xec41de83b30fe2))))) (q (q (q (q (w 0x22c15b885a810b 0xd7c1fc83fb0f3e 0x70416d890a8117 0x19f40f586d504fe) (w 0x9b4027800c814b 0xf2c4af80a50fe2 0xf5c1ef83d90ff2 0x32405b81e30116)) (q (w 0x21419d89630f66 0x1f2441f882910ca 0x1bac35487dd0f7a 0xd7c17880290a02) (w 0x3c33e80210fee 0x3f400d808a809f 0x21943d380ff0f66 0x1f2441f878d1052))) (q (q (w 0xcec40180858f7a 0xbc427785150d52 0xcea045c67d06be 0x200c40488ed010a) (w 0xd7c178808b11fe 0x70c2b340858cfa 0x31c0ac85370a2a 0x185c304846d028a)) (q (w 0x1fe435d83cb0d9e 0x37c2aa808507b2 0x11434380210fee 0x2012042c04f1002) (w 0x230c2d3880710e6 0x3c40f180ab0b8a 0x1e9c3d9882b134a 0x206443d84a50ffa)))) (q (q (q (w 0x1d5c404850b107e 0x4ec04587530eaa 0x6e433e835f0be6 0x1940a487f08117) (w 0x1e743d9880b014a 0x1f1c06188650e4e 0x242c40180a58f92 0x1454354833b0166)) (q (w 0x19f41af82f109de 0xf7c1f081b90d0e 0x22c1ec87f90d76 0x200402280850fba) (w 0x2be01087f7009e 0x149429381d7105d 0x14e42b78065139a 0x1c9c3ce84cf0f66))) (q (q (w 0x1f1c05580c310ca 0x2cc48587bd0f92 0xd7c17886a90676 0xf7c1f081b90cfa) (w 0x1c432d406587b2 0x104c20c846d100a 0x78c055814509a2 0x1a1c1af87b31056)) (q (w 0x2de4df880680e3 0x1064236880510e6 0x1a1c0a284d10826 0x80412e40c3894a) (w 0x230c4038873100a 0x34c00688e5024a 0x269416885c50186 0x20643ab87bf07fe)))))) (q (q (q (q (q (w 0x16449c80710e82 0x1294032850b0ffa 0x6e4343867d06be 0x1661ec87f90fba) (w 0xcec05980a51215 0x164401880911da 0xf643fc86bb015e 0x6e404583e107be)) (q (w 0x1a1c02280850fba 0x19f4007804f1002 0x843fb835f05e2 0xc143998956801f) (w 0x7143f8404585de 0x8ac022805b0672 0x10ec2ec808f100e 0x1fe2027c3690d12))) (q (q (w 0xed402cc803004e 0x1fc4200800d0272 0x20ec2d082070436 0x13c3fe85e70e32) (w 0x153c4e1846d0b06 0xa41b4868901ba 0x14e430983b11002 0x13040f3800c80cb)) (q (w 0x281c05580d101c2 0xf043fc87f1042e 0x4dc03287dd076e 0xec440080290d12) (w 0x17fc0f8881080cb 0x14e451186cf0fe2 0x1fd4344811b019a 0x1aa43df8029001e)))) (q (q (q (w 0x843fb83690a02 0x200a038c5d50cf6 0x16fc4df84290e36 0x17840ee82c908da) (w 0x201c19c83a702b2 0xcfc18283d71202 0x1fe400989530442 0xb5c1da81f113b2)) (q (w 0x1ef43c687bf0fe2 0x1aa43e4872d1052 0xec433d83690a02 0x1fe2042c7fd0baa) (w 0x254c1ec8807144a 0x1cb441487bf0026 0xda428086a90f92 0x1e0c4de408b8cf6))) (q (q (w 0x1fe440383d90bc2 0x1c741778667008a 0x189c31b40458672 0x12244ab88070bc2) (w 0xfd404e8573000a 0x22c00682d107e2 0x11b402281e3042a 0x18643a885390a9e)) (q (w 0x1c43fe80851446 0x46c0b280dd1386 0xa400787f50d12 0x1efc41087bd107e) (w 0x140435487c70f3a 0x19ec01087f706d2 0x78c38e40858762 0x266c21180ab014b))))) (q (q (q (q (w 0x123a057c5431042 0x1dc2ac877b08de 0xf841ef80890a5e 0x1efc009825707ae) (w 0x1aa43e4872d1052 0x175433d83690a02 0xa2408383ec8027 0x14b43ca852f0152)) (q (w 0x230c40340b38a62 0x145c256810b0187 0x15840c488030682 0x11bc247877b00ee) (w 0x85400680b30ab2 0x22143fb83690e3a 0x150c28081b90ae6 0x1ff418288010fba))) (q (q (w 0xb541f881ef045e 0x1fe41d882d105ba 0x1f741e087f1076e 0x1e8c11783388167) (w 0xff400983d703c6 0x288c30c80af0166 0x15cc3fc87f1060a 0x150c0dc83b70782)) (q (w 0x20142ea80850fba 0x1a2408d83b100ca 0x20fc014800f0fea 0x1f2439688290f7a) (w 0x1f1c3ce87bf1042 0x1fdc1b485010d52 0x4e400867b0042 0xb5c09c8a1b00b1)))) (q (q (q (w 0x86c3f88401001a 0x1c6441d85a1040e 0x160c02787fd0bce 0x153c2ab846d0c1a) (w 0xda434481370a72 0xf4406e88010052 0x3437886d0809f 0x257c03b833903ba)) (q (w 0xf5c1ef8305074e 0x286c1fc82570ff2 0x17541b482d703e2 0x26d4102809880b3) (w 0x1c4c1ec8343068a 0x80c1d580050ff2 0x22c00682d5013a 0x11b402281e3042a))) (q (q (w 0x1d4429c854f0aae 0x1ff402c87f11446 0xf44027880500e2 0x1a2408d816501ba) (w 0x20fc014800f0fea 0x1efc410872d0f7a 0x20a400989630a56 0x19ec28086a90f92)) (q (w 0x843fb83691002 0x5b42378018800b 0x14bc0a5855902de 0x1fe437d830513ce) (w 0xf641e78a2304fe 0xfec3f882d507ae 0x150c0dc83e51216 0x14ac4b180050fba)))))))) (q (q (q (q (w 0x1f2441487270026 0xa433d85010d52 0x3c3fa86891002 0x1601087f706d2) (w 0x270c009c60908d9 0x1b40a2887f0d9e 0x39434485550262 0xb0c02e82ae8033)) (q (w 0x184414783ed00f6 0x34236815b0b22 0x288c10a854b0aa2 0x1fc435d871d0ea2) (w 0x1f741db83c10ff2 0x39434483b10032 0x661e88018808b 0x9bc027ca1309a1))) (q (q (w 0x17544d240598832 0x196402805d8cf2 0x1fbc3fe851900b2 0x14c4412405981ca) (w 0xe9c4f386cf051e 0x1fe430c86bb060a 0xfec3f883d707b2 0x1643e4882907ca)) (q (w 0x1660dc83690d12 0x13e20c804f106d 0x1fbc3fe851900ca 0x1fc41f2875710f6) (w 0x16404d83cf100e 0x11400c87dd0372 0x1fdc3f0800501ca 0x3c3fa86890042)))) (q (q (w 0x2054508800c800b 0x661c4847d1142 0x84419b8671119d 0x11607283890d12) (w 0x1aa440184ef0099 0x114402867911da 0x1d5c43d89051002 0x1f743fc83d90c4a)) (w 0x1400c83d1078a 0x1a2401087f706d2 0x2c00f0fea 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1253494),(9,15906586828),(17,7969822190145161576581),(18,332148824689126414179463418089370253705364),(19,968376734759198867),(20,2056277),(22,1026932878649893005),(24,974901),(26,60755754297986471634763909),(32,99135754527523827993616401),(36,19608465954864193977193694692154613796),(37,5071211536932491250450796930990230),(39,604184563086929999375577292948),(40,10469744725),(41,12685058092),(42,3800484189480675639332),(43,134155184070829),(45,1031423832416952468),(46,206714964467753),(48,35062243352570566833111065),(49,871585354523707688695125180448),(51,22838394147670992534588661047346903572227323732101),(57,33899188298270119544435146060494700676),(58,8117522257819062239384),(59,213858098855952),(71,9003051565392493904072),(72,66497856761726133494538388),(73,609131788111892360949530804372),(74,815240603533222034),(81,73751411787507996986376340),(82,9002853380617992831013),(83,117658147291287),(91,129207046316134),(92,693273020434064477219677478917),(97,7969961829224621981798),(106,9002826354621578190995),(119,3763460089244863840260),(128,102816686710932),(130,96717939655672579701866505),(140,74357461130824696754151574),(147,1053959424484868244),(148,7859263336088862007444),(149,1126034062630944956),(151,1031445275242627220),(153,11806195461140087283729),(154,842274297536069785),(155,137454323204284),(156,414379000178704440),(162,120411020501140),(163,4381495706021261492624337459609732),(167,1099007517064200356),(174,986391685037916307),(175,619035913036677177452637946002),(176,1126034062026702892),(179,841834288809837219202749177885),(180,9002839869818506780819),(185,968391031363182740),(188,490950639540117548),(190,6936804533563640979589),(192,2056341),(196,1585317652275126295),(200,107598678072269438676475945),(206,3505165132670800609296),(208,1826971),(211,6936818042712450351248),(213,11806186455591106633753),(227,102761941677051505598177305),(228,74355727132375418508853392),(229,10805805208),(232,73751411787513495148462213),(234,574473094970082794893888233608),(236,1441185969377484817),(239,8707709974639616966796),(240,74357461139831896210219171),(242,732891937394538163725098360867),(252,886400735498763035597401940009),(253,3837337146331765342228),(257,619035913626977496358974627987),(265,9076838532891104731299),(270,13134568226422339960868),(275,7261949424761281343178090410745894),(279,99516675203221),(280,1693418338057494584),(282,1441185969377484829),(284,106397278456674089878093841),(285,819750801170038951),(291,12544182333624384331796),(293,99516675235989),(298,221519075162676594288500897901043367037336191871688712),(300,15385039471619370197028),(301,7859159753297432559773),(303,3252549),(304,31435318207184098411487264),(306,30528513220555479160430617),(309,968375087236694163),(310,102815948365981),(318,3449113),(319,215507366297616),(320,3837319117087902662688),(322,309054435489329930121154516824058735109352444733374480),(323,7859159753297432559769),(330,11363464596172608667668),(331,13909308934777972645929),(332,3837319117087902662685),(339,84628017358724685340286996),(340,8449581680390569533588),(352,3481897),(359,11437427216151650689062),(364,732891937394493123879929782280),(369,11879686302),(374,128654404575399),(382,93696104703966974746763283),(400,16845971609),(403,11806195462790361358361),(405,167678610489360),(406,4990042272649342409390900605296790),(408,846777897163456660),(413,35666558575835301059903508),(420,6936804533563037032601),(421,103367511405016790553763859),(424,855785096552431766),(428,11806195463339915870233),(435,12214280217),(437,6287839149721668752245907385352196),(445,12080062489),(459,12986922209090927329311),(460,35062095724576980114677792),(463,108203214755541697383677987),(465,584365431650461100515561529484),(466,855787295844155546),(469,220455168622608),(477,1126034059878572125),(486,9002835366219483422873),(497,93696104717478324525588505),(498,1441176622521909277),(522,3088681),(523,3547417),(525,534854479687616651637969551493),(527,2056421),(528,8707894651364685750405),(529,8458052038247658741672578189434916),(536,8670375080394481713168),(553,292188911588502819581324623894),(554,7859159751647963676829),(555,846773498580074636),(556,8707921676260649337003),(558,65289927187904619238072468),(563,222658218901580),(569,1585318751787130912),(572,123322977940653436698058772),(574,9002857885867424686243),(584,93694961032856553415655449),(592,3911101602428839280644),(597,71032841529075849917472932),(601,842274297536200868),(602,107598235323379625314517013),(605,12544200349672429617172),(607,881516070650823149021578207252),(608,1531270607113789460),(609,968382783817941139),(614,8117526769666905841817),(618,10330559516384881221640),(626,999917878962077846),(632,1585318751720087581),(637,73751264213560905203613829),(643,102762421292397422382063641),(646,84627500849882925092773908),(648,13423018073),(657,871615572171401731638162620446),(660,12618104421207048380486),(663,8154447273364238590130),(666,1603340847884836900),(711,933434598162037659675272847380),(713,10469253145),(722,1062977070777794724),(724,851283145990242348),(734,1474679),(735,1071984270166769830),(740,66497819940297229112336524),(762,8744815141316982169778),(773,129208119943341),(781,15906586797),(786,1441185969578901533),(800,6247249584408998081345936569999380),(804,9076770979994393542803),(805,107598678076773038303813667),(806,604186074244249558057103949956),(810,74357461157846844609806505),(840,732915213238365811758548197384),(854,206715166064696),(855,93091568007183366327926804),(858,1387155418434150425),(865,855785096552300583),(873,257522056795314166894040481812),(874,216056316706820),(875,16624427273292065200537604),(876,1441184869127626784),(877,1099008066954502308),(878,217706389553168),(879,220459195646028),(880,224852409729028),(881,224853215133712),(890,959370087072440467),(891,3350793),(894,126034132481866612198375459),(895,16577388646),(896,128451984121095870547787811),(897,15905620012),(898,583965419778733641543896270535980684091412),(899,124825317342716425280978979),(900,7564011843719496237213),(901,3252501),(907,1540282755446382614),(908,1099004218328031396),(909,103367511405016791560798230),(910,9002853380617992962196),(913,102762974726247580644352020),(915,3547421),(916,3514697),(917,1697891148339019805),(918,3547433),(919,33253131939832510932431732117450266018616617238563),(920,224307486343244),(924,292188911366997745268137574420),(925,3219781),(926,9076798002144061104275),(927,11806753909693911326752),(929,118211795460249),(935,8449455562006669402260),(936,99517413482644),(940,8523395679382683590806),(943,25390246441303525124358148),(947,3252551),(950,9224214310602019152016),(953,217710416576588),(954,11806195462790361489449),(955,693273020692386448246155976724),(962,8080529691580627828893),(964,8670825501939333521581),(966,3383639),(970,8154447272264659714180),(971,8670825501389309190301),(974,3514721),(975,93696104730989123407880230),(977,9224227824150619988131),(978,3383655),(983,990909029164671124),(989,37726371519693595086924356438105571789191977779204),(992,113643380997842478062567465),(997,91819019894903),(999,1031445275377049801),(1001,14362542169),(1005,99517816127620),(1013,93695551328668561455898665),(1015,25233530921),(1017,3387454592721786398483201567039524),(1029,12986917703841965408285),(1031,15705284765),(1032,2393611567964845825522168060379172),(1034,99517145063570),(1038,128657693180061),(1039,3911115109376611991556),(1040,3416405),(1041,97020577083078641820778516),(1043,15705284821),(1044,3547457),(1046,8781695141208057897161),(1047,218255339962372),(1049,120410819035284),(1050,3088705),(1053,1044961022799421613),(1054,1026915284316102803),(1055,3383607),(1056,1603338098971279396),(1057,9039746869864923635853),(1058,35667148984238949454512157),(1060,584378427639960483573290868876),(1062,8523364151435908800665),(1063,3854123346672659976590779779186838),(1064,1445720359357448248),(1065,762606126775075623240781414445),(1068,71333560125763489279221905),(1070,9224218816401341014189),(1072,1693410090444988472),(1073,9076798002144061595846),(1074,3547445),(1077,9224471044920522014877),(1079,959366237305086098),(1080,117110136389781),(1081,206715099062328),(1082,99517815996548),(1083,71333523232275341860118673),(1084,117112149655684),(1085,3449209),(1086,3726688208735562776580),(1088,732891031327367254858969456648),(1089,1441185968840581145),(1090,1585318751787196445),(1094,3911115109377417396240),(1095,107598678076774687773073476),(1096,9002857885867424719011),(1097,93090424327065744601137177),(1098,3088725),(1099,693272114366956623696335413268),(1104,9002857885867424555155),(1105,15906717914),(1107,84628054252205135909519377),(1108,3416421),(1109,1040432681274597526),(1110,13208332683067693391913),(1114,107601666485341776270606372),(1115,1950088878778253332),(1119,35667591791664011623661600),(1120,12544308434414017421337),(1122,881448370804924729788666847273),(1123,4353918046786837479460),(1124,828761849185280164),(1126,3911115112128210075664),(1127,125909249368228),(1128,3416349),(1129,73751411787513495148585108),(1130,127008962420909),(1131,9003074085041173471428),(1134,1441185969645944857),(1140,1941722),(1141,292188911957505262745366757412),(1142,206715971362872),(1143,129207985995964),(1144,604171565474004530247530422421),(1146,12544308437712955416596),(1147,871611340894139586790537035792),(1149,8707894644216182374533),(1153,544755279439118144216222564484),(1154,206716105564216),(1156,35667591719606417585733664),(1158,73752924434039987816964244),(1160,73752924452054386326446228),(1161,3791284591385592259336257910984269128706162692),(1163,1044961019779457187),(1164,7932955736791659724950),(1167,75564800543959785789448349),(1168,102762974739760578751537172),(1169,84628312650745602659000340),(1170,13872474009369768820777),(1171,11806195461140087250961),(1172,13872978427922203877432),(1176,66499000599488434212601996),(1177,213862125879372),(1182,1884279),(1183,1099007517265797316),(1184,9003002020299303198916),(1185,1053968221517553861),(1187,216057726263300),(1190,22971287871307612950732804),(1192,732891635790277066021579030536),(1193,732891636823294734149783724068),(1194,117651435364375),(1197,1693410639395356697),(1198,74356870835014338048475289),(1199,9224227824150619857043),(1203,3837314613488275292189),(1204,73752334255334215747051668),(1205,8634107667922417778821),(1206,3514649),(1207,3837251563093492105245),(1209,31435318189156504420139028),(1212,71334187369106840803901597),(1218,7932955736791659724953),(1219,73753182900152593737392292),(1220,102762974708232082421948436),(1221,12544240884268099248148),(1224,6789163018732611969033),(1225,828761849185280169),(1226,8707908163813305188516),(1229,12544240880419002884116),(1230,10330559518033678876692),(1232,89767022219441209998868516),(1236,1491063),(1239,419247151069618309790499173073435807055876),(1240,3911137633424881598480),(1242,16624242828372074685399044),(1244,13171506757163304026168),(1246,1108014716520554662),(1247,129208120172745),(1248,1126034062026842300),(1249,1126034061020070045),(1255,2393591759715254546336641207083049),(1257,19042721724464280809750537),(1258,11843206045077848104980),(1260,2393611566755329507414853835604004),(1263,1112484776747786402),(1267,104466155479194),(1268,7859159753297432486053),(1270,9076626847213796245663),(1275,1896080322094366776),(1278,25993897577256564964868112),(1280,102762974726248130400165907),(1281,1032473428561955796012945842181),(1282,841834288957424684241984593945),(1283,1031427131153162388),(1285,1441184320110125085),(1286,9002857885317668741268),(1287,125909249466537),(1291,100617461932185),(1292,11437373172956055093273),(1295,841829755338013664344149499929),(1297,1126034062026703021),(1300,1261054628464893974),(1304,2056408),(1305,3434472662060854829291283694155156177641668612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1789934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e091899107f9 0x287c36a86f3008d 0x6632982f505ee 0x862ab86210d9d) (w 0xb7a022c40b0975 0xe4091404d8656 0x1db417588768073 0x11c37b878080b3)) (q (w 0x2241238441091e 0x140c25d85730246 0x19630e86ce808f 0x2652036c6a30c91) (w 0x1c630982110bd2 0x2202042c60908b1 0xe0c4c9408b85ae 0xe0c19a40998606))) (q (q (w 0xb1c039409b8606 0x83c0aa895f075a 0x1962ab806480e7 0x2be02185d904ad) (w 0x2ce256811509cd 0x20ea01cc0bf0071 0x12ca05fc74f0ce2 0xa3415840c7860a)) (q (w 0x5ec2a7880f0c36 0x19ac25782028193 0x2442e480a900de 0xf3c3f2409182aa) (w 0x1a8432a40cd878a 0x126c27984bc819f 0x44c0a880a881a7 0x80c35e846c81b7)))) (q (q (q (w 0x38e10a871c81bf 0xb5c0f889a112a5 0xbc444940ff8aee 0x41e351895c8207) (w 0x2422087c5090d51 0x248444641138376 0x2f408e41179246 0x251c1a241258366)) (q (w 0x1963428064825b 0x8ea098c3c50b51 0x1204016413b858a 0x5062c68702805b) (w 0x2ca0a4c685029d 0xc43cf40b38d46 0x37e1e380de829f 0x247a0a8c6850e31))) (q (q (w 0x19ec06941558616 0x861e9802081a7 0x281206dc30f01b5 0x1a4c463415b8d06) (w 0x23e342808e82eb 0x3220bdc5cb03f1 0xc419d40c987a6 0x1863418060832f)) (q (w 0x13a0cdc6a103c1 0x172c4e7404f8d16 0x6de33c8810835f 0x89a0ddc67f0845) (w 0x68c01241c18d32 0x19e03c8066804b 0x1820bdc69b02f5 0x1a4c0d7406186f2))))) (q (q (q (q (w 0x6be2e981b68347 0x19a0dbc4ff0375 0x82438e406788d2 0x70e1c189188377) (w 0x11f408a802f0019 0xe0c0e18333066a 0xe0c3508118822b 0x33e1c180ce8233)) (q (w 0x2860c680a113f9 0x63605486650391 0x716070821b066d 0x612019c0330019) (w 0x35c00641cd805a 0x3a6074818481af 0xe3a0ebc3d104b5 0xf1436741e18412))) (q (q (w 0xe144c241e78d76 0x175432041ef8606 0x1e120fac5ff0e06 0x8540ef41f98616) (w 0xb7412b41df80d6 0x5fc03481a683fb 0x21f42cd417f8306 0x7fe2ea86ac834f)) (q (w 0xce2101c69508a5 0x1a3407382058436 0x83e34b86a88417 0x1ab2073c0e703a1) (w 0x64c10141d1849a 0x62c3bb4193831e 0x48c08286ac8317 0x234413e887b0eaa)))) (q (q (q (w 0x150c0b641058e4a 0x35406480948407 0xf4434482170e9e 0xce40f08334812b) (w 0x3041b981968193 0x1ce206ac2f10a12 0xdcc01880d507e6 0x35628486830182)) (q (w 0x105c0c589d309a9 0x62e3e482f30572 0xb8c24a806712f1 0xe9c144807f0c32) (w 0xffa033c3a902a6 0x1aa40cb89d50316 0x1a0c06083730062 0x5c404180a08317))) (q (q (w 0x105c393812502da 0x105c09180bd0366 0x191c3544171817a 0xa1448942199182) (w 0x127c18082d7112e 0x1f8423c80030002 0x70c37189fd0142 0x267409180f1010e)) (q (w 0x1f243df84171042 0xf5c35489090f7a 0x6fc181833d1006 0x19ec1ee83db0a06) (w 0x1fc42ea82608003 0xe3098619100a 0x1f72050c1bf0315 0x142405041c38796)))))) (q (q (q (q (q (w 0x6cc05e816c8143 0x40440a838e82db 0x86e4af81770672 0x52c29c816d0fba) (w 0xf1418281e70e4e 0x1aa43fc87c913ce 0x46c3fb89a907b2 0xdfc284802907ae)) (q (w 0x1264411416d8cf6 0x17ec3f886750db2 0x89e33d83a70f2e 0x20843fe87bf0fdd) (w 0x191c49e84bd137e 0x142411387f90002 0x6fc351867b06fe 0xc0c1e881150fc2))) (q (q (w 0x89e1eb88030052 0x1ff448489bf1279 0x18da114c39905ae 0x113c22682e30bee) (w 0x1b406d86750a3e 0x1d4400684c3095a 0x2ac11487f101ce 0x14e42a7846d044e)) (q (w 0x270c08a86cf0fc2 0xf5c258811b07a2 0x19ec1bf85090052 0x5b418188030d46) (w 0x33c49e40db837e 0x79c3fc80750002 0xc0c1bf83d70962 0x2f408d81cb02da)))) (q (q (q (w 0x23020e5c0db0fba 0x40b886470f16 0x52c4f387f907b6 0x4543f081050406) (w 0x2f42a181cb0d9a 0xc0c0df80db0fba 0xdfc33d816d067a 0x640183d70a12)) (q (w 0x253206dc3050435 0x11bc09180830022 0x156405e83c102d6 0x1c9c0a580db0fba) (w 0x279c182852f082e 0xf8435487f90f92 0x1fdc4d483d907be 0xa41eb84b10236))) (q (q (w 0x14e41f983ef0762 0xaec0ce40118cf6 0x1cb43ce82510ade 0x175435687c90f8e) (w 0x78c1058081100a 0xa4419c800d00fe 0x257c0aa81770526 0xf5c1c989e7074e)) (q (w 0x1fe181833d0a72 0x20e3ee80951009 0x105c4b988a713f9 0x201a04ac6ad0f92) (w 0x26fc4178251044a 0xce43fe86dd03c6 0x9540558043007e 0x20845018a01012a))))) (q (q (q (q (w 0x1f243df84170e5a 0x1fc404185d50d5a 0x1fe41ed83dd076a 0x270c2a7846d00fe) (w 0xfcc1f883ef0fba 0x1a8c19e867b0a72 0xc0c1d881150fc2 0x200c01485030022)) (q (w 0x18d4159409587ae 0x1d6206dc2170b4a 0x208402584bd0932 0x1ab44b987bf01e2) (w 0x201413285d50ffa 0x156423f848301b6 0x1fc44f3852f0342 0xedc05e83c10ff2))) (q (q (w 0x4543f0809502ca 0x19ec00886a30606 0xfcc1f788030962 0x140c1d886cf0a72) (w 0x61eb80290002 0x1fe436781b30385 0xbc417985390316 0x142435481970b1e)) (q (w 0x1a0c06080310052 0x12e00087f506f6 0xe94157815305c5 0x11b4006828f00d6) (w 0x155c2a7895f0f46 0x1b3c3ee87f10ff2 0xec41df83bd0766 0xf5c00087f50096)))) (q (q (q (w 0x17d445140018052 0x1fe4182804b8f0a 0x2561eb87f707b2 0x6fc00140db8fba) (w 0x36c18181150fc2 0x4365880307ae 0x80a082c37f0a12 0x1f244f387270296)) (q (w 0x26a41ec86a90ff2 0xdfc28483d70fee 0x52e05e81b30cf6 0x1f840a583030229) (w 0xdfc08281b30006 0x1b2c40183d70a12 0xf5c02541058002 0xed40b041158d96))) (q (q (w 0x25418181150ff2 0x436486cb0052 0xf040b04115820a 0x1b2c01481150fba) (w 0x41608280010d92 0x1f2443281030141 0xc428486830d52 0x2841de81608143)) (q (w 0x436486cb0052 0x608287f506f6 0xdec050c0a10fe9 0x41600081038d12) (w 0xa3c23680670019 0x1fc43c2895f0f46 0x4141df83bd0fba 0x219435a87f9074e))))))) (q (q (q (q (q (q (w 0x142401886a90f92 0x1a2436387f506f6 0xf5c00086770cbe 0x11c421840018052) (w 0x11b415c855d011a 0x242409c856f0ae6 0x6fc29c85570a9e 0x64c1e880290d9e)) (q (w 0x1f7435487c70f3a 0x13d433d837f0d2a 0xf4402540678002 0xe0c478404b8606) (w 0xa04dc3030136 0x26c3f080750352 0x19c36480db0096 0x12c408d87dd07a2))) (q (q (w 0x41bf84f507ae 0x1aa444a87228097 0x19ec27a86cf0a72 0x208446040678d2a) (w 0x13d424d86a90f7e 0x434a867b06fe 0x12e1bf80a10096 0x492050c3d10135)) (q (w 0x35206dc0f104fa 0x1a243fa800101f6 0xd6c31082ec81ab 0xe9c2fa80a708da) (w 0x12a053c7850752 0x44367404b8206 0x427a8029012a 0x11b2008c04b0762)))) (q (q (q (w 0x1f84367855700fe 0xc0c3ee87850136 0x68c3f8407f87ae 0x201c0328621100a) (w 0x29c2fa86a108da 0xf5c3c2807f0bfe 0x1f7404d87e10606 0x101c2f787ba80ff)) (q (w 0x11b4238855d100a 0x15cc2b7805b0272 0x2ac05885390a9e 0x1ef424d80670d9e) (w 0x1a5435487c70f3a 0x1f7401084f50cf6 0x1b2451140958052 0xe541da87f1012a))) (q (q (w 0x1f8401c807f0ff2 0x46c00883030136 0xfc41d884d70052 0x1aa43e4841707e6) (w 0x19ec02583ef0d2a 0x463ee800109ea 0x3ec23681f90fed 0x1fc43fc86110c42)) (q (w 0xef41d98067023a 0x1f7400887f50182 0xfcc1d8802907ae 0x1a5435487c9082e) (w 0x13d433d804b07de 0x1efc41088c10002 0x126c33d86950d52 0x12c1f7800109ea))))) (q (q (q (q (w 0x1ff424984868023 0x141c23685390802 0x1e243b6815b038e 0x208405387851086) (w 0x1efc3ee87f10ff2 0x1aa41df83bd0766 0x1fd42de88050fee 0x195c344868501aa)) (q (w 0xfbc00886770cbe 0x126c27a804b0762 0xf5c014800109ae 0x19ec10740018236) (w 0x12e4fb87568023 0x1504022407f8eea 0xfec41a810e808b 0x86204ac67b0002))) (q (q (w 0x21ec3aa88210cf6 0x6fc04a409b8eae 0x46206ac9a9014f 0xfec49e875701b6) (w 0x2843ee81b3012a 0x142400080d50606 0x1b3c4df881c812b 0x24941e887fd1386)) (q (w 0x1d5c04d887b0fba 0x200c0df800307f6 0x40538695127a 0x1f84014867b0a12) (w 0xbe41b54003812a 0x29a04ac7f71352 0xc053c7f50062 0xc34480a68007)))) (q (q (q (w 0x78c007400386fe 0x3e0a786af0442 0x20fc414892706d5 0x408787bd0f92) (w 0x7cc45b40a78cf6 0x19ec08780a70f92 0x35617880c10062 0x216206dc18913f9)) (q (w 0x69c0e785ff03c6 0x61c03a887d0b2a 0x14e42a0853b096e 0x1d625880db13fa) (w 0x192c2bd872f0e0d 0x9fc3d486d505fe 0x12dc0d3410380ee 0x1c02082c5410a76))) (q (q (w 0x5e4417828305fe 0x21f424785970efe 0x15cc25c855f08e2 0x12d408181050ade) (w 0x142412482450086 0x1c72058c0b10cf6 0x406344810103c2 0x18a023c0a7008d)) (q (w 0xec42f78611022e 0x23da031c0290006 0x1dec25d85630a82 0x1dc00b803b0f26) (w 0x3ec07c86d70756 0x47409188f503a6 0x205201dc0ab0496 0x270c01d833900e6)))))) (q (q (q (q (q (w 0xff416b82d30fc2 0x105c410879d03b2 0x1f243df87c71052 0x43f881bf0d52) (w 0x142418280030762 0x1fdc34486bb0cf6 0x92c080403b9352 0xee08d803b04da)) (q (w 0x20144df881d026d 0x24f42ea88030ffa 0x43c35688ed0fde 0x220c3ab887b1386) (w 0xc1d8800105ae 0x1f8435d867b0a12 0xee344803b0142 0x34048854f01bd))) (q (q (w 0x9b401080e70496 0x1aec344803b0fe2 0xc1400183b10236 0x5c32980468077) (w 0x1e7409184c11182 0x1efc3e384171042 0x1fdc4d480110f92 0x140c33d8543017a)) (q (w 0x36c09240478366 0x1f243e384170f3a 0x23045008647021e 0x1ce33d85430a06) (w 0x105c3df81d10245 0x19c039878b1042 0x1f8409982d50c32 0xff4023833d0132)))) (q (q (q (w 0x1fc434485030136 0x6cc05e83c10d76 0xec4000803b0fba 0xe404a403b8006) (w 0xff411c82b7009a 0x105c3ce83e30686 0x1f243e3883f1052 0x26a417c80110f7a)) (q (w 0x6fc28480010fee 0x1fc41d88a230a72 0x1fe40148689076a 0x20a023c0030076) (w 0x13628486ad0baa 0x11b433d824700c5 0x1f2420b80210a9e 0x1e742b987bf1042))) (q (q (w 0x1424181804d0f8e 0xec45118539037e 0xb7401483b50fe2 0x11c05087e105aa) (w 0x1fe434483b70fba 0x26c2031c0030076 0x48425c80750816 0x78c2ea80b1096a)) (q (w 0x2ac02d8339100a 0xb4416e82d500c6 0x153c23685ef0236 0x1f143de833d0042) (w 0x1f2420b80391152 0x19ec3df88211402 0x1343e3879d0ade 0xc0c3ee80a10fc2))))) (q (q (q (q (w 0x288c29c83b7008e 0x1a241da87f10762 0xc01d87f90052 0x20a41fe8509037e) (w 0x2843f0804d0f92 0x288c0df80470606 0x1fc43ee80290d12 0xec3fc83b5076e)) (q (w 0x8600183b10002 0x20a44328417001d 0x1aa43de87c9107e 0x1a0c06080310002) (w 0xe343fb85090fea 0x3e0df80210236 0x194c00c8017038d 0x78c106831f100a))) (q (q (w 0x663f086830182 0x135400c861910ed 0x208443282e70102 0x1aa43e484170f7e) (w 0x1db401885090d06 0x1f8401487dd001e 0xef43f883b30ff2 0xc01087f5077e)) (q (w 0xbc10f400f837e 0xe8c29c817f026e 0x924427805900c2 0x135416880f103ea) (w 0x1a40df88831452 0x105c185876d10ba 0x1f243fb882910ca 0x8fc1c8810f01aa)))) (q (q (q (w 0x1fe41368509001e 0xecc01487dd0fe2 0x30434183bf077a 0x46c01087f50062) (w 0xdfc00183b10002 0xe2a689308003 0x3e17c83d91431 0x1a5421585cd0b65)) (q (w 0xc0c1c184fa8033 0xbe1be807e8043 0xf643f5403987b2 0x13bc03687d28077) (w 0x1aec35c8162808f 0x134c0198338809b 0x1a1c34f821310e2 0x3f40774033860a))) (q (q (w 0x13cc24d871709b2 0x3f421784dc80b3 0x1af40af405b8ece 0x18e28786aa80c3) (w 0x19e33c85c711d5 0x1a618183831219 0x1b60dc83c107fd 0x15b2039c30711a5)) (q (w 0x214a03ac77d091e 0xc5c4d740778d02 0x81c326407f8036 0x8c0a340098012) (w 0x1b5401e84468103 0x104446827f0916 0x1062c08986807b 0xd1c15f80fd0079)))))))) (q (q (q (q (q (q (q (w 0x19442bf857d059e 0x6429485b50ac2 0x1a54115842b0382 0x104c26640198bb2) (w 0x23412b403d8aa6 0x20e0de803f0ae6 0x3ba046c5e7017d 0x24626d84d901ee)) (q (w 0x3a204ac8ef12d5 0xcb41aa409b80d6 0xe14181800b0212 0x17fc200821c814f) (w 0x2f644a80d28163 0x18a05fc86f0661 0xce2031c6790baa 0xac48140c181c2))) (q (q (w 0xe234800302b2 0x63c04380151465 0x47409183fb1212 0xbd414a8031037e) (w 0x5633e8375063a 0x22d2015c68710d5 0x7c2ca40d583c6 0x160c255401f82ea)) (q (w 0x21c12940db842e 0x1604403408793b2 0x39e2c3880681bf 0x8f2074c5bf100d) (w 0x178440340ef8b5a 0x4062ee880681fb 0x201a081c69f100d 0x162440341058466)))) (q (q (q (w 0x4563138806821f 0x201a08bc433100d 0x1b6c4034119846e 0x4ce4de8806824b) (w 0x201a09bc82d100d 0x2134403414791aa 0x53e30588068297 0x24f20a9c8d7100d)) (q (w 0x66c40341558b5a 0x56e455880682b3 0x201a047c08f100d 0x33c403404f809e) (w 0xce0198806819f 0x29a020c041100d 0x173c02440a78b5a 0x58628984e28093))) (q (q (w 0x1fc1ed82d311b9 0x7ac41481970356 0x1aa43e488650636 0xbcc1dc83790062) (w 0xb6c089407f8cfa 0x19f41dc803100fe 0x10b41cf407f86f2 0xa2c136815e8227)) (q (w 0xc3433a41638016 0x1b5a087c10f0dfe 0x47e091811f0362 0x17f20a4c2010291) (w 0x39e35b80e7022a 0xc9a0b5c585141d 0x30a025c37f0096 0x145422e416d8a26))))) (q (q (q (q (w 0xe1418181c482e3 0x496309812482ef 0xfe2070c0e10409 0x1f2441483fd02ce) (w 0x3020b3c7bf1042 0x43404040c1842a 0x13e28c804e8103 0x5fe1818383066d)) (q (w 0x38a01ac06b0069 0x22b2035c68f01da 0x1a4c0338951087e 0xc400287d481c7) (w 0x26c06b81848313 0x77403d807d039e 0x155438482af1092 0x1e12037c06f07a6))) (q (q (w 0x1824236807705de 0x4bc36789c3100a 0xf5c05586bb0796 0x1fc1ac80150ff2) (w 0x105c4328829077a 0xdd433e86a90f92 0x1a1c28781bf0062 0x62400088010aaa)) (q (w 0x2424168806e80ef 0x1adc35c83b308da 0x15c51187f90c32 0x155403b87f107a6) (w 0xdd433e88010d0e 0x143c0df8031000a 0x5202bc1890002 0x15c3ee83bf0176)))) (q (q (q (w 0x1f244148865082e 0x19f40c4850f0d52 0xa00ac03106ea 0xd9407f40038a9a) (w 0x15e34e80588063 0x3ba02cc11702c1 0x97c3b9406f83b6 0x129402c4077881e)) (q (w 0x1bfc33a40598206 0xed43fc407f8606 0xb5c2ea80030502 0x18243f8880508da) (w 0x270c01586190c26 0x212441e40038d0e 0x73c026807b012e 0x12040c18185032a))) (q (q (w 0x1adc35c84d308da 0x19ac20f86c10d76 0x3ac05181bf0006 0x8fc08d83d10aaa) (w 0x440086870702 0x11b2001c0150fea 0x13634388271382 0x1fa03dc0790101)) (q (w 0x19e42cb85350aea 0x1a5c1b686a68103 0x21cc20a8952812f 0x26e1b681f105ae) (w 0xda4285872b1251 0x2ee3ee83d90cf2 0x31425a81ed103d 0x12e425d849d093e)))))) (q (q (q (q (q (w 0x35e33f88211152 0x4144018303020d 0xe2434986951352 0x14fc2a3873081df) (w 0x6c05a84b90dc2 0x874447864f0af6 0x101c33f8595097e 0x1200dc5050ba6)) (q (w 0x43ea40b581de 0x27a406340ef816a 0x19e402540ff878a 0x209c0a4850f100a) (w 0x4be40087d507b2 0x209c2a5829300c1 0x1f74006812f0ff2 0x3ac06c80ed0992))) (q (q (w 0x3bc40083250652 0x1863fb80b51352 0x1bd423e8815017d 0x17344ad40bf8d1e) (w 0x84402087cf0ffa 0x200c07788010d1e 0x1fdc05a87d50922 0x4be4d482308083)) (q (w 0x26a433c850f0095 0x20fc43d8041100a 0xbe419387530eae 0x1b2c3fc87dd07b2) (w 0x2fc07f83d10d9a 0x3bc40083670fee 0x1aa2020c0b50faa 0x1cfa0a4c6790a1e)))) (q (q (q (w 0x115a0b0c3b1078a 0x1fc4269802d0412 0xb44075855502e6 0xfec1fe87dd076a) (w 0x129434783d91416 0x1f2441481bf02c2 0xd9c4d488050292 0x3bc40080b50faa)) (q (w 0x8d43f8402d8fee 0xac03087dd0376 0x584020868f03ce 0x2d43ea8367037e) (w 0x60e3fb80ef1002 0xa740ae85350065 0x186430487f1009a 0xff40c185ff0d92))) (q (q (w 0x1efc45484a507f6 0x1f2441481bf02c2 0x1f541b389a90292 0x1fdc0778801016a) (w 0xdc0f6811e830b 0x171c2bb801f0156 0x1f7419c827502ea 0x5743c288150066)) (q (w 0x18243f8804d05da 0x18bc31886c90c32 0x19e4252868f0bfe 0x1efc45487c9082e) (w 0x20041b389a90292 0x2d43ea87f701de 0x18da00fc305074e 0x17e4244826904c6))))) (q (q (q (q (w 0x18441385730672 0xe9c00f81e70a72 0x1aec0c283d707be 0x58401687f9060a) (w 0x20a4347850f037e 0x5243e3879d0f92 0xd9c02089a9100a 0x1f543fb80ef1002)) (q (w 0x21ec4ad401f816a 0x1ff40b085cd0eae 0x169443884190672 0x17a409286130ce2) (w 0x8440df88cf02d6 0xd9c34787f7003e 0x2d43ea80ef1002 0x1d4c41f800e803f))) (q (q (w 0xb61e281610ff2 0x2ac40283051221 0x3c08e81490ff2 0x1d5c41f827d10f6) (w 0x13f44d4868f0ea6 0x7c401802d01f6 0x1fdc077880106ce 0xce2019c0b50faa)) (q (w 0x1a3c108807100c2 0x18602080ef1002 0x15cc1d384890109 0x1b3c0c1853907ae) (w 0x98c0ae804d0c12 0x32419c8269102a 0x105c3ce811d0156 0x20140a487c90f8e)))) (q (q (q (w 0x1a3c18286bb00c2 0xb407d84fd1352 0xd9c020801f1006 0x1f540df80330fee) (w 0x1060778801016a 0x1ef403881491009 0x3c3ee883f0aaa 0xcc02087f91416)) (q (w 0xd9c3fb81bf005a 0x2d43ea80ef1002 0x3e00f88031352 0x11c40186950095) (w 0x1f74010800d04d6 0x3fc3fc868f0142 0x4400800f0706 0x19e443880b50faa))) (q (q (w 0x56408280cf07ae 0x3c1c180ff0606 0x2d43ea80011002 0x17b42888122803f) (w 0x105c1398271006e 0x1a9c45f87c905a2 0x5541bf86790b8e 0x2843ee81b30762)) (q (w 0xcbc055801f0d1e 0x341168383017e 0x440080ed01b2 0x8600780b50faa) (w 0x134c0a6853902dd 0x10041ee8727111a 0xb6c30086030542 0x19c02587c905a6))))))) (q (q (q (q (q (q (w 0x11c35588bf02ea 0x5541bf86790b8e 0x4a40bf81e3102a 0x2fc1d8801f0042) (w 0x3fc3fc80990fe2 0x2843ee81b30706 0x4400868f001e 0x3200fc0b50faa)) (q (w 0x1a407680d902d6 0x2004347801f100a 0x2d43ea800f0002 0x7e00a87f4801f) (w 0x61c4c5809f1369 0x14e41a283430472 0x3436783d903be 0xc1418386190ff2))) (q (q (w 0xce43f882ef0612 0x1a240f181f103ee 0x1fdc06e802907a2 0x43ea8a171352) (w 0x1f2441487bd107e 0x1f1c3ce87bf1042 0xdf42ea85010d5a 0x543fa800f0fc2)) (q (w 0x6bc1dd82588043 0xa41e886890042 0x175428086ad0f7e 0x26a400787e106fa) (w 0x1fd400087d5142e 0x85401a4021802a 0x1c2c065809d001a 0x1fc430280730f56)))) (q (q (q (w 0x1fd43ea80dd02ca 0x15741a5881e805b 0xce07480570852 0x3f408a82211006) (w 0x26c4ec81e5016e 0x102c206802d05ae 0xdf425a84b90802 0x3c3f085d50cf2)) (q (w 0x1ff428080010fea 0x124302402d8bde 0x24cc40187a9016e 0xb447a804501a6) (w 0x1fd400787e106fa 0x17bc3fe85010cf2 0x4ec01984bc805b 0x193c205840d1006))) (q (q (w 0x2dc07e811501ce 0x5d42cb821d0c96 0x14e440785ef005a 0x19e41e886890d9e) (w 0x285c4d487f70052 0x1ef43c680010faa 0x22a441087c90e5a 0x175428086ad0f7e)) (q (w 0x1fd400787e106fa 0xb601087fd002a 0x1dcc40f805b1005 0x102c2068521026e) (w 0x11b42ba864f0af2 0x5d42cb821d0c96 0x17fc304862f0c56 0xa44e18679005a))))) (q (q (q (q (w 0x26a43fb83d10d12 0x1e3400087d5142e 0x1ab43df88a90f7a 0x1f841be85d50a02) (w 0x1ff400a87f5001e 0x884099402d8042 0xec407834301fa 0x18643fc86cf07b2)) (q (w 0x1fc41778667060a 0xb40f181f10672 0x26a441f80210ffa 0x285c06e87bd0fee) (w 0x428087d50d5a 0xdf41e886890052 0x1fd400787e10baa 0x5140094021802a))) (q (q (w 0xf419085190056 0x200c27c80030faa 0x3c3f083d102e6 0x4e00a87f501d6) (w 0x3a416b81f10fe5 0x1864317862b0fe2 0x1f842ea867906fa 0xb600a87f5001e)) (q (w 0x75c269813d0399 0x1b3c336866b1462 0x200c21a8019005a 0x285c3a187f71352) (w 0x20fc3c687a50e52 0xc3de87c70faa 0x4c3fe850b0fde 0x84400855501d6)))) (q (q (q (w 0xdf41e886890b1a 0x543fa800f0fc2 0x9c105800c8007 0xec40187f9060a) (w 0x19421d808f0032 0x1b3c40785830012 0x1e943c6883f0d12 0x443e387290f7a)) (q (w 0x43ea8a170fee 0x140400787e106fa 0x107c309802b1002 0x1fd41e88003100a) (w 0x2dc4014013802a 0x1fc420080490272 0x544046893f03c6 0x26a400987fd0bce))) (q (q (w 0x1f541258a170fee 0x433d85010012 0x14e440788010b06 0x107c30986cf0056) (w 0x1f841be8003100a 0x1fd4007868907a2 0x1cc3ed4003802a 0x209c06d84c90e9e)) (q (w 0x187c1e788fb0d9e 0x2610b868b083e 0x22840be88910019 0xbec11186fc8027) (w 0x66417887d03d2 0xd0c07a82230da9 0x44a010c947025a 0x3e436e86d70ece)))))) (q (q (q (q (q (w 0x142c352402781f6 0xce0768094805b 0xfea01ac6930009 0x6540c6403b90a2) (w 0x67c1a8403d80f2 0x1f433289df0152 0xf343ee400b8016 0x1fe401786250fe2)) (q (w 0x19ec35487c91052 0xdf440188010d2a 0x2a432e80418fc2 0xd541eb83e9033e) (w 0x13bc28b85190016 0xf409f814300be 0x1e4181800701a2 0x2622003c385021a))) (q (q (w 0x19ec43087bf1042 0x8bc3ee88010232 0x13bc05580dd098a 0x19743fe807b004a) (w 0x1e40e489ed0932 0x434181866506aa 0x1464020400b870a 0x211201ec4ef0a2e)) (q (w 0x1f7440085cf076e 0x3406e80e50232 0xf401181430f96 0x1f843fc837d0016) (w 0x7241aa83d707d2 0xc0c32e866513da 0x1c1c2810d00f2 0x1a241e78012800f)))) (q (q (q (w 0x140433d802f0fe2 0x52c34480248017 0x1a540ad8803045e 0xfa43fc800b0d26) (w 0x1c086830307ae 0x7ea003c3850fc2 0xcdc05580dd00a2 0x195c37f85cf00de)) (q (w 0x7bc1a883551006 0x43403e8303000e 0x1e1c287e106fa 0xd441aa806f0dfd) (w 0x9401e81428017 0x2c1eb819907d2 0x2004072868f066e 0x43403e8303000e))) (q (q (w 0xc0c0494007870a 0x4d41f5400b870a 0x7bc083815b0596 0xe14181851b0222) (w 0xdf402a843b0962 0x1a54002401383c6 0x4c22e80059006 0x141420386d30156)) (q (w 0x17541be83850606 0x3f43fe401383c6 0x1004319845a8047 0x10a40ea802300ce) (w 0x200c01b86950e36 0x3c408481110d22 0x1ff40f1858d0962 0x1ef43c680070026))))) (q (q (q (q (w 0x175435687c90e5a 0x8e3f0837d0a02 0x1bfc0ad822f0015 0x2e1c28023006a) (w 0x2c3fe85170009 0x2e3f080070026 0x4e16b88c90fe1 0x41c16580c707d5)) (q (w 0x160f780048047 0x59c1d883490fb9 0x19ec24d801307f2 0x140435687c91052) (w 0x8c401401386fa 0x2c00283d70026 0x1c1c283030baa 0x173c01d40058fc2))) (q (q (w 0x41c0ad83d70f96 0xe14181811103de 0x2f4476400b86fa 0x150c0dc800b1006) (w 0x2ac06e83b10fba 0x5a419b8333001a 0x19ec1be83850606 0xf5c361824e8017)) (q (w 0x1cb409f83f9006e 0x24243e481a91052 0x4e1be869511da 0x37c03f83a107d5) (w 0x12b405382cb0152 0x200c35181ef020e 0x283408483b10026 0x1fc4117800d05ae)))) (q (q (q (w 0x2c0f18217040e 0x1c1c283030a02 0x1a340bb867b0fc2 0x1ff2002c005100a) (w 0x17642e78805009e 0x259a003c0e50baa 0xf3c3ee87f105ae 0xec44018007142e)) (q (w 0x2004072828702e2 0xc0c3f0837d000a 0x152c4a04005870a 0x4e37a886e8017) (w 0x30c43181a50ac9 0xb544fe4023822e 0x12942898022804b 0xb40db87be8047))) (q (q (w 0x6b41cb402d8ba6 0x171c4dc8840805f 0x7400b8122806b 0x540984017881e) (w 0x8a00ec6bb0d9e 0x4040a940238206 0x21c01340378832 0x251c15f81e9068e)) (q (w 0x10b43b280210daa 0x8ac0bd88ad05fa 0x175433c836f0d2e 0x1e9420b872d0172) (w 0x18c3de87c9107e 0x6d4287836f0d2e 0x155447781268043 0x55c43a8454804f))))))))) (q (q (q (q (q (q (w 0x9c48189430b3e 0x23bc03280eb0066 0x9e20f802b0aaa 0x18042e9840701ad) (w 0x10a4456402b8c06 0xee20f812a8067 0x2a01ec2170fe1 0x148c2b8400b8d0e)) (q (w 0x11625282a88083 0x2104023c0a50fe1 0xc633c85cf0062 0xb62024c36d052d) (w 0x1a5c01c403f807e 0x12e10a87f08073 0x1fc2026c3c30fe1 0xa2c3f8404f8c32))) (q (q (w 0x15614787f080a3 0x1fc202bc7510fe1 0x1d3c3f8405b922e 0x18650387f080bf) (w 0x1fc2031c0730fe1 0x53c3f84065828e 0x1a644887f080cf 0x1fc2037c1630fe1)) (q (w 0x3043f8406b80d6 0x2600487f080e3 0x9a039c4210fe1 0x1440af40278536) (w 0x12c0064079809a 0x1a419a83310612 0xce4025887880f7 0x1bc43c407d80c6)))) (q (q (q (w 0x136335804d00d6 0x1ae076804b0835 0x1be3d7807d09a5 0x7f203ec55d09e1) (w 0x643bf848f0112 0x17542cb81790be2 0x12e4205887d1152 0x15cc24d867b1042)) (q (w 0x78c0dc87e10a02 0x228419c835d0712 0x31404e80d10612 0x126c2808821097a) (w 0x1cb43ce807d0cf6 0xb43e487bf0f8e 0xce41ae81e3120a 0x1a5c18480d11142))) (q (q (w 0x22a00cc0cd0cf6 0x3c3f083810086 0x15142388572805b 0x200c048855d00ee) (w 0xc3ee850f0046 0x1f63fe80011002 0x144c3fb89550239 0x20cc00580810156)) (q (w 0x1ff403e84a70d72 0x1cb43ce80b9005a 0x1f243e3878d082e 0x193c20086ab0f7a) (w 0x231410e864b0c8a 0x7c42ea86790322 0x1a2428783810346 0x440080030fba))))) (q (q (q (q (w 0x543fa800f0fc2 0x22a43df86ac8017 0x175428783810016 0x543fa800f0fc2) (w 0x143c1c086ac8017 0x1f600787e10baa 0x200c20088330045 0x191434986950b36)) (q (w 0x100401a407f8cf2 0x144c0a284d10046 0x1d2011c679094a 0x1dc39d853d0aba) (w 0x2b408e4017802e 0x1574048407581ee 0x166c0d3864f0af6 0x1cb401f80171082))) (q (q (w 0x1fc011880300ea 0x1f1c3c688a90f3a 0x1f43de87c90f7e 0x1a240f885d50cf2) (w 0x143c05c80011002 0x1ff400787e10702 0x15743c68090802f 0x1d7c40f87bd006a)) (q (w 0x1a5403a84a10d56 0x209a011c6790a1e 0x1a8c26586750b16 0x8401a87f70802) (w 0x1294289816d02aa 0x74c18380231006 0x36408e800d01e2 0x5c05580ed0302)))) (q (q (q (w 0x7c42ea86790ffa 0x200434486010c06 0x1f7428780b90002 0x1f841c0800b0006) (w 0x2e00a87f5001e 0xb416087c500f9 0x2e00a87f50016 0x2c4b687c700f9)) (q (w 0x1ff2005c0150fea 0xa642e785d9006e 0x1f7440083c105ae 0xe0400180010c26) (w 0x1a34287800f0fc2 0x543fa800b100a 0x1ec03480128017 0x14c0008801071e))) (q (q (w 0x3c08d833d0d12 0x4e00580150fea 0x143438285130ff9 0x940904017894a) (w 0x144c3fe8043015e 0x12c041800d0166 0x2b402b80a303c6 0x200c35180170156)) (q (w 0xbc2b7880b0ab6 0x1f243e3872d0f3a 0x2440285d50d5a 0x43ee88010a7a) (w 0x46c344800300a6 0x1fd400787e10702 0x1fdc005850f002a 0x7fc40240138026)))))) (q (q (q (q (q (w 0xe0400088010012 0x10200bc00f0fc2 0x143408e88cd01e6 0x207c0568075114e) (w 0x2e433c85d50c96 0xc00487dd100a 0x3c3f083810c0a 0x1f1c3ce87bf1152)) (q (w 0x119c3d686df0f26 0x5c3e484170026 0x543fa850f0016 0xc2406c805e8027) (w 0x1cc338805e8043 0x14343fe402381da 0x18c02d80ab0bce 0xe040108023001a))) (q (q (w 0x1f2420b800f0fc2 0x1fd4347850f002e 0x860058141002a 0x4e00080131001) (w 0x60419c80d500dd 0x19e42ea85790cda 0x2441388050d9e 0x3c3f08053009e)) (q (w 0x4400868f0bde 0x2c00b87bf1152 0x8e00a87f50a1e 0x343fb84c7021d) (w 0x3b406c82a70d9e 0x28c40180ab0302 0x1ff42bb81e300b2 0x11c42458595043a)))) (q (q (q (w 0x11cc2b9855b02f2 0x8440286790baa 0x13c3ee88010a8a 0x1a2400180530002) (w 0x1e74011801308ca 0x1efc3e384171152 0x143c00580170f92 0x1fd400787e10702)) (q (w 0x164a005c11b002a 0x134a005c00b0006 0x132009c01d0162 0xf440134015894e) (w 0xc03687dc802f 0x25c00ec7c91052 0xb5c1be85d50cf2 0x3c3f080050fee))) (q (q (w 0x39c20080308043 0x209c4b487f900aa 0x1b3c03588791416 0x23a402980570fba) (w 0xdf40018a31028a 0x20a428c80e50d1e 0x25c3df88a90f92 0x19e400287f70042)) (q (w 0x8600787e10baa 0x84005c00b0fa9 0x175400e812e8043 0x43ea800506fa) (w 0x1f8416b80211002 0x1f8200ec805001e 0x1f5400287f700ba 0x1392011c00f0002))))) (q (q (q (q (w 0x1cf408581030066 0x1f8400c88030a2e 0x1443ca4019801e 0x1c400c800d00f2) (w 0x22143fc855b060a 0x1f7429c85011416 0x14c001804f0d9e 0x1f841be86890052)) (q (w 0x43ea80050fee 0x20a43de87a5001e 0x8c3e3879d0f92 0x201400e80211002) (w 0x4c03388268003 0x1f8440285d5002a 0xf1419c81e3001e 0xf940718689060a))) (q (q (w 0x1e94414872d1152 0x1ef43e487bf0372 0x78c00187ef0fba 0x201418283c50672) (w 0xdf434480010ffa 0x3c00287f70fc2 0x2ea006c80101ca 0x1fe440280138006)) (q (w 0x1fdc00087fd001a 0x1fe2006c00f000a 0x1ff400287f70026 0x4e402800f0002) (w 0x6dc01580ab008d 0x17fc36785391336 0x175400187dd0036 0x1a2400787e1100a)))) (q (q (q (w 0xa400087fd0a0a 0x4c1e288a91042 0x3428287c10f7e 0x201433c80051352) (w 0x1f841be80010ffa 0x8ba000c00b001e 0x1840a0864d0b0a 0x1f740dc83e5007a)) (q (w 0xf14070803b0006 0x12c4000868d060a 0xdf400887c91052 0x3c00287f70fc2) (w 0x12403240038016 0x4400187f90072 0x1fdc3f0837d0002 0x19ec005800f000a))) (q (w 0x11440140038a02 0x25bc27784f90ffa 0xb5c3ee83c10532 0x1c00480e5002e) (w 0x2c1be80031002 0x7c000800f0fc2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h63 h120 h126 h128
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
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
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have good : Claims4 f s1789934 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4139 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,Z894,Z1712,Z2760⟩,⟨Z334,Z1028,(R u101 Z1938 101),(R u57 Z2955 57)⟩,⟨(R Z514 u3 3),(R u57 Z1254 57),(R u60 (R u48 Z2235 48) 60),Z3385⟩,⟨Z702,(R u60 Z1414 60),(R u121 Z2516 121),Z3696⟩⟩,⟨⟨(R u65 Z62 65),Z917,Z1758,(R u126 Z2799 126)⟩,⟨(R u1 Z398 1),Z1092,(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨Z571,Z1313,Z2276,Z3446⟩,⟨(R u71 Z746 71),Z1483,Z2588,Z3776⟩⟩,⟨⟨Z160,Z971,Z1831,(R u57 Z2918 57)⟩,⟨Z456,(R u71 Z1158 71),Z2143,(R u128 (R u126 Z3186 126) 128)⟩,⟨Z594,Z1362,(R u48 Z2340 48),Z3566⟩,⟨(R u48 (R u32 Z778 32) 48),(R u32 Z1514 32),Z2644,Z3860⟩⟩,⟨⟨(R Z192 u67 67),Z1006,Z1869,(R u121 Z2935 121)⟩,⟨Z480,Z1209,Z2198,Z3327⟩,⟨(R Z649 u69 69),Z1396,(R u48 Z2389 48),Z3633⟩,⟨Z859,(R u32 Z1559 32),(R u120 Z2679 120),(R (R Z3998 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z901,Z1727,(R u126 (R u120 Z2781 120) 126)⟩,⟨(R u7 Z341 7),Z1051,Z2011,(R u126 (R u121 Z2979 121) 126)⟩,⟨Z522,(R u121 Z1271 121),(R u60 Z2239 60),Z3412⟩,⟨(R u7 Z710 7),Z1434,(R u121 Z2529 121),Z3713⟩⟩,⟨⟨(R u65 Z66 65),Z924,Z1765,(R u120 Z2839 120)⟩,⟨Z436,Z1109,(R u121 Z2100 121),(R (R u60 Z3075 60) u64 64)⟩,⟨Z577,Z1326,(R u37 Z2291 37),Z3477⟩,⟨Z758,Z1496,Z2592,Z3810⟩⟩,⟨⟨Z178,Z982,Z1844,(R u57 Z2922 57)⟩,⟨Z460,(R u71 Z1171 71),Z2161,(R u128 (R u126 Z3198 126) 128)⟩,⟨Z598,Z1366,(R Z2354 u62 62),Z3572⟩,⟨(R Z806 u112 112),(R u126 Z1535 126),Z2650,Z3864⟩⟩,⟨⟨Z287,Z1011,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨Z484,(R u120 Z1221 120),Z2220,Z3335⟩,⟨Z668,(R u60 (R u32 Z1401 32) 60),(R u48 Z2437 48),Z3651⟩,⟨Z868,Z1591,(R u120 Z2686 120),Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z905,(R Z1735 u33 33),(R u126 Z2788 126)⟩,⟨(R u71 Z362 71),Z1064,(R u120 Z2049 120),Z2999⟩,⟨Z529,(R u121 Z1279 121),(R u60 Z2243 60),Z3424⟩,⟨(R u7 Z723 7),(R (R Z1446 u96 96) u124 124),Z2547,Z3750⟩⟩,⟨⟨(R u65 Z70 65),Z948,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u128 (R u120 Z2900 120) 128)⟩,⟨Z444,Z1127,Z2117,Z3105⟩,⟨Z582,Z1335,(R u101 Z2311 101),Z3509⟩,⟨Z769,Z1500,Z2616,Z3820⟩⟩,⟨⟨Z183,Z992,Z1853,(R u57 Z2927 57)⟩,⟨Z469,Z1182,Z2167,Z3317⟩,⟨Z626,Z1388,(R u126 Z2372 126),Z3613⟩,⟨(R (R Z810 u96 96) u112 112),(R u126 Z1545 126),Z2657,Z3881⟩⟩,⟨⟨(R Z295 u69 69),Z1017,(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨Z493,(R u57 Z1239 57),(R u48 Z2224 48),Z3351⟩,⟨Z678,(R u32 Z1405 32),(R (R u48 Z2460 48) u64 64),Z3663⟩,⟨Z877,(R u32 Z1608 32),(R u37 Z2710 37),(R (R Z4016 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z909,Z1752,(R u126 (R u120 Z2794 120) 126)⟩,⟨(R u71 Z369 71),(R Z1075 u69 69),Z2064,(R u57 Z3013 57)⟩,⟨(R Z541 u67 67),Z1309,Z2264,Z3433⟩,⟨(R u71 Z739 71),Z1469,Z2564,Z3759⟩⟩,⟨⟨Z155,Z961,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2914 57)⟩,⟨Z451,(R u7 Z1137 7),Z2138,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z589,Z1339,Z2329,Z3528⟩,⟨(R u48 (R u32 Z774 32) 48),Z1505,Z2636,Z3835⟩⟩,⟨⟨Z187,Z999,Z1864,(R u121 Z2931 121)⟩,⟨Z476,Z1194,Z2191,Z3321⟩,⟨Z635,Z1392,(R Z2377 u112 112),Z3618⟩,⟨Z833,(R u32 Z1554 32),(R u60 Z2667 60),Z3964⟩⟩,⟨⟨(R u71 Z320 71),Z1021,(R u37 Z1910 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z499,(R u57 Z1248 57),(R u60 (R u48 Z2229 48) 60),Z3372⟩,⟨Z694,(R u60 Z1410 60),(R u57 Z2493 57),Z3670⟩,⟨Z882,(R (R u32 Z1628 32) u64 64),(R u101 Z2742 101),(R (R Z4064 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4146 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z895,Z1723,Z2772⟩,⟨(R u7 Z335 7),Z1041,(R u101 Z1940 101),(R u57 Z2956 57)⟩,⟨(R Z515 u3 3),(R u121 Z1265 121),(R u48 Z2236 48),Z3386⟩,⟨Z703,Z1422,(R u121 Z2519 121),Z3707⟩⟩,⟨⟨(R u65 Z63 65),Z919,(R Z1760 u97 97),(R (R (R Z2830 u39 39) u56 56) u63 63)⟩,⟨Z410,Z1102,(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨Z572,Z1314,(R u37 Z2278 37),Z3452⟩,⟨(R u71 Z748 71),Z1487,Z2589,Z3780⟩⟩,⟨⟨Z161,Z974,Z1839,(R u57 Z2919 57)⟩,⟨Z457,(R u71 Z1163 71),Z2144,(R u128 (R u126 Z3187 126) 128)⟩,⟨Z595,Z1363,(R u48 Z2342 48),Z3568⟩,⟨Z785,Z1531,Z2645,Z3861⟩⟩,⟨⟨Z247,Z1007,Z1870,(R u121 Z2936 121)⟩,⟨Z481,(R u120 Z1212 120),Z2217,Z3328⟩,⟨(R Z651 u69 69),(R u60 Z1398 60),(R (R Z2408 u39 39) u63 63),Z3635⟩,⟨Z864,Z1565,(R u120 Z2680 120),Z3999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z902,Z1729,(R u120 Z2783 120)⟩,⟨(R u7 Z342 7),Z1054,(R u48 Z2022 48),(R u121 Z2980 121)⟩,⟨Z523,(R u121 Z1274 121),(R u60 (R u48 Z2240 48) 60),Z3415⟩,⟨(R u7 Z713 7),(R (R Z1442 u96 96) u124 124),(R u121 Z2532 121),Z3715⟩⟩,⟨⟨(R u65 Z67 65),Z926,Z1773,(R u128 (R u120 Z2887 120) 128)⟩,⟨Z440,Z1121,(R u121 Z2102 121),(R u60 Z3076 60)⟩,⟨Z579,Z1328,(R u101 Z2304 101),Z3479⟩,⟨(R u32 Z764 32),Z1497,Z2593,Z3813⟩⟩,⟨⟨Z179,Z986,Z1848,(R u57 Z2923 57)⟩,⟨Z461,(R u71 Z1172 71),Z2164,(R u128 (R u126 Z3199 126) 128)⟩,⟨Z599,Z1381,(R u126 Z2361 126),Z3579⟩,⟨(R (R Z807 u96 96) u112 112),(R u126 Z1536 126),Z2651,Z3866⟩⟩,⟨⟨Z290,Z1012,(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨Z485,(R u120 Z1224 120),Z2221,Z3337⟩,⟨Z674,Z1402,(R (R u48 Z2456 48) u64 64),Z3656⟩,⟨Z869,(R (R Z1603 u96 96) u127 127),Z2689,Z4009⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z906,Z1749,(R u126 (R u120 Z2790 120) 126)⟩,⟨(R u71 Z365 71),Z1067,Z2050,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z531,(R u121 Z1280 121),Z2251,Z3427⟩,⟨(R u7 Z725 7),Z1447,Z2551,Z3754⟩⟩,⟨⟨(R u65 Z71 65),Z952,Z1799,(R u128 (R u120 Z2902 120) 128)⟩,⟨Z446,Z1128,Z2122,(R u57 Z3123 57)⟩,⟨Z583,Z1336,(R u101 Z2313 101),Z3512⟩,⟨(R u32 Z770 32),(R u32 Z1501 32),Z2618,Z3823⟩⟩,⟨⟨Z184,Z994,Z1854,(R u57 Z2928 57)⟩,⟨Z470,(R u32 Z1184 32),Z2168,Z3318⟩,⟨Z628,Z1389,Z2373,Z3614⟩,⟨Z811,(R u126 Z1546 126),(R u60 Z2661 60),Z3952⟩⟩,⟨⟨(R Z296 u69 69),Z1018,(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨Z494,(R u57 Z1242 57),(R u60 Z2226 60),Z3352⟩,⟨Z681,(R u32 Z1406 32),(R (R u48 Z2461 48) u64 64),Z3665⟩,⟨Z878,(R u32 Z1609 32),Z2722,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z910,Z1753,(R u120 Z2795 120)⟩,⟨Z386,Z1076,(R u57 Z2067 57),(R u57 Z3014 57)⟩,⟨Z546,Z1310,(R (R Z2270 u112 112) u124 124),Z3434⟩,⟨(R u71 Z740 71),Z1470,Z2565,Z3760⟩⟩,⟨⟨Z156,(R Z964 u67 67),Z1818,(R u57 Z2915 57)⟩,⟨Z452,(R u7 Z1146 7),Z2139,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z590,Z1340,(R u48 Z2330 48),Z3534⟩,⟨(R u32 Z775 32),Z1506,Z2641,Z3854⟩⟩,⟨⟨(R Z188 u67 67),Z1000,Z1866,(R u121 Z2932 121)⟩,⟨Z477,(R u32 Z1196 32),Z2193,Z3322⟩,⟨Z637,Z1393,Z2382,Z3619⟩,⟨(R u65 Z840 65),(R u32 Z1555 32),(R u120 Z2674 120),Z3974⟩⟩,⟨⟨(R u71 Z321 71),Z1022,(R u37 Z1911 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z503,(R u57 Z1250 57),(R u48 Z2230 48),Z3373⟩,⟨Z696,(R u32 Z1411 32),(R u57 Z2497 57),Z3689⟩,⟨Z883,(R (R u32 Z1629 32) u64 64),(R u101 Z2745 101),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4157 u63 63) u127 127),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z897,Z1724,(R (R Z2777 u56 56) u62 62)⟩,⟨(R u7 Z339 7),(R Z1046 u5 5),(R u101 Z1941 101),(R u126 (R u121 Z2977 121) 126)⟩,⟨(R Z519 u3 3),(R u121 Z1268 121),(R u60 Z2237 60),Z3390⟩,⟨Z704,Z1423,(R u121 Z2523 121),Z3708⟩⟩,⟨⟨(R u65 Z64 65),Z921,(R Z1761 u97 97),(R (R (R Z2831 u39 39) u56 56) u63 63)⟩,⟨(R u65 Z415 65),Z1103,(R u121 Z2093 121),(R (R u60 Z3073 60) u64 64)⟩,⟨Z575,Z1317,(R u37 Z2287 37),Z3454⟩,⟨(R u71 Z749 71),Z1494,Z2590,Z3784⟩⟩,⟨⟨(R Z163 u3 3),Z976,Z1842,(R u57 Z2920 57)⟩,⟨Z458,(R u71 Z1167 71),Z2147,(R u128 (R u126 Z3188 126) 128)⟩,⟨Z596,Z1364,(R u48 Z2344 48),Z3569⟩,⟨Z795,(R u126 Z1533 126),Z2647,Z3862⟩⟩,⟨⟨(R Z270 u5 5),Z1009,(R u37 Z1875 37),(R u121 Z2937 121)⟩,⟨Z482,(R u120 Z1215 120),Z2218,Z3331⟩,⟨Z652,(R u32 Z1399 32),(R (R (R Z2432 u103 103) u112 112) u127 127),Z3644⟩,⟨Z865,(R Z1579 u63 63),Z2683,Z4001⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z903,Z1732,(R u126 Z2784 126)⟩,⟨(R u7 Z344 7),Z1056,(R u48 Z2029 48),(R u121 Z2981 121)⟩,⟨Z525,(R u121 Z1276 121),(R u48 Z2241 48),Z3417⟩,⟨(R u7 Z716 7),(R (R Z1443 u96 96) u124 124),Z2541,Z3716⟩⟩,⟨⟨(R u65 Z68 65),Z945,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u128 (R u120 Z2894 120) 128)⟩,⟨Z441,Z1124,(R u121 Z2106 121),(R (R u60 Z3077 60) u64 64)⟩,⟨Z580,Z1330,(R u101 Z2307 101),Z3483⟩,⟨(R u48 Z765 48),Z1498,Z2594,Z3816⟩⟩,⟨⟨Z181,Z989,Z1849,(R u57 Z2924 57)⟩,⟨Z462,(R u71 Z1174 71),Z2165,(R u128 (R u126 Z3200 126) 128)⟩,⟨Z609,Z1384,Z2362,Z3589⟩,⟨(R (R Z808 u96 96) u112 112),Z1543,(R u60 Z2655 60),Z3868⟩⟩,⟨⟨Z291,Z1013,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2941 121)⟩,⟨Z486,(R u120 Z1227 120),Z2222,Z3339⟩,⟨Z675,(R u60 Z1403 60),(R u48 Z2457 48),Z3658⟩,⟨Z871,(R (R Z1604 u96 96) u127 127),(R u120 Z2692 120),Z4011⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z907,Z1750,(R u120 Z2792 120)⟩,⟨(R u71 Z366 71),(R Z1072 u69 69),(R u120 Z2053 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z535,Z1288,Z2253,Z3430⟩,⟨(R u71 Z733 71),Z1451,Z2562,Z3756⟩⟩,⟨⟨Z87,Z954,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z447,Z1129,Z2126,(R u57 Z3124 57)⟩,⟨Z586,Z1337,(R u101 Z2317 101),Z3515⟩,⟨(R u48 Z771 48),(R u32 Z1502 32),Z2619,Z3830⟩⟩,⟨⟨Z185,Z995,Z1859,(R u57 Z2929 57)⟩,⟨Z472,(R u32 Z1187 32),Z2169,Z3319⟩,⟨Z631,Z1390,(R u126 Z2374 126),Z3615⟩,⟨(R u1 Z814 1),(R Z1547 u96 96),(R u60 Z2662 60),(R (R Z3959 u63 63) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z1019,(R u37 Z1908 37),(R u121 Z2945 121)⟩,⟨Z496,(R u57 Z1244 57),Z2227,Z3353⟩,⟨Z682,(R u60 (R u32 Z1407 32) 60),Z2488,Z3666⟩,⟨Z879,(R u32 Z1620 32),(R u101 Z2736 101),(R (R Z4033 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z913,Z1754,(R u126 Z2796 126)⟩,⟨Z387,Z1087,(R u57 Z2070 57),(R u57 Z3015 57)⟩,⟨Z569,Z1311,(R (R Z2274 u112 112) u124 124),Z3437⟩,⟨(R u71 Z742 71),Z1472,Z2567,Z3762⟩⟩,⟨⟨Z157,(R Z966 u67 67),Z1819,(R u57 Z2916 57)⟩,⟨Z453,(R u7 Z1148 7),Z2140,(R u121 Z3149 121)⟩,⟨Z591,Z1341,(R u48 Z2333 48),Z3545⟩,⟨(R u48 Z776 48),(R u32 Z1511 32),Z2642,Z3858⟩⟩,⟨⟨(R Z189 u67 67),Z1003,Z1867,(R u121 Z2933 121)⟩,⟨Z478,(R u32 Z1199 32),Z2194,Z3323⟩,⟨Z644,Z1394,(R u48 Z2383 48),Z3620⟩,⟨(R u65 Z843 65),(R u32 Z1556 32),Z2676,(R (R Z3979 u63 63) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z1023,(R u101 Z1932 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z509,(R u57 Z1251 57),(R u60 Z2233 60),Z3382⟩,⟨Z699,(R u60 (R u32 Z1412 32) 60),(R u57 Z2499 57),Z3690⟩,⟨Z891,(R (R u32 Z1631 32) u64 64),Z2748,(R (R Z4113 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4161 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,Z1726,(R u120 Z2780 120)⟩,⟨(R u7 Z340 7),Z1050,Z1957,(R u126 (R u121 Z2978 121) 126)⟩,⟨Z520,(R u121 Z1270 121),Z2238,Z3403⟩,⟨Z705,Z1428,(R u121 Z2525 121),Z3712⟩⟩,⟨⟨(R u65 Z65 65),Z922,(R Z1763 u97 97),(R u120 Z2833 120)⟩,⟨(R u65 Z424 65),Z1107,(R u121 Z2096 121),(R (R u60 Z3074 60) u64 64)⟩,⟨Z576,Z1325,(R u37 Z2290 37),Z3458⟩,⟨(R u71 Z751 71),Z1495,Z2591,Z3801⟩⟩,⟨⟨(R Z164 u3 3),Z980,Z1843,(R u57 Z2921 57)⟩,⟨Z459,(R u71 Z1169 71),Z2150,(R u128 (R u126 Z3197 126) 128)⟩,⟨Z597,Z1365,Z2347,Z3570⟩,⟨(R Z805 u96 96),Z1534,(R u60 Z2649 60),Z3863⟩⟩,⟨⟨Z285,Z1010,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2938 121)⟩,⟨Z483,Z1220,Z2219,Z3333⟩,⟨Z664,(R u32 Z1400 32),(R (R (R Z2433 u103 103) u112 112) u127 127),Z3645⟩,⟨Z866,Z1590,(R u120 Z2685 120),Z4005⟩⟩⟩,⟨⟨⟨Z35,Z904,(R Z1734 u33 33),Z2786⟩,⟨(R u71 Z361 71),Z1058,(R (R Z2034 u39 39) u56 56),(R u121 Z2982 121)⟩,⟨Z526,(R u121 Z1277 121),(R u60 (R u48 Z2242 48) 60),Z3422⟩,⟨(R u7 Z722 7),(R (R Z1445 u96 96) u124 124),Z2545,Z3743⟩⟩,⟨⟨(R u65 Z69 65),Z947,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u128 (R u120 Z2896 120) 128)⟩,⟨Z443,Z1126,(R u121 Z2109 121),(R (R u60 Z3078 60) u64 64)⟩,⟨Z581,Z1331,(R u101 Z2310 101),Z3485⟩,⟨(R u48 (R u32 Z768 32) 48),Z1499,Z2615,Z3818⟩⟩,⟨⟨Z182,Z991,Z1852,(R u57 Z2926 57)⟩,⟨Z467,(R u71 Z1175 71),Z2166,(R u126 Z3209 126)⟩,⟨(R Z625 u5 5),Z1387,(R u126 Z2365 126),Z3610⟩,⟨(R (R Z809 u96 96) u112 112),(R u126 Z1544 126),(R u60 Z2656 60),Z3875⟩⟩,⟨⟨Z293,Z1016,Z1905,(R u121 Z2942 121)⟩,⟨Z488,Z1235,Z2223,Z3341⟩,⟨Z676,(R u60 Z1404 60),(R (R u48 Z2458 48) u64 64),Z3661⟩,⟨Z875,(R u32 Z1607 32),Z2700,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z908,Z1751,(R u126 (R u120 Z2793 120) 126)⟩,⟨(R u71 Z368 71),(R Z1073 u69 69),(R u120 Z2056 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z538,Z1305,Z2258,Z3432⟩,⟨(R u71 Z736 71),Z1455,Z2563,Z3757⟩⟩,⟨⟨Z141,Z958,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2908 120)⟩,⟨Z450,(R u7 Z1135 7),Z2135,(R u126 (R u121 Z3136 121) 126)⟩,⟨Z588,Z1338,Z2325,Z3519⟩,⟨(R u32 Z772 32),(R u32 Z1503 32),Z2630,Z3833⟩⟩,⟨⟨Z186,Z996,Z1860,(R u121 Z2930 121)⟩,⟨Z473,(R u32 Z1193 32),Z2170,Z3320⟩,⟨Z632,Z1391,(R u126 Z2375 126),Z3616⟩,⟨(R u1 Z821 1),Z1553,Z2663,Z3961⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1020,(R u37 Z1909 37),Z2946⟩,⟨Z497,(R u57 Z1245 57),(R u48 Z2228 48),Z3359⟩,⟨Z685,(R u60 Z1409 60),(R u57 Z2490 57),Z3668⟩,⟨Z880,(R u32 Z1627 32),(R u101 Z2738 101),(R (R Z4049 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z914,Z1755,(R u126 Z2797 126)⟩,⟨(R u1 Z389 1),Z1088,(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨Z570,Z1312,(R (R Z2275 u112 112) u124 124),Z3439⟩,⟨(R u71 Z745 71),Z1473,Z2586,Z3763⟩⟩,⟨⟨Z158,Z970,Z1822,(R u57 Z2917 57)⟩,⟨Z455,(R u7 Z1149 7),Z2141,(R u121 Z3150 121)⟩,⟨Z593,Z1358,Z2336,Z3564⟩,⟨(R u48 (R u32 Z777 32) 48),(R u32 Z1512 32),Z2643,Z3859⟩⟩,⟨⟨(R Z190 u67 67),Z1004,Z1868,(R u121 Z2934 121)⟩,⟨Z479,(R Z1205 u56 56),Z2195,Z3324⟩,⟨(R Z647 u69 69),(R u32 Z1395 32),(R u48 Z2386 48),Z3632⟩,⟨(R u65 Z849 65),(R u32 Z1558 32),Z2677,Z3981⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1025,(R u101 Z1936 101),(R u57 Z2954 57)⟩,⟨Z512,(R u57 Z1253 57),(R u48 Z2234 48),Z3384⟩,⟨Z701,(R u60 (R u32 Z1413 32) 60),(R u57 Z2503 57),Z3691⟩,⟨Z892,(R (R u32 Z1632 32) u64 64),Z2753,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
