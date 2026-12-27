import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s1825826 : Store4 := (node (node (node (node (node (lf 286725) (lf 12819325103) (lf 131957033582792) (lf 3457383)) (node (lf 1220755) (lf 14832738445) (lf 1007715) (lf 123159530176596)) (node (lf 1318945) (lf 6510288969) (lf 114852675792886373586534460) (lf 1318945)) (node (lf 12819243183) (lf 106390194929469984315408416) (lf 3211535) (lf 12819243183))) (node (node (lf 11074183301) (lf 55530505183301) (lf 59930162339885) (lf 3252619)) (node (lf 14429708439) (lf 5839151123) (lf 2007157) (lf 14429708439)) (node (lf 87650737709102135901454371) (lf 14832853147) (lf 141304358887615) (lf 87650737709102135901454371)) (node (lf 3959840803) (lf 15772459235) (lf 3522861) (lf 3959840803))) (node (node (lf 112711552966797) (lf 179227241021511) (lf 69826572574823) (lf 3539325)) (node (lf 32437539397651) (lf 119311307530437) (lf 8523800679) (lf 32437539397651)) (node (lf 1026915284114751620) (lf 139103322218715) (lf 8658083937) (lf 1026915284114751620)) (node (lf 1531963) (lf 9003074085041039229092) (lf 3342667) (lf 1531963))) (node (node (lf 14026940553) (lf 8560262142083443769540) (lf 132507192107241) (lf 1867876)) (node (lf 103914654638235) (lf 122609976631495) (lf 8523833403) (lf 103914654638235)) (node (lf 26941055082509) (lf 53332690001951) (lf 141304157569248) (lf 26941055082509)) (node (lf 8389107757) (lf 1908841) (lf 3318163) (lf 8389107757)))) (node (node (node (lf 1335443) (lf 17114325151) (lf 7449960547) (lf 3244399)) (node (lf 1286293) (lf 53331750363153) (lf 111830139851395718072385586) (lf 126458199326806)) (node (lf 53328528777233) (lf 123709622493385) (lf 9445872513900345000124) (lf 53328528777233)) (node (lf 16040452267) (lf 141302345474209) (lf 3326223) (lf 16040452267))) (node (node (lf 1122313) (lf 11953940561512800755716) (lf 139104127639781) (lf 3449251)) (node (lf 10805764233) (lf 14698602707) (lf 8389566565) (lf 10805764233)) (node (lf 11476983971) (lf 1810525) (lf 9445881521099734106334) (lf 11476983971)) (node (lf 16376103076) (lf 15772442787) (lf 3408193) (lf 16376103076))) (node (node (lf 1302673) (lf 1646665) (lf 13503584177088541573166) (lf 3441023)) (node (lf 102815008792731) (lf 9003002018649834406036) (lf 2089207) (lf 102815008792731)) (node (lf 11745419427) (lf 139103322218709) (lf 8658067553) (lf 11745419427)) (node (lf 855787295844155546) (lf 108203214782563847118798918) (lf 3375445) (lf 855787295844155546))) (node (node (lf 1204243) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 2080894)) (node (lf 8117414157133615939732) (lf 9076798002144061472918) (lf 16980599003) (lf 8117414157133615939732)) (node (lf 90671650296583557193433100) (lf 12913288357382577635358) (lf 3252619) (lf 90671650296583557193433100)) (node (lf 16980091067) (lf 7584161895) (lf 3440993) (lf 16980091067)))) (node (node (node (lf 2483200005) (lf 516129) (lf 9224444023324234498218) (lf 3375473)) (node (lf 1745045) (lf 132506252353741) (lf 2007251) (lf 131956697071716)) (node (lf 15100813471) (lf 1008925627905638600) (lf 69827243663423) (lf 15100813471)) (node (lf 1450033) (lf 9445746396616225063072) (lf 3277079) (lf 1450033))) (node (node (lf 13490069641) (lf 117111478853765) (lf 132507057823949) (lf 3187075)) (node (lf 972865490509791368) (lf 1744981) (lf 16980549845) (lf 972865490509791368)) (node (lf 55528357404707) (lf 68725718605853) (lf 9445881518900173848766) (lf 55528357404707)) (node (lf 12819161239) (lf 59930162274341) (lf 3227975) (lf 12819161239))) (node (node (lf 1187857) (lf 99135754527527676485877828) (lf 140203907735783) (lf 94568469331996)) (node (lf 981886983952629915) (lf 1761367) (lf 860249) (lf 981886983952629915)) (node (lf 1400875) (lf 121510330736797) (lf 1056881) (lf 1400875)) (node (lf 1548349) (lf 127008828350631) (lf 3490133) (lf 1548349))) (node (node (lf 5570207763) (lf 1794253) (lf 1007733) (lf 117660227125306)) (node (lf 6375858207) (lf 48934106603593) (lf 17114816699) (lf 6375858207)) (node (lf 130304812884139) (lf 140202699612375) (lf 3416479) (lf 130304812884139)) (node (lf 16980091037) (lf 7047258185) (lf 3375461) (lf 16980091037)))) (node (node (node (lf 13221568645) (lf 1056817) (lf 68727060930661) (lf 3482023)) (node (lf 1237139) (lf 1728595) (lf 2056419) (lf 1237139)) (node (lf 1008894837821505680) (lf 6376087579) (lf 115457138711704186634616894) (lf 1008894837821505680)) (node (lf 7583703085) (lf 6778806307) (lf 3227943) (lf 7583703085))) (node (node (lf 42334217805837) (lf 1026932878649892996) (lf 139104127590605) (lf 3416479)) (node (lf 118757994430600) (lf 102762974726248130400632852) (lf 2007253) (lf 118757994430600)) (node (lf 15369281699) (lf 51132995575837) (lf 70927023841393) (lf 15369281699)) (node (lf 16510337190) (lf 107598678058756990325784612) (lf 3490121) (lf 16510337190))) (node (node (lf 10805715085) (lf 114912455614601) (lf 1974385) (lf 1638472)) (node (lf 85835946946058649289785356) (lf 103367511405016791359471638) (lf 8389615723) (lf 85835946946058649289785356)) (node (lf 1053937981860438178) (lf 53332690034775) (lf 141304359002337) (lf 1053937981860438178)) (node (lf 33539064438813) (lf 8781695141208057757862) (lf 3424599) (lf 33539064438813))) (node (node (lf 1220629) (lf 14027432133) (lf 1007735) (lf 139650460008506)) (node (lf 12819095707) (lf 5973401673) (lf 114852675792889672658419772) (lf 12819095707)) (node (lf 1433647) (lf 1843297) (lf 3178761) (lf 1433647)) (node (lf 4228341791) (lf 132506789404873) (lf 3506533) (lf 4228341791))))) (node (node (node (node (lf 141839281831940) (lf 12819325087) (lf 131957033566408) (lf 3506535)) (node (lf 14295408787) (lf 8707854109071898083468) (lf 1007699) (lf 125358553464916)) (node (lf 2214846493) (lf 14564384981) (lf 141304224522429) (lf 2214846493)) (node (lf 16040468655) (lf 123710025212121) (lf 3244303) (lf 16040468655))) (node (node (lf 13221666949) (lf 55531042054213) (lf 68726792233005) (lf 3375481)) (node (lf 10805764245) (lf 14430150867) (lf 1024117) (lf 10805764245)) (node (lf 11208532131) (lf 14967070931) (lf 140204578824383) (lf 11208532131)) (node (lf 3959840787) (lf 15369789603) (lf 3359035) (lf 3959840787))) (node (node (lf 774704907479523460) (lf 14362935495) (lf 69826438324327) (lf 3359103)) (node (lf 50029725442067) (lf 121510330671253) (lf 8523800663) (lf 50029725442067)) (node (lf 1368103) (lf 139103053766869) (lf 1056895) (lf 1368103)) (node (lf 94905178124558541550665754) (lf 9003056068993060733092) (lf 3178833) (lf 94905178124558541550665754))) (node (node (lf 11879587985) (lf 7969930299079227113608) (lf 141303419314385) (lf 1884262)) (node (lf 121508719763613) (lf 8191327264458147414166) (lf 8255135803) (lf 121508719763613)) (node (lf 59926672416805) (lf 69825498701855) (lf 3187075) (lf 59926672416805)) (node (lf 8389107741) (lf 62129454243941) (lf 3342687) (lf 8389107741)))) (node (node (node (lf 10872832132) (lf 1144019321196232862) (lf 8255299691) (lf 3285391)) (node (lf 14295474325) (lf 12396716465226405969936) (lf 2023669) (lf 138552827412566)) (node (lf 6509830173) (lf 15101272277) (lf 9335178535360133824700) (lf 6509830173)) (node (lf 12819226791) (lf 9445746397716005191888) (lf 3490065) (lf 12819226791))) (node (node (lf 145136608681988) (lf 117111747322053) (lf 130307900350637) (lf 3473785)) (node (lf 14563942551) (lf 14430134419) (lf 8389566549) (lf 14563942551)) (node (lf 15235080355) (lf 53332555817045) (lf 9445881521099734106302) (lf 15235080355)) (node (lf 16376103060) (lf 1876069) (lf 3522881) (lf 16376103060))) (node (node (lf 1433745) (lf 44535120453701) (lf 132507192090855) (lf 3506559)) (node (lf 102814874558611) (lf 9002984002601856041108) (lf 2023655) (lf 102814874558611)) (node (lf 15503515811) (lf 123709890928797) (lf 1056893) (lf 15503515811)) (node (lf 1126004373065261226) (lf 108203214782563847118798886) (lf 3391829) (lf 1126004373065261226))) (node (node (lf 1543675923) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 102266124582956)) (node (lf 8117414157133615890572) (lf 9076798001593970114710) (lf 16980598971) (lf 8117414157133615890572)) (node (lf 90673421238059478307651620) (lf 140202833862875) (lf 3260675) (lf 90673421238059478307651620)) (node (lf 103916399599773) (lf 7047274569) (lf 3490145) (lf 103916399599773)))) (node (node (node (lf 4630683653) (lf 499761) (lf 1941613) (lf 3408241)) (node (lf 14295474325) (lf 132506252353737) (lf 2056439) (lf 138553766936676)) (node (lf 10805813393) (lf 6376104027) (lf 69826438225983) (lf 10805813393)) (node (lf 3288719405) (lf 1859683) (lf 3522845) (lf 3288719405))) (node (node (lf 109960827576452) (lf 125908377247941) (lf 132507057823917) (lf 3219847)) (node (lf 118757994446996) (lf 46734814781461) (lf 2072821) (lf 118757994446996)) (node (lf 55528357404677) (lf 68725987057749) (lf 9408965512754617893054) (lf 55528357404677)) (node (lf 16577454247) (lf 107598678076773038304280644) (lf 3342663) (lf 16577454247))) (node (node (lf 5435957257) (lf 99135754527523827993837576) (lf 140203773485287) (lf 102265050841116)) (node (lf 981886983952621714) (lf 52232775721031) (lf 13872528069060857757784) (lf 981886983952621714)) (node (lf 102816082665643) (lf 139103053717661) (lf 1056865) (lf 102816082665643)) (node (lf 4094124077) (lf 131407143297191) (lf 3539285) (lf 4094124077))) (node (node (lf 3422773267) (lf 15705260236) (lf 958563) (lf 123157785346106)) (node (lf 12819112095) (lf 5973401685) (lf 16846250171) (lf 12819112095)) (node (lf 6936768500368374268044) (lf 1008928926708973726) (lf 3449251) (lf 6936768500368374268044)) (node (lf 1135011022429847708) (lf 7584161865) (lf 3391845) (lf 1135011022429847708)))) (node (node (node (lf 10000375941) (lf 11806492702015303843872) (lf 62129722662957) (lf 3359091)) (node (lf 14429642899) (lf 5839167571) (lf 2056403) (lf 14429642899)) (node (lf 1335331) (lf 104576584825608357357961242) (lf 115457138711704186097745982) (lf 1335331)) (node (lf 132503030849709) (lf 7181492323) (lf 3309863) (lf 132503030849709))) (node (node (lf 86321394720901) (lf 1026937276964839556) (lf 130307497500845) (lf 3441021)) (node (lf 1269787) (lf 102762974708232082422267924) (lf 1040503) (lf 1269787)) (node (lf 11611185285) (lf 68725718556701) (lf 70927023841377) (lf 11611185285)) (node (lf 16510337174) (lf 107598678076773038304034852) (lf 3162443) (lf 16510337174))) (node (node (lf 11879456909) (lf 128107668906183) (lf 62129856946257) (lf 1736788)) (node (lf 85837127663781805736280084) (lf 103367511432038939215052822) (lf 8389615675) (lf 85837127663781805736280084)) (node (lf 1053944579064430763) (lf 69825498701915) (lf 141304358904033) (lf 1053944579064430763)) (node (lf 68723570860077) (lf 9076843046387410583718) (lf 3473751) (lf 68723570860077))) (node (node (lf 46731190509587) (lf 14832738501) (lf 974947) (lf 117661166649416)) (node (lf 14966579355) (lf 53332287332425) (lf 114852675792889672658288700) (lf 14966579355)) (node (lf 4228243495) (lf 106390194929471084095537232) (lf 3293449) (lf 4228243495)) (node (lf 8523341883) (lf 132506789388489) (lf 3539301) (lf 8523341883))))) (node (node (node (node (lf 1204357) (lf 17114325179) (lf 7449976939) (lf 3162479)) (node (lf 10537312403) (lf 1712209) (lf 811091) (lf 123159664394326)) (node (lf 6509830175) (lf 15101272279) (lf 9445872513900345131228) (lf 6509830175)) (node (lf 11745452199) (lf 123710025212065) (lf 3260687) (lf 11745452199))) (node (node (lf 13221798021) (lf 55530236715013) (lf 132507057873125) (lf 3408249)) (node (lf 10134659209) (lf 14698586323) (lf 958565) (lf 10134659209)) (node (lf 11476967587) (lf 14967070875) (lf 140204578693311) (lf 11476967587)) (node (lf 12684927125) (lf 15772475619) (lf 3522875) (lf 12684927125))) (node (node (lf 253969) (lf 15436677319) (lf 69826438291503) (lf 3383707)) (node (lf 50031738724379) (lf 9003002018649834406084) (lf 7986798679) (lf 50031738724379)) (node (lf 56628003266595) (lf 121510733455517) (lf 8658083937) (lf 56628003266595)) (node (lf 94905178115550791936065562) (lf 9003074083391570215076) (lf 3260753) (lf 94905178115550791936065562))) (node (node (lf 14027071633) (lf 8560226109437932765320) (lf 9445818464107210014928) (lf 1966192)) (node (lf 6936696433977169445004) (lf 9076798002144061571222) (lf 17114833147) (lf 6936696433977169445004)) (node (lf 59927477723173) (lf 69825364451415) (lf 3195139) (lf 59927477723173)) (node (lf 12685107373) (lf 7047274597) (lf 3375457) (lf 12685107373)))) (node (node (node (lf 1089541) (lf 516157) (lf 7449960491) (lf 3309935)) (node (lf 1220741) (lf 12396716473473078755344) (lf 2056437) (lf 138553498501216)) (node (lf 6509830161) (lf 14564368585) (lf 9445872510601273245884) (lf 6509830161)) (node (lf 16040452263) (lf 8302034753247350751392) (lf 3277077) (lf 16040452263))) (node (node (lf 9731907717) (lf 125907840344261) (lf 139104127639725) (lf 3506553)) (node (lf 14563860617) (lf 14698569875) (lf 7852564565) (lf 14563860617)) (node (lf 1017906985415508131) (lf 53332555816989) (lf 9445881521099733975230) (lf 1017906985415508131)) (node (lf 16375906452) (lf 57731139264581) (lf 3547567) (lf 16375906452))) (node (node (lf 1433759) (lf 40136939708425) (lf 140203907735787) (lf 3539327)) (node (lf 120409073885339) (lf 9003002017000365523092) (lf 2023639) (lf 120409073885339)) (node (lf 15503581351) (lf 139103322218701) (lf 8658067553) (lf 15503581351)) (node (lf 1126004373065261210) (lf 108203214755541699262988326) (lf 3424597) (lf 1126004373065261210))) (node (node (lf 1812111379) (lf 876635) (lf 9445818463007429755056) (lf 117659287601196)) (node (lf 4228112407) (lf 1777753) (lf 17114816747) (lf 4228112407)) (node (lf 90673421238059478307651596) (lf 140202833862871) (lf 3326211) (lf 90673421238059478307651596)) (node (lf 12684992669) (lf 7584161893) (lf 3514795) (lf 12684992669)))) (node (node (node (lf 9463472261) (lf 499745) (lf 59930565189677) (lf 3441009)) (node (lf 1237015) (lf 123709085524113) (lf 2023651) (lf 131956831289446)) (node (lf 15100813469) (lf 6241869907) (lf 115457138711704186634747998) (lf 15100813469)) (node (lf 7583703087) (lf 6913040483) (lf 3359011) (lf 7583703087))) (node (node (lf 24740957921293) (lf 125908377182341) (lf 139104396091597) (lf 3375485)) (node (lf 118757323341960) (lf 102762974726248130400632900) (lf 16443547861) (lf 118757323341960)) (node (lf 11611185315) (lf 53332555767837) (lf 2105473) (lf 11611185315)) (node (lf 16577257623) (lf 107598678076773038304280612) (lf 3408201) (lf 16577257623))) (node (node (lf 5436088337) (lf 128106595147973) (lf 140203773485231) (lf 1409068)) (node (lf 1286173) (lf 103367511432038939215151174) (lf 2056315) (lf 1286173)) (node (lf 102815948431523) (lf 9298167940976811344076) (lf 8657969249) (lf 102815948431523)) (node (lf 4094124061) (lf 9076870068535266394310) (lf 3359063) (lf 4094124061))) (node (node (lf 10403111059) (lf 5436448837) (lf 958547) (lf 125356808634426)) (node (lf 14966595743) (lf 53332287348809) (lf 16846119099) (lf 14966595743)) (node (lf 8707709976289488486564) (lf 1144037465621479582) (lf 3514795) (lf 8707709976289488486564)) (node (lf 1564735) (lf 132506789404901) (lf 3424613) (lf 1564735)))) (node (node (node (lf 11074117765) (lf 1613893) (lf 68727060930605) (lf 3391859)) (node (lf 1302679) (lf 6107603027) (lf 1859795) (lf 1302679)) (node (lf 2886000675) (lf 14967087323) (lf 115457138711701987074490430) (lf 2886000675)) (node (lf 132503030833297) (lf 6913024035) (lf 3326247) (lf 132503030833297))) (node (node (lf 95118293082253) (lf 1630279) (lf 139104127393965) (lf 3473789)) (node (lf 17044376608787) (lf 102762974726248130400518164) (lf 974951) (lf 17044376608787)) (node (lf 15369347237) (lf 68725718491165) (lf 8658083965) (lf 15369347237)) (node (lf 16510140566) (lf 125909316706469) (lf 3195211) (lf 16510140566))) (node (node (lf 10805715081) (lf 119310502125705) (lf 111225898279995991999184944) (lf 1753174)) (node (lf 85837127663781805736280076) (lf 119311441748167) (lf 8523833451) (lf 85837127663781805736280076)) (node (lf 1417261) (lf 53332690034719) (lf 141304224686305) (lf 1417261)) (node (lf 68723570860061) (lf 9076870068535266164902) (lf 3490135) (lf 68723570860061))) (node (node (lf 46731190509573) (lf 15906480325) (lf 974931) (lf 123158724870216)) (node (lf 12819095703) (lf 6510288981) (lf 114852675792889672121417788) (lf 12819095703)) (node (lf 7449468967) (lf 106390194929471084095537184) (lf 3326217) (lf 7449468967)) (node (lf 8523341871) (lf 131957033582820) (lf 3359079) (lf 8523341871))))) (node (node (node (node (lf 1335429) (lf 17114325167) (lf 7315742763) (lf 3211631)) (node (lf 14295408787) (lf 62128917192777) (lf 679987) (lf 125358687682646)) (node (lf 2214830097) (lf 14564384969) (lf 9445872513900345131196) (lf 2214830097)) (node (lf 12819226795) (lf 141302345474265) (lf 3293455) (lf 12819226795))) (node (node (lf 7231862348606289805445) (lf 55531042086981) (lf 139104396091627) (lf 3424633)) (node (lf 14563860629) (lf 14295916691) (lf 958549) (lf 14563860629)) (node (lf 15235063971) (lf 14698569883) (lf 140203773386943) (lf 15235063971)) (node (lf 12617810068) (lf 15504007331) (lf 3350935) (lf 12617810068))) (node (node (lf 148437157003280) (lf 15436792007) (lf 13503521126143666995246) (lf 3408255)) (node (lf 50031738707987) (lf 8117540287063797563540) (lf 17114783975) (lf 50031738707987)) (node (lf 161631296610338) (lf 123709890928845) (lf 8658067569) (lf 161631296610338)) (node (lf 105016045559979) (lf 1892455) (lf 3342673) (lf 105016045559979))) (node (node (lf 14027202705) (lf 8560262138234951729288) (lf 9445818464107210014896) (lf 2064508)) (node (lf 8117288054694580748428) (lf 9076770979996205891734) (lf 16980599019) (lf 8117288054694580748428)) (node (lf 59926403915789) (lf 69825364418591) (lf 3227907) (lf 59926403915789)) (node (lf 12685107357) (lf 57731273498697) (lf 3408225) (lf 12685107357)))) (node (node (node (lf 872488965) (lf 516145) (lf 16040943787) (lf 3342703)) (node (lf 14295408773) (lf 132505178579145) (lf 2007267) (lf 126459138850916)) (node (lf 10805829789) (lf 15101272265) (lf 2089087) (lf 10805829789)) (node (lf 16040583343) (lf 9445746397715736690848) (lf 3211543) (lf 16040583343))) (node (node (lf 13490004101) (lf 125908377215173) (lf 139104396091621) (lf 3539321)) (node (lf 87970997764232) (lf 981902380739747986) (lf 16980549861) (lf 87970997764232)) (node (lf 1351717) (lf 51133398294557) (lf 9445881521099197104318) (lf 1351717)) (node (lf 134153036398740) (lf 57731139018789) (lf 3178821) (lf 134153036398740))) (node (node (lf 11678236816) (lf 57729796874311) (lf 132507192090799) (lf 1277980)) (node (lf 981871590655615122) (lf 9003002018649834291348) (lf 1056885) (lf 981871590655615122)) (node (lf 126455515504802) (lf 139103053717709) (lf 8657969249) (lf 126455515504802)) (node (lf 1126003273486385306) (lf 128108608413863) (lf 3473749) (lf 1126003273486385306))) (node (node (lf 3422724115) (lf 181426532859980) (lf 974965) (lf 116560715481146)) (node (lf 6375596055) (lf 53332287348821) (lf 17114816731) (lf 6375596055)) (node (lf 90673421238059478307602444) (lf 123710025162911) (lf 3350935) (lf 90673421238059478307602444)) (node (lf 16980091053) (lf 62129454227529) (lf 3539297) (lf 16980091053)))) (node (node (node (lf 11074084997) (lf 1056829) (lf 68726792478765) (lf 3457393)) (node (lf 152834129715218) (lf 132505178546321) (lf 2023635) (lf 138553901154406)) (node (lf 15100813457) (lf 8255152219) (lf 115457138711704186634747966) (lf 15100813457)) (node (lf 3288702993) (lf 7181475939) (lf 3211559) (lf 3288702993))) (node (node (lf 24740957888517) (lf 954875284611965060) (lf 139104396091565) (lf 3391869)) (node (lf 118757994446984) (lf 102762089264516544363790356) (lf 2007269) (lf 118757994446984)) (node (lf 125905692565667) (lf 68725987057693) (lf 8658083965) (lf 125905692565667)) (node (lf 12752044182) (lf 107598382910851810972958756) (lf 3457353) (lf 12752044182))) (node (node (lf 82209907429036952849055752) (lf 110514274869385) (lf 1144045712696983726) (lf 1523770)) (node (lf 18143888236557) (lf 103367511432038939215151126) (lf 8523849851) (lf 18143888236557)) (node (lf 837765199746654370) (lf 1826911) (lf 141304359002353) (lf 837765199746654370)) (node (lf 8389107771) (lf 9076870068535266394278) (lf 3408215) (lf 8389107771))) (node (node (lf 945840594210685075) (lf 7315628109) (lf 958515) (lf 138550948364346)) (node (lf 10671579287) (lf 6510288983) (lf 114852675792889672658419804) (lf 10671579287)) (node (lf 8707709974640019669132) (lf 1144036915530088606) (lf 3547567) (lf 8707709974640019669132)) (node (lf 4228341807) (lf 128108608659657) (lf 3457381) (lf 4228341807)))) (node (node (node (lf 13221601413) (lf 46734412161093) (lf 68726792429613) (lf 3424627)) (node (lf 1761431) (lf 5704933395) (lf 1126035163149254866) (lf 1761431)) (node (lf 3422871587) (lf 14832853203) (lf 141304358985919) (lf 3422871587)) (node (lf 97318457409680) (lf 15504023779) (lf 3457325) (lf 97318457409680))) (node (node (lf 112710479126669) (lf 56630687899719) (lf 1957999) (lf 3506557)) (node (lf 32437673631771) (lf 121510599237843) (lf 974935) (lf 32437673631771)) (node (lf 15369281669) (lf 123709890978005) (lf 8658083953) (lf 15369281669)) (node (lf 135252682260630) (lf 9003074085041039229124) (lf 3244363) (lf 135252682260630))) (node (node (lf 11879456905) (lf 128106595147913) (lf 111225898279994892218925104) (lf 1835104)) (node (lf 85837127663781805736230924) (lf 122610110881991) (lf 8523833435) (lf 85837127663781805736230924)) (node (lf 59926403964965) (lf 69825498701911) (lf 141304291885280) (lf 59926403964965)) (node (lf 4094009373) (lf 9076870067985174806694) (lf 3359067) (lf 4094009373))) (node (node (lf 1243008891726479364) (lf 13758931085) (lf 974899) (lf 117661971955796)) (node (lf 14966841503) (lf 5973385289) (lf 114852565098911132447113276) (lf 14966841503)) (node (lf 7449600047) (lf 106390194929471083827036192) (lf 3162383) (lf 7449600047)) (node (lf 8523341855) (lf 128108541542600) (lf 3408231) (lf 8523341855))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a561f683e50d29 0x1a5434783e90d21 0x19fc17b86808d1f 0x1a1417c867c8cff) (w 0xbdc180867a8cfb 0x11d415e467b8cfa 0x18e431242b7856e 0x136c27c42bd8c6e)) (q (w 0x159c31085be8cfb 0x9ca340c00304de 0x172a34ac341069a 0xd3c13946998c72) (w 0x15dc2d5469b8686 0x1a7630c85f68b57 0x159e00185690acd 0x11c2b286330b01))) (q (q (w 0xdc06080bf0006 0x50205fc0df01b6 0x17f2060c0050012 0x18e431b45698c8a) (w 0x1a7e2ba85d08bfb 0x10ce219813d0781 0x1622350c21d0575 0x12222b7c0470ade)) (q (w 0x45c02745898c36 0x1a9619d84fa8d47 0x1a9e04182a70591 0x13ec30d86450c69) (w 0x18a42ec461b8912 0xb5c355c6490d53 0x4e409f800a8d5b 0x1ac631486268d5f)))) (q (q (q (w 0x190a359c4eb093d 0x42c1be46438c8a 0x190c30846b5866a 0x1ade2fe86128c23) (w 0x179a35cc2a305cd 0x1aee1be86370c72 0x16f22f5c5ed0bd5 0x11c13785810c66)) (q (w 0x1af61d4849e8b03 0x17d235fc6430bc9 0xa9c03b45f58c52 0x1b0e04081aa8d83) (w 0xbcc362c29b0575 0x1434273869a8d8f 0x15cc2f4450d8a0e 0x99c13c823a8ae7))) (q (q (w 0x18e42f9427984d2 0x167a309c6130be7 0x164a2cfc63d0c32 0x3cc02745778aee) (w 0x17dc30c85ce8b27 0x134c2ba862c8d93 0xee22bac4bd0ba2 0x18f22e8c39507ca)) (q (w 0x167c27c463d8c32 0x136c27d46cb82de 0x135c20f84f88d9b 0x1b4631284d28d9f) (w 0x114429545718ae2 0x1b5627285048da7 0x12cc36bc1ef0351 0x132410481ba8db3))))) (q (q (q (q (w 0x12cc09a86d68db7 0x199c36ec6550daf 0x5d236fc41b0832 0x13a4139417582aa) (w 0x8140dd46e189ce 0x1b961af85188dc7 0x72a373c155039d 0x16f413746e98402)) (q (w 0x1bb620f86ca8dd7 0x1ba2377c22f077d 0x80c0e6415382a6 0x54c374c04f0192) (w 0x1bce14c82e48de3 0x18ec2e6c6290b99 0x147423c851a8deb 0x94c02982508a37))) (q (q (w 0x147614d82d680a7 0x3ee07d832506e9 0xc9620284090765 0x13e2202c6290c75) (w 0xe541da46f789ae 0x16ec13746f9894a 0xa5c02745638ac6 0x1b4e27286d28b77)) (q (w 0x119237dc08f0595 0x8cc13946fd884e 0x134c15e84f88467 0x175237fc3ed0832) (w 0x12a436745d58c8a 0xed424084f88d9f 0x1c0e04f81bc8e03 0x1412351c1110d45)))) (q (q (q (w 0x12bc24c83a10d2a 0x34e07b80d28d2b 0x6ea07bc1430799 0x88c15b4705813e) (w 0x1b1611186c48e0f 0xed2383c2fb0e0d 0xcd438347098836 0x1d603a80d28e17)) (q (w 0xeca069c09f05cd 0x16fc137470d872a 0x1c3e14383808b7f 0x19a2388c5ab0435) (w 0x24c0d5471389ca 0x1c5e04881aa8e2b 0x17da38cc3950791 0x8fc1e645f78c7a))) (q (q (w 0x1c6e37a82b88c7b 0x6f2386c2230e19 0x120c15c471d8286 0x12ac19982b88e3f) (w 0xe6c1ce86808e43 0x17de2fb83b4873b 0xb1e1638491059d 0xb3e39086f509f5)) (q (w 0x6f40dd818b0b25 0x142e209850a8b27 0x9ba0d7c1e5035d 0xcdc27d45c18b82) (w 0xba415483748deb 0xa041aa42e785ce 0x3a607480e5063e 0xa061be85730bb1)))))) (q (q (q (q (q (w 0xc7e263845107a9 0x18521aac09505b1 0x134a2b9c6270c52 0x3aa2ecc4bf07da) (w 0x134a30ac03d0226 0x14622a4c4bf0a92 0xf5a390c4d70a76 0x122c247845107f2)) (q (w 0x56620781588e47 0xc7a202c40509f5 0xfec1df431f873e 0x1c9614d82d8881f) (w 0x172c27d84830569 0x189431486390c76 0x124c29745cb8c4e 0x175431144938a62))) (q (q (w 0x2da297c4d305b2 0x8240274531813e 0xfac3314209840e 0x10fc28b47278cb2) (w 0x264057472983ea 0x15c62b886368e57 0xee204dc09b05c9 0x11aa159c4850566)) (q (w 0x1cb61fc863788a2 0x19c2397c4d70a31 0x19ce339867906be 0x19e617e82f30d09) (w 0x13ea2c2c60b0b09 0x125c174468589ae 0x114c29542e385c6 0xdec12582d485d3)))) (q (q (q (w 0xace15982b48e63 0x1cce1b383650b01 0x1cd625e83e909a5 0xb8a39bc2bd09ed) (w 0x1c6c27d4739813e 0x133405081ba8e37 0x189c26b84048143 0x189e3218622880b)) (q (w 0x1cee18782930719 0x111c2de86330c0d 0x87415a426f84de 0x16f60aa81ca888f) (w 0x66e0ce819b009d 0x4b20cec6450b11 0x19142d145898746 0x16962d685a48b47))) (q (q (w 0x1594001473d8386 0x132427885328acb 0x16162c280468e7f 0x5623a0c71f09f5) (w 0x19e433f41598312 0x19e6102873e8313 0x1962219c4b70865 0x12942e8467f87e2)) (q (w 0x1b1e25386c68ba3 0x176237cc3e50df1 0xbdc2a445d9894a 0x172e25585ca8a93) (w 0x1cc237fc4a90dfd 0x76405f42f585ea 0x7662b68002817f 0x11a001c56b0005))))) (q (q (q (q (w 0x15fc023456b8b06 0x11e2c380468adb 0x48202bc58b00ad 0x177c18d41218b2a) (w 0x15fe30e84888637 0x482244c61f0911 0x191418d41218c8a 0x160e30c85b68637)) (q (w 0x185a2c3c6190c01 0x17b42dc458b8c32 0x16de2f685dc8b2b 0x15fa02bc5ed00ad) (w 0x18a4244457f8c72 0x16862d685a08913 0x15b22d6c6310c09 0x18cc2b2456d8c62))) (q (q (w 0x16e631986ea8acb 0x16622d8c6210b61 0x182c2e245998c42 0xe30580028b8b) (w 0x11a2bdc5e10af5 0x169c2be40478bc2 0x16762d3859c8afb 0x15220ecc5a703b1)) (q (w 0x7ac37845498946 0x17762a386fe8b4f 0xf661ec849507b9 0xcc419e84d90b7d) (w 0x1992198c50109f2 0xf1219ec6610832 0xe640ce43dd896a 0x81427881ca892b)))) (q (q (q (w 0x32410181c88bbf 0x12d41d0849e8393 0x114c1d284108743 0xd414480568bc3) (w 0x7540ef866a80af 0xf0413e82368bdb 0x74c329427d8786 0x117a2f6c5ed0ca2)) (q (w 0xd5c1be445f8332 0xd5c37946018bca 0x10f621e82728c0b 0x9ca305c6430a2d) (w 0x6aa30bc2e50552 0xd8c2c04085810a 0x49c24f436386b6 0x18761ca83cc8c33))) (q (q (w 0x187e2b585b10481 0x188626084410a2d 0x1384314c4c30dc9 0x18ce0c5814e8c63) (w 0x18a2309c61308b9 0x16d231cc4e103f6 0x191612983b90be6 0x194614585630b85)) (q (w 0x194e0fe81ff0ad5 0xefa308c61108b9 0x103a1dfc22d07ee 0x130428a422d845a) (w 0x7ec28c440f8882 0xa7418982b88dcb 0xa74062832f0636 0x68424a8228818b))))))) (q (q (q (q (q (q (w 0x17042b181d90b5e 0xc6e1ae837c8453 0x1472195c32b06f9 0x10d41394495897e) (w 0x10e413945638d22 0x14122b1c5630b5f 0xf12375c4af085e 0x12dc34946f1843a)) (q (w 0xf161d183c48de7 0xf5a350c0790d41 0x1bfe26583a70296 0xe642b3473187f2) (w 0x13b429445bf8b7e 0x12141e6444d889a 0x1d0e1cb83b28e7f 0x1d1626d81dd0d49))) (q (q (w 0x15fe0d1829f0afd 0xad23a3c03d01d5 0x6723a4c63b0b9a 0xe8c21944098812) (w 0x130c1af85148e97 0x1bdc35b845c8a2b 0x115622a852a88bb 0x1ade247849d0595)) (q (w 0xa0a3a6c29304d5 0x1c4c3754283851e 0x10a621485ae8e9f 0x127a3a8c5b70c05) (w 0x13a4284475389ca 0xecc36482b48a13 0x1a6c28482728d93 0x14262868427086a)))) (q (q (q (w 0x115a286c6990571 0x60e23684650306 0xb2222bc2310df5 0xe9424f469b8686) (w 0x137426f85808df7 0x137e10581ba89bb 0x7d404a86ad0a35 0x282356c1b9037a)) (q (w 0x28617182e701fe 0xb8e31084810791 0x134a173c27b0475 0x120623d84810e6e) (w 0x1c6239bc18b0415 0x1c661f184c10882 0x179a035c06b012d 0x63c105450d8a1a))) (q (q (w 0x1aee35d84fa8eab 0xb3e14d8333059d 0x1d5e0fe81ff0b01 0xf342c3c5870b9d) (w 0x1d6e2fe85d68eb3 0x184631084410c21 0x1afe28c86bf06f9 0x1d76335841f0ce9)) (q (w 0x13e23afc3e30c21 0x13fa20bc4d9082e 0x17f434c82b50906 0x13fe142846a89b3) (w 0x131c29480ff0a55 0x12d4377476188a2 0xc7e1fa831e8ddf 0x16ee39687610b75))))) (q (q (q (q (w 0xf5a284c4b10a11 0x1b4a3b1c44b074a 0x1b3a369c557098e 0xc0c35c45f78bee) (w 0x16fa3b2c09f099a 0x12141d94397872e 0x1c7c27b45bf8576 0x12dc09c81a889ef)) (q (w 0x61c0c5812c8ecf 0x97612e82428ed3 0x182a35dc3370d75 0x1bdc22e8635041e) (w 0x117626b84c10882 0x6f2305c3cf0489 0xc34163476b8296 0x96c1ef408b8116))) (q (q (w 0x1514314425b87ae 0x1dbe2fe86ce8edb 0x1d123b8c1ed034d 0xcd435f47458956) (w 0x12ac167477386be 0x1436286837c859f 0x1dd61ca83e30769 0x1dde16480870015)) (q (w 0x1b3a38dc4ab0e35 0xcec38d477983c2 0x1df60f381aa8ef7 0x5aa3bfc1590a65) (w 0x10643af459f8b3e 0xcd4286441989ae 0x111428b450d8216 0x1bda3afc4c103fa)))) (q (q (q (w 0x11c427e4781883a 0x1cfc16c44fd8a02 0x1cfe3a882d88a03 0xb2c164827b0471) (w 0x1c36256870c84f7 0x1d460de80fd0371 0xd7c3b6848305a9 0xf9c1ca863c8f07)) (q (w 0xa2408683808c7b 0x1e162fe84fc821b 0x191a30ec3e70c39 0x8bc165476f8ede) (w 0x1e2620a84488f0f 0x2d23c5c05d0065 0xaec04a802900f2 0x165434f82d904a6))) (q (q (w 0xee42f885f90baa 0x12b41ca83e70446 0xa6178823f0536 0x88c1e685870575) (w 0x12b414d823f05e2 0x4a40a742bb872a 0x1a7e187874c8b0f 0x10f22f0c4ed0bc1)) (q (w 0xbcc24a442d885a 0x12562a28638887b 0xefa116c4310459 0x133406943bf873e) (w 0x10c61f3870c81a7 0x15a20cc5390831 0x11cc24040578212 0x120625584d88213)))))) (q (q (q (q (q (w 0x1dda167c2ef059d 0x138c06244d98972 0x13de25584f6818b 0x1e0a2dfc4ad0b7d) (w 0x131401446398986 0x117629c845c8053 0xa2a29cc4c30d59 0x9d42b685c30882)) (q (w 0x1542b585b10482 0x1474076837d06f6 0x17ac17a862902fe 0x18ec2e682b50c7e) (w 0xa6c261835f05aa 0x190c28a82ef0baa 0x14ec26b84fb0c6a 0x1ada02ac3330956))) (q (q (w 0x3b6377822f061a 0x82a177c0890ef9 0x1d440dc812d030e 0xa6c178871a85eb) (w 0xaac04d44c38676 0x13d406681cc8137 0x1a642fe84f68a2b 0x15b6023860c89ef)) (q (w 0x16fa15bc333056d 0x18da2d8c22305fe 0xaf436743f587ea 0x170e14c82b88b7f) (w 0x1b9a306c4410c25 0x3360f580cd09ea 0x169a21dc43b04e5 0x10401e827309e6)))) (q (q (q (w 0x10ac21d403d819a 0x10ae26b86288083 0x10609b804102ed 0x199433484190cc5) (w 0x10b433341378cc2 0x3340aa803d02ee 0x6e20bbc13503d6 0x13da20cc4cb0296)) (q (w 0x66c09b442d80f2 0x10409a81730322 0x7242ef8177019a 0xf60f5803d02aa) (w 0x6a2020c60d0ee9 0x7d42de848d026a 0x1b4201ec1eb007a 0x172a066c5f305da))) (q (q (w 0x6ba09bc3330446 0x6aa0b9c4b7027a 0x1334382417783d2 0x6be04c81bc8337) (w 0x1afa0e4c4b90e29 0xb6a0f5c215041a 0xe64090443b812a 0xa6c1af850c8243)) (q (w 0x13d604481aa89e7 0x5401944f78966 0xca428540e581ca 0x16f620e84f88a17) (w 0xb522efc1ed09e9 0x7642d9460d847e 0x111e14d84468b67 0xb2227bc1f109ed))))) (q (q (q (q (w 0xda2162c2c50046 0x11441eb46138bc6 0x50c0fa81b68c53 0x1ab62aa870e8c6f) (w 0xb1a35bc5570dd5 0xe8c24f46d18462 0x1bae155849e8dcf 0x1a221d0c4ed0741)) (q (w 0xf7a377c4bd097e 0xad2229c453074a 0x11f4237822305f6 0x1c3608980b88e0b) (w 0x1c32387c031009d 0x274027470d8062 0x8240dc81bb029a 0x1d3602581188e2b))) (q (q (w 0x8ca3bac14b07b5 0x19c233477789de 0x1494172406788ca 0x13a233c49b0376) (w 0x6413d477d8226 0x13b417440198596 0x1b6e04e86da85d3 0x1e0e27684ef04e5)) (q (w 0x1a362a585530d19 0xae12980530055 0x1bea129c3a70ee9 0x44c2c9477589ce) (w 0x53410081be8f1b 0x3a20dfc6e90996 0x26406580770f1a 0x2ae055878c8197)))) (q (q (q (w 0x3a632e80550cb5 0x1472374c0490065 0x1aae1af86310d56 0x6b410580170dd1) (w 0xca374c08905de 0x12407980af002e 0x5de25981768f1b 0x82c02480f901c9)) (q (w 0x1a64159870681cb 0x1daa383c2230be6 0x534072476b8996 0x132c0de81bb015e) (w 0x19b424a866a81cb 0x1a2c24a86768cdb 0xafc3ba82728f1f 0x1dd62588343069e))) (q (q (w 0x40e08181070ad5 0x9dc20e835b04dd 0x1a140bc84170a2e 0x19b426b86f70e42) (w 0x7440f6878f0416 0x7d425c81c905de 0x135c1af868a84df 0x1e3a13bc5170a36)) (q (w 0x13d417781d101d2 0x9dc21f825b091e 0x190c2fe826f0622 0x1a341e386230c4a) (w 0x6f404f875109ee 0x96e26581b903ea 0x12e41ec82ef0ea9 0x10f416d865b047a)))))))) (q (q (q (q (q (q (q (w 0xd7c215864b0b6e 0x134c1f086670cba 0x13dc34682ed04b6 0x6f404f80950ea2) (w 0x96e26581b903ea 0x12940d686af0d25 0x19a2137c4a10946 0x6f404c826f04b6)) (q (w 0x197c04484f70996 0x32c016800a84b7 0x2bc27b81e7037e 0x6fe26580ab0112) (w 0x18942fe86850ccd 0x134c33f866084ef 0x39c194827706b7 0x12407c8033002a))) (q (q (w 0x6fc072820b03a2 0x1ba4250848d096e 0xc0c18381bb015e 0x2ac04482ed013e) (w 0x53427b868d0996 0x2ba00ac25b0296 0x12604481bb0dd2 0x1de434384950ce9)) (q (w 0x190c2fe878f0cda 0xd6a072c6230c4a 0x2c09f80e504de 0xbbc0f680490132) (w 0xc4425c81c9035a 0x132c055808905da 0x52c0a684f70d1a 0x16ca024c01504b6)))) (q (q (q (w 0x1a0c1208121001a 0xb6c24382a10016 0x17541af82d7087a 0x6c40e581510cba) (w 0x12dc09781bf012a 0xbbc0d380cb091a 0x132c1e382ed03ce 0x52c0a184f70112)) (q (w 0x32e215865c801b 0x19c433780950879 0x7d40fd81bb0ce6 0x190c006878f0196) (w 0x13dc34684cb0baa 0xd7c10a837c801b 0x199c32e80e90666 0xc3400685e50cb6))) (q (q (w 0xbb400a80490492 0x19a412d84f70d1a 0x234005400d8cbe 0x7a40d580158102) (w 0x1e340d640498966 0x124105801501cb 0x1a12090c1bb0966 0x199c32783370946)) (q (w 0x4da0dfc54303a2 0x1964327866103c6 0x6ac25b86670cb6 0x17f42a18015037e) (w 0x7440d341378c4a 0x27c0908136837f 0x124072820a826f 0x13fa10ac1bb0966))))) (q (q (q (q (w 0x86c1c0843f0322 0x190c2d585eb0a2e 0x18d4320863f0cca 0x134c27d83e107e6) (w 0x128c19a810b03c6 0x196c32c864f09ae 0x5410a855f0cce 0x27c0dd81f5026e)) (q (w 0x34176865f0a86 0x5343b583070606 0x19a4265809f037a 0x197424a8656826f) (w 0x190c3b58049042b 0x7a410a42418c46 0x12cc12080a70356 0x199a10ac6230c86))) (q (q (w 0x132c0dd81f50196 0x85431186430aa6 0x78c37a40cb826e 0x9bc333864f09ae) (w 0x8540658099014e 0x4dc00686250bfa 0xc3409040cb8aa6 0x138435f83350cb6)) (q (w 0x193c32b835f0216 0x5340fa80490cba 0xbb40de81bb0ed6 0x134a090c5530996) (w 0xdfc32c8475049e 0x17ac18682db05ae 0x1aac325865b0b6e 0xd7c24a810b03f6)))) (q (q (q (w 0x7a432e864f0cae 0x48404a80a70356 0x4862a982ed0966 0x85608581e30d75) (w 0x193c26b84a306be 0x32c09086670cba 0x154c09b800d05da 0xf02006c65f0cd2)) (q (w 0x1372065c42f07f6 0xad43b68275020a 0x1794324837b06fa 0x175435483290d32) (w 0x111428e86150bae 0x14e40fa8095014e 0x53c02881b9037a 0xbb401e81530b4e))) (q (q (w 0xf614d835f0a8a 0x72c0dc81850b0d 0x6f431981ba820b 0x6f409180488243) (w 0x7a40d581a9014e 0x43405f41378966 0x73c10540bf8ebe 0x124417580fb01fe)) (q (w 0x53c09181a9091a 0x6ec122818b0b0e 0x3ee04f8307037a 0x2fa0a9c4b90e2d) (w 0x190c2bb85eb00f2 0x18bc316811b01ca 0x13840a7820b0c46 0x195c0c584d30caa)))))) (q (q (q (q (q (w 0x6ec393865903de 0xc1c07d8137037a 0x151417684cd013e 0x42c259800d0cc6) (w 0x195a05fc4f70c9e 0x190c0d5849503d2 0xdf428685e500f2 0x2fc32e835f0536)) (q (w 0x13dc327810b066a 0x129c2a282ed0966 0x74420284d2817f 0x133418380fb0e4e) (w 0xf207dc00d05da 0x1954177848b091a 0x78c0f086570c9e 0x197407481d103ae))) (q (q (w 0x2fc333833301f6 0x198c2a282b1094e 0x11d4269403d801a 0x19242db86b105aa) (w 0x42c35d40bf8c96 0x193c26b84a301f7 0x195c0f481e70cce 0x8fc0e880bf092a)) (q (w 0x1c9c32c81ab06be 0xc0c18680910cba 0xbb401e865b0972 0x197c00686630a8a) (w 0x43c3be400d8cd2 0x43e0f18054807b 0x2fe1f5823f017d 0x121428c86370799)))) (q (q (q (w 0x17542b482d50906 0x90604681ac826f 0x93e25184a50d25 0x96e390820d00a9) (w 0xbba13bc5eb0c59 0x1a5c33b83e50de6 0x1924269849504b6 0x10f42ea86a90c46)) (q (w 0x4da12dc35f0a8a 0x165c0a341378c86 0x1d3410542db8aca 0x15c427d435b81e6) (w 0xf0e25783c286f7 0x2c2202c4b50f0d 0xc7412b837501ea 0x91417282c90596))) (q (q (w 0x27c26686b90546 0x2cc02e85928163 0x133404f80f5816a 0x7ec0858772863b) (w 0x195c327865d09c2 0x62432d854506eb 0x5dc00684f7063a 0x4d404a8120883b)) (q (w 0x193c32a848b04b6 0x78c0f081ab034e 0x1974333805503a2 0x196c18e83c7094e) (w 0x15212dc31d0312 0x195c32e866703ae 0x107412d40558cb6 0x7a40d4425b801a))))) (q (q (q (q (w 0x6f4091841d8966 0x1116266809f0242 0x13dc32e84f30c9d 0x96c03c8545094e) (w 0x196c1e384450312 0x1afc302871a888b 0x193c26b833303c6 0x120e2a282fd0cce)) (q (w 0x2dc08081130cb6 0x7d4101804f0e1e 0x6ec09082450292 0x133404f80a1037a) (w 0x43c3274203878e 0x196c044865d0cce 0x96c03c800d0406 0x1d6415c410f888a))) (q (q (w 0x198419a839507ca 0xb941e182990c9e 0x2dc07f825f04ae 0x524091835b0416) (w 0x6ec00581430256 0x13dc040808d037a 0x8f403c82fd094e 0x27c26680a1048a)) (q (w 0x28632d83c7001a 0x196c2a284f706e9 0x43c12d80a10312 0x120c085864e8143) (w 0x1e404481bb03ea 0x196c006809f099a 0x96c08780a100aa 0x74407d864e80ab)))) (q (q (q (w 0x128c25c81ab05de 0x199c1af82f709ae 0x1542a281770cba 0x154048800d063a) (w 0x8bc2e886608143 0x17cc32c82c7043a 0x1afc32380bf0652 0x12541af82f70216)) (q (w 0x197432784e103f6 0x13dc0d6812f0cae 0xf1c00684b10162 0x2c605080550a8a) (w 0xf841f280ed0cc1 0x196437b84d30826 0x192405f85fd0d62 0xd7c17b84a30c8e))) (q (q (w 0x195c32e8667092a 0xc7425c81ab03a2 0x1542a2800d0162 0x15602a80910142) (w 0x1cca050c6990b85 0x15432f40b180a2 0xb5c04a876a80ab 0x9414c82a70016)) (q (w 0xcd432d82c70592 0x192c35f85b70652 0x13840fd84950216 0x13dc32b81ad0c9e) (w 0xd7c2a281770966 0x7aa05fc31d0cba 0x151432d80e90666 0x3a626b865d06be))))))) (q (q (q (q (q (q (w 0x8d409c82a70015 0xca433082c70592 0x191c2fe86850d9e 0x7b432b8655092a) (w 0x74407d864f03ce 0x3a425c81ad0356 0x2fc33384d70946 0xc7432e835f05ee)) (q (w 0x151402a800d0cc6 0x27c3b5800a801b 0x62425384f2817f 0x2fc327865b0cba) (w 0x204044808d0122 0x15400680790cc6 0x9a2006c65f0a8a 0x10ec09b4055852e))) (q (q (w 0x2fe26986230baa 0x3a61be827709a5 0x2fe1f5823f017d 0x3b604080990169) (w 0x1b1207dc1c70259 0x1e42e140ff895a 0x133404f831d05ca 0x360068668821f)) (q (w 0x4de13d80250595 0xee20c4c42704e5 0x163403f41eb825e 0x7c11c40038006) (w 0x9e40128266803f 0x5d609a817480ff 0x33a09ac1350015 0x73c15480cf81f2)))) (q (q (q (w 0x49c092849f0396 0x13ac0f480490352 0x80e17d86ac81f3 0x12607c80090091) (w 0x73a07cc4350311 0xeea067c1cb019e 0x117a0c4c3b708e6 0x8be1f7841b050e)) (q (w 0xc9211ac079034d 0xa9434d425787e2 0x190c171425b8962 0x1dc213bc4410ad2) (w 0x15f42e342878112 0xb8e0bd83ca85af 0x321adc4710e3d 0x122c0dd43758a1e))) (q (q (w 0x2a1dbc0990d86 0x2340dc81cb0252 0x6a40d3848b091a 0x4ec09a43bb876e) (w 0xf0e1db81358caa 0xf0c1f7c3bb0cad 0x195220dc1fb03ea 0x7ec32b843b83ca)) (q (w 0xe6c30d441b8836 0xa7c06180730b82 0x1ce329856f0ace 0x30e14d82f30571) (w 0xe6e0dd809f0cb9 0x2c344811b00e5 0x30c1cd84cd0996 0x36c01b8039006a))))) (q (q (q (q (w 0x1e4046808101be 0x15dc0ff81fd03ea 0x13ec31d85cd0c82 0xe626b84ab0676) (w 0x6ec04f82f30cb9 0xf941f8861e80e7 0x36e32e86610e4a 0xd415a83af0d95)) (q (w 0x198406d829b083e 0x27c03984d30cba 0x122c25b81bb012a 0x17343588039035a) (w 0x13ec31a863b0baa 0x8440ff81fd0676 0x12ac20d820d041e 0x79c32781f509ae))) (q (q (w 0x1bb21cdc1fb0cae 0x4bc06d8661006a 0x17540dd809f012a 0x18ec35884d30c6a) (w 0x12ac039833b09f6 0x193c0f3865680e7 0x264357807301b7 0xc3c13040738376)) (q (w 0x8741f087270526 0x1cd415a84d30cca 0x1974331829b05e6 0x13ec31d85cd0d62) (w 0x36c12384ab0676 0xe6c03984cd0996 0x7f40fd81f506ea 0x106c106820f03fe)))) (q (q (q (w 0x7ec1f7807389ae 0xe432741fd83ea 0x107c2cf40398112 0x4bc0a886610d9e) (w 0x72c32b41518d5e 0xe40d5848d02a2 0x7d403983b703fa 0x834107821103f6)) (q (w 0x7a433340398836 0xe34281838e80e7 0x7ec039865682a3 0x6a4259867680e7) (w 0x7ec0fa80730776 0x4940e541fd8072 0x84333800b09d6 0x7fc0bb866683ff))) (q (q (w 0x7f40398657076e 0xe601c81fb03ea 0x8d2039c3e70575 0xbc430641fd825e) (w 0x84c30841ff8536 0x134a106c4d708ba 0xcf4106421185fe 0x83622c83c70d1e)) (q (w 0x84e32a85df0c9d 0x8d625581e30d49 0x84a15dc1e10f01 0x17f415d820d096e) (w 0x8d426b86210c8e 0x12ac31086470bfa 0xc1439c420d89ae 0x18ec35882108577)))))) (q (q (q (q (q (w 0x17cc0f5438d8956 0x19543278625050e 0x1de41cdc2230422 0x135c255838d046a) (w 0x3da1d7c661072a 0x27c39c81bd047a 0xc3c179865d099a 0xd5c07bc65909a6)) (q (w 0x15a432186b10e5e 0x12ac1ba86350c76 0x26409a43b7872a 0x45404482870166) (w 0x195432c864f061e 0xebc1db82350ef2 0xf9433084d706ea 0x2c401943af8cc2))) (q (q (w 0x26415d80af0cba 0x1d7c357813f06ae 0x22432181ad0e5e 0x8443278623022a) (w 0x78420b86f70846 0x9141c682350426 0x12ac1e383750492 0xe41d784b709ae)) (q (w 0xf0421286168163 0x27c04d822d0d5e 0x3dc32e8393099a 0x1cbc269835705e6) (w 0x18ec2b486430d62 0xc3c25b84ab0c6a 0x1aba04dc65907f6 0x2240d680b30132)))) (q (q (q (w 0x3de11a864f022a 0x199432c830f0136 0x83426b83750162 0x26e01c83af096e) (w 0x91c32e844704c1 0x45432740b1821e 0x2c4194833b0e76 0x190c2e6872f06ae)) (q (w 0xc3c25586350c76 0x199418780f70526 0x26c1f0872709a2 0xf1c1ba83af096e) (w 0x26e01c820d09ae 0x1384062857f0d01 0x4cc0988421082a 0x6b432a865700f2))) (q (q (w 0x10c409786d9083a 0x129c1ca82230ba2 0x17cc34c84b305fe 0x1b1c35786f08163) (w 0x14a062c0790102 0x16442dc8585043e 0x1d7c04b84430b1e 0x1abc27080690a2e)) (q (w 0x3140bb81ad0cae 0x19942ae842f0d2a 0xb641b2836704ee 0xdd414d80bf047e) (w 0x190c2ea84b305fe 0x198431685950d32 0x189427b864f0162 0x1a625382110c46))))) (q (q (q (q (w 0x6ec1b780490e6d 0x133404f8739037a 0x13dc034865d060a 0x143c1f586670966) (w 0x91404d803906ea 0x86a034c3c70492 0x8a432b4097832e 0x4c03d822702ee)) (q (w 0xca406182b500f2 0x19942ae82930716 0x1884221835706ca 0x190c34c85170a32) (w 0xbcc26986230c4a 0xf9432c84a70536 0xaec12c81508163 0x48c05b836f0352))) (q (q (w 0x62c00586a30416 0x6f404680810092 0x133404f831d0376 0x12627b84b3061e) (w 0x1e437c850b06b5 0x7a420e8177025e 0x189432b86990be6 0x2c426984d509c2)) (q (w 0x193c024865d05e6 0xc3c25984f707ca 0x143c32c86670cc2 0x25a058c375094e) (w 0x1aba04bc1df020e 0x12dc0f4841d0d86 0x18843138734818b 0xc4227819e81ef)))) (q (q (q (w 0x10cc134846d08ca 0xa4c1fd86950306 0x41e187855d085e 0x41c27080f70cc9) (w 0x197417980c50cae 0x19643338049048e 0x2c425383c70a1e 0xe41ba809b00d2)) (q (w 0x1a60f184c28093 0x26e3c6814d0415 0x6ea058c41d05e9 0x26e04c81bd0136) (w 0x26430a8033015d 0xad409a813b0652 0x224242828703da 0x193c1cd8655022a))) (q (q (w 0xdd426b82350ef2 0x1a6411182ff0492 0xfc410886250bfa 0xe5c0f540f7894e) (w 0x1ec19c832f035a 0x1b1c15a807900fa 0x52083c4a70536 0xc1404f831d0ed6)) (q (w 0x193c083865d021f 0x3dc33384b309ee 0x84431286990be6 0x198c330822307e2) (w 0x3de17f84a706ea 0x1e404480690c9d 0x10fc1f083d480d3 0x190c35885170422))))))))) (q (q (q (q (q (q (q (q (w 0x36c11a86350c76 0x1e340a6820b0382 0x1abc04c81bd0376 0x197403481ad0356) (w 0x129c124850f0486 0x135c1cf84cb096e 0x2c0a582f480d3 0x132c04680810d5e)) (q (w 0x26c3574107873e 0x199c0628107035a 0x198c265810f00d2 0x12dc12483750a1e) (w 0x274387406981ee 0xc3c35180b30172 0x193c0f1877a8137 0xb6207bc0790112))) (q (q (w 0x104c11e84f90eb6 0xa4c1fc846907b2 0x195c0eb85dd0cca 0x8040c0818f012a) (w 0x26c0a681b9037a 0x197414d82f301ee 0x196433184cb021e 0xdd425584d70cc2)) (q (w 0x3de01c804900d2 0x1acc0678327039d 0x70a067c4b309d6 0x35c01b85670346) (w 0x168410d816f0206 0x18bc0ef85ab0b4a 0x19942ec86df0332 0x13840bc818f0e62)))) (q (q (q (w 0x49406786570416 0x2c432a812f034a 0x52c1d386d7013a 0x2c08d84190ed6) (w 0x132c287808d0102 0x14ba01bc4f70c9e 0xf7c1eb823d07c2 0x33e388862e8163)) (q (w 0x1a7a06bc5d90332 0x40406b866507f2 0xc3c01780250172 0x35c093800a81af) (w 0x63c04a80990162 0x7bc0dc81bd0caa 0x6b40d5814d03a2 0xa6c17980370136))) (q (q (w 0x199c32e84cb0966 0x129c33086590cc6 0x198a01bc06906ea 0xdd407b8037021e) (w 0x1aba01bc0390092 0x26c0d6814d035e 0x1d9a04dc4cb096e 0x1abc20c814b01f6)) (q (w 0x23404081070016 0x1964331839f0136 0x1a41ba850f006e 0x187201bc0390092) (w 0x4d201cc5690e3a 0x150c01b40498d86 0x1a617880fe806f 0x8fc2ea83550071))))) (q (q (q (q (w 0xa6c07f85c90073 0x35e26687028137 0x1c9207bc3c30775 0x9fc00f40fb812a) (w 0x3fe2658252803f 0xba2081c4c708a5 0x13243714107898e 0x46e29d842a821f)) (q (w 0x5d209dc53d0ef1 0x131431e415183ca 0x32e25780ca82eb 0x7fa0bcc30d08ad) (w 0x129c0614181898a 0x1ce26280728187 0x1c520c1c4c908cd 0x129c108418b8996))) (q (q (w 0x6962528256833f 0x1c020e0c54d0429 0x12b438341cf8952 0x1061f1804083cb) (w 0x2c2072c0fd01c9 0xbec0f240b1897e 0x7bc02486d881fb 0x13dc32740498966)) (q (w 0x7ae0ea865683cb 0xee201bc4bb006d 0x167430741ff82c6 0x23409f81ac841b) (w 0x846012800a827f 0x6da047c08f0da1 0x107c2fb42138292 0xd7c0e042158952)))) (q (q (q (w 0x4b40aa82f4843f 0x87e26b821e82ab 0x1362113c1e70391 0x7c40e44229858a) (w 0x8d60cc8664845b 0x8a624e83a70451 0x19c2129c22b04e5 0xbe426942578336)) (q (w 0x196a12cc4a507e2 0x5cc32a4261806e 0x199c32781e10112 0x199c0eb865682e7) (w 0xe5c1dc417382e6 0x9de092815884d3 0x4ac24f8323055d 0x8140dc427f8012))) (q (q (w 0x158c21386908577 0xf8413242c58852 0xdc417242e9843a 0x65414542a98552) (w 0xbd627286b68517 0xf3217dc56d0891 0xc8e25f823f07d6 0x152006c1170019)) (q (w 0x48c0dc405587f6 0x6f40918140864f 0x39c075807503da 0x13b437d435b8992) (w 0x21625c808486cb 0x2140f681410359 0x24c25c8009000a 0xd9e3c18618810b)))))) (q (q (q (q (q (w 0xbb41bd83030ddd 0x189420f878486df 0x136c269866b0cea 0x199c176836f08f2) (w 0x7440f381ed0d1a 0x93c1a583290392 0x264059436f86a6 0x127c1d481ad0422)) (q (w 0xdc6264827309da 0x13ec27e84db0eb9 0xdbc1b882ca86eb 0xd141a881c901c6) (w 0x9ca1b7c4b90126 0xd441b7836586ca 0xdbe25c84c9068a 0x1c9a1b8c4ed04e5))) (q (q (w 0x9ca0bcc4b902f2 0x2141b8800b0d7a 0xd441b7836502f2 0x21625c84c9068a) (w 0x132404283a104e5 0xdd2042c351068a 0x199c2a584d3057a 0x19ec08187270dde)) (q (w 0x48c104870d0486 0x5e613784c9064e 0x5e400580170171 0xca404981ad0d5e) (w 0x79c0e8834b06a6 0xa8c0e480e303da 0x21413982bf054e 0x21625c8351068a)))) (q (q (q (w 0x127a03ac07501cd 0x39e16683a10eee 0xf20bcc1ed0e8d 0xd6c0a08327040e) (w 0x21400f823904e2 0x6ac0f681e70992 0x24c25c81ad004a 0x824160870c803f)) (q (w 0x12e40d6832706ce 0x50411584c90126 0x940d581ed003e 0x7e04984b9035a) (w 0xef410882a701cd 0x6b4042801f0272 0x7e26480930972 0x1d60558075015d))) (q (q (w 0x79c0a08017003a 0xb1c15281ab03da 0x7c16682a70d5e 0x12e40d684c9010a) (w 0xe4311401d8126 0x198432c865d0cc6 0x1c9c127868d09a6 0xfc13981030dde)) (q (w 0xc2c04580750486 0x48c10481bd015a 0xbb4357801d064e 0xa6415182a7054a) (w 0x7c400f82cd058e 0x2140d581ad03ce 0x7604984b90992 0xf6c1ef84510805))))) (q (q (q (q (w 0xe620f81ce803f 0x18a200fc4c7003d 0xb4c269403f898e 0x15a429f8719081e) (w 0x17cc31285f10c86 0x71c0c3815680eb 0x17840838125010b 0x24e26482ba8117)) (q (w 0x1d02056c15b0259 0x39e25586990bfa 0xf2a083c13d050d 0xd540de415b8892) (w 0x13b422a41878532 0x14ec3b7811a8393 0x128c08483b48237 0x2404c81208213))) (q (q (w 0x486040872a8013 0x16f20e7c33b0185 0x155c36a41e783b6 0x7c6183853083db) (w 0x67a115c3330d99 0xf1c200423987e6 0x9161e38244849f 0x91a137c3c707f9)) (q (w 0xe7c3314247878e 0xa8e1d28662850f 0x198a15dc3d10cc5 0xf5433142bf88a2) (w 0xb4e1eb86628583 0x53a1a2c3df0cc5 0xfe4331414f878e 0xd461fb86628697)))) (q (q (q (w 0xffa1a9c4cb0cc5 0x131c3314355878e 0xd961d3866286b7 0x198a1b3c44b0cc5) (w 0xf3c331414b8296 0xdc61e9866286df 0x198a0a6c14d0cc5 0x1cb433143758e46)) (q (w 0xe6e1e38726871b 0x198a1cfc5e10cc5 0xefc33143a18dfe 0xc7e18f8662874b) (w 0x198a1d3c7610cc5 0x1d8c33143a98da6 0xede2dd8662875f 0x198a1ddc3f50cc5))) (q (q (w 0x3fc33143bd8832 0x40e081866281ff 0x198a0c5c18b0cc5 0x1dd433143bf8ed6) (w 0x4161e381048783 0x198a058c0b10cc5 0xfc33142298452 0x22e0458662807f)) (q (w 0x2200fc01f0cc5 0x151c11c4009878e 0x17542b485008473 0xe8439481b88787) (w 0x19c10443c78296 0xd4c24f40678a56 0xa8c1b38410879f 0x33c26943d189ce))))))) (q (q (q (q (q (q (w 0x14a2067c5510332 0x13240044199857e 0xf56143849e87a7 0x9621ebc17f0891) (w 0x8e21ecc5370b7e 0x128c2a381e7057a 0x26408741e789b6 0xaf617c860c8473)) (q (w 0xf6e2a783010e69 0xe9625784390749 0x197a1b3c3670df9 0x156432f43098612) (w 0xf9e2ae865e87bf 0x197a1a4c3490cbd 0xe1c32f430b8616 0xe0e1c1865e870f))) (q (q (w 0x197a08ac1150cbd 0xd3432f43ef8ab6 0xd1e1a3865e869b 0x197a148c2910cbd) (w 0xdac32f436d86da 0xe161c2865e86d7 0x197a149c2930cbd 0xc3c32f4295852a)) (q (w 0xc16182865e861f 0x197a19fc33f0cbd 0xd0432f43898712 0x446088865e8683) (w 0x197a08bc1170cbd 0xe2c32f43918722 0xe3e1c7865e8717 0x15821b9c37906e5)))) (q (q (q (w 0xde408c43f586f2 0xc461bc83108233 0x122047c30d011d 0x1554117404982ba) (w 0x1d61f18074845f 0x26a05fc4c1017d 0xdb439c409b898a 0xf8e2a8873486f3)) (q (w 0x6fe27e812f037d 0xc3c1fbc29504c5 0x30c3638335043a 0x13a427385ae87f3) (w 0x2c04382cc87f7 0x8cc25786e1069e 0x21e274849b09ce 0x84139834f0599))) (q (q (w 0x8627484e70936 0xf740108139010d 0x139c27482330932 0x1c4a010c3fb095e) (w 0x8ce32d8087806e 0xa441c840218042 0x53e091814e8523 0xbc614d82f10571)) (q (w 0x11a20ccc35b0331 0x6ba1eec46d0a42 0xe4c1e741af86a6 0xed625283b50df2) (w 0xfee09982250771 0xbe42a0835f017d 0xc0408580e8817f 0x3a61ab836d0aa6))))) (q (q (q (q (w 0xdca0edc1db0cf9 0x6621b6c199074e 0x45405c43a786d6 0xffe1f580e887fb) (w 0x1702200c1310d01 0xad40ec832f0672 0x12141cc801100f6 0xecc2d881890e86)) (q (w 0xbfc1f88223095a 0x108420a84008023 0x766006804e8313 0xff2084c1bf0211) (w 0x116c17d41bf8112 0x944077817d064a 0x5d41e4843100a6 0x17cc2ca81810e4a))) (q (q (w 0x189431685d50ad2 0xe5411184ad0c46 0x107c27e4181847e 0xe6618084d2864b) (w 0x195c32782270cb5 0xff60e883d8844f 0x100618583490d4d 0x103e18482930721)) (q (w 0xa5608b8295071d 0x13a208c2050a29 0x39a20bc1170222 0x1cfc19140e78676) (w 0x188c269847308ea 0x8fc1f584bd0786 0x189c318432385f2 0xbdc26943c389a6)))) (q (q (q (w 0xbdc2a785d887d7 0xde618283788833 0x12941ed8573045d 0x20e04186c087b7) (w 0xffa20dc117016d 0xfb40674423897a 0x15343a4822a884b 0x1b6c334442b8956)) (q (w 0x6ec0a78352885f 0xc34130414f836e 0x10bc04e80e50166 0x24413040e581e6) (w 0x39621780e501e7 0x6b20dbc4b904c1 0x6dc072814f01e6 0x13604e804d085e))) (q (q (w 0xfdc05b823d01f5 0x276027870f022e 0x396131829304dd 0x10041a48211058d) (w 0x90c1a240f38616 0xfe01f82bf0696 0x9cc1d283110699 0x22e21486d50116)) (q (w 0xf7c13983a50621 0xab4214808b073e 0xf3c3758085054e 0x26414381bb01ea) (w 0x4fc09c800b07a6 0x12cc0d581ef035a 0x2b2042c4e50992 0xdca045c3650206)))))) (q (q (q (q (q (w 0x42c10140ad89de 0x4941b9877e81f7 0x13c40e681cb0192 0x14ac13b81ca8193) (w 0x49625783d48207 0xbc38781490015 0xf340be81468273 0xfbc1c641cb8792)) (q (w 0x27435080b8839b 0xa6c187804b0062 0x7c638781f0813b 0x1892081c4f10205) (w 0x3f61f8839901fa 0xed2101c40b0811 0x33625282c9019a 0x2d6059878b0169))) (q (q (w 0x9de14e832f0569 0x19e1ad82bf00cd 0xbec303835d0b71 0xf240be83630892) (w 0x62214ec3950c3a 0x37406f831900da 0x92c1dc813302ce 0xfc425e84a5053a)) (q (w 0xdf42108415072a 0xf6c08581df0702 0x18942f9862f0aee 0x17ac08686230ad2) (w 0xfc425284d30c5a 0x1b62a98301097a 0x72c015857b0b35 0x37e20e825681bb)))) (q (q (q (w 0x712036c32d00d9 0x37c27181a3018e 0x4bc2d185b90aca 0x199c210841502be) (w 0x4cc09880dd047e 0x188c2b4862d0b2a 0x18bc2d5821b03ea 0xecc20f816502c6)) (q (w 0x18942f983950772 0xc04252855309a6 0x56a063c4bd07e2 0x56e0fd81f7028e) (w 0x37a0afc17b028d 0x31c2cb860702b6 0x7d406e823f0cce 0x18bc2d583db0436))) (q (q (w 0x188c2b4862d0b2a 0x58c0988133025e 0x105420f83b902ca 0x134c31285f30766) (w 0x12f418084a50aa6 0xb8a063c39507e2 0x794333415b82fe 0x107c063810b02c7)) (q (w 0x134c31285f30766 0x12f418084a50aa6 0xaf2063c39507e2 0xa8402382d901de) (w 0x5f40e582db0b36 0x11e25e823f0792 0x134c31185690baa 0x3be25e83010aa6))))) (q (q (q (q (w 0x72a0b2c56f0c25 0x59e078837f0496 0xa240bdc31306fd 0x194c224410d821a) (w 0x47c30e417f8c12 0xc5c18a824b033a 0xd740b3837d06fe 0x17ac3118569072a)) (q (w 0x12942a984d30c5a 0x59e25e83f10602 0x67430e811f0395 0xdf41bf83150496) (w 0x59c17d85130a22 0x188c2b4817f0b32 0x17ac086826d072a 0xfc425284d30c5a))) (q (q (w 0x47e1808553097a 0x89a0b3c17b0701 0x18942fe841f03b6 0x129426980c70446) (w 0x154c25e83f10602 0x92c1e4416382c6 0x1d5c07883d706fe 0x4740b480350b02)) (q (w 0x16e42cb860702be 0xf6c37c841500da 0x17ac31285f30b42 0x56c06382210c5a) (w 0x42c31785ab0436 0x188c2b4816303be 0xc04252855309a6 0x1b61f884bd072a)))) (q (q (q (w 0x7e407780df0ccd 0xf22022c1f5008a 0x5b412685c1081a 0x15ac01a8057021a) (w 0x16642ce8331008a 0x4bc1d88131028e 0x18942fe85a100da 0x894110862d0bd6)) (q (w 0x16ac10d815b018e 0x58c0ef810b0c5e 0x154c26986230ad2 0x12f41ca8301094a) (w 0x144c0b2403587e2 0x47c1bf805701e2 0x5d41e5824b049a 0x86c0ad80350c3a))) (q (q (w 0x15a431685eb07b6 0x16ac06383950c46 0xc0425284d30c5e 0x154c08584bd07e2) (w 0x16e201ac16303be 0x165c03780710406 0x5840a382db01b2 0x83c01a40458262)) (q (w 0x1b63b2865c80af 0x181c224863904c2 0x2f416d406f8b72 0x105437c8131008a) (w 0x924122861d00de 0x188c32185690baa 0x42c11285f30aee 0x18bc0b1805703be)))))))) (q (q (q (q (q (q (q (w 0x31c11080350326 0xfc418084d30c4a 0x12941ed8553097a 0x15e036865a808b) (w 0x914022806d847e 0x11606382230492 0x914022806d0791 0x188c2b483950492)) (q (w 0x154c26980c70446 0x12f41f88301094a 0x114196831a808b 0x154c269862d0bd6) (w 0x12f41f88301094a 0x1be2022c1630216 0x16040e584150262 0xdf41bf832d0496))) (q (q (w 0x18b42f586250be6 0x15a42b585990442 0xc0425284d30c46 0x1b61ca83f1097a) (w 0x5d41e5844306d1 0x105437c8131028e 0x16642b785e30b02 0xe541f884bd0ad6)) (q (w 0x59c125829c80df 0x114036806f04da 0x42c01a8193032e 0x17ac063822102c6) (w 0x189431685690be6 0xc042a984d30c46 0x12f425283f107b6 0x12941f883fa806b)))) (q (q (q (w 0x1b620f81da808b 0x17cc10c862504b1 0x12f425283f10772 0xbe4023406f872a) (w 0x5d41f883950262 0x112410681ca808f 0x69426983e30a86 0x16d42ca85f30c5a)) (q (w 0xf240be804700a6 0x12f425283f102ea 0x4c411f82f9072a 0xa3416b802a808f) (w 0x94402983e30842 0x17cc2ca86230766 0xfc42ff86030ad2 0xbe401a8395094a))) (q (q (w 0x160c06e4053847e 0x4c402980470bb6 0xbe41ca84bd07e2 0x16b43c44047847e) (w 0x5142a1821702d6 0x134c1f1811d0af2 0x37401581750792 0x15a42d085950c4a)) (q (w 0x17c42fd85f90be6 0xfc4023806f0772 0xbe41ca84bd094a 0x101c224402b847e) (w 0x85c304816902de 0xf8c2cc817d0a86 0x72c0ba83c909a6 0x3c2b485a10c4a))))) (q (q (q (q (w 0x19142f885fb0be6 0x4099804500de 0x12f425283f10056 0x611f82f9072a) (w 0x5640ab818505a5 0xae0c883b6801f 0x14aa022c2090371 0x2a023c493015a)) (q (w 0xc4135405386ca 0xd4c092406f852e 0x2b609e865480e3 0x30a05ec1ef0ca9) (w 0x4441bb40c780f2 0x244207838b04b6 0xa4c18783e70692 0x3760a8865481b3))) (q (q (w 0xfc411185cb033d 0xacc15b40df85fe 0x3be19986990be6 0x3bc0e881fd056d) (w 0x189434c83330b96 0x17cc216810881df 0x43621b865481e3 0x10a088c15d03e5)) (q (w 0x5740a0404382ba 0x47e0b88654823b 0x17b2092c6d90ca9 0x1d2c32a413182ba) (w 0x4f62ef86548267 0x1952024c0490ca9 0x5e432a414182aa 0x41e0838654828b)))) (q (q (q (w 0x22a060c15d0181 0x574081408b82ba 0x3260ae80c88207 0x1982007c15d001d) (w 0x1ec15c40ad815a 0xd3436a4147853e 0xb9a0a8c4af0872 0x1742011c2c30046)) (q (w 0x2f42844155843a 0x12cc05e85070466 0x27402740bd821a 0x189434c86230baa) (w 0x4361ac832a813b 0x1b6252854b00d9 0xe620abc1e10649 0x774366415987e2))) (q (q (w 0xfb415f866482b7 0x123c160415d87ca 0x58639e864c82bf 0x16ac103802b0435) (w 0x154c08586b50bde 0xea40cc81f506ae 0xbf401b86690e26 0xdac139402b8cb2)) (q (w 0x19c0cc8367086a 0x98401586690526 0x2f40ef86590562 0xebc094800e8057) (w 0xd0c13982a307a2 0x141c28281e9069e 0x8a2007c4b3017a 0xd0c15283cf061a)))))) (q (q (q (q (q (w 0x3c213843504e6 0xd4c32c802b0cb6 0x16c021400f8966 0xa0c166846d0036) (w 0x94c21a834f051e 0x21c274865b04e6 0x193c007849b09ce 0x13dc32c84b3017a)) (q (w 0x9841d38668801f 0xa4c0e6401b8562 0xf841f3800e8057 0xfb433283f107ca) (w 0x844017826a801f 0x6b41e38099023a 0xd4c25c809101ea 0x18d418486430976))) (q (q (w 0xeac09d826109ae 0xfc432c829307c2 0x152c1f283ed0cca 0x2e2007c00f0cce) (w 0x17c03783910046 0xac0c5830f022e 0xa4c007866907de 0xfc41f286650cb2)) (q (w 0x3e1d583e107da 0x134c01f85510cc9 0x2c179809d0296 0x23425f865b00a6) (w 0x2e4090865d0122 0x1324026803103e2 0xae0c581170096 0x294021c3bf0015)))) (q (q (q (w 0x1abc0d6405b8102 0xff43334067896e 0x6dc0bb81ab01ba 0x100c334820b08c2) (w 0xd140338661003e 0x12fc0a580ff0372 0x197412180530016 0x16c07a831d0132)) (q (w 0x134025802d00be 0x90202dc65906a6 0xcc3348017036e 0x8da02dc05b0316) (w 0x47c15783c504e2 0x1d9c2c486e70116 0x7c29184b70d5e 0xd14334818f0126))) (q (q (w 0xef40a58243006e 0x14c005809f0cb6 0x48405b8091011a 0x762037c3530172) (w 0x12fc1a2801f031e 0x6e432e824300ce 0xefc0a5809f0146 0x21e1a980530016)) (q (w 0x6e424e818f0689 0x13c0d6814d026e 0x19a400681b704c2 0x22e18e824306a6) (w 0x4dc1dc82230cb5 0x123c24e81ad025e 0x27633086590726 0x8bc33383a90cc9))))) (q (q (q (q (w 0x4bc09a81d10072 0x19c33081ad0356 0xcec0f180de8073 0x12cc25c86670cb6) (w 0x27400f81b10072 0x18ac2f985fd0b16 0x154c0ac864f0c4a 0x22c0c581170226)) (q (w 0x198425f84a507e2 0xc74033865d0486 0x3b4043808d01ea 0x13432c805b00de) (w 0xd2c19e401f86a6 0x8742fe80f104d6 0x129426980ef0c4a 0x179c35a40398cc2))) (q (q (w 0x87420983570902 0x9ac33284690a66 0xe41f083ed02ba 0x199c32d833b03c6) (w 0xd4c24684b30972 0x12fc00280670cc2 0xbdc2a9806500c6 0x193c18e865d022e)) (q (w 0xbc05c818b0226 0x98a01cc08d003e 0x6b4108826b06de 0x1c00281b10072) (w 0x62c032835301ea 0x23400f802f0172 0x4d406786648073 0x9ac01383e10696)))) (q (q (q (w 0x10ac3334027800a 0x196c259829b066a 0x87401282310482 0x7d432b81d5004e) (w 0x193c01c81b90126 0x44c02c806505ee 0x4041a9818b022e 0x12fc00f802f0172)) (q (w 0x1984252831d0cba 0x96002808d00ce 0x46410080f30221 0x53409a80e30372) (w 0x13c0d681ab011e 0x19a400681b704c2 0x2e432e84bf004a 0x1c046802f063a))) (q (q (w 0x7c1a9804d000a 0xb1c1a48110800f 0x6dc13082550356 0x63c33483a1068a) (w 0x6fc20b802b0402 0x6e4029801f001e 0xd4c003800b0296 0x19c33084a50172)) (q (w 0x46c333400f81da 0x4640d584f703a2 0x134334800d036e 0x19940988424804b) (w 0x62c01f80930226 0x14c00782f7004a 0xd4c0a581b903ea 0xefc04f865d097e))))))) (q (q (q (q (q (w 0x2e408080070016 0x3b40338661094a 0xbdc26d85dc801f 0x74420b86650cae) (w 0x5043b48375038e 0x199c0d6812d034e 0x198400786dd026a 0x14c00f80670172)) (q (w 0x12fc1a9814b0372 0x2c1df809f0cba 0x187a007c00701da 0x16ac392821b032a) (w 0xd842e485d30baa 0x42c19a850d0186 0x2c42908527052a 0x199432b855103aa))) (q (q (w 0x62c01f809300a2 0xbcc14d80370cd2 0x22432d864f094e 0x12fc00780790122) (w 0x27c0dc865d03ea 0x2c1df814b012a 0x9241a980ed00a6 0xd12007c007003e)) (q (w 0x2c0c783a104be 0x5340d781b900a6 0x7c003800f0e1e 0xf0a003c04d06a6) (w 0x1b7c020400f85ee 0x3c06c8665046a 0x9840e982150cce 0x4bc09a86570a86)))) (q (q (q (w 0x2c3b482010cd2 0xc4017870f0412 0x7d432e84bd009a 0x19841ca83e5094a) (w 0x188c2ea8186803f 0x6dc13082590032 0x9ea00cc2f90a86 0x175432d81870972)) (q (w 0x8fc33086230302 0x154c1c740258cb2 0x14d4332846b0a4e 0x17c01284d307c6) (w 0x19a4022802d00c2 0xd5411f82f90032 0x35c32e84bd0cb2 0x6f405480a50372))) (q (q (w 0x1c33083e5094a 0x123c09381ac8033 0x64017801f0016 0x6f40dc80a500ce) (w 0xd2200cc0d7000e 0x17cc333862507d6 0xf941ca85d1042a 0x19840978135094a)) (q (w 0x19c0d681d1043a 0x2440a982cb0592 0x19a42a180370cb6 0x6424584970992) (w 0x1c25e80d70cba 0x5e00b800a8033 0x6cc0d6814f0426 0x5a00fc48b036a))))) (q (q (w 0x152c19140178246 0x12cc012c0950cce 0x196400381ad016a 0xae292827e804f) (w 0xbc2016c3ef071d 0xe6419a86250d32 0x93c015802d0aa6 0x132425b827d0376)) (q (w 0xdc03986690cc2 0x29432d864f094e 0x9c03c80910112 0xcc095805d00c2) (w 0x5c0a184bd0016 0x6409c839b0cb2 0x9e32e8007009a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3800484190580187365421),(1,153137781902819332),(3,1769574),(4,16509984871),(6,139648782442614),(7,2596462901704984092539427211427899),(8,107606942218116409842016285),(10,1327253),(11,91820295078025),(12,118758397067401),(13,77380476912861035522424917),(14,17114505373),(15,1112480927114739849),(16,16980599013),(17,125359158239381),(18,9297839113324034859046),(19,972895177055215748),(20,65285794743380556426846244),(26,463926293466521645),(27,1040469),(30,11678261405),(33,82473171058790),(34,140204242682000),(35,633902378211985191995148845153),(36,2072620),(38,159),(42,72846230213455200470048904),(43,13288259668),(51,15369142418),(52,12544240881519320178708),(53,152834129715221),(54,1711436584656003117),(56,1139548160047857766),(58,7241134702150216280266264464367703),(63,574473094970082794893888233608),(65,117108324352147),(66,140204712960148),(71,120960574890117),(73,17114292390),(75,11806492702014297055249),(77,609097632894900839442616492052),(80,126038301743292337110032404),(85,135254494159005),(86,11073781804),(90,972887480742346884),(95,4685995468910360191049),(96,125355399733293),(97,1531274456680013844),(98,16980418747),(99,1531305793096966229),(100,347128892442322808259525436556115956211757),(101,9335137994716479037604),(102,2787925301964533285942620826436317259634614308),(103,2393611569476003041481014116720672),(105,118761685926086),(107,1761446),(108,76776124683515421863256160),(109,12684050460),(111,316950433342806823076943700028),(114,4726366003598164084313157710700640),(115,1032480683002317199327327658004),(116,5172566635172813996071605236211741),(119,62642465759313500431897750160894763076),(122,135254426960020),(123,104466222637100),(124,139104396091610),(125,106389641527147772827475997),(126,2596440618179260612037006848499748),(127,127556637712486),(129,633902378211769004919182630957),(130,9224480026829331587175),(131,15369216044),(132,63145550704071345824474454457032867928),(134,871548476862213607912668569632),(135,17114292374),(136,1135011022429716525),(138,10805813344),(139,10805715040),(140,725166411895406689),(144,10738622600),(146,16979886124),(153,1085495068914376748),(154,11074158636),(155,604183655912936430039031128212),(156,905315344926785673),(158,16375849004),(159,16376438917),(162,8117288054694178070572),(163,102762974726248130400198675),(165,11208515686),(166,11745419366),(168,9445881522747860426848),(169,1745084),(170,1603389776152272932),(171,14020102025497818136621),(172,113643749941746546550513737),(173,114852675792886372512522269),(174,140203772420197),(175,9076901597031259750502),(176,115759148512910894814347290),(185,138553833529372),(187,16980074644),(192,62642425177159505764209241434991796297),(193,1148555908186038422),(196,32946955232150242298314756),(197,17113940070),(204,9445881521099398430822),(205,1761470),(215,11141275750),(219,2007167),(224,37783433390982036238041117),(228,9445881518899972260015),(231,12544348967910376710164),(243,37783285803512049200226349),(245,12482748445),(246,9408979022454189818076),(255,7220825053936174841332417650106413),(264,108312969625746),(266,2596462903820161541497008299548708),(271,38388006981253792680042525),(275,5637619740),(277,940873120095325166373106581563),(278,16980287645),(279,13577312600539970215981),(282,16106528813),(284,17114292371),(288,16375906437),(290,13423403111),(291,14362927207),(295,131957033336935),(300,13872528069059850985545),(302,119311374540937),(304,1736831),(308,59152998829464836807049202854514540548),(311,131957033566311),(315,102762974721744530773147677),(316,574473094970082794893887996036),(318,604184865318429938479321612420),(320,103670111835338168452448288),(323,15369789542),(325,101552757562481949010157584),(328,77380144776890474221011040),(340,9408947483511224983702),(349,124807925784678),(354,1139541012483276900),(355,990910679573102740),(359,316950433490362758519331454996),(372,7674750867049053757509),(375,16376094877),(378,1148557009375502556),(386,14564384864),(389,14564368480),(391,14564270176),(392,977398781112287329),(398,14497276052),(399,1148550411500175462),(403,135252682252451),(414,131956697178221),(415,121510733455456),(416,139103053766752),(419,121510330736736),(420,139103053717600),(421,132506789159014),(424,128108474212454),(425,2023526),(438,633902378359572657584340779105),(440,131404995551334),(444,140202162569312),(445,2596457951153826611656295782744124),(449,122610379333728),(450,122610378874976),(451,141302077005920),(452,141302076547168),(459,3726688208735562776580),(461,13422633063),(462,3800475185030400983044),(477,77380661380307277290274918),(480,9335160508315965497446),(487,1126034062429536358),(489,17113964647),(492,314474553264236059777560969261),(494,77077913394053207259865264),(497,1693417239149863000),(501,113643749941746546751840343),(506,141304157569121),(508,6896516976984538906255478585794580),(511,5172566635172813996071055480397853),(514,8449581680390569533588),(520,1148538314120716445),(523,11678261344),(524,1693415589077065815),(525,972859992616009824),(529,631416825582609881657948839965),(533,2535541388632621027711233607303227),(541,12685107244),(542,1540282755446382614),(550,9445881518900375281886),(580,127243944051482240049889330),(623,9372053977219044982934),(634,16376103069),(635,2072733),(646,2596435660676447532393141599707156),(676,1693422186348159063),(698,12581255982800872202328),(706,220455168622608),(709,3481969),(721,3383611),(725,3547457),(738,3285329),(742,3449173),(744,1603338098971279396),(746,3383639),(757,3514721),(761,3416421),(762,3449189),(766,3416445),(768,124527587244677764246863904),(773,128106528039079),(808,33853834064321745101848592),(828,140203706269883),(831,13422633061),(844,3416405),(846,3481957),(855,15369281682),(856,3449209),(868,19275996696640531701791573239889805380),(882,115457138711704186634616891),(885,9224480056518695903379),(892,1603340847884836900),(898,102763085447249917576388681),(900,881448370989392170525762363428),(901,102762421346442267177754644),(905,16980598910),(909,2596457951152867254853227287904276),(914,103367511405016791560798230),(922,13872528067961144795224),(924,122060287959238),(930,14020102025496744124445),(935,9445872508951536042110),(937,9408979023553902690514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1825826,get4 s1825826 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1825826 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7c259802501e9 0x1974013808d0482 0x196400b8143000e 0x5e02680190272) (w 0x19a41bc833507fd 0x22425380370c9e 0xb4418e873900ae 0x4e432c8017048a)) (q (w 0x1c25e804d0032 0x30421d80d0802f 0x38416484050642 0x6b40d580770cb6) (w 0x125c05980b5006e 0x20404c86690916 0x13400283d30012 0x196406c8664800b))) (q (q (w 0x8742e8800100ea 0x195c1a484e1058e 0x199c11681e90232 0x4bc09a81d1042a) (w 0x98400681ad0356 0x1342878543036e 0x197400b80b9097a 0xe541f284a5063a)) (q (w 0x1c00280670cc2 0x18942a983ea801b 0x174402285f3022e 0xb1c005821d0246) (w 0x5c05c84bd011e 0xf94252831d0cba 0x1c00280670cc2 0x4bc00686690992)))) (q (q (q (w 0x98c2f981548033 0x46426980650c4a 0x129425e855305ee 0x724139401f87ca) (w 0x6419f83470712 0x2e420b82070992 0x19a40038005002e 0x8440724019801a)) (q (w 0x81c00c832700fe 0x134097801f082e 0x91c32e80170172 0x140338661063a) (w 0x3433484c9000e 0x195c0ab843a8033 0x189426d85fd003f 0xcec17984d306f6))) (q (q (w 0x744333865b0a96 0x6b40d384b30972 0x197425e864f0032 0x19841f284a5063a) (w 0x66003800500ce 0x98c133846307e9 0x3bc0c6821d008e 0x152432d8207008a)) (q (w 0x44c333855305ee 0x13dc08a801d007a 0x5c05c804d0032 0x129418e82470cba) (w 0x14033866107ca 0x3433484c9000e 0x4942a586668033 0x604097800109a6))))) (q (q (q (q (w 0x129425e80290446 0x14033866107ca 0x196417c800d000e 0x9618e865d0032) (w 0x81c1c283890a59 0x126c10e8417058e 0x4d409b8001006a 0x9432d84b9035a)) (q (w 0x19a426480190cb2 0x19c32e8661001a 0x1400b831d0172 0x132404d400d800e) (w 0x11200cc2f30cd2 0x96264804f0292 0x14d42a981170521 0x1894011823b09a6))) (q (q (w 0xfe414b869904c6 0x6432c827904de 0x5c25e83ab07ca 0x129c044864f00f2) (w 0x2c01b8669004a 0xbcc0268005011a 0x91c00680910cb6 0xf8a00cc00705a2)) (q (w 0x15434c86650c4a 0x91c17984a707f2 0x154c20d402385a2 0x189439284d3012a) (w 0x129c2e486990baa 0xca417a402785e6 0x73c06180298cce 0x9f411f824f004e)))) (q (q (q (w 0xe8c01186590736 0x6433084b70d5e 0x193c03c8017097a 0xdc33480250112) (w 0x23400580910cb6 0x1340038005001a 0xd5c14c850c8033 0x199a011c73901a6)) (q (w 0x127c2f384b301ce 0xcd41ab82e106fa 0x155c162846c804f 0x199c1f083e50cca) (w 0x18940ad84d30e6a 0xae42e686990c76 0x8c01382e50532 0x7542a9833505fa))) (q (q (w 0x40420b806300ca 0x60c05b82a90cae 0x66c04f812b040a 0x12c00c865d01ae) (w 0xdc33484c9004a 0x196c327800b094e 0x1e40488089011a 0x12f40028017001a)) (q (w 0x1d4a002c04d000e 0x12dc33040078966 0x147c20983cf0022 0x1994142846b07ba) (w 0x86c07d83810322 0x17342fa85ab0bd6 0x1d14320863b0c7e 0x195c0ea80070cce)))))) (q (q (q (q (q (w 0xdc415d86690cf2 0x91430581f5006e 0x154c08583350cb2 0x66c16e82df0cb6) (w 0xc1426680d7060e 0x1e00282ed0606 0x17142c2828b0435 0x9d40dd859103ea)) (q (w 0x1c941c0809500d6 0xd842ea85ab0bd6 0x70431a86410c7e 0x136c3a2842b0e36) (w 0x78c19a829b0216 0x19e42ea8600801b 0x24c04a83710e4a 0x14a200bc23d021e))) (q (q (w 0x10640ae86650aae 0x1754330862309a6 0x2540538725010a 0x6632d84bf05da) (w 0x198434c80c70109 0x33c10d83ed0b52 0x14a42ab8665046a 0x6f40dd837103ea)) (q (w 0x8f400282ed0032 0x19a42a98353097e 0x66024865b006e 0x641ab828105a9) (w 0x75400686670e26 0x62c02880170cae 0xdc14d83350cd2 0xc342a9810b0cb6)))) (q (q (q (w 0x12fc1a98249061e 0x1c32e82470486 0x1e00282ed047a 0xf84057806504c9) (w 0xad42698095043a 0x175434c86b1087a 0x17942f385e900f2 0xa6c25f837d0a1a)) (q (w 0x3601883350216 0x48420c80670cc1 0x99414b80650cca 0x134c03c821d07c2) (w 0x1a6435883f9056a 0xa6c25f85e70bd2 0x134a00bc031066a 0x173435882b505d2))) (q (q (w 0x6b40ae815e8033 0x132403382110cc2 0x6b2011c3e101fe 0x12cc02480850182) (w 0x8e432b815b0cce 0x3fc13280150046 0x560c5803107c2 0x8e09787090269)) (q (w 0x96330833d0211 0x1240d680c10045 0xe5c01286670966 0xd2c1a886650cc2) (w 0x1f410e827504ca 0xfe40a382b500f2 0x134c31286990be6 0xa1400c863b002a))))) (q (q (q (q (w 0x341ac80170702 0x14176818b0062 0x19a414d84bf000e 0x3619a810b006e) (w 0x8c33384b30359 0x19c3308665004a 0x25c20a8650802b 0x14b409781f50df2)) (q (w 0x1c4c0248557035a 0x92433484c90966 0x10ec082401788b2 0x55c32b84d5040a) (w 0x199c0f1874509f6 0xe743308015002e 0x1f413a835700ce 0x4341be838100f2))) (q (q (w 0x17ac0618147056a 0x16ac34c85f30bfa 0x134c31786250c5a 0xa6c25f800505da) (w 0x3400483350216 0x5601b86690992 0x4cc08780cb0221 0x2c05381a90746)) (q (w 0x12dc09f80670d5e 0xf941f486610cca 0x34004801507c2 0x197406a80050622) (w 0xdc33484c90562 0x198418f8664801b 0x19641f8839b07e6 0x2040538042802b)))) (q (q (q (w 0x8e408880ac802f 0x19c04281ad0356 0xeac25b813f002e 0x199c0c480488033) (w 0x1ec19c833b04d2 0x4415a827700fa 0x4614d822300d2 0xae40e78029049d)) (q (w 0x1abc1d1807904fa 0x64004800b00ce 0x4433084b7027e 0x134c31286990be6) (w 0x341878659002a 0x1c06a800505da 0x197414d82b1097e 0x3601b86690992))) (q (q (w 0xe0c1a0844d04e5 0x46334874f02a2 0x6c1c180f903d9 0x198411180010332) (w 0x12cc27280490022 0x199418786670cb2 0x14d42a885530a96 0xdc33484c9001a)) (q (w 0x332000c65d000a 0x155c209836d054a 0x8bc1e0866503da 0x12e42728049006a) (w 0xfc418585530122 0x56c00f400d8992 0x7ec0074011866e 0x5dc00686570cd2))))))) (q (q (q (q (q (w 0x17f42c580110cce 0x5641f886250c56 0x19640a9865d097e 0x141858553061a) (w 0x12e404881ad025e 0x1c2006c0010cb6 0x840428669017e 0x87c0878668801f)) (q (w 0xa9c00786670222 0x198405680670132 0xc2c0d68659001a 0x12e40488153061a) (w 0xbb432e80010cb6 0x282000c0d5000a 0x19c175862500f2 0x12f4004842309a6))) (q (q (w 0x133406a82ed0032 0xc1419a8553013e 0xdc33480150cb2 0x418382d100ae) (w 0x5a006c007000a 0x1e4046870b0aea 0x12440d6400f85da 0x3a407e82eb025e)) (q (w 0xcd42a9809f099a 0x1240ff821a8023 0x173c33385ab0d3a 0x1c1421586c90ba6) (w 0x3c008847b08fa 0x75400686610446 0x19a400a810f0cae 0xcd432c81f5006e)))) (q (q (q (w 0x27c02b85530216 0xb4418283070336 0x1417680070002 0x1b940fd81608003) (w 0x20c33480bb06be 0x19c042865d0132 0x24418583030cae 0x196c33080c503d6)) (q (w 0x129c25284cf0cce 0x11bc23884770946 0x137a000c0050002 0x2fc1a981af029a) (w 0xc3418586690cb2 0x13dc33384a3003a 0x19c04c84b705de 0x79c33240078112))) (q (q (w 0xc418f8659001b 0x2ac0c5812104ba 0x98433484c907a6 0x197425f80070cb6) (w 0x13dc3338005009a 0x36c0448067020e 0x432784b709ea 0xeec23f800c800f)) (q (w 0x18402f81c30a3e 0x48405d85a30dd6 0x19a431a818b050e 0x2ac32c81f500ee) (w 0x196c130822b0012 0x1334183819b0556 0x136c0038303060a 0x19c27a809901b6))))) (q (q (q (q (w 0x1425b810702e6 0x199c2a584a30112 0x1e000864f09ee 0x195c23e81d70855) (w 0x19a4077810f02b2 0xccc33f86590446 0xc1c04f865b04c2 0x141768303060a)) (q (w 0x13dc333854b0946 0x1c33080010c9e 0x62c03681448013 0x18940c083290bfa) (w 0x2241f8825901be 0x75c33484bf0a96 0x68c0d08002801b 0x18ec00983ad0912))) (q (q (w 0xb3c115842b06f6 0x3432c830f0666 0x128c17681d709b6 0x198427b86670a96) (w 0x197414d84bf000e 0x19a426480ab0012 0x43278005006e 0x40c1c380ea8007)) (q (w 0x3dc0c580c90076 0x69c208814b0016 0x8e410284f1020a 0xc32b80db0126) (w 0xdc33484c90156 0x43278089000a 0xf6432c40038012 0xc340eb8669027a)))) (q (w 0x196c113801d0972 0x2432e84bf0006 0x13dc33380070cc2 0x280010c9e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h32 h60 h84
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u76 := (R (R (R Z3940 u12 12) u20 20) u84 84)
  have u90 := (R (R (R Z3981 u20 20) u26 26) u84 84)
  have u91 := (R (R (R Z3982 u20 20) u27 27) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s1825826 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1590 91),(R (R Z2698 u84 84) u124 124),Z3789⟩,⟨(R u90 (R u76 Z469 76) 90),(R u101 Z1940 101),(R u57 Z2923 57),Z4133⟩,⟨Z758,(R u60 Z2240 60),Z3184,Z758⟩,⟨(R u71 Z1163 71),Z2461,Z3384,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z69 65),Z1724,Z2772,Z3854⟩,⟨(R u91 Z538 91),(R u57 Z2080 57),Z2946,(R u91 Z538 91)⟩,⟨Z833,(R u101 Z2311 101),Z3246,Z833⟩,⟨(R u57 Z1253 57),(R u121 Z2519 121),Z3534,(R u57 Z1253 57)⟩⟩,⟨⟨Z293,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2811,Z3879⟩,⟨Z605,Z2145,(R u57 Z3010 57),Z605⟩,⟨(R Z913 u84 84),Z2358,(R u60 Z3270 60),(R Z913 u84 84)⟩,⟨Z1447,Z2589,Z3670,Z1447⟩⟩,⟨⟨(R u71 Z367 71),Z1865,Z2886,(R (R Z3993 u20 20) u84 84)⟩,⟨Z681,Z2207,(R u57 Z3118 57),Z681⟩,⟨Z1088,Z2389,(R (R Z3316 u96 96) u124 124),Z1088⟩,⟨(R u32 Z1515 32),Z2647,Z3756,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1598 91),(R u37 Z2712 37),Z3821⟩,⟨(R u90 (R u76 Z478 76) 90),Z2029,(R u57 Z2929 57),Z4142⟩,⟨Z773,Z2260,Z3207,Z773⟩,⟨(R u71 Z1171 71),Z2477,Z3390,(R u71 Z1171 71)⟩⟩,⟨⟨Z141,(R Z1735 u33 33),Z2784,Z3861⟩,⟨(R u76 Z577 76),(R u121 Z2102 121),(R u57 Z2951 57),(R u76 Z577 76)⟩,⟨(R u65 Z849 65),Z2329,Z3258,(R u65 Z849 65)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u92 92),(R u121 Z2532 121),Z3615,(R (R u90 (R Z1336 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),Z1818,(R Z2830 u39 39),Z3883⟩,⟨Z628,Z2166,(R u121 (R u91 Z3038 91) 121),Z628⟩,⟨(R u91 Z954 91),Z2367,(R u60 Z3276 60),(R u91 Z954 91)⟩,⟨(R Z1494 u89 89),Z2615,Z3707,(R Z1494 u89 89)⟩⟩,⟨⟨Z387,Z1869,Z2908,(R (R Z3998 u20 20) u84 84)⟩,⟨Z701,Z2221,(R u121 Z3137 121),Z701⟩,⟨Z1097,(R Z2408 u39 39),Z3322,Z1097⟩,⟨(R u90 Z1533 90),(R u60 Z2652 60),Z3760,(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u28 Z1612 28) 32),Z2748,Z3826⟩,⟨(R u90 (R u76 Z482 76) 90),Z2051,(R u121 Z2933 121),Z4154⟩,⟨(R u76 Z791 76),(R Z2270 u124 124),Z3226,(R u76 Z791 76)⟩,⟨Z1182,Z2487,Z3427,Z1182⟩⟩,⟨⟨(R u76 Z185 76),Z1753,Z2791,Z3866⟩,⟨(R u76 Z594 76),Z2117,(R u121 Z2978 121),(R u76 Z594 76)⟩,⟨Z871,Z2339,Z3262,Z871⟩,⟨(R u91 Z1384 91),Z2560,Z3645,(R u91 Z1384 91)⟩⟩,⟨⟨Z334,Z1839,Z2837,Z3961⟩,⟨(R Z649 u69 69),Z2170,(R u60 (R u28 Z3072 28) 60),(R Z649 u69 69)⟩,⟨Z1023,Z2373,(R u60 (R u32 Z3282 32) 60),Z1023⟩,⟨Z1500,Z2636,Z3713,Z1500⟩⟩,⟨⟨(R u1 Z396 1),(R u101 Z1891 101),(R u57 Z2915 57),Z4057⟩,⟨(R u7 Z725 7),Z2225,(R u121 Z3144 121),(R u7 Z725 7)⟩,⟨Z1111,Z2420,Z3331,Z1111⟩,⟨(R u90 Z1545 90),(R u60 Z2661 60),Z3775,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 (R u28 Z1624 28) 32),Z2764,Z3830⟩,⟨(R u91 (R u76 Z522 76) 91),Z2064,(R u121 Z2939 121),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z808 u96 96),(R u37 Z2291 37),Z3234,(R Z808 u96 96)⟩,⟨(R u32 Z1197 32),(R u57 Z2497 57),Z3501,(R u32 Z1197 32)⟩⟩,⟨⟨Z267,(R Z1761 u97 97),Z2796,Z3875⟩,⟨(R (R u76 Z598 76) u92 92),Z2140,(R u121 (R u90 Z2982 90) 121),(R (R u76 Z598 76) u92 92)⟩,⟨(R u90 Z899 90),Z2347,Z3266,(R u90 Z899 90)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2565,Z3658,(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u71 Z362 71),Z1851,Z2859,(R (R Z3987 u20 20) u84 84)⟩,⟨Z673,Z2194,(R u57 Z3110 57),Z673⟩,⟨(R Z1072 u69 69),Z2383,Z3293,(R Z1072 u69 69)⟩,⟨Z1508,Z2643,Z3719,Z1508⟩⟩,⟨⟨Z440,(R u101 Z1932 101),(R u57 Z2919 57),Z4064⟩,⟨(R u71 Z745 71),(R u60 Z2231 60),Z3180,(R u71 Z745 71)⟩,⟨Z1129,Z2435,Z3351,Z1129⟩,⟨(R u32 Z1556 32),Z2679,Z3782,(R u32 Z1556 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u91 Z1591 91),(R (R Z2699 u84 84) u124 124),Z3791⟩,⟨(R u76 Z470 76),Z1957,(R u57 Z2924 57),Z4134⟩,⟨(R u32 Z761 32),(R u76 Z2253 76),Z3200,(R u32 Z761 32)⟩,⟨(R u71 Z1165 71),Z2462,Z3385,(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z70 65),Z1726,Z2773,Z3858⟩,⟨(R u76 Z573 76),(R u121 Z2093 121),(R u60 (R u57 Z2947 57) 60),(R u76 Z573 76)⟩,⟨(R u65 Z840 65),(R u101 Z2313 101),Z3252,(R u65 Z840 65)⟩,⟨(R u57 Z1254 57),(R u121 Z2523 121),Z3589,(R u57 Z1254 57)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2817,Z3880⟩,⟨Z606,Z2161,(R u57 Z3011 57),Z606⟩,⟨Z917,Z2361,(R u60 (R u32 Z3271 32) 60),Z917⟩,⟨Z1470,Z2591,Z3689,Z1470⟩⟩,⟨⟨(R u71 Z368 71),Z1866,Z2902,(R (R Z3994 u20 20) u84 84)⟩,⟨Z694,Z2218,(R u57 Z3124 57),Z694⟩,⟨Z1089,Z2392,Z3318,Z1089⟩,⟨(R u32 Z1516 32),Z2648,Z3757,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1603 u96 96),(R u37 Z2714 37),Z3823⟩,⟨(R u76 Z479 76),(R Z2034 u39 39),(R u121 Z2930 121),Z4145⟩,⟨(R u32 Z774 32),(R u76 Z2262 76),Z3209,(R u32 Z774 32)⟩,⟨(R u71 Z1172 71),Z2482,Z3397,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z1749,Z2786,Z3862⟩,⟨(R u76 Z579 76),(R u121 Z2106 121),(R u57 Z2952 57),(R u76 Z579 76)⟩,⟨(R u65 Z853 65),Z2330,Z3259,(R u65 Z853 65)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u92 92),Z2541,Z3619,(R (R u90 (R Z1337 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1819,Z2833,Z3885⟩,⟨Z631,Z2167,(R u121 (R u91 Z3040 91) 121),Z631⟩,⟨(R u91 Z958 91),Z2368,(R u60 (R u32 Z3277 32) 60),(R u91 Z958 91)⟩,⟨(R Z1495 u89 89),Z2616,Z3708,(R Z1495 u89 89)⟩⟩,⟨⟨(R u1 Z389 1),Z1870,Z2910,Z4001⟩,⟨Z704,Z2222,(R u121 Z3138 121),Z704⟩,⟨Z1098,Z2411,Z3323,Z1098⟩,⟨Z1534,(R u60 Z2655 60),Z3762,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 (R u28 Z1617 28) 32),Z2753,Z3827⟩,⟨(R u90 Z485 90),Z2054,(R u121 Z2935 121),Z4156⟩,⟨(R u76 Z795 76),(R u37 Z2278 37),Z3231,(R u76 Z795 76)⟩,⟨(R u32 Z1184 32),Z2488,Z3458,(R u32 Z1184 32)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1755,Z2792,Z3868⟩,⟨(R (R u76 Z595 76) u92 92),Z2126,(R u121 (R u90 Z2979 90) 121),(R (R u76 Z595 76) u92 92)⟩,⟨Z883,Z2341,Z3263,Z883⟩,⟨(R u91 Z1385 91),Z2562,Z3651,(R u91 Z1385 91)⟩⟩,⟨⟨(R u7 Z341 7),Z1842,Z2843,Z3964⟩,⟨(R Z651 u69 69),Z2175,(R u60 Z3073 60),(R Z651 u69 69)⟩,⟨Z1051,Z2374,(R u60 (R u32 Z3283 32) 60),Z1051⟩,⟨(R u32 Z1502 32),Z2639,Z3715,(R u32 Z1502 32)⟩⟩,⟨⟨(R u1 Z404 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2916 57),Z4058⟩,⟨(R u71 Z739 71),(R u60 Z2226 60),(R u121 Z3149 121),(R u71 Z739 71)⟩,⟨Z1123,(R Z2430 u103 103),Z3333,Z1123⟩,⟨(R Z1550 u96 96),(R u60 Z2664 60),Z3776,(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u32 Z1630 32),Z2766,Z3833⟩,⟨(R u76 Z523 76),(R u57 Z2067 57),(R u121 Z2940 121),(R u76 Z523 76)⟩,⟨Z811,Z2299,Z3235,Z811⟩,⟨Z1212,(R u57 Z2499 57),Z3505,Z1212⟩⟩,⟨⟨Z284,(R Z1763 u97 97),Z2798,Z3876⟩,⟨Z599,Z2141,(R u60 (R u57 Z3000 57) 60),Z599⟩,⟨(R u90 Z907 90),Z2348,Z3267,(R u90 Z907 90)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2567,Z3661,(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u71 Z363 71),Z1852,Z2862,(R (R Z3990 u20 20) u84 84)⟩,⟨Z675,Z2195,(R u57 Z3112 57),Z675⟩,⟨(R Z1073 u69 69),Z2385,Z3298,(R Z1073 u69 69)⟩,⟨Z1509,Z2644,Z3721,Z1509⟩⟩,⟨⟨Z447,(R u101 Z1936 101),(R u57 Z2920 57),Z4106⟩,⟨(R u71 Z746 71),Z2234,Z3181,(R u71 Z746 71)⟩,⟨(R u7 Z1146 7),Z2456,Z3357,(R u7 Z1146 7)⟩,⟨(R u32 Z1557 32),Z2685,Z3783,(R u32 Z1557 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1592 91),(R u37 Z2703 37),Z3818⟩,⟨(R u90 Z472 90),Z2011,(R u57 Z2926 57),Z4140⟩,⟨(R u32 Z768 32),(R u76 Z2256 76),Z3205,(R u32 Z768 32)⟩,⟨(R u71 Z1167 71),Z2465,Z3386,(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1728,Z2780,Z3859⟩,⟨(R u76 Z574 76),(R u121 Z2096 121),(R u60 (R u57 Z2948 57) 60),(R u76 Z574 76)⟩,⟨(R u65 Z843 65),(R u101 Z2317 101),Z3253,(R u65 Z843 65)⟩,⟨(R u90 Z1331 90),(R u121 Z2525 121),Z3596,(R u90 Z1331 90)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2824,Z3881⟩,⟨Z609,Z2164,(R u57 Z3013 57),Z609⟩,⟨Z930,Z2362,(R u32 Z3274 32),Z930⟩,⟨Z1472,Z2592,Z3692,Z1472⟩⟩,⟨⟨(R u71 Z369 71),Z1867,Z2906,(R (R Z3995 u20 20) u84 84)⟩,⟨Z699,Z2219,(R u121 Z3132 121),Z699⟩,⟨Z1094,Z2394,Z3319,Z1094⟩,⟨(R u90 Z1531 90),(R u60 Z2649 60),Z3758,(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨Z35,(R u32 (R u28 Z1607 28) 32),(R u37 Z2716 37),Z3824⟩,⟨(R u90 (R u76 Z480 76) 90),(R Z2035 u39 39),(R u121 Z2931 121),Z4151⟩,⟨(R u32 Z778 32),(R u76 Z2264 76),Z3210,(R u32 Z778 32)⟩,⟨(R u71 Z1174 71),Z2483,Z3417,(R u71 Z1174 71)⟩⟩,⟨⟨(R u76 Z178 76),Z1750,Z2788,Z3863⟩,⟨(R u76 Z581 76),(R u121 Z2109 121),(R u57 Z2954 57),(R u76 Z581 76)⟩,⟨(R Z859 u89 89),Z2333,Z3260,(R Z859 u89 89)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u92 92),Z2544,Z3620,(R (R u90 (R Z1338 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1822,Z2834,Z3886⟩,⟨Z635,Z2168,(R u121 (R u91 Z3041 91) 121),Z635⟩,⟨(R u91 Z961 91),Z2369,(R u32 Z3280 32),(R u91 Z961 91)⟩,⟨(R Z1496 u89 89),Z2618,Z3710,(R Z1496 u89 89)⟩⟩,⟨⟨(R u1 Z392 1),(R u37 Z1885 37),Z2911,Z4009⟩,⟨(R u7 Z722 7),Z2223,(R u121 Z3142 121),(R u7 Z722 7)⟩,⟨Z1100,Z2414,Z3327,Z1100⟩,⟨(R u90 Z1543 90),(R u60 Z2658 60),Z3763,(R u90 Z1543 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 (R u28 Z1618 28) 32),Z2760,Z3828⟩,⟨Z493,Z2055,(R u121 Z2936 121),Z4158⟩,⟨(R u76 Z797 76),(R u37 Z2281 37),Z3232,(R u76 Z797 76)⟩,⟨(R u32 Z1191 32),(R u57 Z2490 57),Z3477,(R u32 Z1191 32)⟩⟩,⟨⟨Z261,Z1758,Z2793,Z3873⟩,⟨(R (R u76 Z596 76) u92 92),Z2138,(R u121 Z2980 121),(R (R u76 Z596 76) u92 92)⟩,⟨(R u90 Z895 90),Z2342,Z3264,(R u90 Z895 90)⟩,⟨(R u91 Z1387 91),Z2563,Z3653,(R u91 Z1387 91)⟩⟩,⟨⟨(R u7 Z343 7),Z1847,Z2847,(R (R Z3980 u20 20) u84 84)⟩,⟨Z652,Z2191,Z3105,Z652⟩,⟨Z1054,Z2376,(R u32 Z3284 32),Z1054⟩,⟨(R u32 Z1503 32),Z2641,Z3716,(R u32 Z1503 32)⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z1906 37),(R u57 Z2917 57),Z4059⟩,⟨(R u71 Z740 71),Z2228,(R u121 Z3150 121),(R u71 Z740 71)⟩,⟨Z1124,(R Z2432 u103 103),Z3337,Z1124⟩,⟨Z1553,Z2674,Z3778,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1712,Z2768,Z3835⟩,⟨(R u91 (R u76 Z525 76) 91),(R u57 Z2070 57),(R u121 Z2942 121),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u1 Z823 1),(R u101 Z2304 101),Z3236,(R u1 Z823 1)⟩,⟨Z1224,(R u57 Z2503 57),Z3506,Z1224⟩⟩,⟨⟨Z287,Z1765,Z2799,Z3877⟩,⟨Z600,Z2143,(R u60 (R u57 Z3001 57) 60),Z600⟩,⟨(R u90 Z908 90),Z2349,(R u32 Z3268 32),(R u90 Z908 90)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2577,Z3663,(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),Z1853,Z2881,(R (R Z3991 u20 20) u84 84)⟩,⟨Z676,Z2198,(R u57 Z3116 57),Z676⟩,⟨Z1076,Z2386,Z3304,Z1076⟩,⟨Z1510,Z2645,Z3722,Z1510⟩⟩,⟨⟨Z458,(R u101 Z1937 101),(R u57 Z2921 57),Z4107⟩,⟨(R u71 Z748 71),(R u60 Z2235 60),Z3182,(R u71 Z748 71)⟩,⟨(R u7 Z1148 7),Z2458,Z3359,(R u7 Z1148 7)⟩,⟨(R u32 Z1562 32),(R (R Z2695 u84 84) u124 124),Z3784,(R u32 Z1562 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 Z1597 91),(R u37 Z2710 37),Z3820⟩,⟨(R u90 Z476 90),Z2028,(R u57 Z2928 57),Z4141⟩,⟨(R u32 Z772 32),(R u76 Z2258 76),Z3206,(R u32 Z772 32)⟩,⟨(R u71 Z1169 71),Z2473,Z3388,(R u71 Z1169 71)⟩⟩,⟨⟨Z87,Z1729,Z2781,Z3860⟩,⟨(R u76 Z576 76),(R u121 Z2100 121),(R u60 (R u57 Z2949 57) 60),(R u76 Z576 76)⟩,⟨(R u65 Z847 65),(R u101 Z2320 101),Z3257,(R u65 Z847 65)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u121 Z2529 121),Z3613,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2829 u39 39),Z3882⟩,⟨Z618,Z2165,(R u121 Z3036 121),Z618⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2366,(R u60 Z3275 60),(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨Z1475,Z2594,Z3696,Z1475⟩⟩,⟨⟨(R u71 Z370 71),Z1868,Z2907,(R (R Z3997 u20 20) u84 84)⟩,⟨Z700,Z2220,(R u121 Z3136 121),Z700⟩,⟨Z1095,Z2401,Z3321,Z1095⟩,⟨(R u90 Z1532 90),Z2650,Z3759,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 (R u28 Z1611 28) 32),(R u101 Z2742 101),Z3825⟩,⟨(R u76 Z481 76),Z2049,(R u121 Z2932 121),Z4153⟩,⟨(R u76 Z785 76),(R u76 Z2267 76),Z3211,(R u76 Z785 76)⟩,⟨(R u71 Z1175 71),Z2486,Z3424,(R u71 Z1175 71)⟩⟩,⟨⟨(R u76 Z182 76),Z1752,Z2790,Z3864⟩,⟨(R (R u76 Z593 76) u92 92),(R Z2112 u97 97),(R u121 Z2977 121),(R (R u76 Z593 76) u92 92)⟩,⟨Z864,Z2336,Z3261,Z864⟩,⟨(R u90 (R Z1339 u89 89) 90),Z2557,Z3632,(R u90 (R Z1339 u89 89) 90)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1824,Z2836,(R (R Z3960 u20 20) u84 84)⟩,⟨(R Z647 u69 69),Z2169,(R u60 (R u28 Z3065 28) 60),(R Z647 u69 69)⟩,⟨(R (R Z966 u67 67) u84 84),Z2372,(R u60 Z3281 60),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1498 u89 89),Z2630,Z3712,(R Z1498 u89 89)⟩⟩,⟨⟨(R u1 Z395 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2914 57),Z4056⟩,⟨(R u7 Z723 7),Z2224,(R u121 Z3143 121),(R u7 Z723 7)⟩,⟨Z1102,Z2415,Z3328,Z1102⟩,⟨(R u90 Z1544 90),Z2659,Z3764,(R u90 Z1544 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 (R u28 Z1619 28) 32),Z2762,Z3829⟩,⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z2056,(R u121 Z2937 121),Z4160⟩,⟨(R u76 Z802 76),(R u37 Z2284 37),Z3233,(R u76 Z802 76)⟩,⟨(R u32 Z1196 32),(R u57 Z2493 57),Z3500,(R u32 Z1196 32)⟩⟩,⟨⟨Z264,(R Z1760 u97 97),Z2794,Z3874⟩,⟨(R (R u76 Z597 76) u92 92),Z2139,(R u121 (R u90 Z2981 90) 121),(R (R u76 Z597 76) u92 92)⟩,⟨Z897,Z2345,(R u60 Z3265 60),Z897⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2564,Z3656,(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨Z360,Z1848,(R Z2858 u103 103),(R (R Z3983 u20 20) u84 84)⟩,⟨Z654,Z2193,(R u57 Z3106 57),Z654⟩,⟨(R Z1070 u69 69),Z2382,Z3292,(R Z1070 u69 69)⟩,⟨(R u32 Z1504 32),Z2642,Z3718,(R u32 Z1504 32)⟩⟩,⟨⟨(R Z436 u89 89),(R u37 Z1913 37),(R u57 Z2918 57),Z4063⟩,⟨(R u71 Z742 71),(R u60 Z2229 60),Z3179,(R u71 Z742 71)⟩,⟨Z1127,(R Z2434 u103 103),Z3339,Z1127⟩,⟨(R u32 Z1555 32),Z2676,Z3780,(R u32 Z1555 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1723,Z2771,Z3837⟩,⟨(R u91 (R u76 Z529 76) 91),(R u57 Z2074 57),(R u121 (R Z2945 u89 89) 121),(R u91 (R u76 Z529 76) 91)⟩,⟨(R u1 Z825 1),(R u101 Z2307 101),Z3241,(R u1 Z825 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R u121 Z2516 121),Z3531,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨Z288,Z1773,Z2806,Z3878⟩,⟨Z602,Z2144,(R u60 (R u57 Z3002 57) 60),Z602⟩,⟨(R u90 Z910 90),Z2356,(R u60 Z3269 60),(R u90 Z910 90)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2588,Z3665,(R u91 (R Z1393 u89 89) 91)⟩⟩,⟨⟨(R u71 Z366 71),Z1854,Z2885,(R (R Z3992 u20 20) u84 84)⟩,⟨Z678,Z2201,(R u57 Z3117 57),Z678⟩,⟨Z1083,Z2388,(R (R Z3313 u96 96) u124 124),Z1083⟩,⟨(R u32 Z1514 32),Z2646,Z3733,(R u32 Z1514 32)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R u101 Z1938 101),(R u57 Z2922 57),Z4132⟩,⟨(R u71 Z751 71),(R u60 Z2237 60),Z3183,(R u71 Z751 71)⟩,⟨(R u7 Z1149 7),Z2460,Z3382,(R u7 Z1149 7)⟩,⟨(R u32 Z1563 32),(R (R Z2697 u84 84) u124 124),Z3786,(R u32 Z1563 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
