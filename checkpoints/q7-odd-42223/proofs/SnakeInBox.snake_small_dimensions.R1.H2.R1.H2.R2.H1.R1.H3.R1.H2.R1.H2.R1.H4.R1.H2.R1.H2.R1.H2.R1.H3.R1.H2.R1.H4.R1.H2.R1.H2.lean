import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2442389 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131954818023496) (lf 155653) (lf 155653)) (lf 8412634141899923931268) (lf 108203214782563847118798918) (lf 3457321)) (node (lf 5435957261) (lf 1958095) (lf 8389533805) (lf 3490135)) (node (lf 6375858207) (lf 66526426882133) (lf 679987) (lf 3506557)) (node (lf 4228243495) (lf 53332690034775) (lf 140204511772910) (lf 14227767336))) (node (node (node (lf 2483101701) (lf 17046683727) (lf 2483101701) (lf 2483101701)) (lf 99135754527527676485877828) (lf 57731273498697) (lf 3359035)) (node (lf 46730922074131) (lf 132506252353737) (lf 69826572574823) (lf 3228003)) (node (lf 55528088969251) (lf 66526963769369) (lf 8523817079) (lf 1105978)) (node (lf 30239992635415) (lf 140202699579551) (lf 3187075) (lf 14362001462))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 1794253) (lf 66527500509225) (lf 3260743)) (node (lf 86871553228934) (lf 1744981) (lf 9372026984762365821102) (lf 3211625)) (node (lf 95668720124038) (lf 14967087323) (lf 13872528070710259515480) (lf 15436144742)) (node (lf 69823216672815) (lf 123709958062288) (lf 3178761) (lf 15435874362))) (node (node (node (lf 139277) (lf 16107110512) (lf 139277) (lf 139277)) (lf 100344827939109294114897932) (lf 109412288176133265261609002) (lf 3244369)) (node (lf 2214813717) (lf 52232775721031) (lf 132507124957392) (lf 3539315)) (node (lf 10994736881380318601250) (lf 68725987057749) (lf 70926889492573) (lf 14227767320)) (node (lf 46734143692805) (lf 59930162520133) (lf 3408153) (lf 15435874371)))) (node (node (node (node (lf 1106053) (lf 14227767375) (lf 1106053) (lf 1106053)) (lf 98530627489893313900199942) (lf 108203214782563297027211302) (lf 3244331)) (node (lf 3288604689) (lf 62128917192781) (lf 7315693645) (lf 3211615)) (node (lf 2214797329) (lf 53332287348761) (lf 2023635) (lf 3408255)) (node (lf 3288719401) (lf 69825498701855) (lf 70927023841401) (lf 15435874344))) (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (lf 99135754527527676485861384) (lf 66527500755017) (lf 3211583)) (node (lf 46730922074117) (lf 1728595) (lf 69826438324271) (lf 3391845)) (node (lf 55528088969221) (lf 123709622509769) (lf 8523800679) (lf 13422878792)) (node (lf 11437512784544503578646) (lf 53332555735073) (lf 3252619) (lf 16107044918))) (node (node (node (lf 22541666164741) (lf 15033368672) (lf 22541666164741) (lf 22541666164741)) (lf 1925315) (lf 132506789404873) (lf 3457353)) (node (lf 10330573015638421454868) (lf 102762974726248130400632852) (lf 62129856716849) (lf 3244399)) (node (lf 57727649128487) (lf 16846151899) (lf 2056315) (lf 1106040)) (node (lf 581699) (lf 7181475939) (lf 3244303) (lf 17046683706))) (node (node (node (lf 385041) (lf 17046683768) (lf 385041) (lf 385041)) (lf 14832738501) (lf 15906726059) (lf 3227987)) (node (lf 6241394709) (lf 103367511432038939215151126) (lf 958563) (lf 3424633)) (node (lf 7315267621) (lf 8389402717) (lf 14020102025499227553884) (lf 15435874328)) (node (lf 97926681115943860034904130) (lf 107598678076773038304280644) (lf 3195163) (lf 983107)))) (node (node (node (node (lf 1204359) (lf 15301640271) (lf 1204359) (lf 1204359)) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 3457325)) (node (lf 114358941221000) (lf 62127843385361) (lf 131957302051044) (lf 3342687)) (node (lf 1335331) (lf 53332287332425) (lf 137455464104146) (lf 3211649)) (node (lf 7583703057) (lf 105785658228184424664121374) (lf 70927023808609) (lf 17046683688))) (node (node (node (lf 13221601413) (lf 14228095060) (lf 13221601413) (lf 13221601413)) (lf 8560226109437932765320) (lf 62129454227529) (lf 3178821)) (node (lf 30238247673875) (lf 6107619411) (lf 110621361574202983892762670) (lf 3539301)) (node (lf 56627600613411) (lf 1794139) (lf 7986798647) (lf 14228185172)) (node (lf 11585104751532957909018) (lf 106390194929471083827036192) (lf 3350935) (lf 548922))) (node (node (node (lf 40134926016521) (lf 131956697071716) (lf 40134926016521) (lf 40134926016521)) (lf 5436448837) (lf 1925227) (lf 3244363)) (node (lf 3959676955) (lf 121510599237843) (lf 111225898279995991730552880) (lf 3375473)) (node (lf 10920940888539839889416) (lf 1810525) (lf 8389615675) (lf 17046757502)) (node (lf 1630403) (lf 106993846205060452603936802) (lf 3490065) (lf 14227767363))) (node (node (lf 647215) (lf 15906480269) (lf 7584194667) (lf 3424597)) (node (lf 1279072873855746060) (lf 9076798002144061571270) (lf 974947) (lf 3539321)) (node (lf 1351139265060618276) (lf 8389369933) (lf 70927023595583) (lf 17046683672)) (node (lf 117111747322053) (lf 107598678076773038304034852) (lf 3359011) (lf 17046683715)))) (node (node (node (node (lf 1597603) (lf 983119) (lf 1597603) (lf 1597603)) (lf 44535120453701) (lf 9076870067985174806694) (lf 3424567)) (node (lf 1812127763) (lf 101553901350691461298487312) (lf 1957999) (lf 3490145)) (node (lf 6644129827) (lf 48933972287513) (lf 8389566565) (lf 1105960)) (node (lf 3691405331) (lf 123710025195679) (lf 70926889525345) (lf 13422362678))) (node (node (node (lf 188423) (lf 126458199326806) (lf 188423) (lf 188423)) (lf 745551) (lf 57731139051561) (lf 3342661)) (node (lf 47832446984211) (lf 14430150867) (lf 132507192058031) (lf 3457383)) (node (lf 30239724199971) (lf 6376087635) (lf 16577781975) (lf 15033491552)) (node (lf 34638576148511) (lf 123709890961617) (lf 3449251) (lf 14227767354))) (node (node (node (lf 79174032212100) (lf 131956831289446) (lf 79174032212100) (lf 79174032212100)) (lf 6241755205) (lf 7449960547) (lf 3391821)) (node (lf 50031738707987) (lf 118761551708356) (lf 132507057856721) (lf 3482023)) (node (lf 3959808043) (lf 68725718605909) (lf 8255266875) (lf 548888)) (node (lf 46734412161093) (lf 15772475619) (lf 3227927) (lf 15033172035))) (node (node (lf 1433735) (lf 909391) (lf 68727060930661) (lf 3359063)) (node (lf 2080595991) (lf 9076798002144061472918) (lf 1007699) (lf 3391869)) (node (lf 3288719399) (lf 123160135155916) (lf 115457138711704186634616894) (lf 1597480)) (node (lf 125907571875973) (lf 129757741859012) (lf 3309863) (lf 117661166649416))))) (node (node (node (node (node (lf 286725) (lf 13422755912) (lf 286725) (lf 286725)) (lf 8412670172895966150788) (lf 108203214782563847118798886) (lf 3506473)) (node (lf 2214731785) (lf 1712209) (lf 7584194637) (lf 3539287)) (node (lf 14966579351) (lf 48934106603545) (lf 111830139851395718072385586) (lf 3539325)) (node (lf 7449468967) (lf 69825498701915) (lf 140204511772894) (lf 14362001448))) (node (node (node (lf 4630585349) (lf 17047347326) (lf 4630585349) (lf 4630585349)) (lf 99135754491495030974873608) (lf 57731273498665) (lf 3391803)) (node (lf 5704425491) (lf 123709085524113) (lf 62129856897071) (lf 3309923)) (node (lf 6778298403) (lf 66526426767385) (lf 8121147495) (lf 1105987)) (node (lf 34638307581975) (lf 9371954918371161129118) (lf 3195139) (lf 15033172022))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 1925325) (lf 108807751488355205487820872) (lf 3342663)) (node (lf 117658348609670) (lf 46734814781461) (lf 9372022478413690945710) (lf 3228009)) (node (lf 22542605918217) (lf 14832853203) (lf 13872496543863466164312) (lf 16107044871)) (node (lf 69823216672799) (lf 123709823844560) (lf 3227913) (lf 16107044922))) (node (node (node (lf 106501) (lf 16107143280) (lf 106501) (lf 106501)) (lf 14027432133) (lf 16040960235) (lf 3260753)) (node (lf 1812111373) (lf 48934106488855) (lf 132506990739664) (lf 3252619)) (node (lf 15704899755) (lf 6510321749) (lf 114852675792889672658419804) (lf 14362001432)) (node (lf 55530236715013) (lf 55531981545509) (lf 3424537) (lf 15436636262)))) (node (node (node (node (lf 1204357) (lf 14228774996) (lf 1204357) (lf 1204357)) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3309867)) (node (lf 5436088337) (lf 53331750395921) (lf 8389501005) (lf 3244383)) (node (lf 6509830169) (lf 66526426882121) (lf 2056419) (lf 3441023)) (node (lf 62125695688745) (lf 69825364451415) (lf 70927023841393) (lf 16107044904))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 114912455614661) (lf 66527500754985) (lf 3277119)) (node (lf 5704425477) (lf 5839167571) (lf 69826438291503) (lf 3424613)) (node (lf 1368103) (lf 123709622493385) (lf 8523800663) (lf 1105999)) (node (lf 11437512780695877238806) (lf 106390194929471084095537232) (lf 3260675) (lf 983094))) (node (node (node (lf 40134925950981) (lf 15033401440) (lf 40134925950981) (lf 40134925950981)) (lf 1925339) (lf 132506789388489) (lf 3490121)) (node (lf 10330573011789929414664) (lf 102762974708232082422267924) (lf 62129722499121) (lf 3285391)) (node (lf 57727112241161) (lf 14698569883) (lf 8523849851) (lf 1015815)) (node (lf 680003) (lf 6778806307) (lf 3260687) (lf 13422362691))) (node (node (node (lf 647185) (lf 17046683772) (lf 647185) (lf 647185)) (lf 15906480325) (lf 1941613) (lf 3277139)) (node (lf 1279072873855795220) (lf 103367511405016791359471638) (lf 958547) (lf 3449251)) (node (lf 7315267597) (lf 68725718556749) (lf 14020088513050675347548) (lf 16107044888)) (node (lf 97926090784102505085681668) (lf 107598678076773038304280612) (lf 3375389) (lf 1597560)))) (node (node (node (node (lf 1335431) (lf 15435874383) (lf 1335431) (lf 1335431)) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 3522861)) (node (lf 1204243) (lf 62128917192721) (lf 131957302051020) (lf 3375457)) (node (lf 2617548835) (lf 66526963769429) (lf 8389599349) (lf 196615)) (node (lf 62125695639569) (lf 105785658223678075989245982) (lf 70927023743073) (lf 475190))) (node (node (node (lf 107761535877253) (lf 139652204838996) (lf 107761535877253) (lf 107761535877253)) (lf 8560262142083443769480) (lf 62129454227497) (lf 3195205)) (node (lf 47830433718291) (lf 5839151123) (lf 132507192090855) (lf 3359079)) (node (lf 30239724216359) (lf 6376104027) (lf 7986667575) (lf 14362001415)) (node (lf 11585104749883086422042) (lf 106390194929469984315408416) (lf 3375365) (lf 1597498))) (node (node (node (lf 40134926082057) (lf 15301804132) (lf 40134926082057) (lf 40134926082057)) (lf 6241787981) (lf 7449976939) (lf 3260747)) (node (lf 3959644179) (lf 119311307530437) (lf 111225898279994892218925104) (lf 3408241)) (node (lf 10920940892388331929608) (lf 53332555817045) (lf 8523833451) (lf 327704)) (node (lf 1728707) (lf 15504023779) (lf 3358995) (lf 14228676692))) (node (node (lf 9961593105864873607174) (lf 663631) (lf 68726792478821) (lf 3473749)) (node (lf 2214846487) (lf 8191327264458147414166) (lf 974931) (lf 3187075)) (node (lf 1351139264657915916) (lf 123709890978005) (lf 69826438225983) (lf 442408)) (node (lf 125907840344261) (lf 1062977070778040516) (lf 3457315) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 1695864) (lf 873787397950718084) (lf 873787397950718084)) (lf 40136939708425) (lf 1908841) (lf 3473719)) (node (lf 82814444134824463330082835) (lf 123709085556937) (lf 62129856929895) (lf 3514795)) (node (lf 87650737709102135901454371) (lf 66526426865689) (lf 8389566549) (lf 442375)) (node (lf 3959840803) (lf 140202833862871) (lf 70926621089889) (lf 647222))) (node (node (node (lf 319495) (lf 131955757547606) (lf 319495) (lf 319495)) (lf 876623) (lf 66528037642313) (lf 3162439)) (node (lf 47832447049751) (lf 14698586323) (lf 140203907735727) (lf 3506535)) (node (lf 56628540137507) (lf 6376087579) (lf 139654554501334) (lf 15301640199)) (node (lf 69823216705591) (lf 1013431976714764496) (lf 3482023) (lf 14362001466))) (node (node (node (lf 109960357789828) (lf 15436021862) (lf 109960357789828) (lf 109960357789828)) (lf 7315497029) (lf 8255299691) (lf 3457357)) (node (lf 10404369013426501148690) (lf 120960574963908) (lf 1085498367919587536) (lf 3359091)) (node (lf 3959775267) (lf 6241869909) (lf 8255135803) (lf 1597464)) (node (lf 55530505183301) (lf 15504007331) (lf 3277079) (lf 15033983072))) (node (node (lf 1433759) (lf 1712335) (lf 62129722662989) (lf 3408215)) (node (lf 6375596059) (lf 9076798001593970114710) (lf 1007667) (lf 3416479)) (node (lf 4228259887) (lf 121510666338508) (lf 115457138711704186097745982) (lf 13422362664)) (node (lf 125908377247941) (lf 129757943210180) (lf 3326247) (lf 123158724870216))))) (node (node (node (node (node (lf 286739) (lf 13422788680) (lf 286739) (lf 286739)) (lf 1630279) (lf 108203214755541699262988326) (lf 3522857)) (node (lf 3288473609) (lf 53331750395977) (lf 68726792429645) (lf 3359067)) (node (lf 2214846489) (lf 53332287348809) (lf 2056439) (lf 3359103)) (node (lf 7449600047) (lf 69825498701911) (lf 140204511707358) (lf 15033172008))) (node (node (node (lf 4630618117) (lf 117661971955796) (lf 4630618117) (lf 4630618117)) (lf 99135754527523827993837576) (lf 66528037642343) (lf 3440955)) (node (lf 1677893637) (lf 132505178546321) (lf 69826572574767) (lf 3342691)) (node (lf 2751766533) (lf 123709622509781) (lf 8121147479) (lf 1597575)) (node (lf 11437260579116744491030) (lf 9371950412022486253726) (lf 3219847) (lf 15301640246))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 1794255) (lf 132506789404901) (lf 3375433)) (node (lf 48929945346057) (lf 102762974726248130400632900) (lf 1974385) (lf 3359083)) (node (lf 57727112241189) (lf 16846135515) (lf 13872528070710259417176) (lf 16107233392)) (node (lf 11732696719070832476190) (lf 1859683) (lf 3162383) (lf 983098))) (node (node (node (lf 630797) (lf 139654083887216) (lf 630797) (lf 630797)) (lf 14832771277) (lf 15906726115) (lf 3293521)) (node (lf 6241345557) (lf 52232641372183) (lf 974965) (lf 3375481)) (node (lf 3288686629) (lf 68725987057741) (lf 14020102025499227619436) (lf 15033171992)) (node (lf 55531042086981) (lf 59930430971973) (lf 3490073) (lf 16107044931)))) (node (node (node (node (lf 1335429) (lf 14362001487) (lf 1335429) (lf 1335429)) (lf 98531217821735768159698950) (lf 135805324288167) (lf 3326251)) (node (lf 5436219409) (lf 62128917192777) (lf 132507057873125) (lf 3277151)) (node (lf 6509830161) (lf 48934106505241) (lf 2056403) (lf 3506559)) (node (lf 3288670225) (lf 69825364418591) (lf 70927023841377) (lf 983080))) (node (node (node (lf 78582687194285503361908741) (lf 131955623329876) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8560262142083443769540) (lf 57731273269289) (lf 3350935)) (node (lf 1237015) (lf 6107603027) (lf 110620845065368920025317422) (lf 3457381)) (node (lf 25841275035683) (lf 119311374647496) (lf 8523800631) (lf 1695879)) (node (lf 11437512784544503480342) (lf 106389051217826615441096736) (lf 3285391) (lf 1015862))) (node (node (node (lf 22541666230281) (lf 139653010145376) (lf 22541666230281) (lf 22541666230281)) (lf 1053962173398220994) (lf 128108541542600) (lf 3162443)) (node (lf 10330573015638421454856) (lf 102762974726246480931749908) (lf 111225898279995991999184976) (lf 3309935)) (node (lf 10920940892388331929636) (lf 16846119067) (lf 8389615723) (lf 1106044)) (node (lf 811075) (lf 7181492323) (lf 3293455) (lf 13423370312))) (node (node (lf 385055) (lf 13758931085) (lf 62129722712165) (lf 3375445)) (node (lf 1279072873855795212) (lf 103367511432038939215052822) (lf 958515) (lf 3473785)) (node (lf 7315169293) (lf 6241820749) (lf 14020102025498824900700) (lf 983064)) (node (lf 97926681079912863791333380) (lf 107598382910851810972958756) (lf 3391773) (lf 1015875)))) (node (node (node (node (lf 1335443) (lf 16107044943) (lf 1335443) (lf 1335443)) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3359031)) (node (lf 1543675923) (lf 101553310987325458780586000) (lf 130307833233612) (lf 3408225)) (node (lf 6644080675) (lf 53332287332377) (lf 8121131109) (lf 1105944)) (node (lf 3959873587) (lf 123710025195735) (lf 70926889590897) (lf 548918))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 8560262142083443753096) (lf 66527500738633) (lf 3227973)) (node (lf 30238650343447) (lf 6107586579) (lf 140203907735787) (lf 3408231)) (node (lf 56628003282983) (lf 6241869907) (lf 17114783975) (lf 14362402902)) (node (lf 94905178124557991190806554) (lf 123710025212113) (lf 3391749) (lf 13422362682))) (node (node (node (lf 79790579942186610048679940) (lf 15301836900) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315529805) (lf 7315742819) (lf 3293515)) (node (lf 6107389979) (lf 990910679573217476) (lf 132507192107241) (lf 3441009)) (node (lf 10920940892388331913224) (lf 68725987057755) (lf 8523833435) (lf 442392)) (node (lf 1859779) (lf 15772459235) (lf 3522835) (lf 14362001475))) (node (node (lf 1187975) (lf 647239) (lf 7315742821) (lf 3490133)) (node (lf 4228128799) (lf 9076798002144061571222) (lf 974899) (lf 3219847)) (node (lf 1351139265060569100) (lf 123709890928845) (lf 115457138711704186634747998) (lf 475176)) (node (lf 125908377215173) (lf 129757943210210) (lf 3211559) (lf 13422420040)))) (node (node (node (node (lf 1089541) (lf 1015887) (lf 1089541) (lf 1089541)) (lf 57729796874309) (lf 62129454243941) (lf 3506487)) (node (lf 115459056910483) (lf 132505178579145) (lf 69826572574827) (lf 3539297)) (node (lf 124256223805603) (lf 66526963769417) (lf 7852564565) (lf 1105974)) (node (lf 3959840787) (lf 140202833862815) (lf 14167680482238152966240) (lf 1695798))) (node (node (node (lf 581639) (lf 14362280022) (lf 581639) (lf 581639)) (lf 12175328519692063703106) (lf 66528037642281) (lf 3211591)) (node (lf 84023517438318590189256710) (lf 14295916691) (lf 140203773485287) (lf 3539303)) (node (lf 88859811084653856798556166) (lf 6107586587) (lf 113643749955258445950943320) (lf 15301927012)) (node (lf 69823216705583) (lf 123709958095064) (lf 3514795) (lf 15033172026))) (node (node (node (lf 109960827576454) (lf 15436054630) (lf 109960827576454) (lf 109960827576454)) (lf 5167947789) (lf 7449960491) (lf 3178833)) (node (lf 10604470418) (lf 120960776315076) (lf 132507124990184) (lf 3391859)) (node (lf 7181000739) (lf 8389369947) (lf 17114816747) (lf 13422362648)) (node (lf 42336097181701) (lf 8634112179769926238370) (lf 3326231) (lf 15301640259))) (node (node (lf 927837191354318982) (lf 1695943) (lf 7584194661) (lf 3424599)) (node (lf 4228112407) (lf 1777753) (lf 811091) (lf 3441021)) (node (lf 7449485359) (lf 123160135106764) (lf 115457138711701987074490430) (lf 647208)) (node (lf 125908377182341) (lf 1892455) (lf 3375401) (lf 125357748158536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139651399532616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56630687899719) (lf 108203214782563847118569510) (lf 3195179)) (node (lf 5435957257) (lf 62127843418185) (lf 8389501029) (lf 3162463)) (node (lf 6509830175) (lf 66526963769431) (lf 2023651) (lf 3383707)) (node (lf 16040452263) (lf 53332690001951) (lf 140204243271902) (lf 15301640232))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3522875)) (node (lf 5704458261) (lf 132506252353681) (lf 69826438324327) (lf 3375461)) (node (lf 6778331173) (lf 119311441764553) (lf 8121147447) (lf 13422362631)) (node (lf 11437512784544503578662) (lf 1843297) (lf 3227907) (lf 15435874358))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 1925327) (lf 128108608659657) (lf 3408201)) (node (lf 18143619751945) (lf 102762089264516544363790356) (lf 62129856946257) (lf 3211631)) (node (lf 26940786663433) (lf 14967070931) (lf 13872528070710125199448) (lf 983047)) (node (lf 565315) (lf 6913040483) (lf 3211535) (lf 1015866))) (node (node (node (lf 13691363460) (lf 1015928) (lf 13691363460) (lf 13691363460)) (lf 15906513101) (lf 16846266603) (lf 3342673)) (node (lf 2214764557) (lf 103367511432038939215151174) (lf 1007733) (lf 3408249)) (node (lf 7315218469) (lf 6510321741) (lf 14020102025499227619420) (lf 15301640216)) (node (lf 55531042021381) (lf 59930162274341) (lf 3522841) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 15033172047) (lf 1597573) (lf 1597573)) (lf 127008023060679) (lf 9076870068535266394310) (lf 3375405)) (node (lf 82209907429036952849055752) (lf 53331750363153) (lf 132507057823949) (lf 3318163)) (node (lf 53328528744465) (lf 66526426882073) (lf 1859795) (lf 3539327)) (node (lf 7583703081) (lf 105784551419033653416149022) (lf 70927023808625) (lf 1015848))) (node (node (node (lf 13221568645) (lf 14228062292) (lf 13221568645) (lf 13221568645)) (lf 7969930299079227113608) (lf 66528037642341) (lf 3547567)) (node (lf 17044108140563) (lf 5704933395) (lf 110621361578709332567638062) (lf 3506533)) (node (lf 30239321546787) (lf 123159866687688) (lf 7986798679) (lf 14227767303)) (node (lf 11585104751532957909034) (lf 106390194929471084095537184) (lf 3326211) (lf 17046683702))) (node (node (node (lf 40133852274697) (lf 126459138850916) (lf 40133852274697) (lf 40133852274697)) (lf 1679437) (lf 131957033566408) (lf 3195211)) (node (lf 10330573015638421438472) (lf 102762974726248130400518164) (lf 111225898279995991999184944) (lf 3342703)) (node (lf 89464347790445215167578120) (lf 9224371956933029675162) (lf 8389615707) (lf 17046683655)) (node (lf 1614019) (lf 6913024035) (lf 3326223) (lf 1597519))) (node (node (lf 647199) (lf 15906611405) (lf 68727060930667) (lf 3391829)) (node (lf 1279072873453092876) (lf 103367511432038389123694614) (lf 1007735) (lf 3506553)) (node (lf 1351106279309082636) (lf 8389369941) (lf 2089087) (lf 1015832)) (node (lf 97926681115943859833552900) (lf 107598678058756990325784612) (lf 3522845) (lf 1597564)))) (node (node (node (node (lf 1597587) (lf 16107823216) (lf 1597587) (lf 1597587)) (lf 1646665) (lf 9076870068535266164902) (lf 3408183)) (node (lf 5570207763) (lf 101553901283135817486237712) (lf 131957302001868) (lf 3440993)) (node (lf 2886000675) (lf 66526426865737) (lf 8121131093) (lf 327687)) (node (lf 3691405347) (lf 140202833862875) (lf 70926889590881) (lf 1597494))) (node (node (node (lf 73735) (lf 125358687682646) (lf 73735) (lf 73735)) (lf 647245) (lf 66527500738601) (lf 3293509)) (node (lf 47832447000599) (lf 102157552558725185994768402) (lf 140203907735783) (lf 3424615)) (node (lf 56628540153895) (lf 6241869851) (lf 17114783959) (lf 15033171975)) (node (lf 34638576148527) (lf 123710025179345) (lf 3416479) (lf 1695802))) (node (node (node (lf 79791760533807327459983364) (lf 139653278580836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 5436448781) (lf 7315742763) (lf 3342667)) (node (lf 50029859659795) (lf 120960776315090) (lf 132507192107217) (lf 3457393)) (node (lf 1400875) (lf 6510321755) (lf 8523833403) (lf 475160)) (node (lf 1613893) (lf 15369789603) (lf 3211543) (lf 14362894422))) (node (node (lf 1302663) (lf 778319) (lf 8389501035) (lf 3539285)) (node (lf 6375612447) (lf 9076770979996205891734) (lf 1007715) (lf 3375485)) (node (lf 1433647) (lf 123160135155924) (lf 115457138711704186634747966) (lf 548904)) (node (lf 117111478853765) (lf 127558718603460) (lf 3227943) (lf 116561655005256)))) (node (node (node (node (lf 1409359877) (lf 1695868) (lf 1409359877) (lf 1409359877)) (lf 44535120437257) (lf 66527500755045) (lf 3522871)) (node (lf 1677893651) (lf 132506252353741) (lf 62129856929839) (lf 3195235)) (node (lf 2751766563) (lf 53332287234073) (lf 2023543) (lf 475143)) (node (lf 34638307680279) (lf 140202699612375) (lf 3162371) (lf 14227767350))) (node (node (node (lf 1122439) (lf 14362312790) (lf 1122439) (lf 1122439)) (lf 1695949) (lf 62129453998121) (lf 3227975)) (node (lf 84023517546408279781031942) (lf 14698602707) (lf 140203773452463) (lf 3178857)) (node (lf 88859811120685952352403462) (lf 104576584825608357357961242) (lf 13872528070710259515496) (lf 15435874311)) (node (lf 69823216705567) (lf 123709958095056) (lf 3547567) (lf 15301640250))) (node (node (node (lf 1140957189) (lf 139653412798566) (lf 1140957189) (lf 1140957189)) (lf 7315628109) (lf 7181459499) (lf 3211601)) (node (lf 14631026843) (lf 1761367) (lf 132507124990160) (lf 3424627)) (node (lf 7181131819) (lf 53332555767885) (lf 17114816731) (lf 647192)) (node (lf 55531042054213) (lf 1876069) (lf 3375385) (lf 15302418532))) (node (node (lf 1187857) (lf 1827023) (lf 68727060930637) (lf 3473751)) (node (lf 6375596055) (lf 53332287348821) (lf 811059) (lf 3473789)) (node (lf 7449468971) (lf 1826911) (lf 1148555360443678942) (lf 1695784)) (node (lf 8412670172896167502018) (lf 61029808136231) (lf 3408169) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8a436c1f505a9 0xeba437c3070642 0xeca438c3570702 0x6a21b3c28906ce) (w 0xb3a439c2e90a02 0x932163c2c709d6 0x1b9a43ac55d0abe 0x21e637c88778df6)) (q (w 0x21f62b2887b8a7e 0xdea43fc5510ac9 0x1942440c4950496 0x1c11e85a70dc6) (w 0x221637d866e9107 0x169a443c6d90d59 0x171a2d4c0070b52 0x1c03985a30dea))) (q (q (w 0x18c06980d11113 0x1852445c0f101d6 0x1c1c359488d8e0e 0xfac20186a7111f) (w 0x14c41e38127026e 0x224e44686e49123 0x19d244ac6fb0df1 0xda41d745bd8b7a)) (q (w 0x1cc2d885ce912f 0x6aa2e7c6430b63 0x2266298840309fe 0x159a36dc6db0a05) (w 0x1c1c37b489b86de 0x227e37d85e0913b 0x1502450c2b905e1 0xc3c3fc48a38b2e)))) (q (q (q (w 0x229e09b8402914b 0x19f2454c4e909ca 0x22ae385867d8dd6 0xbd230cc6eb0c31) (w 0xdfc2ba48ad8572 0x22c61c283ae915f 0x1ba2459c88f0dc9 0x1c1c38248b58dd6)) (q (w 0x187e2df861e8e0b 0x1b4235bc6eb0d6d 0x225436948b78e0a 0x22ee15c82f69173) (w 0x22f637c86fb0d29 0x1a6c34c48bf875e 0x143c16983f68d33 0x2306125837885a7))) (q (q (w 0x171c461c6f50c9d 0x177a462c073047a 0x15e230ac6150e0e 0x1c1c36848c78376) (w 0x232644685fc8da3 0x6a465c7050d25 0x1aaa466c7b30e42 0xaf404e46ab8dd6)) (q (w 0x233e15083c2813b 0x2346398880b00f9 0x14fa469c50f05a9 0xc042a048d5884a) (w 0x1f4e3e9801a91af 0xb2c46cc8850dcd 0x181e37a860691b7 0x150a46ec6e70a85))))) (q (q (q (q (w 0x1bd42f448df91b2 0xd8c18982ce8bd3 0x238629b82f4859f 0x16e61d985b90d2d) (w 0x237e18988df059d 0x1b4c471c6fb0d51 0x239e43b86a891cb 0x184637f86d90c21)) (q (w 0x1c022f7c5bf0bdd 0x1b6433948e98d36 0x107c1f746738d5a 0x7d41fb48eb878e) (w 0x23be36c86fe91db 0x18460ba86110ac9 0x1592478c5510acd 0xbda479c54b090e))) (q (q (w 0x14f247ac20f0a72 0x23e62db88f78dce 0x14fc47dc5bb0dd9 0x1b2c32048fd8d5a) (w 0x23fe25d807c8c83 0x14943b4820f0ec5 0x1bec2f649018a46 0x240e1e983f28bdb)) (q (w 0x1bda359c6d10d65 0x24162bc86d18e0a 0x1502483c5251049 0x115c0b04909860e) (w 0x15e20b7c16f02ea 0x143417a4457870a 0x145c18985409217 0xe6c29b8582921b)))) (q (q (q (w 0x2446327823c921f 0xfca489c3d707e9 0x6ec0d4491583ea 0x1bac33849178a5a) (w 0x15e248cc6fd0ce3 0x6ba48dc4f509f6 0x13bc2bd491d8aae 0xaac174457b8afa)) (q (w 0x23d428784148afb 0x152c2b2491f841e 0x248e14984d29243 0xfaa492c6f50b45) (w 0x8f2493c515078e 0x14fa2d0c5a10c9a 0x1602326c58f0a42 0xf541f949298a16))) (q (q (w 0x223437b492b891a 0x227644e8620925b 0x24be25983d9081d 0x1382498c5210a81) (w 0x111c1fb4933896e 0xb5249ac3d303ea 0x21e42b2493783f6 0x172c365862a9273)) (q (w 0x19e638386788c57 0x24ee09b842d02a1 0x24f621181370299 0x1592479c51911e5) (w 0x6aa49fc3eb09ee 0x15924a0c0390076 0x162c0dd852d120a 0x4dc0d349058aa2)))))) (q (q (q (q (q (w 0x111c20a49438a62 0x25161e98539041e 0x15162a284e50a8d 0xa3411345478646) (w 0x13dc1f54947887e 0x7e41fb49498ad6 0x179634d85e49297 0x1514064894d8dde)) (q (w 0x151c4a680ca929f 0xb524a8c0530646 0x254e28681f1064e 0x255609981b7034d) (w 0x168c2d285c700e6 0x2c405a8527000e 0x16b432945a5832a 0x4940aa45ad847a))) (q (q (w 0x255e21485428ca7 0x217a4acc523062e 0x14c067495b8a46 0x25724afc31912bb) (w 0x77c16349618216 0x13f416549638622 0x10c41f8496587de 0x238c2ff496783be)) (q (w 0x227e44f866e92d3 0x147433786a912c9 0x1946328823c8d53 0xb2a4b5c5270f5d) (w 0x13c427983ef0ce6 0x1aa42db86e70a86 0x29c4b045b78a3a 0x25b622283f48d53)))) (q (q (q (w 0xb22136c26d07f1 0x1494155854311b2 0x32402685a492df 0x224c2a145a5819e) (w 0x197437985c492e3 0x16ec300497380e6 0x180647d86008b77 0x179a2e3c5c700e5)) (q (w 0x1bac2f145bf8b7e 0x146423c85648bc7 0x23ee18f89608bcf 0xeca356c8ef0d59) (w 0x81c20248ef8216 0x2dc29981a892c3 0x25de45c84d292eb 0x246416449798aca))) (q (q (w 0x25f628d856b12f7 0x25fe05a80b11111 0x1b8c2d3809f000d 0x260627c82c88b4f) (w 0x260e28d83610591 0x26161e683cf1105 0x13fc2b586ad07d5 0x1ba24c3c51909f6)) (q (w 0x166c14685450b72 0x1be443b85408b73 0xae419382d690ef 0x262e28482d49313) (w 0x108c49e896907d5 0x195c11e493d878e 0x25a61b485668caf 0xae4197498d8aa2))))) (q (q (q (q (w 0x1442197c2db05ba 0x103a4c7c53507b6 0xb124c8c535096e 0x1b8c2e148d991b2) (w 0x264e05880ca8b87 0x265637486eb0da9 0x18d24cbc0b70195 0x13f417346358dc6)) (q (w 0x1bcc2cf80069333 0x14942cb853c8b3f 0x26763d988749337 0x26424cfc72100f9) (w 0x21dc2b349a187a6 0x152c2c485211347 0xdf41208376934b 0xdf622583f286ef))) (q (q (w 0x269e2ca843d0a7d 0x21424d4c28d09a5 0xbaa4d5c4870902 0x13e416249ad8556) (w 0x1bf433789af8ace 0x1ba437386eb0df6 0x19d4474856c8cdf 0xa0413d84e08ceb)) (q (w 0x161c28285848dd3 0x161e43b856c8b0b 0x1ffa474c6790dc9 0x8b24d8c77b0856) (w 0x24ca4d9c1cf03a2 0x10ac3ae87690542 0x26d620d87530882 0x26c422084290f11)))) (q (q (q (w 0x26de1da84de9363 0x26e6140827f0b09 0xf0413288750b05 0x22ba43ac5370736) (w 0x99411649bb8932 0x14844ad49bd84d2 0xd0c1a082f092b7 0x9bc231824c937f)) (q (w 0x1be24e0c4e109c6 0xaac16446f991f2 0x13f416183ee91f3 0xc0446c85408587) (w 0x2b40d549c38556 0xca44858582938b 0x8ca485c5370736 0xca443a49c7808e))) (q (q (w 0x2726224893290eb 0x2702101c1cf0405 0x152c2bc49b39366 0x149429387a09383) (w 0xc4c18d87649397 0x25ae290896a939b 0x273e25b89291321 0x172a172c2e50809)) (q (w 0x18ac03945cb8d96 0x152c2b3462b838a 0xbcc28482f893a3 0xbe643c856685e7) (w 0x1ece3d988750f75 0xb9a43ac4bd0b01 0x137210cc3ab0432 0xe2c46249d3896e))))))) (q (q (q (q (q (q (w 0x21e42b549d5871a 0x276621a854293af 0x276e29184250a79 0x2776132826f09bd) (w 0x19324efc8790ac5 0x1edc4cf49e1887a 0x278e4bd8566933f 0x27962ca858910c9)) (q (w 0xd144f3c3410b05 0xc0418d876293d3 0x27b613483f893d7 0x1b1a4f7c7050dc9) (w 0x8f4256864f0dea 0x16bc31686a48c9f 0x1b6a4f8c00707a2 0x11042a146db8e0e))) (q (q (w 0x148443b856293e7 0x1c1c31049f58a96 0x189e31786268c43 0x27de376888707e1) (w 0x27e621b843d10a1 0x1a4fdc13702a1 0x230c34445a38b46 0x141c1fc48c3847a)) (q (w 0x27fe05b81aa93fb 0x249600389250bad 0xba22e5c5cb00e5 0x103a500c2ab016e) (w 0xef2501c539041e 0x26042b34a058736 0x1f0421487b4940f 0x282e1e384029413)))) (q (q (q (w 0x84a02dc03f00b5 0xa04261421383a2 0x8460e882108987 0xe9210ac1d10429) (w 0x7541ee43a584fe 0x130614084c087bb 0x7fa100c1cf0401 0x9fc1d141ff839e)) (q (w 0x506021814084ff 0x302061c0410185 0xfc02e40c18082 0x16601f805880bb) (w 0x2fa05ec0390179 0x9cc14c40bf8072 0xa5613982948533 0x82a104c03d0411))) (q (q (w 0xf4106420b807a 0x15601b8054841b 0x7aa02bc03700ad 0x71c0f741eb838e) (w 0xe4613b839083df 0xe4a1c7c277071d 0x9e4258439384ee 0x12b613c84ac8747)) (q (w 0x7a20f6c1c703d9 0x9cc14b41e9838e 0x12be13c84ae852f 0xada1e8c1cd07a1) (w 0xec09e42b78396 0x4fe01d813e827b 0x245a258c51511d5 0x145c4ac48eb832a))))) (q (q (q (q (w 0x249e20f8926922f 0xb3a451c5131145 0x14e448f42cf8a2e 0x256628e8966923f) (w 0x269a4b3c3071335 0x144c4d2499b8a26 0xb0e27582c2934b 0x22424d3c3031401)) (q (w 0x10ec2dc48918846 0x25be180896e8b73 0x2612188c3110d51 0x144c4fa46a9839a) (w 0x193e13c864e930b 0x237a337c51b0cdd 0x14744b248df8a2e 0x25fe01c897e92cb))) (q (q (w 0x8624d9c6e91365 0x16bc0034219860a 0x1e2d58006860b 0xb22d5c5b30059) (w 0x1724039402d8b6a 0x16ce2e280728b5f 0x23a039c5cd00e5 0x174c04d408f8ba2)) (q (w 0x26e2ea809a8b6b 0x46a2e2c5f30235 0x195411e411b8be2 0x172632c8260847b) (w 0xada130c65b04c1 0x19a415b45cd8cd6 0xcfe342833e856f 0xf422e8c69f07a1)))) (q (q (q (w 0x1a841e845d38d4a 0xf4635183d08bab 0x140a230c6c508c1 0x1b7c28145f18dba) (w 0x140e37085028be7 0x46a2dac7070b69 0x1c1c19f411b8e0e 0x11863838460867f)) (q (w 0x1ae2324c6d90c91 0x1b6436b46558db2 0x171636c85c48cb3 0x192a130c6d904c1) (w 0x1a6c340464b8d36 0x23e34d808e8cb7 0xb2311c6fb0c45 0x1bec2e4402d8df6))) (q (q (w 0x17c637d85f08b93 0x184a2f9c6eb0be5 0x18bc30246138c5e 0x26e317809a8c0b) (w 0x1a1a317c6f30c75 0x1bcc2d9463b8de6 0x18ce37a86328b67 0x24422d1c6f50b45)) (q (w 0x1bd42e846698dea 0x18fe371863e8ba3 0x17da2ecc6e30bb1 0x1b8c36145f78dc6) (w 0xade37182b68cd7 0x198a2eac6e30ba9 0x1b2c00346638d96 0x19963478664800f)))))) (q (q (q (q (q (w 0x1ca31bc68f0c6d 0x1a3c11e40738d1e 0x177631685dc847b 0x18322fdc62d0bf5) (w 0x18b4182460d8c5a 0x7560ea801a860b 0x6a0e7c1cf0035 0x92400d41d383a6)) (q (w 0x7460e8801a8493 0x6a316c7cf0035 0x1de400d46818f9a 0x1a1e3f9801a8d0b) (w 0x6a347c7df0035 0x1f5c00d469b8fc6 0x1a863cb801a8d3f 0x6a351c7eb0035))) (q (q (w 0x1fbc00d46a58eb6 0x1b0e3ed801a8d73 0x93200dc7e70035 0x3c1264017802e) (w 0x6600c824c801f 0x822126c7250499 0x72410542098392 0x8360e4820c8417)) (q (w 0x82a104c2750411 0x9d4106420b84ea 0x84e13e8212841b 0x852108c27d0421) (w 0x1140e8421584fa 0x9f6395862c83a3 0x1a02126c72d0499 0x1c64342462d8e52)))) (q (q (q (w 0x1a163a886868d03 0x1a6a343c73d0d1d 0x1cd434f468f8e82 0x1a7e39887d28d37) (w 0x1a8a350c71d0d41 0x1c5435246a38e92 0x1ae63a686b88d4b 0x6a361c7390d85)) (q (w 0x144c4b3401b8e8a 0x1b2e29989a68d8b 0x16e236bc44112a1 0x145c4b745b9863a) (w 0x1b762c489848db3 0x1a7a36fc7b70f65 0x141c20b46e1802e 0x143416c44138826))) (q (q (w 0x9bc13582da882f 0x1bae1ea85108dc7 0xbcc17a85390425 0xc8418e875c8de7) (w 0x1d9419187fa8deb 0xc8c3b146fb8dea 0x22943ae47078616 0xc8c40347078e0e)) (q (w 0xc8c3aa47258ee2 0xc3c3b2472d8f32 0x1a6a398c86f106a 0x138a3a0c6a5061e) (w 0x143416b475b854e 0x210c21b87848ef3 0x14d425e840e8f2f 0x69c27781ae8f67))))) (q (q (q (q (w 0x1f360ca813302b2 0x5523e7c52d034d 0xa3c04747d3824e 0x173c106408f80c2) (w 0x47c0a845cf84ea 0x6240a947d7825e 0x134a3edc97f0266 0x196c17547df831e)) (q (w 0x78416347e38c3a 0x32c30a88ea8fcf 0x1fbe097897e8fd7 0x1a8a3f9c1591111) (w 0x1f32452c019002e 0x14c3f547cd836e 0x2546346838e9223 0xb23f7c1330fdd))) (q (q (w 0x18c0f0804b024a 0x64370402d8156 0x14c18f89468dc3 0x251e029894692cf) (w 0x25be00c80171199 0x65447587ef034d 0x23124c2c1bb0a5a 0x11f44ac49a78512)) (q (w 0x27d615782c892b3 0x28060c6806102e9 0x283615780b10b69 0x46a507c04902a1) (w 0x25fa508c15b079e 0x284e06780c9009a 0x2856026810f019d 0x285e1c183891189)))) (q (q (q (w 0x25ba452c00f1149 0xf1c202496f801e 0x286629881370846 0x286e2d7863f0415) (w 0x287629484a10aed 0x285a22bc52b08ad 0xb9a50bc28f050a 0x287250fc5751156)) (q (w 0x49c41b4a218aae 0x29c1b182c89447 0x23942674a25862a 0x289e33c85de91cb) (w 0x6400780170d41 0x49c1f546a18f3a 0x178444289629453 0x28ae471864692c7))) (q (q (w 0x29c1b189630621 0xa5c2d0865c92c7 0xe401b80ca945b 0x1b8600786e0945f) (w 0x28c60f9844707e5 0x15e2519c1f306f9 0xd4c1644a35837e 0xf241f54a37855a)) (q (w 0x14a42ba4a3988da 0x5c3404a3b8942 0x1042340c00f0032 0x1dfc3404a3d8932) (w 0x28fe0f286688d03 0xb2a520ca3907e2 0x168c15786db07c6 0x2592521c1210252)))))))) (q (q (q (q (q (q (q (w 0x28fe5218a39147e 0x290e16581e70b45 0x28fc280819b033a 0x29162528576947f) (w 0x28d2523c557037a 0x1b6a524c5570712 0x15d2525c1cb039a 0x15e2526c27904ee)) (q (w 0x7b2527c0f501ee 0xabc16482cb04b2 0x16cc2e386310b46 0x155c07f8a3494a3) (w 0xabc49280be946b 0xe0c19f49258556 0x28fa529c2ad06a6 0xccc1644a3f946e))) (q (q (w 0x28d40644a55855a 0x32a52bc557149e 0x7b40008049017e 0x16cc2e586310bb6) (w 0x71c1654a59945e 0x29541c74a5b8396 0x6ec4ba857914bb 0x295419f4a5f8aae)) (q (w 0x295615680d506b6 0x4fc1f385d10be9 0xabc05882cb0db6 0x297c09f4a618226) (w 0x168a531c5f50d12 0x29845318a65824a 0x296c382888d0aae 0x168c2fa4a618226)))) (q (q (q (w 0x674165813f0056 0x44c5308501032a 0x13440aa84530942 0x181421e84d302a6) (w 0x295c51786ed0cb2 0x221452d86e50e0a 0x32c50a80690dce 0x134067808b0112)) (q (w 0x14842a086f10b7e 0xb2a2fac31b0a2e 0xeaa530c2c904b2 0xb3a533c28906be) (w 0x1bc42df831103da 0x29ae0c7815294d3 0x29a4024810b019d 0x2894155839314ce))) (q (q (w 0x28fc3778699146e 0x16fc5178a5b087a 0x1b9437388e30de2 0x18c428b831b0a82) (w 0x172c34685c70b66 0x150437885bf145e 0x19a251fc31b0a2e 0x13e42ac8a6994c2)) (q (w 0x28dc52d85c7147e 0x150437885bf145e 0x53251fc31b0a2e 0x128c0c185d507c6) (w 0xf840f643e38316 0xf8c26884cf051a 0x18142d086510c62 0x62c37686590de2))))) (q (q (q (q (w 0x116422a84ce87c3 0x67436d83e187c2 0x196437280050002 0x532000c18b0dda) (w 0x552002c12d022a 0xf8208ac0490056 0x19643788605000a 0x7b2002c18b0dda)) (q (w 0x1344267828d08da 0x167c3288631093e 0x1436d819b0b52 0xb2c5308001022a) (w 0x18143728a3714b6 0x16fc51786ed0cb2 0x237a000c18b0de2 0x534029812103da))) (q (q (w 0x296c182812d02a6 0x2fa002c5170636 0x181406581530266 0x18c4002412d8b7e) (w 0x28dc52d86570b42 0x299c02485170636 0xaac1578393025a 0x1a643028a370002)) (q (w 0x1bc42df8a2f0dde 0x10f418d85170a82 0x634485d70316 0x427c85171449) (w 0x1612d82c68003 0x4b6144835f09a6 0xf860e981d50a21 0xf8e1298251058d)))) (q (q (q (w 0x9e4268445589a6 0xdc06644a384e6 0xf3c20245d58072 0x29b61a983ae94cf) (w 0x29be52581950f29 0x1942538c05302a1 0x168c2d485c7093e 0x534010815294e7)) (q (w 0x29d608683b28043 0x171a53bc12107d5 0x19a253cc1c30382 0x133c1f1849d14aa) (w 0x171c52d855709a6 0xa841df4a7b945e 0x29fe292857c94fb 0x6400780170035))) (q (q (w 0x4240674a81902e 0x6340aa4a83809a 0x1b8640586e0950b 0xc843fb88cf104d) (w 0x15142a382fd1017 0x3c00b86b8919f 0x171a543c81f0032 0x2a262678a410306)) (q (w 0x134c0c189730529 0x2841654973899e 0xf9c32b8305055e 0x1eb21f3c47b08da) (w 0x28416483a90b4a 0x134c1448a73055e 0x20743f6874b099e 0x16fc372888d0a2e)))))) (q (q (q (q (q (w 0x196437388850de2 0xa4c18d85450dda 0x4a409083e709a6 0x145c40e87ed0e96) (w 0x1bb432c86e7110a 0x1eb21d4c31b0a8a 0x11ec33485c70266 0x5340aa804d1512)) (q (w 0x1fb43a583a91472 0x1bc43028517103a 0x1bb432c86e711c6 0x253a1d4c31b0a8a) (w 0x2be18d80a1015e 0x28e4520847b0cd1 0x11b605a87ac87cf 0x251a23dc1b90351))) (q (q (w 0x29841658a590b9e 0x13cc29285270a46 0x1b9c4428517147e 0xc6c50a86ef0c96) (w 0x22d2c6f10b7e 0x120c22a40018cd2 0x11c424f84ce88ab 0x148452b40018002)) (q (w 0x1bc42df86e50e0a 0x5540898152893f 0x414236894e8227 0x195a236c31b014e) (w 0x13e42ac855b14c2 0x251e29387ac8ab3 0x1d2c1d480010b49 0x1964096881d0fda)))) (q (q (q (w 0x221428b8a370dda 0x618d85450dce 0xf0c10b839b0659 0x134c1418295077e) (w 0x156452a866908e2 0x171c2d985b10cba 0x1f343d6412d88aa 0x1d2c4188a83025a)) (q (w 0x22343b7881d0fda 0x442588630c42 0x1bc42df86e50a2e 0x1bb432c86e7110a) (w 0x21ac4a3831b0a8a 0x63c418876f10c6 0x20c43b7846d10c6 0x63b78831014e))) (q (q (w 0x1154334847114f5 0x17d42e38a55031e 0x145c40e87ed0e96 0x1b9c44286f10b7e) (w 0x291c2ab86ed0cb2 0x151437287050a42 0x2012096c0a70636 0x14c1de883f0652)) (q (w 0x212c066837f071a 0x28d45248a4f0af2 0x14842ab812d037e 0x1b9438288630002) (w 0xc6c2a286f10b7e 0x6a2000c76f1062 0x532096c1a70fde 0x1a321c6c11f025e))))) (q (q (q (q (w 0xf8c1c982970cc6 0xc4415583b3075e 0x28dc51283630216 0x12432943119506) (w 0x11561c685a90753 0x1b5c01687d712fd 0x2814194880500a6 0x29541c886cb107e)) (q (w 0x172c2d8868d0ab2 0xc4442587ad0f9a 0x20743f6874b1506 0x19e4310888d0a2e) (w 0x1bc42df86050dca 0x1bbc34c86e7110a 0x21ac262831b0a8a 0xc463b7846d014e))) (q (q (w 0x1a34067810b14bd 0x23ac4bf85cb0092 0x6ec0d38133025e 0x8a4402446d832a) (w 0xefc2d181150542 0x212c53180890116 0x11b40268a15019e 0x2c41bf812f0266)) (q (w 0x23ac4a18579034e 0x1fb43a581950376 0x145c3d68557103a 0x18143728705111a) (w 0x1b9c44286f10b7e 0xc6c2a286ef0c96 0x1514053849f0a42 0x1f1c00083110636)))) (q (q (q (w 0x6433876f1062 0xb9c08ac37f0b09 0x14942a086e50cf2 0x814107883f0556) (w 0xc6c28b84b71322 0x4ac4a2883e8623 0x6540dd81a712ea 0x1b9444687ad08db)) (q (w 0x148418d85170a82 0x218c1e9831110d6 0x10f442a880510ba 0x106c21b84410856) (w 0x20c43b787c70002 0xafc288400190ce 0x6000878e8623 0x20443ee873b1189))) (q (q (w 0x28bc52d88c4893f 0xf4c22383f48ab3 0x17d61e58a768b4b 0x6d2329c9410e35) (w 0xb120dac0fd01f2 0xeaa331c1cb038e 0x158a4a0c27304ee 0x15924a3c36b08fe)) (q (w 0x12742bb494f8902 0x28d619187f6945f 0x28fe39b87d91189 0x29063a787f11189) (w 0xb12254c4a90aed 0x2240674a47855a 0x154428985648113 0x1514524c6e7112a))))))) (q (q (q (q (q (q (w 0x29660dd857694af 0x297e0cd815b0365 0x151437388951135 0x298e2a885130636) (w 0x29ce29f85270ea9 0x22140f3812912c9 0x29144624a7791c6 0x16a2522c66914f2)) (q (w 0x15fa53dc6510796 0x1012544c4b50aba 0x2d423d4a8b89fa 0x6544aa4a8d832a) (w 0x20ec4a2885892ab 0xf241f44a8f9002 0x2a4e07980ca9523 0x53244dc5511135))) (q (q (w 0x17c254ac18302fa 0x226a0cec19d055e 0x254bc6e7112a 0x149c3cf4a6394c6) (w 0xbf4191880a9533 0x295e2408a569017 0x1c144e081bb0f3d 0x20cc290864d0dca)) (q (w 0x20941de8a0506fe 0xbf4190830f104e 0x233a502c51314ae 0x2312524c82d1492) (w 0x20243e8872f06ba 0x11dc3cf8955151a 0x2a642b3825f1506 0x1b9444685510a26)))) (q (q (q (w 0x1b9c44a86f10b7e 0x295e524882d119e 0xc1254dc6c70959 0x39423b865714be) (w 0x97c052809f06ba 0x144c5248a570ace 0x20243e8872f0aa2 0x1b9c44a86e50c42)) (q (w 0x20b4405882d119e 0x1cbe0008a63140a 0x202e07980ff075d 0x159437e88b514e5) (w 0x2a5c53948cf8a26 0x439787610a26 0x28161e48a288e5f 0x144c053836f140d))) (q (q (w 0x1b9c44a88850002 0x1d5c3dc831b0a8a 0x83c41a472f8e5e 0xca41e148358ff6) (w 0x201c4208a498542 0x203c51f4a57909a 0x297e1b089a2947f 0x298e37e86710589)) (q (w 0x297a115c22b09b5 0x150252fc5130626 0x19c416349399272 0x13cc2a04a738dfa) (w 0x1bf433888b50592 0x144c053836f1136 0x297a54bc0010636 0x1dc2480c9911202))))) (q (q (q (q (w 0x15441898901134a 0x1da41e984410eba 0x10dc3b3841b0856 0x24061b7843d0ed6) (w 0x25ac1e182fd0a81 0x24043b289b50542 0x1dac44d86fd116a 0x42898a970eba)) (q (w 0x2406397843d0882 0x22d410789070a81 0x159c41986fd1322 0x144c1908369134a) (w 0x6f423b864e920f 0x22544e085750aca 0x1b9c1b8835d0e0a 0x20cc2a089a50dca))) (q (q (w 0xf0c499837f05fa 0x209c1508a7d1532 0x20ac41683d3120e 0x1f443b088290fee) (w 0x10dc20d85131202 0x1cbc21e842b0882 0xfda480c0010aa2 0x1eec29289c303ae)) (q (w 0x241e1e98991041e 0x144c48389a50f91 0x123c246896e920f 0x1ed41b78906936b) (w 0x1efc3e087c30636 0x10f448087b90eae 0x106c21b84410856 0x16ba000c0010e5e)))) (q (q (q (w 0x1b6a397c1b9036e 0xc0c47c490188b2 0xd84539856291f3 0x1872483c51b062a) (w 0x63c4bc49c18cb6 0x13f41624a978902 0x77c21c8a9987d2 0x2a7e0c38140953b)) (q (w 0x25fa550c4871451 0x6ac0a98125031a 0x14c409b893b0fae 0x226a551c053085a) (w 0x146c053836f14e6 0x159445c84cc954b 0x14ac1c28574954f 0x221c37f85649553))) (q (q (w 0x1a5a443caa1090e 0x22e426745e38bc6 0x1602555c9210d2f 0x14c409b84030932) (w 0x15d445b84cc955b 0x2abe28682f0916f 0x7d41fb850f05b1 0xba427585429563)) (q (w 0x1874446865b0dca 0x2ace05b830f035a 0x2ad60cb81990b45 0x49c0c7847d1279) (w 0x6d60ad81b4956f 0x15da502c4751409 0x2940674ab989f6 0x9a43bc4abb8092)))))) (q (q (q (q (q (w 0x195430d4417882e 0x25d44e086ca957b 0x168c31e82089383 0xdbc4bd889a957f) (w 0x2f24bdc51b014e 0x69c00380fd0bb6 0x17cc37e4ac18356 0x2b1628987c69587)) (q (w 0x2b1e056837f0de5 0x1f12496c92d0355 0x9a41fd4ac5958a 0x2b2e08580c89593) (w 0x2b3637885bf11f5 0x19ce1f486730589 0x32a567c5bd0c39 0x100230ac1ab0c2a))) (q (q (w 0x11f426746b38d66 0x2b4e103840095a3 0x2b5617484f908ad 0xba256bc88f0801) (w 0x2dc18489750a02 0x269e14989a695b3 0xb9c56dc4fd0801 0x2b7e05682f295bb)) (q (w 0xb52570c5551189 0xaac1734ae38572 0x2b862a98ae095cb 0x186432d870b15a9) (w 0x24a420c4ad58c3a 0x14f2494c535096e 0x13c427b8ae793be 0x11e4218897895d3)))) (q (q (q (w 0x225e085889692f3 0x231245fc8bf0acd 0x1592575c4a5093a 0x158a237c46f0a9a) (w 0x25dc2b64aed89ee 0x29c1b7897c92ef 0x153c2b34aef8556 0x2bce28482d895e3)) (q (w 0x28ae1f48a2b0441 0x168a57acab50355 0x32c57bc0a10152 0x2dc10389ac95f3) (w 0x4844414afb8a62 0x232c1d74afd88e6 0x2ad42e348cb8af2 0xbc4286858295ff))) (q (q (w 0x13fc2024b018736 0x19fc30f86550356 0x101233fc5310d06 0x140427e81ab157a) (w 0xc34103867f05d6 0x33233fc531016e 0x40c0604abd8216 0x50e0a180ca9607)) (q (w 0x2226099812f1111 0x23e2582c6890721 0x121c3df48f986de 0x153423b8564960f) (w 0x2b141b78a9c8a9b 0x2ab2584c7c5062e 0xdbc2b5854909ee 0x1f0457d87bb0a6e))))) (q (q (q (q (w 0x225458487bf088a 0x19e4447888511c6 0x149c2a186e50dce 0x1f0c56287930eea) (w 0x106c2c487c90b2a 0x2ab63ab87c5062e 0x1b7c36c80a70ead 0x1b7e3e28a7d06a2)) (q (w 0x2a8453ec8e311b9 0xe6c3dd83011613 0x1dd420d8ac50dbe 0x27243e083c70a46) (w 0x1ed422587bf0542 0x1ef42c487c9155a 0x1f142ca87c30b2e 0x1b7c2158774955b))) (q (q (w 0x1ef415089c90f82 0x1f242ca87c30b2e 0xcb2585c7c50b12 0x22cc2034b0d921e) (w 0x9bc4ce8b0c961f 0x1edc27183bf0782 0x16543e185970f7a 0xb043e285890f92)) (q (w 0x19e457d87569623 0x1f043c989170dca 0x161448784b70f76 0xc5c588829f133a) (w 0x1ef43db8b0b0f6a 0x1f242ca87c30b2e 0x2bee55687c50b12 0x77c1e382071455)))) (q (q (q (w 0x14d43df87c11412 0x12ec26e8581091a 0xa7c03e899d12de 0x1edc3908283054e) (w 0x1ed43e28301158a 0x19e43728916854f 0x24cc3e0820705ce 0xe741bf87b5054e)) (q (w 0x1f141808525072e 0xa9e1cd87bb0556 0x107c1e38b090ee9 0x12d44b7848f0f7e) (w 0x272427084e30f82 0x149418082a70542 0x2bec1cb839b0f76 0x165c3de8ac50f6e))) (q (q (w 0x16243e485950f86 0xf02153caad0f8a 0xc9445082130542 0x1012515c5370736) (w 0x4dc2a181ab05c6 0x223444786e70f26 0x2a844c386a711c6 0x106c1e38775024e)) (q (w 0x26dc24689b30f7e 0xdcc4b783c1096a 0x148c562835106ea 0x1f241fe8a2b0f76) (w 0xcac39087b70b12 0x1ef415082a70f72 0x1f142ca87c30b2e 0x2ab653e8926936f))))))))) (q (q (q (q (q (q (q (q (w 0xcac15089b70785 0x16543e182a70f72 0x26de3e285970f7a 0x282456283c71541) (w 0x1b9c47183fd0f8a 0x2c261cb858495f7 0x137c4dac7b71369 0xedc4c54b099612)) (q (w 0x75c2c28581076a 0xa0c14f8221133a 0x282457d87bf1612 0x1eec3da82070616) (w 0x16243e483fd1456 0x165c3de85950f86 0x192c39087b70f8a 0x4dc3c94afb8dde))) (q (q (w 0x148c57d8499080e 0x1eec3da82071412 0x16243e483fd1456 0x165c3de85950f86) (w 0x1b9444787210f8a 0xa9c3dc89b70eea 0x28242918ac50a86 0x1eec4db87b50616)) (q (w 0xa9c3dc83fd1456 0x16543e185890f92 0x1c843e285970f7a 0x150c3008150854f) (w 0x24a402981270256 0x1efc3da82110eea 0x2c244e4830f0836 0xa7c3ab85251266)))) (q (q (q (w 0x16041cd899d0f76 0x2b143db87210b0a 0x1f0429a84b70f8a 0x1f0c2cb87bd054e) (w 0x1f142c487c90b2a 0xdd41b9896e854f 0x13fc20149298f6e 0x2c3a499c943026e)) (q (w 0xc2c3c98543026e 0x267448787bb040e 0x1edc150829f0f6a 0x10ac2918499158a) (w 0x1f142c284b70f82 0x142c4f6899c921f 0x1ee436f844d161a 0x138c1df83c11252))) (q (q (w 0x12dc3e0842b121e 0x1dd43e28585096a 0x81c56e46df8f6e 0x149424c84b70f82) (w 0xb9a487c7c50616 0x1e4c10381371516 0x26742c085350f82 0x223c48784df053e)) (q (w 0xc2c2a186e50cf2 0x1f142928ac50f6e 0x1ed42258b06921f 0x243e235841b121e) (w 0x243c3ad88ff09b9 0xdfc1ce839b0f76 0x11ac3db87210dbe 0x16243e482a70eea))))) (q (q (q (q (w 0x165c3de85950f86 0x10ac29f42a78f8a 0x14d42c046df8a46 0xe6c2bf4721896e) (w 0x23fe22289a08eb7 0x243e042808709a5 0xf4c4a28a9f1405 0x267615084e09253)) (q (w 0x10424d0c9450f75 0x280a4dbc4b307b2 0x8324f6c4b307b2 0x88e11482230616) (w 0x1602504c53705e1 0x239c1f54a2b897e 0x2a7e43c89209517 0x2b760a686010a85))) (q (q (w 0x2bc21c0c3810431 0x14d45154af186ba 0x2bee19085409457 0xeba53dc3c914f5) (w 0x150a1abc3570706 0x2c2627a84ff1516 0xb2e16584fd07d1 0x9b20a1c1430355)) (q (w 0x14dc188426d84e2 0x152c4b442718abe 0x25a61b488be8623 0x1062101c02f0405) (w 0x2482585c3d90966 0x23ca586c51908f2 0x146c44d4b0f912a 0xfaa588c8951137)))) (q (q (q (w 0x15e220ec3c7083a 0x14b453c85c70712 0x2c5625d85809627 0x29c1b7848712f9) (w 0x146c4f14b178556 0x2c66053836f13c7 0x29c1b786750591 0x9ac27146758a36)) (q (w 0x280c4dd82f09637 0x139c2b449bb841e 0xecc45e85698ada 0x8022b6c10b06d2) (w 0x22f616c82d704d2 0xfa458ec6ad0ad1 0xb6416b81d706a2 0x221444a89ae963f))) (q (q (w 0x1ace35984cc935f 0x1bf433886ab1531 0x16642b64b218ad6 0x15d2591c31f051a) (w 0x220a592c54b0b1a 0x2582593c1db03c6 0x11824b0c421078e 0x1c22230c4a702be)) (q (w 0x1b445104b0f961e 0x75c23589068da3 0x8460228210920f 0x19e44478adb05d5) (w 0x20bc15c883c9443 0x6400b868495b7 0x10b433f4b299046 0x1ab42b5467f826e)))))) (q (q (q (q (q (w 0x2dc1848aca9657 0x2cb60fa82d89597 0x25d4281c61f0a05 0x1340248afe965f) (w 0x208c0078b2895ff 0x84e02282129653 0x229210ac0450429 0x1edc4b748a59036)) (q (w 0x1ece1ec87b292df 0x173a4f6c44913d9 0xc0453f45cf807a 0x28ce2478a3294ff) (w 0x294a518c3d31461 0xf4c4b64a538aaa 0x1d6e29b875a92db 0x2842506c1991419))) (q (q (w 0x146c4a34a118336 0x2a8628c8aa0928f 0x24a20dac19b0369 0x145c4e14929888e) (w 0x23e086808e9387 0x290252fc59714bd 0xe44924a419042 0x2ba62748ae8924b)) (q (w 0x26ba4e7c535139d 0x143c16b49af8a36 0x2c262768b089663 0x287a510c52f1441) (w 0x156c52a4a1f8a56 0x29562c58aaa8ab7 0x2a72443c519110d 0x9dc4ea4a9d8a3a)))) (q (q (q (w 0x2aae2998ab293ab 0x2b62499c5311265 0xec4444ab38a66 0x21ce29988729113) (w 0x269a4bcc51912f1 0x9e457549a784e6 0xb2e28e82ca95b3 0x2c9a50bc277142d)) (q (w 0xdc57f4aeb838e 0xf9e28e83e695ff 0xe02590c51b1641 0x14b423643818562) (w 0x26ee29c89ba88db 0x25ca58fc519163d 0x293452244a38946 0x291652d8a5092e7))) (q (q (w 0x12462488243092d 0x16cc32e84a1052d 0x16bc31f820b04a2 0xe41d783ab0116) (w 0x6142be80fd04f2 0x1c0434c821908ae 0xb9c37e8671058a 0x19e4155852b070a)) (q (w 0x1bdc3828aa905fe 0x146c2c6854b0ace 0x114209421986c2 0x28450644978086) (w 0x270e29289c28afb 0x128a492c1cb1249 0x14b44b944a38076 0x283628783f292e7))))) (q (q (q (q (w 0x1ac251ec12b1479 0x10e43e94a518c3e 0x296e48d89428fa7 0x14541e38a7d1451) (w 0x123c2468a869553 0xf6c5158140964f 0x14d4209840f0a16 0x172c2ed80be9667)) (q (w 0x176e1908930817f 0x2c82498c48d07e9 0x1e62590c48703be 0x1340664b3580a6) (w 0x184259cc10f166f 0x2cee28c8487024e 0xb2e0ef83170595 0x2cf61b0831315cd))) (q (q (w 0x137259fc21305f5 0x23925a0c4e104ce 0x13c44cd48e58942 0x10f435588b507d6) (w 0x27d605089f49687 0x230253bc0a914ed 0x6ec3e748c18486 0x139427785648f9f)) (q (w 0x2d1e23c83f0968b 0x19325a4c54b08ad 0x13c40d34a9f953e 0x2dc1754b4b89fe) (w 0x20ba5a6c3030556 0x2d3e3c08829086e 0x6960d684f50349 0x146409481e7168d)))) (q (q (q (w 0x239420e41ad8866 0x1e2c4fc886083cf 0x13d63118616883b 0x16243e788930a7d) (w 0x2c40d548e5832a 0x23f44934b518332 0x207a47ec515083e 0x2540d549278a26)) (q (w 0x8fc2a8896e96a7 0x205a11fc245048e 0x14dc58042458dd2 0x77c4fb8542848f) (w 0x149c3ce46e9862e 0x25bc11f887c92df 0x16244dc8822847f 0x91420d881f047e))) (q (q (w 0x8fe235881b124e 0x2692122c89513a1 0x16fc55e482386d2 0x25be17c8544924f) (w 0x137a3e7c1950f9d 0x8fc40b827b0502 0x9ee09b81a4847f 0x2742140c50d05f5)) (q (w 0x22240d5481786a2 0x11fc1b885689373 0x2af62a8894e93ef 0x22542ca85130f6e) (w 0x1e74293899b0dce 0x8fe40f881b047e 0x21f23cec20705cd 0x8fc3bf47b78a46))))))) (q (q (q (q (q (q (w 0x1dfe1b48568847f 0x29d240dc3050c85 0x18fc104481f8526 0x2b561c28ad494eb) (w 0x2c061d782530761 0x214a5aac1f505b9 0x216c41e8803128a 0x2d6618c880296af)) (q (w 0x2d6e23e84331451 0x2d6a5aec43307d5 0x21b2272c4f109ca 0xd242884b5b864e) (w 0x26f41a088a496bf 0x27b4224820f1142 0x1f611f807c937b 0x5a00cc23f0031))) (q (q (w 0x8fc0074017847e 0x8fe15c8b5a801f 0x1a02581cb0305e1 0x12dc2084b5b8abe) (w 0x2d8e07e80cc96c3 0x2d96020804505ed 0x20025b3c43d0a89 0x18b25b4c441087a)) (q (w 0x1b9c2a2462d8032 0x12dc22484da96d7 0x1d6e25b875a96db 0x2cca5b7c2a51365) (w 0x2dc610784b70892 0x2dce00b8019039d 0x7ee0fe81fb049a 0x2dd622084370ff9)))) (q (q (q (w 0x5c00780190d85 0x5c00c869a96ef 0xca41e0469b801e 0x6e00b801a96f3) (w 0x1ff25bdc1fb07ed 0x20025bec43b085e 0x2df65be8851086a 0x216a375c55d0dd5)) (q (w 0x20e25bfc83d0a5e 0x2dfe5bf85230a4a 0x28d24adc95b10d1 0x298c4e84a358636) (w 0x45624c811494c7 0x3c00b80190d0d 0x2e0e00b86a49703 0x2e162af839f0afd))) (q (q (w 0x2e1e247848d1149 0x21d25c4c2830451 0x157c00c48758aba 0x645c14b8b8aba) (w 0x152c52f4b83801e 0xf44d6873294bf 0x9d450d4b8d8072 0x145421b853c9437)) (q (w 0x1f541c282e6971f 0x214a5c8c1c90396 0x23a42a04b938a3a 0x21525cbca7f172b) (w 0x1bba5ccc5130a2a 0x107c37c4b9b8d32 0x2e7e36384ae973b 0x29b25d0c6f90acd))))) (q (q (q (q (w 0x112c5584a6d8706 0x7d4225822c9747 0xf1c2118aa0974b 0x55e0ab811c974f) (w 0x1c1420184f71475 0x14544144403911e 0x19243764ba98a2e 0x20ba5d5c2250c93)) (q (w 0x1c1452d4b939726 0x2d2c1724a5b911a 0x4dc2158a5b04f6 0x200a172c88f111a) (w 0x2eb64d8885b085a 0x69240dc81b0415 0x69a5d7c0390076 0x4dc3e74ab99572))) (q (q (w 0x282e09b8a0a9763 0x101c44c820515bd 0x15da56fc1370856 0x100a5d9cad915c2) (w 0x7e41fd44038942 0x2ede21b853e976b 0x2ee63d585130f59 0x193c367828b0b61)) (q (w 0x15e2145c9a7095a 0x13a41f849a7958e 0x9dc2bd43ed87da 0x18f410543f184f2) (w 0x2b1e028888889d3 0x1d825ddc4e91359 0x15e24e6c321139a 0xb1a5dec5550706)))) (q (q (q (w 0x139c4c04bbf83ca 0x26b451380ca9303 0x14c2208154944f 0x22ae455891a9783) (w 0x15da05fc039017d 0x223438287cf147a 0x53e02b814e947b 0x2f0e15583010591)) (q (w 0x2f161e384231451 0x79e093847d03cd 0x10025e3c3590acd 0x14f25e4c1c9039a) (w 0x14c0a94bcb862e 0x71c0e683e8979b 0x6bc08b813c979f 0x2f464ea82e8822f))) (q (q (w 0x9d413c8277143d 0x18b250fc80d0556 0x1502316c017001e 0x2ad40d44bd38636) (w 0x2f5e21e815297ab 0x2f663b6843d0ea5 0x2e1243ac53510e9 0xe9c4e64b858a6e)) (q (w 0x2d262c68b48939b 0x286a4b0c52f12c1 0x145c5e14a1b807a 0x2d1e28c8b469787) (w 0x23f22edc5910bb5 0x163418848fd8a46 0x282e2118a0a8623 0x2f2a5edc52114bd)))))) (q (q (q (q (q (w 0x73453d4bcb8a2e 0x100e294840294f7 0x2d0a49fc519127d 0x165c59e4b438a26) (w 0x2aa62118aa8967b 0x1eda54fc513153d 0x14e44de47b78a26 0x1ba628a86e8937b)) (q (w 0x21f2472c52d11c9 0x108c0f3487d8a26 0xb9629582e483cf 0x2cba145c2790515) (w 0xfc45d94b2f8a66 0x282e2988a0a87e3 0x2cf25a1c4791685 0x148c5544b3d8a36))) (q (q (w 0x2a7e2c78a9e9553 0x1ba24dec3271379 0x144c47246e9886a 0x79e0c781e691cb) (w 0x6a256fc53115bd 0x223407d80f91236 0x4cc55c4bb38e0a 0x2ae6382888d094a)) (q (w 0x6542ab81170f9d 0x1efc4d087b4822f 0x641f049a18f82 0x26405f43e1801e) (w 0x12141f4409981f2 0x12b42fd86ce97bb 0x15dc0c1845d022e 0x188438287cf123a)))) (q (q (q (w 0x101208bc195111a 0x1ff22fdc03d0076 0x250a367c429083e 0x2b1a281c3c70a06) (w 0xdc43274ac78096 0x24c61ea893097bf 0x23aa5f0c1e30449 0x1c144468557134e)) (q (w 0x28f62968a3c934f 0xfca5f1c3cd0801 0xab44f14be5891e 0x11dc32b4be786b2) (w 0x6544ba4be98916 0x25d44558ab297d7 0x2dc184838515aa 0x244c5da86a29157))) (q (q (w 0x244e4de885a8d47 0x1b92458c3091161 0x2435249bd95ae 0xd6452346a58022) (w 0xfbc57e83e8948f 0x2472523ca4714f6 0x2072559c19b02b6 0x2fa2526ca4d0a96)) (q (w 0x153c5e34ad58b62 0x14945cb4ad78a36 0xdac245856895fb 0x1f5439988c4972f) (w 0x2f1e2938540976b 0x2e562928b9515c9 0x2b9613a8ae51019 0x1414286890b167d))))) (q (q (q (q (w 0xd444d1490b8736 0x14942438938967f 0x6a49cc7830f0e 0x15742af800f1716) (w 0x2ed64068bb48037 0x3aa5f6c27715c9 0x4c45084bef86c6 0x49c0a64bf1823e)) (q (w 0x5c1f0414d8866 0x2fce15682c887c3 0x2f1a1f0c24d07c1 0xc544244bf58a2e) (w 0x2bdc5344bf78636 0x117c08c83910d12 0x136a08cc33b01f6 0x290a22fc48f0896))) (q (q (w 0x2e3408c4a4395ee 0x221432d81af0362 0x187413b81cd0c46 0x6a44e08b2f0c2e) (w 0xaac16f80b7032a 0xe6c5bc41198606 0xd7c5df4a698542 0x29c28d88f8965f)) (q (w 0x150a5bcc88511f3 0x178406648b39166 0x158c27b8b5c971b 0x150c4498974977f) (w 0xbb419c839097f3 0xd4411f433985d6 0x2f960fd8be497f7 0x1f125fec3091091)))) (q (q (q (w 0x2dc41f4bff8aa2 0x300e24784e29803 0xba2602c52311a9 0x301e27c854f0722) (w 0x2fa4158833305d1 0x1a3460385670aca 0xbaa603c5cb0b62 0xbb20e5c1c90396)) (q (w 0x301e603827504ee 0x2582604c0970db5 0xc2c29185151166 0xa1c14883f092c3) (w 0x2d8e07a8b6287e3 0x149410384290809 0x165417c89da9817 0x303e35683ec981b))) (q (q (w 0x1cc441e8bfd0ed9 0x15a42a88b0697fb 0x107c3434b078ace 0x154449c46878d1e) (w 0x1a3e5cc87750f1e 0x113a49cc30f0f05 0x304620a8419096e 0x304249fc487127d)) (q (w 0x165c5d04c118a6a 0x10e45504c1386d2 0x15ec0bd8ae0982b 0x63c0a64c178aea) (w 0xb9c05d8a1a829b 0x2e440d4c1985d2 0xc041558a7f05ce 0x2e410582ea9037)))))))) (q (q (q (q (q (q (q (w 0xe2c32888830c7e 0x206e18082ab1036 0x29fe120824b0929 0x222c0ac818902e1) (w 0x1c0c2f786131402 0x146424385510ad6 0x14fa60dc10b06d2 0x10cc35588b509ca)) (q (w 0x2d8629a8b60983b 0x6f40d7817f0aed 0x10bc2ca853e837b 0x276619189d8983f) (w 0x2482610c3210a85 0x29c5654c238b12 0x309e47383ec984b 0x14f25f1c49b17c5))) (q (q (w 0x3ec2bc4995932a 0x55a0dfc1bf0362 0x187c0d381af0256 0xb5a0abc1950c4e) (w 0x2284081827f0682 0x14e415c820f11ea 0x1d025fec2fd17fa 0xb7415c82bd03ee)) (q (w 0x1442614c2fd05ae 0x2092615c5390572 0x22545034c2d8cfe 0x1982503c51b110a) (w 0x12042b44c2f8c6a 0x2b0e561856a9863 0x19e4510811505d9 0x10b45e64115816e)))) (q (q (q (w 0x2a605487e69443 0x1f9e0ca8a8d1371 0x82c0268af90c79 0x4dc09981011436) (w 0x22340d58975025e 0xbac36586f10b7e 0x2dc15586e50cf2 0x228c2cb82f895f3)) (q (w 0x2f362a886da85f3 0x269a52cc55714b1 0x64c0a949a78376 0x5d412e83ec8327) (w 0x74c16a425d8912 0x640078017039e 0x183431c424d849a 0x2dca306c1eb02c2))) (q (q (w 0x2f231cc1f703e2 0x2dce0d581a701fa 0x2a82619c46b07e9 0x2caa61ac2e909fa) (w 0x30de60a8b2b890e 0x2d262c68b0f1691 0x247406880d30fe5 0x2e9a3f9c5570362)) (q (w 0x30c2595c5191656 0x220a61cc3690b32 0x194261dc11f024a 0x2b5e2a68b9715ae) (w 0x2e5e2898ae907d5 0x15a25cac3011729 0x22544a44c3d90f2 0x81c08a494991c6))))) (q (q (q (q (w 0xfa208ac5230852 0x30fe28c84790862 0x22544718127127d 0x1f6e3eb87da927f) (w 0x3106246848f001d 0x1592621c5950bcd 0x2daa44ec1b1113a 0x26c25b5c437127e)) (q (w 0x21f2622c41b11da 0x49c60d4c478b12 0x31262438c469837 0x23ba625c36f1785) (w 0x149c43e4c4d86c6 0x4bc0ad811a989f 0x14544ec4c518796 0x315629b858098a7))) (q (q (w 0x16841c981c10951 0x7b4318863b0b66 0x21c05a802304a2 0x26041d78c4d043e) (w 0x33c06482cf146e 0x1c142df88850d32 0x1b9437886e70dde 0x145c29380a717a6)) (q (w 0x1f02043c3630636 0x5e42e741ed8aa2 0xb3e30b897482f3 0x23ca254c36f1349) (w 0x162421b81170dee 0x149c2a881bb1892 0x173e1928246822f 0x18ee0d5814b0195)))) (q (q (q (w 0x310c2b38bfb109d 0x1ffc0f685950a26 0xc6c19188391056 0x1b9c44a8769061e) (w 0x216c29387891336 0xc9416b4bfb8f4e 0x159c41583510572 0x22542ca85131136)) (q (w 0x149c3c4899b0dce 0x310e0f687a710b6 0x315e05a81050191 0x2bd2621cc430f81) (w 0x82c50d863d0266 0x140415989b898b3 0x32c0248c5905d6 0x149c5418c570dae))) (q (q (w 0x1f9c3e049b9816e 0x149c3c488130fc2 0x1e9c3b480b710b6 0x2cde0848b3698b3) (w 0x26e404f80a518b2 0x2fec6218839016e 0x1da440987e10e7e 0x1b9433c888d0b2a)) (q (w 0x1e244cd86f10b7e 0x26e63d3885b0a4e 0x14dc1cd890b0b05 0x1e9c0dd87c09217) (w 0xc8c3ff8a6910be 0x216c3b4830f1072 0x159c22e8bde97f7 0x225448e857715e2)))))) (q (q (q (q (q (w 0x1b9c09986210e0a 0x149c29f88e50dca 0x11760ca85890a26 0x11741b9841b1365) (w 0x217c5fd87c11492 0x1ffc0f682a114d2 0xc6c19188391056 0x1e9c3f082fd061e)) (q (w 0x21643c4885b0ed2 0x26744d84a499372 0x15dc24c845d0836 0x16242a086e50e0a) (w 0x1e9c29387890fc2 0x26e442c885b0a26 0x7b63e081ed1492 0x22340d480ad1215))) (q (q (w 0x29a43ff89f30dca 0x149c3c481ed10be 0x26e442c885b0a26 0x1e9c3e081951492) (w 0x16fc05380ca83db 0x14c4f9882b0de2 0x84c3ff80ad0b9e 0x6ec42f8a691216)) (q (w 0x1e243b487c103da 0x216c28987a70a4e 0x7b652489b910b2 0x20ac22ec32b1749) (w 0x26c442782a10232 0x22343728543086e 0xe9c293878912ea 0x4662a881950a26)))) (q (q (q (w 0x18ea22ec2a108b9 0x19b433b888d0b7e 0x117441588f9014e 0x1e2421b89b1109e) (w 0x26e442c885b0a4e 0x20e405b82151492 0x173e3d3876903da 0x172c50d868d0671)) (q (w 0x2dc59b87888673 0x1da452481ed1072 0x2943f3463b8f4e 0xce402980cb013e) (w 0x223433c85bf0c76 0x173c2a186e50de2 0x65408c81b70372 0x1e2440987e10e7e))) (q (q (w 0x216c28983a70a4e 0x85452489b910b2 0x1da40f68839016e 0x1f0208cc7c10f4e) (w 0x1504372888d11d6 0x20e405b81190b12 0x1da42898a4903da 0x4663d3885b0a4e)) (q (w 0x21720f6c0d30af9 0x27c3f341198232 0x17d45008a1312fe 0x238c3098437024e) (w 0x1b9444689550dce 0x1bc42df8abb0a4e 0x145421b8c208673 0x144c4c687c08afb))))) (q (q (q (q (w 0x228c37388950b2e 0x464422832110ba 0x1e9c42d85270ed2 0x173e2ab88c68233) (w 0xea20e0c1c11571 0x12043ef463b831e 0x1da622589148e7f 0x23c23c4c54f17cd)) (q (w 0x1abc5df47a786c2 0x20c11346af8e02 0x1f0623c887c8107 0x1ede21285950f6d) (w 0x1d323f0c43b1795 0x10943a247ff8a26 0x8cc48f82a10232 0xc5c39a87390e52))) (q (q (w 0xfc02083010626 0x106c17e80450086 0x204e2e7899e807f 0xe6c382882b8ea2) (w 0x14fc17986e506fe 0xc4c01f87350e72 0x104008869f0602 0x1d402280130012)) (q (w 0x1c74293807900ee 0x1a1a01fc2fd0ffe 0x24008841b1562 0x1c1440948398026) (w 0x20e429f88138dca 0x23d429b837f0ea2 0xae445d82f30e52 0x4435287410646)))) (q (q (q (w 0x11400980090082 0x149c03c807700ea 0xfc17e87ff0e3a 0x20e625b8418807f) (w 0x44466898d0e99 0x4436180130012 0x211637388950012 0x2112087c10f0765)) (q (w 0x542422c5410026 0x14c5e0893b02f2 0x213e02989fa82f3 0x21656e808502a1) (w 0x149c3ff803f1089 0x2f1c38e48458e3a 0x1d3242cc03f0ffe 0x216437388cd1622))) (q (q (w 0x216e00980090022 0xdfc3a8881310b1 0xc945b282f30a6e 0x149c02280410572) (w 0x216c46888450e3a 0x1d4603a807900ee 0x1dc38e85271055 0x1b94382807500f2)) (q (w 0x2cdc38c407590b2 0x6044668a8d180e 0xba443985010356 0x2400880750ade) (w 0x1ffc2938723006a 0x19e444683a7007e 0x225437885bf0dca 0x1a9405b88590dce))))))) (q (q (q (q (q (q (w 0x1cd438e8013108a 0xdc446140358ea2 0x153457885670722 0x23344758551151a) (w 0x1cac00980090022 0x33201fc71d0e46 0xfc01a407581d2 0x22341d387ff0a4e)) (q (w 0x216437388950dca 0x4c42286a5016e 0x1d343a887350e3a 0xfe1ac8bf2806b) (w 0x125a03bc48d09b5 0x4420d8687096e 0x1c6203cc0130012 0x6063a68513178a))) (q (q (w 0xf141858a8b13e5 0x106439a8729024e 0x1d6c224873d00f2 0x23fc29a84b7139e) (w 0x1c7429380450086 0x442c486850a26 0x165c39c80130012 0xd43a685950e8a)) (q (w 0xbf41238740892f 0x442c48685008a 0x165c39c80130012 0x20e2123c0350e9a) (w 0x162434280450086 0x1d1400980090022 0x142c01a874d0b2a 0x29f40c040438a0a)))) (q (q (q (w 0x149c39e8079090e 0x162434285130e3a 0x1d1400980090022 0x1e601a874d0b2a) (w 0x242a0c0c42b0e31 0x442c486850082 0x165c39c80130012 0x1c52020c0350e9a)) (q (w 0x1a7a343c71d0cfe 0x1ca422e86a511f2 0x1c6402087350d0e 0x1e42a186e7110a) (w 0x144c38e8527008a 0x16543a285970e72 0x44009874d006a 0x10608c81810012))) (q (q (w 0x1cf424384970e31 0x11402088ff0086 0x2400885890d0a 0x1d342ca87450026) (w 0x14ea004c247006a 0x111408c401187fa 0xd61fe82128027 0x852020c3fd0985)) (q (w 0xf4c08c404387fa 0x1e61ec8118808b 0x4620c0c3fd07b9 0x103c08c4213896e) (w 0x91e20a8118842b 0x4621e9c4110231 0x106408c43d98826 0x103e224811887bb))))) (q (q (q (q (w 0x1132208c4470231 0x14e408c441387fa 0x106629a8118882b 0x462206c40d0231) (w 0x12cc08c43db87b6 0x111e25e8118888b 0x462224c4bf0231 0x12e408c440b8816)) (q (w 0x83e1078118889b 0x46222ec8f50231 0x24d408c4497928a 0x12de4c881188967) (w 0x46225cc98f0231 0xff44d844bd9392 0x130e3d98118897f 0x462236c46d0231))) (q (q (w 0x169408c453593a6 0x14ee51881188a73 0x4622d2c8350231 0x1c8408c468591fe) (w 0x1a7e4b681188d0f 0x462352c9b70231 0x24a408c471593da 0x1c764e781188e33)) (q (w 0x462390ca030231 0x2c2c08c47239456 0x1cae4dd81188e53 0x46239acb330231) (w 0x2db408c473996e2 0x1d1648181188e7b 0x256a3a6c8750231 0xff45bf475187fa)))) (q (q (q (w 0x1ece1fe8bac8eb7 0x4623ffc92f0231 0x2d8408c4813947a 0x20d660881189057) (w 0x46241ccc2b0231 0xff4622411997fa 0x26004874887fb 0x25f23a4c5950fc1)) (q (w 0x15aa3f0c4fb0a02 0x144c29f48459302 0xbda42cc5210b12 0xc9c17842f79606) (w 0xe2452783ae90b7 0x14c3ed80ca90bb 0x1f6e30285bf1506 0x150a42fc20914cd))) (q (q (w 0x242243ac5170636 0x230e1b48597187a 0x161a463c30b12ad 0x145c2cb83610626) (w 0x1f6004807c8b0f 0x74a379c0090de5 0x2412441d38012 0x75600481d48493)) (q (w 0x269a0e7c009039d 0x2431c48cd8012 0x83c5a6883a8013 0x2cc0654639840a) (w 0x234605b88ea8167 0x14d246ac9ef11a9 0x1b2a47ac41b083e 0x4244bf45718ae2)))))) (q (q (q (q (q (w 0x1fca47fc0cf0196 0xc9c22e49039566 0x247e109857e9217 0x236e28b88db0a85) (w 0x2c82494c4410a8d 0x1f34551492f86de 0x11428847cd832a 0x2ac416982da926b)) (q (w 0x11441542d383ea 0x16244e8493b8026 0x59e0b381b2928b 0x1b9a4adc5510f79) (w 0x25f65c7896d927e 0x212442187971891 0x15924c7c84b0a96 0x212c424851312b6))) (q (q (w 0x26762af86869323 0x267e0228a3316ee 0x123c5bb8b850421 0x12dc29a848d133e) (w 0x12de00980450426 0x2124289895b0ad5 0x6545e6495b9096 0x253c43c8748933f)) (q (w 0x1d262a885130b2a 0x209a43cc20f05ed 0x1fec4218bd30966 0x1bf421d842f116a) (w 0x15444a787b710fa 0x165424087650a26 0x149c3de884b1092 0x211e3d188471092)))) (q (q (q (w 0x13bc27b8a8b0a79 0x7ac617829490fb 0x23d408c494f84a2 0x1e8c293853f083e) (w 0x1bf44218a7f116a 0xb642b481f50012 0x30a415c83511182 0x144c17e87310df6)) (q (w 0x46642588471092 0x23d642485270f45 0x150437388951321 0x2124289811911ea) (w 0x112c16941199096 0x1ef41a887cd0ff6 0x1d9440787d912b6 0x1b94310888d108e))) (q (q (w 0x1b9c44a86f10c0a 0x1e8c4238785096e 0x150c21584b685a7 0x144c47a878505a6) (w 0x1f36423884b1092 0x1e8c29387970a85 0x256e42588490a26 0xaf40f5801d0d85)) (q (w 0xcbc16d8635042e 0xdc41ae81d70ca2 0x25241f68a0506a2 0x238c3c28797024e) (w 0x1f34421895b0dce 0xb04289880f0fb2 0x212408c8589109a 0x6042d2432f9096))))) (q (q (q (q (w 0x7d400489bf04e2 0xae429b88c105b2 0x1bec191830f1852 0x213419782fd0e62) (w 0x212442581190b12 0x27a400441198eca 0x14dc16b82d91182 0xbf439886fb0572)) (q (w 0x14342c041819092 0x28141ae8a3e84e3 0x2524084810512aa 0x1b9c19c888d11c6) (w 0x1e8c29385430dca 0x12e45c587bd049e 0x2aa420c821304e2 0x1f643c28797024e))) (q (q (w 0x1d944248513101e 0x60442381191096 0x107c62441819086 0x263a138c5210a96) (w 0x21240c0884d0a42 0x1a14611884c8303 0x22543258225040a 0x11044f986e70dde)) (q (w 0x1bec3c281d700a6 0x4c25983f70ff6 0x1d9442588490a26 0xcbe47a83d7108e) (w 0x23b219cc54b188d 0xb4c42644b98896 0x27cc19783fd0672 0xf5c25c86fb0ff6)))) (q (q (q (w 0x23d43c288470232 0x212442585130302 0x5440b48a208233 0x14c4f986f10c0a) (w 0x212c28987fb0df6 0x4dc3b288490856 0x7d422583fa8303 0x11ac423818105a7)) (q (w 0x212c243884311ea 0x1a7c3d181190f0a 0x46423584871086 0x1fea08cc8471096) (w 0x4c20788431642 0x2fdc423884b0836 0x2bbc2d241818eca 0x212424384371642))) (q (q (w 0x212c1b7876517ee 0x60425b87351086 0x21341b785510426 0x1e1442587bd0952) (w 0x4644138bf71092 0x21120c0c8470eca 0x2554541803f15aa 0x16fc4428895151a)) (q (w 0x1b9437886e7111a 0x149c0c0842b0a86 0x203c3ec87370f46 0x21243c28bf70a26) (w 0xdbc3b280a70f7a 0x4664258119104e 0x11540a9804d0b5d 0x22141b788448303)))))))))) (q (q (q (q (q (w 0x1143b4432f912a 0xb3427e8c3e87fb 0x4dc47242cd83be 0x16242ba44b78856) (w 0x55e0dd81568aeb 0xeca2d2c1bb1025 0x1002142c28506ca 0x1e72200c27504f2)) (q (w 0xc8c4ab46c38616 0x20742c48a4c8df7 0x1fd4534880c8e63 0xc4c48b83010232) (w 0x1b0c47488c68e6b 0xb9c27e84008d87 0x191439bc679111e 0x9cc029842d044e))) (q (q (w 0x1aca3b2c27704ea 0x162c45b4785878e 0x9dc13c82730a96 0x89c32485428f2f) (w 0x1e8e220832300a6 0x1ef61b085971281 0x91a3e6c6490441 0x9f23ecc415041e)) (q (w 0x9f600c8017001e 0xc4c4868b9b1281 0x203e1378ac88ff7 0x462195c32b0231) (w 0xdd408c429b8536 0xa7e14f811886eb 0x4621cdc39b0231 0xe6408c4397872e)))) (q (q (q (w 0xe761ce81188733 0x4621dac3b50231 0xa8c08c42a18542 0xee61dc81188547) (w 0x4621dbc3b70231 0xc9408c43298652 0xdce1b98118864b 0x4621cac3950231)) (q (w 0xeec08c43c38786 0xef61de81188777 0x4621dfc3bf0231 0xe9c1bb41198782) (w 0x9fe1d3827e86ef 0x1d421bcc3a706f1 0x162c58643a78a52 0x117e14e845e8783))) (q (q (w 0x29622e7c52d0b9d 0x10844b047518a5a 0x209e29788c69027 0x2eca3cec52f0f39) (w 0x14cc45548438a5a 0x21261208be4908f 0x3142425c5191291 0x14b40e0484d8246)) (q (w 0x213e216884e8383 0x1b0a43ec4e710f9 0x146461b46c38a5e 0x6fe2ab81be9157) (w 0x31220dec5570379 0xc3408a48b78a96 0x22762a8889c822b 0x14d2357c4790d5d))))) (q (q (q (w 0x14c428148c18026 0x231e2998c188a07 0x291a043c10b010d 0xe6c2bf48e58a32) (w 0x9dc13a8b9491d3 0x19245e548f58a2e 0x9cc21a81df0442 0x2ed2324c31704ea)) (q (w 0x9d439b49418736 0x1f3239bc52f04ee 0x9d413985470646 0x14dc1cd8a888a8f) (w 0x10ec10787f48f9b 0x83c42d4949884a 0x75c2a3875e92af 0xae410787f505b2))) (q (q (w 0x252440e8595064a 0x1e122a3c8151032 0x9e413a827308f2 0x2cb424f4785903a) (w 0x151c01a85230f0a 0x1bc03588a11292 0x8ec11c823700e2 0x20642ca83250572)) (q (w 0x1e5a24fc81d102a 0x14dc21288210902 0x206424f851f082a 0x1df224fc815103a) (w 0x151e25987f5087e 0x151e2a384251031 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,990908474844979241),(2,102762716471831098466869268),(3,14794586003383372529668),(4,1053962173867958469),(7,128657491853445),(8,139654554370151),(9,132506789388390),(11,128657491853459),(12,128657491853475),(13,1148555909796561008),(16,10920940892388331929605),(22,1878047778756960261),(26,13423403111),(31,102763306875729497698246676),(32,1144045712696524903),(33,14362927207),(34,15369789542),(42,9740061028098951421956),(43,9740205143287027277828),(44,9664798852),(45,13422895236),(46,13422952585),(57,14942214005766452543494),(58,84628238863752264786550792),(59,8892402629447505453264),(60,15772442726),(62,11678236816),(65,812120101089506725772310880273),(66,49183890307792841106999834611372294161),(67,174244678465437886873655294779024012943366),(68,84628054220671142089334792),(71,15827743304542046003208),(76,25994783057009696403808272),(77,130869245464505973024653331),(78,117108324352147),(84,102762089264516543759458309),(87,316949223900406283800890515475),(89,84628054391807927929430024),(94,10256777031044749778962),(95,212949262803023434589264822288),(96,10604437650),(97,14362591383),(135,871548476862218111511825686545),(137,10920940892388331905032),(138,1022615545935300524109549985817),(139,314474553374966072063935602743),(140,122060287901792),(141,124825206662251983023669283),(150,421969742677092898114105378711087295365124),(158,10847144907794660253730),(159,10847144912193109418018),(160,11678310562),(161,421996660355358394052522362193109764456468),(166,1333127618886967334),(167,402938189067800919618494819228475361198084),(171,1072124384344158136871130980407),(179,94905178336227173677178906),(183,742854090684827965436595552268),(188,3300675003329830372354129167358101015073333264),(192,27038940035551093305120939767898747064441079218182),(201,89464680084040121072099336),(206,1032478869355459468289701797907),(210,1396149973036613654),(214,107599010140682712871411717),(218,11585104749882079698967),(222,945881095413808783310612480047),(223,945881095413808783310612480031),(224,124826313813712610708021289),(229,12618104419557713666070),(231,108312768168068),(232,109412279795844),(233,116009349562500),(234,124805442584708),(243,38690312223142541911695401),(244,11953940565911115726917),(245,11953868503918762827780),(246,15237393443291700338707),(247,11953940565911115702276),(253,1053968221517553861),(255,1026937276964864197),(256,1026932878649892996),(257,1026937276964839561),(260,179226167279687),(261,179227241021511),(262,179227241136199),(263,118210990497894),(264,14362935495),(265,140203907735654),(266,9076870068534930620518),(268,572025878663061589),(273,6653437523477205392514944128811016),(277,72846562344937562421387461),(286,14942340130748496445506),(287,1031445275377049801),(290,15385161088053447393372),(291,9076843043636752203878),(292,129203489095812),(294,8634067138275356352716),(302,107605466460576114031329316),(304,128452353245149422426816524),(310,125909249663117),(312,572025880273805413),(317,11437445230550092947478),(318,128657491853391),(319,1144036915529629793),(320,9261373532570748764310),(322,871548477895258297637496496160),(325,18445188629502782599727253331441336326),(330,12396644407632368042000),(331,12396716465226405969936),(332,12396716473473078755344),(333,114912724066400),(335,132505178579040),(336,132505178546272),(337,114912455172192),(339,8658067514),(347,14647120165776485146642),(353,107598235323379625314517013),(355,12544200349672429617172),(357,7221379654700699738004498948890644),(358,59157542141214070751696524022722928660),(359,15348082916582480035865),(361,1085497267938042057),(370,8376952117346056291189497501507625),(377,999917878962077846),(379,9076770979996205891730),(380,309521886523486869286535528536),(386,15089733908562725355524),(392,1711437685778710625),(402,119311441764448),(404,119311441666144),(405,119311307448416),(407,126035128903320455160176660),(412,4686036011204020633704),(415,124826092304153396034289690),(427,106390195064580722116984864),(435,106390195001530327132381216),(441,121510733455456),(442,121510330736736),(443,14832795745),(444,121510666272865),(446,8892393618949312946372),(448,58492968715569064226871214046093844549),(454,10920940896237092413475),(455,12913153249393756520478),(456,12913288357932669026334),(457,12913288357382577635358),(458,122610245099616),(459,140202699612256),(460,122610244640864),(461,140202699579488),(462,140202699120736),(465,13503584176538450182190),(466,1144036915530088606),(467,17046626407),(468,10920940892388331823109),(474,122610379268192),(475,122610110832736),(476,121510599204960),(477,999920078052524128),(478,122060556402784),(479,122060556337248),(480,1711437685778686053),(481,120960776274016),(488,14905446649199623692322),(489,9076870068534930358374),(492,1071984267951915110),(493,15235047526),(494,9076870065234516426854),(496,1126035162478100684),(497,12544182333624384331796),(499,65305546110558776927524043133746167844),(502,13134568226422339960868),(504,34894779011851063932903739518741833777086132895750),(510,8892393618948440531046),(512,13208400238713586335823),(513,1022577162761933733861903810598),(517,131407277252710),(518,135805323763814),(519,132506789159014),(520,128108474212454),(521,128108407095399),(522,16577650790),(523,138003206545613),(524,17114783846),(526,131956697071721),(546,132507192090726),(547,140203773485158),(548,140203772993638),(550,132507191599206),(554,65968943141580608564037695745023950854),(555,115457138711704185225273406),(558,7969961829224621981798),(559,1085498367449604297),(560,1022576860345988873118645239867),(566,6288114014423219002721822799487001),(567,14020102025498824941675),(573,93696104717477774434230294),(584,16108069092),(587,1031442525658071142),(591,8855437072709655986255),(593,4103511359879034376755541690397597659153285136),(596,572025880273682517),(598,13503521126143666995246),(599,13503584177088541573166),(600,13134626772667739963428),(601,125908377215078),(603,38388007003775087405359145),(604,1085493419446018249),(606,1148550410090913894),(607,109959283810407),(608,1144046262788374702),(609,1148547113166618726),(626,1603346895869878313),(628,215511124738119),(634,2580791),(641,2474741204868184466654189828063273),(666,1148550411970216038),(668,129757741654118),(669,1062975419899781222),(674,1693423836756508760),(675,1031441420240363599),(678,1711438235534524523),(684,254443782598804386995916655380211666936254822057410576),(685,1022641235424445851597449682964),(692,1711438235534458972),(694,38690238400128652954697753),(696,846789979414747534445165076505),(698,945824578021038818609528160350),(701,14093889002892771967038),(702,113643491687321268010688537),(706,17114710238),(707,4612231018860734324821),(719,14351864145614343290884),(720,14352044320389790793794),(721,14499438098204019703812),(722,68626385329631267509746511711729836087),(723,119988322720105807885680644),(724,14647012050793696116740),(725,124521868339641412000743429),(726,14794766178158820032578),(727,14610172612439680614406),(728,15089787958356128956422),(729,14351918195407746891782),(730,124824616366432827151122451),(731,299612925305010673274476331028),(732,4464621025928092917792),(733,3481897),(734,3514709),(735,3547417),(737,3252489),(738,128451984121095870547787811),(739,14462598659850004201478),(740,126034501605920164077404172),(741,14794640053176776130566),(742,14757800630218742456338),(743,14093889002891697938487),(744,14499618279578013556770),(745,15053020601789300105250),(746,1261056276323049479),(748,3252503),(749,13872523567110497771545),(750,3350807),(753,2892057),(754,3514649),(755,14020102025499227594853),(756,3219739),(758,3416349),(759,3547421),(760,126035018231867610875183154),(761,127243944051482240049889330),(762,107598678076773038303813667),(763,3252519),(765,13208400238713586335751),(768,3088681),(770,3547433),(771,3219755),(774,17613974854745491238333836469593194500),(776,316950433490448338454640361484),(777,3547437),(778,2393542227302386202213211216969736),(780,3449143),(783,3547447),(784,3383611),(785,3416379),(787,3547451),(789,311984466277949301900057903110),(790,1053962173263970376),(791,3187015),(793,3219781),(794,3252549),(795,3318085),(796,56829365095822074173724258112700342297),(797,10920981455571303735301),(799,3252551),(800,3285319),(804,38690090871214258373910601),(805,3514697),(806,13872523567110497902696),(807,277332120402588647808542720046),(808,14610298737421724516418),(809,170432221560839),(810,3481959),(811,15053020595190753755202),(812,3481969),(813,3514711),(817,12544308438262711230531),(818,3318097),(820,14499618272979467206722),(821,3252585),(823,113945981428162206223736900),(824,3449173),(825,19275996696640531701791573239889805380),(826,38690238400123704951062553),(828,3383639),(830,3449175),(831,3800421132487614603289),(832,128657491853352),(834,1148550411500175462),(835,140204511731814),(839,8412679138308677894184),(843,115154907193743536816980016),(844,3514721),(845,1053962173935091798),(847,132506990714982),(848,128657491853366),(849,8707908163812029775992),(850,9076883580983482564710),(852,255045572327589054522597621764),(853,3449189),(854,3121509),(855,8681188260796184015344349456179236),(857,21270041536699583187071434083579592774),(859,3449191),(860,89070240825468),(865,36574286151890077655646281),(866,13872514559910437724247),(869,12617996332616766644249),(871,1026930674324283495),(872,115154907256795580531720251),(875,38690090668519285766406164),(876,4464580490782332067860),(877,124826092412252981700476978),(878,4686036011203349413976),(879,13872528070710125191209),(880,1053962173800874068),(881,130306423800013),(884,36574359961388218787110948),(885,1148553160682152146),(889,8191327264458147430550),(890,109959283744857),(892,115154907229776732419326040),(893,113643491687329514750812185),(898,3383679),(899,117661166936153),(906,1085496717242605670),(908,1031442525658038374),(910,1148550411701502054),(912,8781695138458540515430),(913,140204511191142),(914,1144024264971591769),(916,9076883580981200863334),(917,4259758152510924064703371286466590236755279974),(918,109959283679286),(919,119686534117683002794442758),(920,1720444884765032527),(922,931007987455482035047766859855),(923,15237479035876091289679),(924,1148550410560675942),(926,9408924974858399981670),(927,111225898334040836526440489),(928,7895936126960530301017),(930,1062977070777794662),(932,37783396506509883562598459),(934,17114685542),(936,14093889002892771680311),(941,14362271847),(946,292184982358223635153512898585),(948,8892393618949313044681),(956,138003475005653),(959,1711438235534458977),(964,4722929482856751865876),(974,103366958029716727928602697),(977,299617157098745611293919879193),(979,114852675792886372848279611),(985,109958210052137),(987,4612235524109964771431),(990,106390084357094681894101071),(992,316950433490470861954697986149),(998,1148550411902967904),(999,1396185707433091110),(1001,10920927395333814951944),(1003,10920940896236622602248),(1004,8560307181928007909478),(1005,589386341256055808457719512099081834102788),(1007,111225898279994892218925097),(1008,37782916774056632907096084),(1009,93998336303003415255498774),(1011,3456776132010745013923110694575492904293367812),(1013,314463368523481624088825462792),(1015,1582191373794258791633498526580740),(1017,427415755929323171560023963161679183790084),(1021,38690090871212059820466255),(1023,9076883580983482826854),(1029,106390194929469984315006999),(1031,127558718562509),(1033,4464575992130506924070),(1035,14020520861914176135284),(1037,17174928946306447633972524084667824116976781862069848273633284),(1039,106390195001530327400906769),(1041,572025880273756248),(1043,13872496542763081982025),(1045,9408924972660584398950),(1050,77077433733653701680480358),(1052,1126024166086713446),(1057,124826313813684573161381915),(1058,7708157486397560813708492415868948),(1059,38690312137559852588654617),(1060,72846414752968926645887181),(1061,126035128867289459990429732),(1062,124825317383255969558241315),(1063,89464311009554755215458329),(1068,1693423287269269608),(1069,74357129229059453252870342),(1070,63477776523861256272513163484960849951),(1071,7261909810680061145029287881261091),(1078,8449599696438547857609),(1079,117655865139289),(1080,106390194929469434559651872),(1081,846844682090604492249562013718),(1082,13872496543862660702233),(1083,14056995511447355031640),(1084,74356907868128918866378854),(1085,14056995511447355031656),(1086,316949828990609012000148881444),(1087,14020102025498824900667),(1088,1067478470845169868),(1089,2150158270771006118228631549427716),(1090,3416405),(1091,38690238463182896901144617),(1092,1582191373794258791636246970105860),(1093,386576056526328996030301003998396661497862),(1094,3383607),(1095,3383655),(1096,35062907538965853551124521),(1097,3088695),(1098,3416445),(1099,106390195055573523063570457),(1100,886458763938104537794700689430),(1101,1711438235534270523),(1102,316950433269051355485077651482),(1103,2793753),(1104,9076798002144061595846),(1105,13872514559911377248344),(1106,128657491853432),(1107,886400735498763035597200613417),(1108,108203177889075699699343401),(1109,37783433323428591448956969),(1110,9076798002144061595798),(1111,115460643597584540124495982),(1112,871548477969045276132028710937),(1113,13245307245357341409368),(1114,3449209),(1115,4686036011204020600933),(1116,3121521),(1117,9076770979996407218326),(1118,8412688192243150422148),(1119,2596457951153752739106110466359328),(1120,1148550411970191462),(1121,37783396506511534373740631),(1122,2150158270771006118235229424582662),(1123,56826565858344053000806811550511120400),(1124,2548009),(1125,21270224100671354205007912149505785888),(1126,68625776815248363576988058394577821751),(1127,38690238463192243219791896),(1128,11437553330685313736729),(1129,1022438076189417668),(1130,115759370139584047006752871),(1131,113643749955258445950804053),(1132,113945538557683450266665028),(1133,299617156656059788919784898580),(1134,15348236069760230293592),(1135,36574359943371621254332436),(1136,9408839395470833500310),(1137,3416421),(1138,2182528079817193615768989173198098383392700791180299911172),(1139,3088741),(1140,9408965512754617835616),(1141,1396185707433091094),(1142,1044961022799683785),(1143,106390194929469984315408409),(1144,14020102025498824769595),(1145,1711438235668815973),(1146,576527278596071503),(1147,125733008151404737698005080),(1148,1531292598621872153),(1149,10330613570576129925140),(1150,4722911477805097984036),(1151,381130874041596086948024738757480764473348),(1152,1022575349041176433238810968114),(1153,52174774893716207465823237689426624516),(1154,314474553190503138224532578359),(1155,4807418863131162793482856345837588),(1156,113643749955258445950885975),(1157,7933059333877948137574),(1158,13872528070710259359829),(1159,111225898279994892218408969),(1160,2576083919175749542257884496314388),(1161,72845935061053018760740966),(1162,8707908163813708046537),(1163,1693419987257696329),(1164,3121493),(1165,14093889002891697963059),(1166,11585127269531094761514),(1167,9408965512754819219558),(1168,14020102026598940573804),(1169,911162558709718157058575302673),(1170,25692736069540179337207812),(1171,15975317265376516161544),(1172,13872528070707239002137),(1173,1085496718383685828),(1174,14056950439162633568278),(1175,37783433336941039330173001),(1176,132506923630821),(1177,886458763938104537795170590761),(1178,1126035162142490726),(1179,8449599696438547857613),(1180,963836846683783193),(1181,1148550411499913318),(1182,287234733911821991750637264932),(1183,15385161086952526356521),(1184,42373665605458113640286044282482311184),(1185,11437445230550093021225),(1186,14020097521899533140060),(1187,114852675792889672456904781),(1189,1044961022799585413),(1190,3088665),(1191,29017319088586640263872516),(1192,14757827656764711682078),(1193,9261256435132012273865),(1194,11437512782895236112425),(1195,74357129229059453252870246),(1196,13134590742770135670820),(1198,84628054328766330044620820),(1199,84627943648301887787311124),(1201,3726679198787327827993),(1202,7221379649562506678158901750562836),(1203,99136086609449551411879961),(1204,316950433490448332410413842464),(1205,17046642807),(1206,13909421561055762227241),(1207,316950433490470860854582280280),(1208,11474419814281224454232),(1209,34894779011851728546941248778129192442921580888070),(1210,11437373172956055093273),(1211,2596457949340253378764817906139184),(1212,316950433490434823809615339568),(1213,38690238310050062934695961),(1214,316950433453563855311009939497),(1215,1582191373794443236556237485244420),(1216,12544339963460102823956),(1217,102763306790159455309414420),(1218,51510160895823749418672850371321397252),(1219,37782916828106975730884644),(1220,120960709206217),(1221,1112510068736827588),(1222,14020102025498824810555),(1225,84628054247692739853574152),(1226,111528129770932844895207512),(1227,84628054391824420939399176),(1228,103367511454560235954036806),(1229,13872514559911377379369),(1230,140203907571814),(1231,1022576255735541137062188507191),(1232,6124778454614916268090),(1233,316950433490470861954899214424),(1234,572025880273715288),(1236,911162558709718157058575507504),(1237,131956697178221),(1238,103367511405016791560798230),(1239,126035239624308497970798660),(1241,72846340916446987921522889),(1242,1085497817693896762),(1246,113945612425733335698653254),(1247,9076793500193768792262),(1248,28412966877252667945926681),(1249,4722911469007931088964),(1250,11437661434118532382758),(1251,8560262142083443769353),(1253,14362288247),(1254,116556353511513),(1256,14020102026598940573788),(1258,2576128491667288936085706539925510),(1259,13909408048608418037852),(1260,113643491687329514616594457),(1261,113643749955257346237980760),(1262,132507124867277),(1263,113945981428178700777390172),(1264,13872523567110497902633),(1265,316950433490340241070950596628),(1266,1144046255405506681),(1267,1148555360443539675),(1269,117655865073749),(1271,3137913),(1272,2150187987981889525463080228667396),(1273,113643491687329513744179241),(1274,102762974726248130400165907),(1275,1711438235534499917),(1276,1080989263015518249),(1278,135805525598404),(1279,93696104843578564000661529),(1280,1351139264590807057),(1282,13134604256868827963433),(1283,126035239624308497970798612),(1284,9408839395470833500358),(1285,13208364209366676987945),(1286,1062977070777917636),(1287,89464347758918368374235141),(1288,15237474508083852247075),(1289,3122224120148755144278218918196238449356472324),(1290,84628386437713650757304337),(1291,2576128492272047016320048250077190),(1292,13208332683067693391913),(1294,115457138711704186299146302),(1295,64682254287889759283617871),(1296,89464311009550906924777497),(1297,1026938368556343333),(1298,12544308441011288948761),(1299,2393542236975084175330592359088136),(1300,107598678076773038304280617),(1302,2271892346101135253292025345753104),(1303,945824880326280696912057032766),(1305,1085493419445952713),(1306,954873080286224409),(1307,102762974748767778006278164),(1308,107598678099292685909925924),(1309,115457138711704186299146334),(1312,628911625031406149845175746576),(1313,4382559234806134603776467419316554896494444550),(1314,254428802028591282491371421251298301037893019624325124),(1317,15237560108917600051250),(1318,1720445434923499599),(1319,115457138711704186634117151),(1320,2924855),(1321,15237582615369187237914),(1322,314474553190503139324984098864),(1323,76775681867033674294935624),(1325,1022577162761888692365320183849),(1326,58160621122086417846642413886219993108),(1327,4686036011204020543573),(1328,102762974708232082422341652),(1329,2596462903820604222816884802338884),(1330,118779396932022974044848134),(1333,10920981455571303841800),(1334,871548477969045275582340440096),(1335,15237560108917600051259),(1336,89464347903035205851840537),(1337,14056833363716612849684),(1338,218258830065735),(1339,1032473428561955796012945842181),(1340,118479416146543790589607942),(1341,250093812170447533423001124868),(1343,15906668763),(1344,1080992568060772464),(1345,10330573020586223763473),(1346,10920940888539705516040),(1347,128657491853436),(1348,1148553161084854494),(1350,11437512782895235981337),(1351,72543998533322627097477192),(1352,107598678076774687773073476),(1353,84628054148616846921859080),(1354,10920972448372451778596),(1355,316950433490448341207177887785),(1356,59157542118928731860879056489618776132),(1357,14462751817976563679278),(1358,7221379650771432515789579843346473),(1359,4686036011203685089384),(1360,13134644787616005505065),(1361,421999318507089066469463952976256583409689),(1362,38690238310050061995171865),(1363,2596457951153752811172501671182416),(1364,4464598511229095051305),(1365,299612925046751739997659119641),(1366,2454463750953957205017653802631204),(1367,9261373532570816012486),(1368,1044961022128595145),(1369,1414200106143932451),(1370,14499438109751106387972),(1371,4280153588490136117289),(1373,10330573020586693566469),(1374,14020102025498824941627),(1375,212947450041573385342862540804),(1376,3456776133339972999802994985281808532812906500),(1377,2535603293493636245479785067331634),(1378,958522),(1379,1582208708279871308746537518120969),(1381,10330613578273650843668),(1382,13909281920875782938644),(1383,2793783),(1384,111225898279995991730724912),(1385,886400735498763035597200875593),(1387,980563363789814064092149301314),(1388,2576145827663652890332513010057222),(1389,116006530498644),(1390,2454463750953809558977229491585060),(1391,59489240908062784699889769356160589865),(1392,2576170576490284032236265043787782),(1393,990910679707459780),(1394,103371053314990781107970127),(1395,21270183535853054370894114311654572120),(1396,316950433453518819314602049624),(1397,2150185509078721673959301611405318),(1398,114852675792886373586591836),(1399,37783433354948290946965529),(1400,1711438235534524507),(1401,135804183290052),(1402,7971754532725210308949869229817860),(1403,118780098020886115820675078),(1404,4203851097823481878875399682963338270123171846),(1405,113643749955258445950885913),(1406,316949224343168704756650254358),(1407,1582191373794627758048966672064521),(1408,106390194929471083827011616),(1410,14462814860124271362078),(1411,14020552387111433437276),(1412,36573991008492346287743012),(1415,1724949034550927461),(1417,533626224565293143356711360002713557532678),(1418,1148555360443703471),(1419,37783433323423093555372057),(1420,38690238463174099734249497),(1421,1085495067505434821),(1422,1607855444104937564),(1423,4381527900318824842829948651348066),(1425,4612194984565418827801),(1426,115457101809206640400670814),(1427,1085497817693896828),(1428,1144042962843959422),(1429,4612235514213554683945),(1430,1031443076219551945),(1431,102762421346443917250895892),(1432,124809335472341),(1434,900749615039717385),(1435,10330573020586223779857),(1436,84628386437713650757320721),(1437,38690238463181244076466188),(1438,309521886523486864888958820437),(1439,547208187602601273749303885912),(1440,132507124957389),(1441,127244054745455832122859556),(1442,1711438235534549100),(1443,107599010140684363212816420),(1444,4686036000207494897726),(1445,1396170314471628838),(1447,125358553505876),(1448,11437512780695071825939),(1449,93696104699460626340290579),(1450,1031445275444158665),(1451,6124859520508660203592),(1452,900785902145151001),(1453,1148555909393907752),(1454,881448370989410184924271812644),(1455,1108009768114151634),(1457,10330573032681254363144),(1459,13872528070709923741737),(1460,1080973869852729385),(1461,4722929499350298722345),(1463,72846340916446987921465489),(1465,6288235307460345269194200354848786),(1466,1026930674324283433),(1468,1878069769929400345),(1469,8634121187518869881045),(1470,1080989268317249641),(1472,1053967671761666148),(1473,128657491853336),(1474,140203706245335),(1475,1085497817693896824),(1476,99139628415845147576139784),(1478,15348087403687419494408),(1479,113643749955258444944179241),(1480,103371053355536372497842243),(1481,125358553628789),(1483,59153242270379607570387240501977481252),(1484,15301812341),(1486,943349000026330991979051917400),(1487,14462814868921438257198),(1488,2596457951153937301134535169900632),(1489,1085493418774929609),(1490,72846230213461798211363014),(1491,1603350193733673001),(1492,125358553636981),(1493,113945095817803035383988232),(1495,170428463505415),(1496,11437553339481406758953),(1498,529870376669163829950157144080),(1499,113643749955258445950918697),(1500,958518),(1501,7951551351285401217082552576704534),(1502,115457138711701986202050622),(1504,89464975092337560468619289),(1505,12544330956260780974100),(1506,13134604257418516668457),(1508,13208400242012188368963),(1511,13134604257418583777347),(1512,31241013755899047813867827181415810804602642759686),(1513,113643749955258445950787609),(1514,7971754532725210340484412470247428),(1515,89464975272481545563455496),(1516,7584161816),(1517,572025880273756245),(1518,881451091183166767883663024196),(1520,812120101569158100485777981445),(1521,108203214796076295335501894),(1524,15053106174029839581250),(1525,11437373172956323569689),(1526,12618536781614682906703),(1527,10478187529762272133140),(1528,1860043274912604195),(1530,13872528070708245995575),(1532,20106967047813607907317115926545317913),(1535,8389615736),(1536,963838493669400599),(1537,1085495068914745549),(1538,13872528070710125273191),(1540,1022575349041176426088159682579),(1541,108203325431499792375685158),(1542,309521886523477860438415999064),(1543,14056905430107817541668),(1545,309521886523486869287005331544),(1546,13134644785966536532009),(1547,34894779011851063872066413321517421293766048874502),(1549,170157966931502886444376188834144990691334),(1550,127244165425921924453408809),(1551,113643639274794003693707365),(1552,113643491687329514818117657),(1554,10330613578275664355353),(1555,13909331477518141128740),(1558,529902413682989954691817087001),(1560,1711438235534499932),(1561,127558718603373),(1562,484618917527829562866940207142944716955670),(1564,208915598811233),(1565,2150158270771006118232481115291654),(1566,1697927436652347484),(1568,1085497817693896837),(1573,12544348986602209058836),(1574,106390194929467785090826265),(1575,38690238463192243219791927),(1577,13872496543862459277337),(1578,140204511707351),(1579,10330573028283207852052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442389,get4 s2442389 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442389 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c408842f1031 0x9cc24084cc8a8f 0x1e1640a881d04f2 0x1e1436a88b50a7d) (w 0x203429285130a8e 0x205424f88190b2a 0x75c16c449f903a 0xb9c11082a90f0b)) (q (w 0x1b9437786790c96 0xbb405b879a8f2f 0x1b944adc6791293 0x1c3432d894892c3) (w 0x1a144108589149a 0x149440e827704ea 0x25243b2877c9293 0x144c4ec47658a4a))) (q (q (w 0x25844a4c525103a 0x84429287651022 0x2064406875f0fea 0x9d417e83250656) (w 0x1e5a3b2c49f04ee 0xc2c13b827504e6 0x1e5c4a4875e8f2f 0x1e5e3b28819086a)) (q (w 0x252614f83750775 0x162452682450e11 0xdcc13e8a891042 0x1d944a4881d06a2) (w 0xae416b4245893e 0x2ed420a82450e13 0x1c4037806b0f2e 0x146411d8239046e)))) (q (q (q (w 0x20443b28819103a 0x2e1413e42458fea 0x2ed454487978426 0x147c29085251042) (w 0x1bc0358819048a 0x8ec11c823700e2 0x91624f87651292 0x9144b0c2a10231)) (q (w 0x2582122c49f0eca 0x209a4c7c49f0eca 0x223c372881d0a32 0x107c1e385230802) (w 0x2ed415c8a089323 0x263c3fa8991006a 0x1adc38587311042 0x1ac291841f0802))) (q (q (w 0x8e411b807100de 0x9141e387650476 0x1fd2122c8191022 0x1df421584410966) (w 0x1cc438588b510b2 0xb5a200c81d0a42 0x1b9235bc2bb06e6 0x203418588270e6e)) (q (w 0x2a2420c85370852 0x100441086b704fa 0x91440c85131292 0x1fd440e849f0eca) (w 0x25044104245931e 0x1bc03585210a4a 0x8ec11c823700e2 0x9d413987a28803))))) (q (q (q (q (w 0x216224fc81d0a26 0x1cde40e873113de 0x1df424fc49f0ebd 0x250612287658802) (w 0x263e1a0834705a9 0x9f41ba88d31465 0x7d4225892b131e 0x250440c48d38656)) (q (w 0x234e12288d30fea 0x2a9a4a0c8951861 0x9cc24086b309ee 0x1654289827904ea) (w 0x1d943fa84b3103a 0x20542a388190802 0x256a2a3c24511a6 0x1ace187827704ea))) (q (q (w 0xc3c35986e50a85 0x151c40885190ebe 0x20341228401103a 0x162458787308d67) (w 0x2074359839b1042 0x91420085471022 0x1c54004822c848b 0xa841958395041e)) (q (w 0x1ace1ba83c28803 0x9143b2c4370ef9 0x91640c85471022 0x9cc23c842f0999) (w 0xeaa2a3c81d04f2 0x14f4377869906d2 0x165c289827704e6 0x9dc190889691a7)))) (q (q (q (w 0x256e122881d0b2e 0x263e19088a31039 0x263c377869912b5 0x26542a34245848a) (w 0x256e40e8513085e 0x1e6a122c2450ebd 0x2064122898f8a4e 0xd842cb87fa848b)) (q (w 0x20641228809103a 0x264615084bc8ff7 0x16542c488151042 0x207429288f50ff6) (w 0x1fee12288091032 0x283415f81f304f9 0xca41cd846b05e2 0x1a6432c87bd099a))) (q (q (w 0x10f42a286ef0dda 0x1ce426188150b2a 0x104440e827904e6 0x105412288090636) (w 0x1d7c3fd8bb5041e 0x1bc11b82391032 0x1fee11d806b00e2 0x148439889ef17a5)) (q (w 0x146c3fd88210b12 0x206440e82451012 0x127a3fdc77d0ebe 0x1fec3fa877d0a4e) (w 0x192224fc79b1032 0xb0c27882c50ac2 0x238c4b283ed07de 0x77c1108647110a)))))) (q (q (q (q (q (w 0x9d41398317086a 0x207412288090a36 0xa8411645619032 0x8b2324c20f0652) (w 0x2082116c20f0652 0x19f43858731097a 0x202413b822d15ca 0x12f62078819048a)) (q (w 0x19f640c88d31039 0x12f633e82a10979 0xc0418986491769 0x8dc038806f00d6) (w 0x914404823b0472 0x2062324c40f1032 0xca4178467d931e 0xe5415f8415041e))) (q (q (w 0x9f42c4854b143e 0x1cf422287fb9042 0x914404881d09b6 0x118c3fd473d9032) (w 0x914404881d0426 0x7fc39e84e11032 0x7fe24f82451636 0x165c3de89af0d29)) (q (w 0x2074122880906c2 0x49c2b0473d9032 0x7fc20787f50efa 0x127c40881d70e7a) (w 0x202428d89f283ff 0x158640c881d048a 0x1df23fdc351077d 0x88432586ef0ac2)))) (q (q (q (w 0x9d4139843503be 0x204440c82451012 0x12f22b0c67d093e 0x19f42b087f50eca) (w 0x127c408881903fe 0x1c543cb882083ff 0x1c1433e8bed164a 0xa843de86930cf2)) (q (w 0x207413b8279053a 0x7fc40c82451012 0x2e14544827c897b 0x1494572427d8736) (w 0x9144048277101a 0x84c13e42779032 0x10540ff873d053e 0x884322867904ee))) (q (q (w 0x91440481df04ea 0x204425e87f5086a 0x7fe1398819093e 0x7fc41085210e61) (w 0x77c11086450e0a 0x9cc25e87f5086a 0x2064122880904ea 0xf0a0ffc49f1022)) (q (w 0x80e119820304d2 0x83c20782a10c92 0xc4c18b8bb50fea 0x1ac0ff82fd0602) (w 0x8e411b807100de 0x206412288090476 0xc6c3af406b893e 0x1be40c82451012))))) (q (q (q (q (w 0x22540378b4512b5 0x16542a384790da6 0x127c408806b102a 0x2e9a035c819103a) (w 0x1c635a806f91c6 0x20520ffc2a30231 0x1b942a1899b0e6a 0x1cdc2038821111e)) (q (w 0x9e413a842b026e 0x207412288090a36 0x1df440c806b0a46 0x8245f1406b8f36) (w 0x1a2c344863f0cd2 0x225461c422180d6 0x281a11cc6e7046f 0x916373823b86de))) (q (q (w 0x9ce1a5834d0a21 0x302a13ac34716bd 0x21d213bc4ff0342 0x2ec213cc0a7159a) (w 0x1dea13ec52112e2 0xa7c1e143478876 0xd36035888a8697 0x1aa224fc06b12fd)) (q (w 0x1ac4c244bd80d6 0x15860358a128a8f 0x19422d7c06b0b5d 0x1ac3f7464980d6) (w 0x16ce03585b28ca3 0x171a039c06b00e5 0x1ac2e545c780d6 0x16c603585b08b97)))) (q (q (q (w 0x19a232bc06b0cad 0x1ac2d6466980d6 0x168603585a08b5b 0x156211ec06b0479) (w 0x1ac1f3455980d6 0x19f603588c487cf 0x2912354c06b14f1 0x1ac096473180d6)) (q (w 0x1cbe035872e825b 0x18aa39ac06b1545 0x1ac444462b80d6 0x1cf60358b128e6f) (w 0x2bfa3afc06b15d5 0x1ac53d476580d6 0x1e5e0358ae08efb 0x2b1a05fc06b017d))) (q (q (w 0x1ac04c479b80d6 0x1ef603588828133 0x23923f7c06b17d1 0x1ac61d47f580d6) (w 0x20360358a2c9013 0x305a3f9c06b0fe5 0x1ac60d481180d6 0x1f9e03587e6902b)) (q (w 0x206a40cc06b15ad 0x1ac043481b80d6 0x1f6e03587da810f 0x240a40ec06b11fd) (w 0x1ac0c0482180d6 0xdd41b986a080d7 0x220e59888388303 0x22260f586350c91))))))) (q (q (q (q (q (q (w 0x222e20a82b912ad 0x14dc37548c586fe 0x239620c891e91a7 0x24541b9848d1651) (w 0x111403b48f586ea 0x82c320868c80ef 0x1b2c4d68c570722 0x23e444f80a7016e)) (q (w 0x149c198883306ee 0xe465bc867a86ef 0x1f221bbc83306ee 0x27c07546418aa2) (w 0x144c4b748ff81a6 0x10ac1d385429207 0x216c2078400874f 0x100615c8415041e))) (q (q (w 0x216e392884110ca 0x27e45ba8401106d 0xc8442d8859086e 0x216e4b5899b061e) (w 0x247e4198b4f10b1 0xb5c1a886411655 0x216442b88410572 0xbf448f885b0856)) (q (w 0x2ca2320c30f0636 0x24ac42dc37506e6 0x112c48fc1f5047e 0x21644f287251082) (w 0xc84289842b0dbe 0x1c924abc641061e 0xdcc436495b8966 0x24c45bd486d8576)))) (q (q (q (w 0x11419083731263 0xae416b88590836 0x278425988010e0e 0xbf4289895712b6) (w 0xbc24abc6410646 0x7cc37082bf072a 0x83c1508715045a 0x1b7c416841b082a)) (q (w 0x20942c489e110b2 0x19044ab8833146a 0xbf4190831b061e 0x16242a046418a26) (w 0x7fa38ac5130a42 0x7e45948059072a 0x83c116823303e6 0x104415080770652))) (q (q (w 0x7fe1bb87ae83f3 0xd041bbca331651 0x255e15081190786 0x85c02281ff06ed) (w 0xdde1c886ca83ff 0xe461df837f0f5e 0x1dc0fc884103fe 0x104438a88330542)) (q (w 0x7e62898641074e 0x1c5443289e516cd 0x25ac4f941ff8c82 0x7fc38a81f9100e) (w 0x228a0fcc5130c82 0x7e632081f912d6 0xca410782030459 0x16da101c2a1081e))))) (q (q (q (q (w 0x77c053895b824e 0x165c4208203100e 0x10dc43a85450a4a 0xe9c41981f910ae) (w 0x7fc32087150a26 0x11447a83c283f3 0x201c42b832b0542 0x150c4f9841b086e)) (q (w 0x1c54289896b074e 0x7fe0fc81ff0c82 0x201c1938ab110ad 0x24a4420841b086e) (w 0x228c2cb85250a8a 0x190438a81f903fe 0x255a0ffc77103f3 0xa84207804500ee))) (q (q (w 0x23d62a88b2a874f 0xf0c08c83410d35 0x1264390495780ee 0xc3c4124965904a) (w 0x235646a8a1c92d7 0x8f43de83d11811 0x123424786e087a3 0x14dc1cd858292df)) (q (w 0x165c43d898c92ff 0x26160ca87b890f7 0x65442788c9034d 0x2ec43dc48c9826e) (w 0xc74179839b1066 0x10ac291854305fa 0xbce01a87f7105e 0x4940c4818d093d)))) (q (q (q (w 0x14c4278a210fae 0x18143b0898f826e 0x10ac3e882f30de2 0xbce05687f7105e) (w 0x20bc17985131061 0x26140d542f3911a 0x4dc29182f3130b 0x1d82179c88d105e)) (q (w 0x144c2a1882f146a 0x148c17986e51062 0x45a179c82f0856 0x27345b5411784e2) (w 0x144c60f49958b2e 0x269c4738b5c934f 0x1bf42b184ef09ee 0x2262277c4791686))) (q (q (w 0xeea473c88d111e 0x83c4df49a78652 0x149c29f49af882a 0x26de1cd82f09363) (w 0x253a4dcc5890aed 0x134c4878023043e 0x49c0c7815507da 0x1b5430288e308fa)) (q (w 0x87e60e86f10dce 0x10bc28a858f0c9a 0x15442ca8c4e921f 0x145410f853e929f) (w 0x3543de421f885e 0x253c41849bb81a6 0x20a43cf842f08fa 0x18cc39e49c9905a)))))) (q (q (q (q (q (w 0xa4c01184f703d6 0x28a41f6828d0512 0x181447184d302aa 0x1b9c36a870b0382) (w 0x193460e86e50de2 0x145423e858f121e 0x243e0c78127085e 0xe8c0f586370d99)) (q (w 0xa3414480230c6f 0x55454a8a0507da 0x181447184d3099e 0x87c37886e70daa) (w 0x10bc23e89b1183a 0x2adc0c781270a4e 0x27243dc49cf8a2a 0xd742b9833e9393))) (q (q (w 0x6fc56c87f31376 0x13fc27e8081004a 0x17d412e83ed14aa 0x221c59d84e5140a) (w 0x49c0c78433152e 0x18842a5858b08fa 0x272441740258e0a 0x4ac10283dc8fe7)) (q (w 0x1e0409b88129393 0x204e414882f0f3e 0x9961de82650231 0x20943cf82f30f01) (w 0x20c2409c2171026 0x1e044148aa9090e 0xe6c08c49d3905e 0x162447e49d98542)))) (q (q (q (w 0x27644198831090e 0xbf418789cd104a 0x204c3fb87f313a6 0x20bc3c08829024e) (w 0x20341d948138ec2 0x27a629088b693a7 0x265641489950f01 0x84c5a0874d0929)) (q (w 0x4ac1e283dc93db 0x181447181511542 0x1bc4373812700a6 0x150c3c087f70422) (w 0x106428a841b081e 0x209418785250426 0x27b64f6853493df 0x27b44f7839b0b09))) (q (q (w 0x84c3b08829132a 0x20c4409882f0fe6 0x1c54101896a932b 0x1bf43fb88b50bb6) (w 0x162445b88f3086a 0x1d844ca88330a42 0x20a441785150fe6 0xfd22edc8311026)) (q (w 0x1a7c2ed47f3808a 0x152c289856508d6 0x1b9c44a88330b12 0x1d12409c78103f2) (w 0x84c34280130456 0x12344ce86e08457 0x176c0228a330456 0x2e144b785348457))))) (q (q (q (q (w 0x1a14109822b0422 0x20bc2ed80131026 0xe5c472422b9062 0x8ae11587608a6b) (w 0x20c43dc84b70f3d 0x204e417822b0f02 0xbce3fb82f31859 0x150c372888d1309)) (q (w 0x10ac291830f016e 0xca44ec48b7826e 0x273459f800092df 0x1ee42a8896f0b2e) (w 0x204c41988b7104a 0x20bc41885130a46 0x1e7c3c0876105e6 0x98c26d422b8456))) (q (q (w 0x8dc36942f387e6 0x63c2cd828d09a6 0x133a11bc481087a 0x22d432c86c512ca) (w 0x104461c86fd0dfe 0x20c424082370fee 0x166c3c0818f087a 0x114417822b105a)) (q (w 0x14944cd42378bb6 0x1142088721104a 0xa5403483a29027 0x168411e865d0d9a) (w 0x2bc423789f71242 0x126440986e7112a 0x85c3e8873f099e 0x1a6289843d031e)))) (q (q (q (w 0x1b4c44a8abd0f71 0x8dc2ed851300d2 0x20c4417822b105a 0x1a4240883080d3) (w 0x20c2034c22b105a 0x20bc115882d0b2a 0x8dc0348780846f 0x313c2a887b880d3)) (q (w 0x8ac41685950902 0x20b421d879f105e 0x1a43fb882f0456 0x253c3cf40699062) (w 0x1a43dc8481084a 0x1a6115882d105e 0x20c211bc96b0ec1 0x81c4de406980d2))) (q (q (w 0x2e7a237c429104e 0x238c54c45a18cd2 0x48c3de45db910a 0xabc05582c30fa3) (w 0x238c16282c7055a 0x195a409c51d110a 0xb14182835b06da 0x13f41e580270146)) (q (w 0xfa416583ed1522 0xc5c21a81df0a3a 0x122423a87d08597 0xab415782c30156) (w 0x21aa1b6c2c5058e 0x21dc43f47d193ca 0xcac10048778a26 0x2e00582d705b6)))))))) (q (q (q (q (q (q (q (w 0x165c18e84351741 0x64e0268192916f 0x1f2094c129141d 0x1cdc0a849658122) (w 0x3b405280c7020a 0x4bc2d140c781de 0x2ad45ea81a70162 0x334082873681df)) (q (w 0x4bc40e8651013e 0x127c31f885e8ca3 0x207605b80b50b5e 0xe9e17e83a70e49) (w 0x14f242fc5991351 0xc6c5fa4985863a 0x3fc2d68950932b 0x81424c83d88b5b))) (q (q (w 0x19e438282e70af6 0x139c27c85410dca 0x25461c283070b22 0x5ba4cec10d1601) (w 0x17c2d580e50362 0x232c04583aa80bf 0x394303805e81cb 0x18cc2d1899d03d2)) (q (w 0x231c173820b0c7a 0x243405c81a109d6 0x22d45c888730a82 0x189c309865b0d32) (w 0x1c3438587050c3e 0x52c4a884570e1e 0x11040a48145086e 0xc1c16f85270836)))) (q (q (q (w 0x4ac01d8591070a 0x17e0978133026e 0xffc145810d0761 0x69c0c184f905ce) (w 0x154c43980bb1236 0xb7c33c8b910af6 0x1a642aa888d175e 0x115c27385410dde)) (q (w 0x164429383070e0a 0xc09e40e5870a 0x964114879b00aa 0x231c3cb85c10bf2) (w 0xeac07285b300e6 0x1a641ec828b0836 0x1bbc10283ff0c96 0x1504173812b0306))) (q (q (w 0x15542a98499034e 0x2ec05c84e709f2 0x21cc22b857b1236 0x19e43828baf1722) (w 0xc1c16f8527111a 0xe2c88847070a 0x187c0d3805f0f1d 0x139c27684570e1e)) (q (w 0x1b942a088a30a8a 0xc1c2c885270006 0x14040cf82e88007 0x17e009878a80ab) (w 0x152c05dc3691345 0xc1c2c885270f8e 0x2bf2072c0030376 0x2b14072413d816e))))) (q (q (q (q (w 0xba2001c0030376 0x136a05cc2b30172 0x11642f840e58542 0xa841e1416f8aa6) (w 0xa8419641838656 0x1f20cfc3bf077a 0xaf40e941a78546 0x36e2f480da83d3)) (q (w 0xc9415c8537136d 0xa2e2c787d084b3 0xa2c434858b10cd 0x86610c886685cf) (w 0xc1e37388951579 0x27e21d5c6691609 0xffe20d842b1056 0x24ba139c273069d))) (q (q (w 0xdfc08c44578632 0x139e1818b1688b3 0x22ea2aac6d11579 0xc9c021457b864a) (w 0xcd42b545ab846a 0x189431085f30dee 0xcdc19e8ac28b83 0x208219bc5c10362)) (q (w 0x18c03085c1832a 0x15562c585548bd3 0x1bf430986ab0049 0x14641e086f70e06) (w 0xf060ff886a804b 0x40c13f45f393c2 0x17e6107845d1142 0xcac25980431749)))) (q (q (q (w 0xc9457146078542 0xae419385f88c4b 0x18ce2c788d48bf3 0x12368c44114e1) (w 0x10ac453400586d6 0x10ac45987978a4e 0x8841c7479b8a4e 0xe3e0cc8b528443)) (q (w 0x7e00f802702a1 0x13f41578bdd0fe9 0x17662ec8b72804f 0x1b323e8c37f0d85) (w 0x4c24946cd847a 0x1fd602283f707f2 0x2ee28985970175 0x1942410c1150dc9))) (q (q (w 0x6544aa81ab014a 0x16fc06586e5111a 0xdfc56f46518de2 0x8c0aa44038806) (w 0xa401180ce9167 0x116c480402383d6 0x21b6195886c88b7 0xb5a45dc60517ad)) (q (w 0x235615c88c7864a 0x268a2fcc4150bf1 0x69a1aac54f06aa 0x69e1de83c3073a) (w 0x24060fa84110e89 0xb520fbc1f705b1 0x149c57d491b86ea 0x158655d8560925f)))))) (q (q (q (q (q (w 0x17e420a89bf1311 0x6aa39cc739041e 0x156446867900aa 0xda447749519556) (w 0x128409b840291df 0x100e447888d087a 0x16924c4c7370355 0xc743b6499d8aae)) (q (w 0xdfc1df49a9863e 0x2094001879e937b 0x6460c88922937f 0x55a487c90f139d) (w 0x10ac13e41578aae 0x233619288cc84fb 0x10d40ef86631025 0x122423a88850a2a))) (q (q (w 0xabc15687bc9027 0xccc1d842ad858a 0x122433449238766 0xc943b149d988ea) (w 0xc9445049e18ec2 0x89c04580cc9143 0x192c37885bf009e 0xae4466404f8dde)) (q (w 0xa84207822c844f 0x27ee53a85ae93df 0x127a501c63f0b5d 0x223c4538899079e) (w 0x229e09b8531111a 0x238c53b80270589 0x10e418c81df110a 0x1aa439b8af4804f)))) (q (q (q (w 0x158a504c52d0386 0x2472506c3610a36 0x20a48ec1950376 0x3cc43940838116) (w 0x2e7447940f381ee 0x133a07bc5890a42 0x19d2439c5950902 0x1e3c15585950902)) (q (w 0x1e343c1878b0ea6 0x30c445c8872941f 0x283a439c43d0b2a 0x1dca507c78d13d6) (w 0x22e42b44a13966a 0x2a3a39fc4810e7e 0x125c40348b99276 0xf6250dc84110ae))) (q (q (w 0x20dc4fc820f0426 0x110420d88b90ffa 0x20ac28586869173 0x106c21988610d0f) (w 0x287609b88530256 0x1a0a48dc91b1149 0xc2405b814b124e 0x24ec430843f16ae)) (q (w 0x4ac50e83df026e 0x26b4476882e924f 0x91c1028309124e 0x200c20d8419008a) (w 0x10fc5ab80b70a66 0xf7c09b893b10c2 0x2292493c12b143a 0xcac43681a704de))))) (q (q (q (q (w 0x29c5134a1f9202 0x249c50f882f0606 0x91c102814b016e 0x1141e98449088e) (w 0x14cc401841b0832 0x24ec430843f16ae 0x4ac50e83df026e 0x157c1cb8582924f)) (q (w 0x249e493876c943b 0x64007801703a1 0x287e259880283a3 0x8441ec4a27887e) (w 0x7ec3528445082a 0x21842598b870e8a 0x106c09b812b144e 0x21845c387f28d4b))) (q (q (w 0x7cc1fb4a278836 0x68c2bc41f3808a 0x19e438289d505de 0x184437b806500c2) (w 0x14b401d836f1862 0xbbe28d854b0556 0x219c17383d9040a 0x106c095846b08c6)) (q (w 0x114426288690fd2 0xbbc1708a628af3 0x146c240890506de 0x75c43382e70f8a) (w 0x21a43f485790e8a 0x229422882ab098a 0xf7c5ab880303e6 0x289c21f841b0256)))) (q (q (q (w 0x4dc09986a5105e 0x7ce4938149028a 0x188430985e902e9 0x15a4170c6f70e06) (w 0x3e42d842ef8376 0x110c04788eb0362 0x1c3c386861f0c4e 0x1924327866b0aee)) (q (w 0xbbc3f784770916 0x16342a5852d06d2 0xec3e281bb032a 0x52c0a481450266) (w 0xcc409b83df0fd2 0x249c434886703e6 0x2dc3b640f9898a 0x135c3fd856a8af3))) (q (q (w 0x20bc1fa851b08d6 0xe541e982f5064a 0x15e441e8415057e 0x17a21e9c045015a) (w 0x1fca2bcc1bb0fd2 0x15e62bc817508d6 0xf4c47586170c46 0x106c095803b0c1e)) (q (w 0x7cc09b8149028a 0x21a407c88670a96 0x152c1e9460f924e 0x4ac307888d11d6) (w 0x219c0f981370836 0x3e6493886901f2 0x1c0c31086130af1 0x106c01d80f90dee))))))) (q (q (q (q (q (q (w 0x21a409b8149028a 0x1f1207cc7c5124e 0x20bc3f4836f05de 0x200c2408493122a) (w 0x3e443082e7087e 0x7cc120824b10ce 0x106c09b803b008a 0x249c4348149028a)) (q (w 0xc9c4898b3081f3 0x152c243856a83e7 0x121c17082418a32 0xec3e281bb10ce) (w 0x21a43f48149028a 0xd4407c8853124e 0xf4e22288a485c3 0x6ec47584f50361))) (q (q (w 0x25a227ac54b032a 0x163408583850612 0x20bc0c185798a96 0x183e2a5851909ce) (w 0x42c50385e1019d 0x29c18a83610b1a 0x1f640f9882f0406 0x1db4429860f107a)) (q (w 0x2d22307c86910ce 0xb8430746118376 0x200c0a5843310c2 0x249c07c88530872) (w 0x3e609581370836 0x2dc4ba83030fc5 0xc0c06542e18556 0x1d443e2460f816e)))) (q (q (q (w 0x19ae25988248c4f 0x2682352c0450fb2 0x16240fc86e50b4a 0x106c35288050a96) (w 0x11421b88b91436 0x3e421e84410256 0xc8441146a5826e 0x105433587f88e1b)) (q (w 0x4dc07c84410d4a 0x1f64254883e8cd7 0xc6c21b88b91436 0x3e421e84410cd6) (w 0x106c09b80450256 0x1a9425488048d4b 0x22e450d866b0636 0x3e42208437087a))) (q (q (w 0x2682335c12b026e 0x7e437287050ea2 0x10f445c8a1b0b12 0x83c1ec84990882) (w 0x19ac5ba8437106e 0x4ac20d813701f2 0x3e421b866b10aa 0x19ac24b875c8cd7)) (q (w 0x4dc07c84410256 0x1d9a24bc66b0ec6 0x3e43358497086e 0x16fc053860e892f) (w 0x67c1bf86cb0d06 0x183a0cfc83105be 0xd440538bc3113e 0xc2598831033e))))) (q (q (q (q (w 0x125c07c814b10d6 0x114095841b1056 0x10f4431876f026e 0x3e4220880501f2) (w 0x22d40fc875c833f 0x1d443da466b8e16 0x201c24c85890cd6 0x3e4220821107b2)) (q (w 0x20ac0cf849705be 0x4dc022812b0836 0x75c1b089c28cd7 0x165c1fe87450456) (w 0x11ac43f87c887fb 0x2424373889507fa 0x144c29385970006 0x82c57b863c87fb))) (q (q (w 0x19e42df89ad0c1e 0xe9c37286f1016e 0x1fc40ff88330ee2 0x149c0a5812f0076) (w 0x67c24b80f90882 0x12cc022812b1056 0x52e09b841b0cd6 0xe9e05b8af71775)) (q (w 0x26b4105863f1031 0x144c09b84410a4e 0x1b9c44a86e50cf2 0xc040cf858917ea) (w 0x1b1a352c0f9092e 0x17c40b784ad0ba2 0x149c0d181a11372 0x1a920b7c54b0a26)))) (q (q (q (w 0x19e4382816f0396 0xc045fa86e50dce 0x4dc09781330556 0x125c21e84370a4e) (w 0x8ac07c819f0b12 0x3e41fe84b30296 0x106c415819f092e 0x19ac09b80450256)) (q (w 0x5bc47587c28297 0x1b94373888d0e0a 0xc0415588650e2a 0x221447c876a82df) (w 0x18e43b541a18cf6 0x5bc20c82470342 0x10dc293812f0266 0x2da4259882d008a))) (q (q (w 0x4ac09b841b033e 0x3e424b843d0296 0x4dc09586868297 0x3e40a589f90836) (w 0x4f42c4885482df 0x2d3c17e837f0a2e 0x60c1e183bf0ece 0x206a09ec0030542)) (q (w 0x22145e1802908ee 0x1b94373825b0cf2 0xc0438a86dd1386 0x1efa0cfc5890a4e) (w 0x111426d846b05de 0x2d3c1ba83731702 0xd4442a8589033e 0x215c00182a1027a)))))) (q (q (q (q (q (w 0x27e45ba87dd02de 0x110421b84970296 0x106c0a2814901f2 0x3e609b812f0076) (w 0x141428388391079 0x60c3848706827b 0x10444a5414585fa 0x5be1cd88e48297)) (q (w 0x4c0cfc48f05e5 0x72e12c87608343 0x53a177c47d0fbd 0x63c568413f827e) (w 0x1dbc0388a0a829f 0xd418b81ca80e3 0x1d820e5c96f0eba 0xbce4f587070c0e))) (q (q (w 0x223c38288af15bd 0x152c42c86e5111a 0xbcc0e587710b12 0x1d9c3b7842b0a4e) (w 0x1dc20e5c2fd00e2 0x1d8c2018adf0736 0x223c44c840705c6 0x16544cd86e5111a)) (q (w 0x10ac29381cb0ed6 0x72e17e876f026e 0x27343ae82b91659 0xbf40e589a910de) (w 0x240a0e5c0710ece 0x72c3cd836909ee 0x1dbc2cb842b0a26 0x5ec0c6867c85c7)))) (q (q (q (w 0x25446d821b02a6 0xdac33485d716e6 0x3f4378860506b2 0x22344a181370356) (w 0x10ac28985430dca 0x2b0204ac2070a4e 0x254164801f071e 0x1b944468137040e)) (q (w 0x1b9c44286f10c0a 0x149c21585130a86 0x75c235837c812b 0x1654162856b0ed6) (w 0x1d743ab889b06de 0x1d9c3898759012a 0xf3c27e84f7078a 0x1b9c44a8885079a))) (q (q (w 0x10ac289854309fe 0x16c433340958a4e 0x2340bd8295058b 0x2ba426684cf04a6) (w 0x112c3b585950902 0x1c4c10b832b1562 0x1dc41bf8574811b 0x1d8c4f0825915be)) (q (w 0x1d84046875d040e 0x3f410282e3012a 0x19644a181ab080e 0x13dc446888f0e0a) (w 0x1e6c37286ed09fe 0x1c43b381cb0a86 0x10ac293876f0a26 0x25bc41b4071826e))))) (q (q (q (q (w 0x150c37d830f0ffa 0x28840108abe811b 0x263c0c689fa8043 0x2dc05a802102f6) (w 0x226420383cf0e76 0x2f243cb8a0b1266 0x2234447860516a2 0x149c29f86e50de2)) (q (w 0x25628981370856 0x25fc29b839b0501 0x2b405b8205106e 0x223444781ab080e) (w 0x214442b808d0dca 0x10ac29384ff078e 0x23442840fd826e 0x223c37281f900de))) (q (q (w 0x165c07e87970d6a 0x149c04a85950b12 0x25fa037c5130856 0x6e1ba896f0036) (w 0x150a037c06f00e1 0x2dc18781ab09da 0x1b9435e861f0a4e 0x145455b408d911e)) (q (w 0x282c42a409590aa 0x72e37280fd911e 0x149c0e58b991841 0x2e642a141cb8856) (w 0x3f2129c42b0a4e 0x60c40240fd80de 0x1f3c3e342818646 0x2a1c3e6886b05c7)))) (q (q (q (w 0x218c140837306ea 0x282c35e861f026e 0x94c1878855107e 0x1bc03880950396) (w 0x21d403480fd0dca 0x10ac29380fd0dca 0xdd4543406f80e2 0x7d4436823f1256)) (q (w 0x201441f88630896 0xc8c18d8831012b 0x1bb4454854281fb 0x149c2fe85bb111e) (w 0xd6c2ac41cb8856 0x29c54182c914c2 0x101c05a802102f6 0xf345a889331132))) (q (q (w 0x16fc44284fd079e 0x1b9c3cd888d111e 0x21d428b86e50de2 0x149c3f6874b1062) (w 0x1c403780fd0396 0x1f1a129c42b026e 0xd412c886b04fa 0x263c0d5427d842e)) (q (w 0x13b445486bd0c3e 0x149c3f6883f04fa 0x4dc03880fd0396 0x1bc12980950856) (w 0x2d40c58a02812b 0xf3c01e80210412 0x2f243cb84071132 0x149c446888f16a2))))))))) (q (q (q (q (q (q (q (q (w 0xf621581370326 0x2262129c87500d1 0x2234447803d131e 0x1c409b81cb0dca) (w 0x187c4e2427d8856 0xc941cd86bd11c2 0xa2c27688a90572 0x9f42a2854304a6)) (q (w 0x10ac29387ed107e 0x2542628071026e 0x13b446985f284fb 0x6ac0628a6a8503) (w 0x962145c61f0c0a 0x22a420385f3040a 0x2a1c140828b0d7a 0x21b411f82b906ea))) (q (q (w 0x149c41f88051062 0x25403781370856 0x1c413e831b0646 0x1bc4302803c8503) (w 0x9f419182810dca 0x158a04ac071012a 0xa1c265867d06ba 0x62c453802b0452)) (q (w 0xc8c0298a21109e 0xe405a84f7079a 0x2f243cb8193007a 0x181444a864b1132) (w 0x1b9c377888d111e 0x16544cd86e50de2 0x144c09b842b0a4e 0x1814215898e8057)))) (q (q (q (w 0x12400f8088807b 0x18f432185a30b62 0x2d42df803d0412 0x181401c802102f6) (w 0x18f2010c42b026e 0x314104815114ca 0xe41e780210646 0x2f243cb84071266)) (q (w 0x223c3028b511132 0x149c37286f1111a 0x1c4010c1370856 0x1c1c5d1883a8073) (w 0x8fa01ec2fd04b2 0xf401a80430036 0x20b44b788248037 0x21d42a1801b146a))) (q (q (w 0x144c015803903f2 0x1c42158527012a 0x22a44b8402b80de 0x2dc187808d1132) (w 0xe609b842b0a4e 0x892010c0710042 0x14c4c781c9038e 0xae41938b2c807b)) (q (w 0xf441f88050113 0x1aec30f864b0356 0x94c27688a90d7a 0x72c0108c211146) (w 0x1bc01c802b0642 0x4dc215852700e2 0x201411f88308043 0x112c271402b907e))))) (q (q (q (q (w 0xa9c3e340398542 0x114c1b885a0807b 0x154457885650ace 0x25543738895157a) (w 0x29bc09b888d0f9e 0x144c01085510dca 0x30043b7406f8a4e 0x6540d585850736)) (q (w 0x1264037886b0a4e 0x223409b87cf0042 0xa34491406f8dca 0x64c1b3881d0cfa) (w 0x1c608581370936 0x21aa046c51310f5 0x1b9444681370f9e 0x149c215806f011a))) (q (q (w 0x254c2478412812b 0xa0c270806909be 0xec4543835106c6 0x31541bf855d075e) (w 0x2e1403888630b0a 0xc84085883f1576 0x2543b787ed016e 0x16fc44780210932)) (q (w 0x1bbc34c86f10c0a 0x194c09b81ab12aa 0x1b9444689430372 0x10ac037808d032a) (w 0x15744bf406f8a4e 0x21ac4368375150e 0x20c4402883f0056 0x24a418780fd0942)))) (q (q (q (w 0x145c2a280210642 0x10ac293853f0a26 0x149c29f85130ede 0x1bc29f8b990856) (w 0x28ba037c42b0a4e 0x3841d740718aa6 0x294c4428699146e 0x14f437286e70dde)) (q (w 0x145c1c185210b26 0x3162ca84ee812b 0x1b6207ec821104d 0x154405d417b814e) (w 0x83c19489b68177 0x64e539856a8317 0xc6c28b82450a81 0x1f6a0dcc0a70a4e))) (q (q (w 0x104440081cb805a 0x211423583f30836 0x221444a82c703ae 0x145c3f286f10dce) (w 0xdbc053878b0636 0x9ac249423f808a 0x130c3f983f7048b 0x21d4400841b0c72)) (q (w 0x145c022823f13e6 0x2794293878b0636 0x211211fc82d0372 0x1b9c44288951356) (w 0x19e411f89f910ea 0x149c3c5831b0a2e 0x8fe416836f014e 0x20ec154818b1001)))))) (q (q (q (q (q (w 0x1b9462582c913e6 0x279420c823f0cda 0x29c1b781b90b2e 0x1e2c416831b0a2e) (w 0x2abc4bf418b8a4e 0x10641cd8329041e 0x183c02485a28373 0x66410583a70c7a)) (q (w 0x2dc57c89ad032e 0x1bc42df86e50cf2 0x8fe0508992832f 0x2ce439b8a090349) (w 0x54c0b4856484a7 0x16ba135c0530da2 0x6340c485a916c6 0x28843eb812504f6))) (q (q (w 0x4dc029884f131e 0x15cc08081c484fb 0x65420282090d96 0x614314863d09fe) (w 0x127c0c6806a838b 0x6140e281ab016a 0x4dc5a881250b46 0x2dc1044281823e)) (q (w 0xa045a581a5080a 0x49408f85a30c7a 0x712140c13716a2 0x207413d81ab156a) (w 0x5440428a950092 0xc6c28b827d0502 0x16fc44786790042 0x22345a886f10c0a)))) (q (q (q (w 0x4dc21588750dca 0x1d0c0c580858a4e 0x1ea4416878b0fca 0x7160268a848317) (w 0x23a20c5c18b10c5 0x13f451442818a6e 0xa2e44288e30592 0x185a0c5c18b0ed5)) (q (w 0x62c43042a796f2 0xc0605b87ea85e7 0x1dbc41f867f1009 0x178c56543598f5a) (w 0xb221adc10b1162 0x11ea1b3c2af0146 0x2fe21bec1951016 0x25c2e643a78a4e))) (q (q (w 0xebe37b856a812f 0x140a1e6c42d15a5 0xb121fec1bb0aae 0x3c40408297037a) (w 0xd661ac878e858b 0x2ca4021848f0a75 0x2e94436891f1256 0xcac150844b03ea)) (q (w 0x100e14f8c028087 0x286409a809901d5 0x112c1028857080a 0x27bc11a822f0856) (w 0x13f40eb83290542 0x2104403804709e6 0x33c06482c9058e 0xdbc625895f1506))))) (q (q (q (q (w 0x223c18d8517014e 0x1bc42f785bf0dca 0x21ac0fc86e7110a 0x266419879110d2) (w 0x8c3be809f12b9 0x1894420830f1576 0xfb432481d70c6a 0x10dc0938a051452)) (q (w 0x8e16087f10e9e 0x235442080b70f5d 0x6d40c48a40819f 0x20243de81c51782) (w 0x6d622087f10e9e 0x3b40b5816d1781 0x114424581b501aa 0x33c1a8885b0ad6))) (q (q (w 0x257455d80cd013e 0x10c403872500a6 0x1b9431085130132 0x225430285ef0b7e) (w 0x1e440fc86f10dce 0x33e435855110d2 0xd441b8835d0045 0x33c42b84870ad6)) (q (w 0x16fc28980990aa2 0x1b9c44a88e30de2 0x1e44434886b03f2 0x165c4b640238f92) (w 0x1e44434843703f2 0xf0204cc02310d6 0x21a43c885e50dde 0x2f0404f8808819f)))) (q (q (q (w 0xb4c403416d92ba 0x26442b874f02da 0x11ac3788605019e 0x9542a687f115e2) (w 0xc84377869911de 0x13e451288330ad2 0xda444a85970ace 0x1e440fc86e7110a)) (q (w 0x8c434886b0a26 0x290407d80ec8133 0x2640c6818902d6 0x2bc42a6856904aa) (w 0xc841b488ef112e 0x17bc01185970a26 0x1a6437388950de2 0x21a443581f90dde))) (q (q (w 0x144c1aa40238f22 0xe4a067c5970133 0x123434f40fb81fe 0x137c24c802082d7) (w 0x8a414187af02db 0xf5424683f903ae 0x1c940b5844100a6 0x192c42d8043100e)) (q (w 0x1e4443581f90dde 0x1cdc3d741b590d2 0x1fc4302879102a6 0x11ac053832e845f) (w 0x1b9c28988070072 0xc6c435879103f2 0x8d643481b51066 0x2fa169c46b065d))))))) (q (q (q (q (q (q (w 0x14c06581890fb6 0x23e4053822f0b7e 0x8c3f881050212 0x2a428989f50de2) (w 0x21ac0fc86e7110a 0x1e4422080530636 0x20cc11a80bf90d2 0xe420dac351036a)) (q (w 0x21ac4038a570542 0x4e42e2422f836a 0xdbc05f822e8273 0x75c5c440bf90d6) (w 0x8be19286250786 0x8a404586510f91 0x2ca415d82db03ae 0x4c022816b1092))) (q (q (w 0x8bc42080b70cfe 0x14c22086ef0c96 0x8c3f8879103f2 0x1c9440381b510d6) (w 0x149c05f88330086 0x27c059404390d2 0x10e02187ae8117 0xdbc47c802714ad)) (q (w 0x215c28987f10e9e 0x1e440fc86e7110a 0x9e434886b0086 0x39c0708127018d) (w 0x17bc3f880b70196 0x16fc04581090c0a 0x2cc07480ca8167 0x8bc42087af016e)))) (q (q (q (w 0x60c403872500a6 0x215c21b80271066 0x1bbc32586f10b7e 0x21ac021879103f2) (w 0x212a013c8690046 0x10dc059c127090e 0x1e440fc86e710ae 0xd44434886b0086)) (q (w 0x8e011810b004e 0x11e42f386ad16b9 0x8fc13e40278a32 0x48450840bf80a6) (w 0x2bb2063c6e50262 0x22544718aa1090e 0x48615c890a8213 0x21fa0dac4730cf9))) (q (q (w 0x144c243841f0df2 0x10d44c242358a46 0x9f621b897c847f 0xd5612c896f0069) (w 0x1dbc41f8beb0f8d 0xe4e55e87c88723 0x2c8a1e0c43f10bd 0x144c1c944078902)) (q (w 0x1e440ff86e7112a 0x1dc401189e510ca 0x1cfa011c86910d6 0x12041e041ff851a) (w 0x14d40114393831e 0x14f410e82c68783 0x1a5437384f30766 0x8761b1823b13c6))))) (q (q (q (q (w 0x10ec3c386850f15 0xece3bd8435097e 0xeca165c8130595 0x12a401143b38422) (w 0x4ec4e244738636 0xd415487bd05f6 0xfc054800508ee 0x221419788c10592)) (q (w 0x1b9c169888d03da 0x115c43a87870dca 0xdbc28b87170eee 0x14dc053831b0aa2) (w 0x149c3a4878b032a 0x1a02002c77b0ee6 0x1e1c285855f0342 0x12fc21a816f0426))) (q (q (w 0x1d243c587cd000a 0x1e0c1cd87730a4e 0x872002c77b08e6 0x165c08587a71232) (w 0x154428b877b000a 0x2432002c0a70636 0x2c6450384f30dce 0xc6c2a8836f0b2e)) (q (w 0x30343c5403f814e 0x1401f81b912de 0xdbc28b878308e6 0x21d2002c31b0aa2) (w 0x1b9c02180390766 0x11ac3c385890b2e 0x139c50789e3110a 0x14941558c4b15de)))) (q (q (q (w 0xc6c053800505be 0x1dd41b785510ea6 0x1dca002c78d0f1e 0x1bf445a803f925e) (w 0x144c1b4859711e2 0x10e3c787750ea6 0x165455e843b0df1 0x45449d413b8a26)) (q (w 0x6ac475812b0046 0x1a3c2a086e5111a 0x149409d878b0a26 0x2dc3ba81950f1e) (w 0x4ac41a416f8f06 0x1604446850b0356 0x1a1410984190dca 0x8c1d980fd0a86))) (q (q (w 0x65405b816f0b12 0x149409d878b0ee6 0xcac3c1877b0422 0xbf43a98043064a) (w 0x144c3ba80050f02 0x27fc3a940438f1e 0xd4459888350256 0x1a143c384870ad6)) (q (w 0x154428980050f02 0x1e3c2c480230086 0x1b9c44a86e5111a 0x1dd40ca82df0422) (w 0x3f408a875281fb 0x85c3c785890046 0x2d6a07ec7730dca 0x1f341aa88e51292)))))) (q (q (q (q (q (w 0x3f42a141158736 0x144c10b83b30616 0x8c08a87830a4a 0x10c3c785970b12) (w 0x27b207ec0050f02 0x60a0dcc41b083e 0x22542b5821d86a2 0x149428985430dce)) (q (w 0x6e43a9830f090e 0x3f43bd86070f0e 0x165c01181150f06 0x154400287810b12) (w 0x3f602187750f1e 0x1e1c18782351321 0x45430387530f06 0x22d401f8752822b))) (q (q (w 0x1e0408a898d0dfa 0x1dd43c78513000a 0x1dca01fc0fd0086 0xd4609825902de) (w 0x143c08523097e 0x1dd43c785510a26 0x24c208ac77b0646 0x17c0dcc211170a)) (q (w 0x143c08685008a 0x8d6109803f098a 0x121c21a8c4f0ee5 0x154408a82350f0e) (w 0x1dec07e87750f1e 0x2ea01fc753007e 0x14843ba878f063a 0x1b9208ac03f0046)))) (q (q (q (w 0x1dd40b78541044e 0x1dec290878f0a26 0x1dec191875282df 0x1d4c0b78772846b) (w 0x8d401f802301fa 0x143c0877b022a 0x45c5d1878681fb 0xfc01180fd0ee6)) (q (w 0x1e3c0028781098a 0x12ca01fc0430eea 0x154400287810f6e 0xfc3c587750902) (w 0x10bc62740058f1e 0x15443b980050f0e 0x1e2c2ca87750902 0x1dca002c78f007e))) (q (q (w 0x10ec11a853d0a4e 0x1bf445a80050ef6 0xfc3c58595157a 0x1e3c002c7750a26) (w 0x2ab2021c78d007f 0x3f620f85230a2a 0x156a08ac0530601 0x11d41f54117814e)) (q (w 0x10ac3c3416f8792 0x238c16542d3883e 0x1382165c317110a 0xc6c4b543558542) (w 0xfae1ca89a68767 0x15aa22bc55f0a69 0xdae28c836b090a 0x11ce2ca842f0f81))))) (q (q (q (q (w 0x11fc19981010441 0x2a7c51d89451792 0x144c2a586330942 0x88621285230b2a) (w 0x144c3dd83071809 0xb62183c30f0b2a 0x25fc50e855d0012 0xae429b8259006a)) (q (w 0xc8417e8069060e 0x225411042d98636 0x1b94373888f0e0a 0xc842ca8513180a) (w 0x8a110c30f0646 0x1b32110c22105b2 0x2cac257835d06e2 0x6c41b87830042))) (q (q (w 0x11443a682210f42 0x5dc3ea83b30ade 0xbf41908707034e 0xc3c3dd883f0aa2) (w 0x2c54110883a85b3 0x262c16a850d0e46 0xc8438381a70766 0xb56187883f05fa)) (q (w 0x1c1c1d982d90011 0x2c06e400985aa 0x157c1cb82bb069e 0xb540fa81f10012) (w 0xc8417e81a700f6 0x1e0a004c3b30e0e 0x88400d88371656 0x1a6c41f874d0aa2)))) (q (q (q (w 0x241a8837306ea 0xc3c3dd83b30642 0xa6c12686e08013 0xdd4034400b8776) (w 0x1574178800b03a2 0xbf44bf8a1d0a1a 0x241cd85370636 0x111c140400b8642)) (q (w 0xdd4316401b8aba 0xd400d83bd06e6 0xe6c0058a3504b2 0xc8c19082fd0012) (w 0x22d4320877a8013 0x144c3da88f10dfa 0x2512005c8050b12 0xbf4384401b8a26))) (q (q (w 0x69e1ba893681bb 0x37651a80dd0e0d 0x8c06e83510015 0xdac0da40098012) (w 0x2a34541855b108a 0x16fc442889512aa 0x1b9437886e7111a 0xdbc3ae831b10ea)) (q (w 0x1f2c39388050aa2 0x200c21b85270a2e 0x2304042875c8017 0x15ac4a2846b0046) (w 0x145c3e58727112a 0x20142a8880306de 0x2e3bd800b0ffa 0x8443e684030c59)))))))) (q (q (q (q (q (w 0x1ed206ec71d08ae 0x251437b888d0f9e 0x10ac07c80dd0046 0x200c28b841b16ea) (w 0x1b9a06ec80506de 0x1d7405388750016 0x3743da88030a4e 0x224c486400b9002)) (q (w 0x37629385910f9e 0x1ce20dac4411009 0x1e940018837064e 0x214422087fd0856) (w 0x7c60118437087a 0x10dc2908a5f10a9 0x7c601181f1169e 0x22d40fcc1f90ecd))) (q (q (w 0x60c1a889d10dfa 0x214442a85891732 0x23e43b342218046 0x20dc42a86e7110a) (w 0x8845a7820303f2 0x1ff442881f110aa 0x10f421b842b0882 0x7e65bc86e683e3)) (q (w 0x162428b88170001 0x88611586e7112a 0x162428b852111ad 0x8c110822b0046) (w 0x1644d78b6e8443 0x83c19482330786 0xd444d240598542 0x8844ab82fd0002)))) (q (q (q (w 0xa8451980230b12 0x6022814b00b2 0x1b2c341861f05c5 0x8c1bf87ad01f2) (w 0x15c40d24221907e 0x65c446867917ea 0x1eb433680f9016e 0xefc1a880a71786)) (q (w 0x20fc3a587ed0442 0x164000876f13d6 0x110420d814b0542 0x10ac02280230a42) (w 0x10f40c5822b03e2 0x65e246862c8003 0x10f4220800b0f31 0x10f40c5822b0002))) (q (q (w 0x3e406e87c68003 0x8a005c8310f5a 0x4005806917b6 0xc3d640018046) (w 0x21dc3da400b907e 0x1a7c235875d0012 0x7c45b485890a42 0x12cc01184410856)) (q (w 0x37621581f10002 0x26ba110cb2710c5 0xc41f802b064e 0x2454110886d0f5a) (w 0x201401182c1008a 0x10f40f8800101ba 0x620d84410856 0x10e4429402b90ce))))) (q (q (q (q (w 0x16341df40dd9006 0x1f140ab870f0ea2 0x14b42888275068a 0x8c15d87ab0282) (w 0x113424c8247170e 0x55e022821509ae 0x1eac2d286f70efd 0xd143e288c70b1a)) (q (w 0x106c0ab82110a22 0x114011802b0a96 0x2e1c15d846b0f66 0x3320abc00101ba) (w 0x18742f281f181c2 0x1f143e7830109ea 0x1db41868053016e 0x8ae3d588030046))) (q (q (w 0x55c09e87ab01f2 0xae00087b30056 0x20f41ec812b0455 0xac3f941578422) (w 0x406e841b0f66 0x200c21f88608057 0xae000802b0457 0x108c429850711d9)) (q (w 0x8ce000802b0836 0xa840c183731365 0x18443e2424d8656 0x96642987ab027a) (w 0x1a7444685bf04a5 0x29404f81c30d26 0x2dc1ad8847112e 0xda42c683850612)))) (q (q (q (w 0x93412c886684a7 0x12cc429843310c2 0xac011841b0466 0x12cc42942338002) (w 0x401588610866 0x214c28c857884b3 0x8c433802b0966 0x17e413ac001107a)) (q (w 0xa06000876d0056 0x9d600082750ed9 0x113443c80150281 0xc9c0f987210fb2) (w 0x106c14082bb04ea 0x964119802b0002 0x10cc558885283e7 0xcac20d824d10c2))) (q (q (w 0x7ce000802b03e6 0x1eaa119c3d711d9 0x181c3a387e904a6 0x1db44338089107a) (w 0x8c62d58230849b 0x109c429824d10c1 0x8c01581f30846 0xa94271402b8002)) (w 0x93647c876c83e7 0x96619483950231 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139646097760297),(1,572023679639806007),(2,8389599272),(3,14794586003383372529668),(4,900786451900858393),(5,963840147568140385),(7,128657491853445),(8,139654554370151),(9,132506789388390),(11,128657491853459),(12,128657491853475),(13,1711437685778751580),(15,10920940888539839766533),(16,544996034964021289),(17,2080894),(18,314474553079768607494653681670),(19,316950433490434823810823036964),(21,139652271775785),(22,1878047778756960261),(26,13423403111),(28,1085497267937943648),(30,1056826),(31,991272),(32,1144045712696524903),(33,40),(34,15369789542),(39,933438224939442465862746030097),(42,8376927348570415014583655349927958),(43,9740205143287027277828),(44,72846340889416038670450784),(45,13422895236),(46,13422952585),(47,1049464614775734312),(52,1736788),(53,3300651857814417951957991792644616414795284486),(55,4722911475053365747753),(56,115457138711701987275923518),(57,1823983139865886726),(58,84628238863752264786550792),(59,8892389116999154401382),(60,15772442726),(62,11678236816),(65,99135754527523827993550865),(66,299612622483160863572188405766),(67,21270102351738023300006743253146869766),(68,125908511531209),(69,10330573045874991194120),(70,4612231018860465889339),(71,15827743304542046003208),(74,2576165635309260969648179771015253),(75,14757800630218742456341),(76,38690238458686993586675800),(77,130869245464505973024653331),(78,117108324352147),(84,102762089264516543759458309),(87,316949223900406283800890515475),(89,15385147564608570753065),(92,103367511432038939214929939),(93,4612231018859996053563),(94,10256777031044749778962),(95,28319895114709159577123716220913114587096032681990),(96,10604437650),(97,14362591383),(98,309521584107541998647336312868),(99,13909308957867918041123),(103,4612231018859996078168),(109,14499546197790021607442),(110,1026930674257174569),(114,8892402629997261037664),(119,65304613132084923109248317402902478852),(121,846844681869239046021054734367),(123,38388007003782237184106584),(124,57728051781671),(125,12913288357382577635351),(126,4464598511229095051300),(132,1032480683002443310565006475305),(135,871548476862218111511825686545),(137,10920940892388331905032),(138,2576083923407506437765246639874068),(139,1022641235424445851597449682969),(140,122060287901792),(141,124825206662251983023669283),(144,968391031363125350),(148,89464348029135995418124293),(150,51509978324425546537373823031492870148),(156,1052278654104520846009797214243),(157,37783396506509883763925051),(158,1112506214002770006),(159,1814694741419613348008145838254556868258111653805836861444),(160,11678310562),(161,421996660355358394052522362193109764456468),(162,8892321552552134705241),(165,1031448572971753574),(166,1333127618886967334),(167,111225898279995991730724905),(171,5152321368911817773594146635563049),(179,94905178336227173677178906),(181,132506923606118),(182,72846488431799448543617065),(183,13134604256868827963428),(188,3300675003329830372354129167358101015073333264),(189,4464580490782332067865),(192,1053963823134539830),(193,1085488470771179616),(197,131955623403632),(200,111225898279994892219064337),(201,2535603292888878115704199061209108),(203,72846525419916521230630984),(206,1032478869355459468289701797907),(207,8892402627798036660429),(208,8892402626148567720038),(210,1396149973036613654),(211,8449581680390569566304),(214,107599010140682712871411717),(218,900788103316054057),(220,5172611207969758099168261360386247),(222,945881095413808783310612480047),(223,945881095413808783310612480031),(224,124826313813712610708021289),(226,10920940888539705581585),(229,589438347625934209377495070747182319738900),(231,108312768168068),(232,128657491853511),(233,116009349562500),(234,124805442584708),(243,38690312223142541911695401),(244,117112149655684),(245,11953868503918762827780),(246,15237393443291700338707),(247,11953940565911115702276),(248,84628054121591950421434376),(249,1085497268139270289),(251,972894631594893445),(252,1697925784834580505),(253,1053968221517553861),(255,316950433158352895887979126825),(256,1026932878649892996),(257,72846193315469500938502240),(260,179226167279687),(261,179227241021511),(262,179227241136199),(263,118210990497894),(264,14362935495),(265,140203907735654),(266,9076870068534930620518),(268,572023129883992149),(270,1085484621674315869),(271,316949224417041256591838052393),(272,1067479020398936176),(273,6653437523477205392514944128811016),(275,68625756527883974797291421611711750199),(277,1080973869785620521),(278,70125630574459423805980768),(279,6653175108602655052064516156760072),(280,70125556787483128968052839),(281,1044961021927170211),(282,109959283679272),(283,963886876610732116),(284,207266331369569),(285,15385161086951452483604),(286,1824016129241743426),(287,930969599633477189229926424649),(288,1711437685778587740),(290,131957302051013),(291,9076843043636752203878),(292,129203489095812),(294,1531292600836481109),(297,2576175533993244645301423370870790),(300,986406529854414944),(302,107605466460576114031329316),(304,128452353245149422426816524),(306,122060287877216),(309,4237544503313436323885581404391463475304775705),(310,125909249663117),(312,572025880273805413),(313,75566940541934164860690642),(315,886401641934796751847922491415),(316,299617156656100321315827032089),(317,11437445230550092947478),(318,38690238458686993855086633),(319,1144036915529629793),(322,871548477895258297637496496160),(325,69288362307229247752488923074279055380),(330,12396644407632368042000),(331,12396716465226405969936),(332,12396716473473078755344),(333,114912724066400),(335,132505178579040),(336,132505178546272),(337,114912455172192),(339,1400688209428127769),(342,3791284592382594393244929773927636009186541572),(347,14647120165776485146642),(353,107598235323379625314517013),(354,157161455044745195364817316328531056018260326991924020183858053126),(355,12544200349672429617172),(357,1032478566496707172587595644934),(358,59157542141214070751696524022722928660),(359,15348082916582480035865),(361,125352446599271),(368,292180146544188141653834743833),(370,8376952117346056291189497501507625),(371,139654083911793),(375,111225898279992692994342953),(377,16107864176),(379,9076770979996205891730),(380,309521886523486869286535528536),(384,314463369556517323107945578504),(386,15089733908562725355524),(392,1711437685778710625),(402,119311441764448),(404,119311441666144),(405,119311307448416),(407,126035128903320455160176660),(411,20771662180299868122970398720482828338),(412,4686036011204020633704),(415,124826092304153396034289690),(419,900786453511741480),(421,1085488470972538976),(422,47189459995473967980527260616219557894),(426,1085498367650898016),(427,106390195064580722116984864),(428,117661166960743),(435,12544308438262711230483),(438,3969995448633480374553803174080567806540660742),(441,121510733455456),(442,121510330736736),(443,4612109404626821242905),(444,121510666272865),(446,58492319678461747373417646082906054687),(448,58492968715569064226871214046093844549),(454,10920940896237092413475),(455,11437512780695071793171),(456,1396233540551032887),(457,13577366650332568428585),(458,122610245099616),(459,140202699612256),(460,122610244640864),(461,140202699579488),(462,140202699120736),(465,13503584176538450182190),(466,1144036915530088606),(467,2454458795566284658305981558964249),(468,10920940892388331823109),(469,311992929976338370547667189790),(471,15200680133768086650972),(474,122610379268192),(475,122610110832736),(476,121510599204960),(478,122060556402784),(479,122060556337248),(480,9224457524769951891552),(481,120960776274016),(486,886400735498758529248056123433),(488,2531773935528590794361469021604065004297633722601247391748),(489,8892407123699404046438),(493,15235047526),(494,9076870065234516426854),(496,1126035162478100684),(497,12544182333624384331796),(499,7971868421699069449160649796501540),(501,8117553798962057125984),(502,13134568226422339960868),(504,34894779011851063932903739518741833777086132895750),(510,2576153252886442818772276817051689),(511,77077433733635004814925865),(512,8892299034559366611040),(515,563012082338439193),(517,131407277252710),(518,135805323763814),(519,132506789159014),(520,128108474212454),(521,128108407095399),(522,16577650790),(523,138003206545613),(524,17114783846),(526,131956697071721),(546,132507192090726),(547,140203773485158),(548,140203772993638),(550,132507191599206),(554,65968943141580608564037695745023950854),(555,1148550410828300384),(556,118761215230047),(557,124825944829290444594233394),(558,7969961829224621981798),(559,1085498367449604297),(560,1022576860345988873118645239867),(566,6288114014423219002721822799487001),(567,299617157098880735777294835785),(569,4612235524110300356709),(584,16108069092),(591,163424709612943488351884935172),(593,4103511359879034376755541690397597659153285136),(600,13134626772667739963428),(601,125908377215078),(603,38388007003775087405359145),(604,1085493419446018249),(606,31133492715769044853112836),(607,109959283810407),(608,1144046262788374702),(626,1603346895869878313),(627,4612235513113103474713),(628,215511124738119),(634,4686035977114931642390),(668,129757741654118),(674,1693423836756508760),(675,6287861433851449305176072557559812),(678,1711438235534524523),(682,38388006981262589779492923),(688,46524764867941886511605572965608136724),(692,1711438235534458972),(694,38690238400128652954697753),(700,4686036008453832106009),(701,9076766475296261193824),(702,113643491687321268010688537),(706,17114710238),(707,4612231018860734324821),(719,14351864145614343290884),(721,14499438098204019703812),(723,119988322720105807885680644),(724,14647012050793696116740),(726,262472306053458114634186244119),(727,1783450743219552262),(728,1841997538375368710),(729,1751925545827958790),(730,124824616366432827151122451),(731,299612925305010673274476331028),(732,4464621025928092917792),(733,3481897),(734,3514709),(735,3547417),(736,6368991072266166685358398306828292),(737,3252489),(739,1765436344710070278),(740,126034501605920164077404172),(741,1805968741356404742),(743,14093889002891697938487),(745,15053020601789300105250),(746,1261056276323049479),(748,8052884171140554860415204760682514),(749,8458052039456695282286245492465732),(750,3350807),(754,3514649),(755,14020102025499227594853),(756,777464730501241050458788831238),(758,3416349),(759,3547421),(762,107598678076773038303813667),(763,3252519),(765,13208400238713586335751),(768,3088681),(770,3547433),(774,17613974854745491238333836469593194500),(775,84628017489329074265554952),(777,3547437),(778,2393542227302386202213211216969736),(780,3449143),(783,3547447),(784,3383611),(785,3416379),(787,14093889002893443186743),(789,38083487868848175575072774),(790,1053962173263970376),(791,3187015),(794,3252549),(795,20937592543552549369948128208811835396),(797,10920981455571303735301),(799,3252551),(804,1783483732595408962),(805,3514697),(806,13872523567110497902696),(807,277332120402588647808542720046),(808,513165417214728501452112072490108867182600),(810,3481959),(811,1837526928123854914),(812,3481969),(813,3514711),(817,12544308438262711230531),(818,3318097),(820,1769972933713297474),(823,113945981428162206223736900),(824,3449173),(825,19275996696640531701791573239889805380),(826,38690238400123704951062553),(828,3383639),(830,262470491963644309505084358662),(831,3800421132487614603289),(832,128657491853352),(834,1148550411500175462),(843,115154907193743536816980016),(844,3514721),(845,1053962173935091798),(847,132506990714982),(848,128657491853366),(849,8707908163812029775992),(852,14462819345579271913478),(853,3449189),(854,3121509),(855,8681188260796184015344349456179236),(857,972894631460708448),(859,120411020501088),(860,89070240825468),(865,36574286151890077655646281),(866,13872514559910437724247),(871,1026930674324283495),(872,89464975092333711976595481),(875,38690090668519285766406164),(876,4464580490782332067860),(877,124826092412252981700476978),(878,4686036011203349413976),(879,13872528070710125191209),(880,1053962173800874068),(881,130306423800013),(884,36574359961388218787110948),(885,1148553160682152146),(889,8191327264458147430550),(890,109959283744857),(898,3383679),(899,117661166936153),(902,572025880273756185),(906,1693423287269269592),(908,1031442525658038374),(910,1148550411701502054),(912,8781695138458540515430),(916,9076883580981200863334),(917,4259758152510924064703371286466590236755279974),(918,109959283679286),(919,14610105065593773359110),(920,31058203372630771788482624806783132702360884789252),(922,51513588684945884393682258783946219545),(923,163424709428498568361369796612),(926,65139919990880510663661042042843299846),(928,7895936126960530301017),(930,1062977070777794662),(936,14093889002892771680311),(941,14362271847),(943,262473817026188621641226010630),(946,163424709797464981081071755273),(948,8892393618949313044681),(956,138003475005653),(958,30529029805961730265759748),(962,118761551708229),(964,4722929482856751865876),(974,103366958029716727928602697),(977,299617157098745611293919879193),(985,109958210052137),(990,262470491963644302907209203716),(999,1396185707433091110),(1000,67402079078055601664311369),(1001,10920927395333814951944),(1003,10920940896236622602248),(1004,8560307181928007909478),(1005,71946574860356863640295481267324092420),(1008,37782916774056632907096084),(1011,421969742433686649593598532539770254524420),(1015,1837537374759501890),(1018,1053968220577890406),(1023,9076883580983482826854),(1030,277330608654923735874344075280),(1031,127558718562509),(1032,4259616578595100570320607021079772953288245254),(1034,20771236197689596407122685676897861638),(1039,106390195001530327400906769),(1041,572025880273756248),(1043,13872496542763081982025),(1052,1126024166086713446),(1057,124826313813684573161381915),(1058,7708157486397560813708492415868948),(1060,72846414752968926645887181),(1061,126035128867289459990429732),(1062,124825317383255969558241315),(1063,89464311009554755215458329),(1068,1693423287269269608),(1070,63477776523861256272513163484960849951),(1078,1031444725486919776),(1079,117655865139289),(1080,106390194929469434559651872),(1081,37783396483990236627861545),(1082,13872496543862660702233),(1083,38690238458686994324848699),(1086,316949828990609012000148881444),(1088,1067478470845169868),(1089,9224362947534483267686),(1090,3416405),(1091,38690238463182896901144617),(1092,262470492258837264976979705860),(1093,999917329072070758),(1094,3383607),(1095,3383655),(1096,35062907538965853551124521),(1097,3088695),(1098,3416445),(1099,106390195055573523063570457),(1101,1711438235534270523),(1102,316950433269051355485077651482),(1104,9076798001594171441248),(1105,13872514559911377248344),(1106,128657491853432),(1108,108203177889075699699343401),(1109,37783433323428591448956969),(1110,9076798002144061595798),(1112,871548477969045276132028710937),(1113,89464347885024655834382341),(1114,3449209),(1115,2535603294400404433197498408599625),(1117,130870684594282594797142024),(1118,8412688192243150422148),(1119,2596457951153752739106110466359328),(1121,37783396506511534373740631),(1122,968391031362732127),(1124,2393579370944173768337144630509593),(1125,21270224100671354205007912149505785888),(1126,562182197476450302100898720544606961229879),(1127,38690238463192243219791896),(1128,11437553330685313736729),(1130,120960709206112),(1132,113945538557683450266665028),(1134,15348236069760230293592),(1135,36574359943371621254332436),(1137,3416421),(1139,124825649627337668176429078),(1141,1396185707433091094),(1143,106390195055573522660851737),(1144,14020102025498824769595),(1145,1711438235668815973),(1146,4612149944720518766633),(1147,125733008151404737698005080),(1148,1531292598621872153),(1149,10330613570576129925140),(1150,4722911477805097984036),(1151,10478164997470484111379),(1152,1062975420436652134),(1153,38690238463192242951258200),(1154,314474553190503138224532578359),(1155,4807418863131162793482856345837588),(1158,13872528070710259359829),(1159,316949224232519763310613438470),(1160,2576083919175749542257884496314388),(1163,1693419987257696329),(1165,579421832812679787967843074144),(1166,1414200105942573098),(1168,14020102026598940573804),(1170,25692736069540179337207812),(1172,13872528070707239002137),(1173,1085496718383685828),(1174,14056950439162633568278),(1175,113643749955257345163845657),(1176,8892375604550803603669),(1178,1126035162142490726),(1180,963836846683783193),(1182,287234733911821991750637264932),(1183,15385161086952526356521),(1184,1878071421747208284),(1185,11437445230550093021225),(1187,114852675792889672456904781),(1188,8892330561406831796320),(1190,3088665),(1191,37783396483989137921630263),(1192,562166577120408441666144770426187683143702),(1194,11437512782895236112425),(1196,13134590742770135670820),(1197,299612925305010673274476371988),(1198,84628054328766330044620820),(1199,84627943648301887787311124),(1200,1085489570484133984),(1201,3726679198787327827993),(1202,936844390609027208),(1203,99136086609449551411879961),(1209,34894779011851728546941248778129192442921580888070),(1210,11437373172956055093273),(1211,2596457949340253378764817906139184),(1212,316950433490434823809615339568),(1213,38690238310050062934695961),(1216,12544339963460102823956),(1217,102763306790159455309414420),(1219,37782916828106975730884644),(1220,421969742433676744562126997497282730000388),(1222,14020102025498824810555),(1223,6003850765341599181564842969604119),(1226,13872528070708044423193),(1227,84628054391824420939399176),(1228,103367511454560235954036806),(1230,8377244302933504334685852137906231),(1231,1022576255735541137062188507191),(1233,316950433490470861954899214424),(1234,572025880273715288),(1236,6510288969),(1237,131956697178221),(1238,103367511405016791560798230),(1239,8154447287659701805158),(1240,13872528070710125199415),(1241,72846340916446987921522889),(1242,1085497817693896762),(1245,262466260354309245034119086084),(1246,120960238485599),(1247,7896161296495799967828),(1248,28412966877252667945926681),(1251,8560262142083443769353),(1252,9076870065228073197607),(1253,14362288247),(1254,116556353511513),(1255,316950735684996239319758200873),(1256,14020102026598940573788),(1257,32154463421436684779508246098153927193300425768976),(1258,2576128491667288936085706539925510),(1259,13909408048608418037852),(1260,1769974583719051330),(1261,113643749955257346237980760),(1262,132507124867277),(1263,113945981428178700777390172),(1267,1148555360443539675),(1268,572025880273813605),(1269,117655865073749),(1270,1148550411701747814),(1272,2150187987981889525463080228667396),(1273,113643491687329513744179241),(1274,102762974726248130400165907),(1275,1711438235534499917),(1276,1080989263015518249),(1278,135805525598404),(1280,1351139264590807057),(1282,13134604256868827963433),(1284,421971237815191811144269818851914223239172),(1286,114852675792889672121458773),(1289,109954786861065),(1290,84628386437713650757304337),(1291,2576128492272047016320048250077190),(1292,13208332683067693391913),(1295,1031441420710101064),(1296,89464311009550906924777497),(1297,1026938368556343333),(1298,12544308441011288948761),(1300,107598678076773038304280617),(1305,1085493419445952713),(1306,954873080286224409),(1307,102762974748767778006278164),(1308,107598678099292685909925924),(1313,4382559234806134603776467419316554896494444550),(1317,15237560108917600051250),(1319,115457138711704186634117151),(1320,2924855),(1321,15237582615369187237914),(1322,314474553190503139324984098864),(1325,1022577162761888692365320183849),(1326,58160621122086417846642413886219993108),(1334,871548477969045275582340440096),(1335,15237560108917600051259),(1339,1032473428561955796012945842181),(1343,15906668763),(1344,1080992568060772464),(1345,10330573020586223763473),(1347,128657491853436),(1350,11437512782895235981337),(1353,84628054148616846921859080),(1355,316950433490448341207177887785),(1357,14462751817976563679278),(1358,7221379650771432515789579843346473),(1362,38690238310050061995171865),(1364,4464598511229095051305),(1367,9261373532570816012486),(1368,1044961022128595145),(1369,1414200106143932451),(1370,14499438109751106387972),(1371,4280153588490136117289),(1373,10330573020586693566469),(1374,14020102025498824941627),(1376,3456776133339972999802994985281808532812906500),(1383,2793783),(1389,116006530498644),(1390,2454463750953809558977229491585060),(1395,21270183535853054370894114311654572120),(1396,316950433453518819314602049624),(1399,37783433354948290946965529),(1400,1711438235534524507),(1401,135804183290052),(1403,118780098020886115820675078),(1411,14020552387111433437276),(1412,36573991008492346287743012),(1420,38690238463174099734249497),(1421,1085495067505434821),(1422,1607855444104937564),(1423,4381527900318824842829948651348066),(1425,4612194984565418827801),(1429,4612235514213554683945),(1431,102762421346443917250895892),(1435,10330573020586223779857),(1436,84628386437713650757320721),(1437,38690238463181244076466188),(1438,309521886523486864888958820437),(1440,132507124957389),(1441,127244054745455832122859556),(1443,107599010140684363212816420),(1448,11437512780695071825939),(1450,1031445275444158665),(1452,900785902145151001),(1454,881448370989410184924271812644),(1460,1080973869852729385),(1461,4722929499350298722345),(1465,6288235307460345269194200354848786),(1466,1026930674324283433),(1468,1878069769929400345),(1470,1080989268317249641),(1472,1053967671761666148),(1473,128657491853336),(1475,1085497817693896824),(1478,15348087403687419494408),(1479,113643749955258444944179241),(1481,125358553628789),(1483,59153242270379607570387240501977481252),(1484,15301812341),(1490,72846230213461798211363014),(1491,1603350193733673001),(1492,125358553636981),(1493,113945095817803035383988232),(1495,170428463505415),(1496,11437553339481406758953),(1499,113643749955258445950918697),(1500,958518),(1502,115457138711701986202050622),(1505,12544330956260780974100),(1506,13134604257418516668457),(1511,13134604257418583777347),(1512,31241013755899047813867827181415810804602642759686),(1513,113643749955258445950787609),(1514,7971754532725210340484412470247428),(1516,7584161816),(1517,572025880273756245),(1520,812120101569158100485777981445),(1527,10478187529762272133140),(1528,1860043274912604195),(1535,8389615736),(1541,108203325431499792375685158),(1543,14056905430107817541668),(1546,13134644785966536532009),(1554,10330613578275664355353),(1555,13909331477518141128740),(1560,1711438235534499932),(1561,127558718603373),(1562,484618917527829562866940207142944716955670),(1564,208915598811233),(1566,1697927436652347484),(1568,1085497817693896837),(1574,106390194929467785090826265),(1575,38690238463192243219791927),(1577,13872496543862459277337),(1579,10330573028283207852052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442389 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c412c824d1079 0x11ac5c3856b0dfa 0xa84011854b0a36 0x20bc433803906de) (w 0x1f140dd87aa849b 0x1c1426e84990aee 0x146c29483110dee 0x8c433858d0a96)) (q (w 0x2184015824d105e 0x9d620d8001084e 0x203206dc0db0d51 0xf8c27e808108c2) (w 0x29c58c8c4d01e2 0x1bdc1b087c50216 0x1bf433887030bde 0x152c50687010d32))) (q (q (w 0xcc43b683150b1a 0x93413a846b170e 0x1fa4417886110ce 0x109c01182170056) (w 0x241c1fb424d8002 0x2bdc2a5858d0d46 0x34088886700b2 0x1140118719002a)) (q (w 0x563b687470fd2 0x26b433d8b7910cd 0x5441e8303016e 0xac417841b0eda) (w 0x1b0401187ab0a5a 0x110c35f862f0416 0x93400083df098a 0x1f3c3e24015842e)))) (q (q (q (w 0xdbc61886f7111a 0x20bc011886705ce 0x21843d580f90056 0x1f1200ac001002a) (w 0x187c3e7411192f6 0x30cc2b5424d81f2 0x152c1b7824d0e06 0x106c43387c50a36)) (q (w 0x4015882f0046 0x1eac00a87b3008a 0x139c41e40158002 0x20bc06e820310ce) (w 0x10cc20e84230056 0x1f142ab801510a6 0xb1213ac0230002 0x1c142f7856d0712))) (q (q (w 0xf940f288bf0c42 0x1bdc381850109e6 0x25ec552810b014e 0x163418a8557131a) (w 0x1f1413a836310ce 0x1d1c06e82170046 0x10cc0158b93105e 0x1db4000801510a6)) (q (w 0x5240b840018002 0x56c0cd85f50236 0x2e4a00ac1270796 0x149c17c402b9752) (w 0xd4c04a411b9732 0x5261cd8022812b 0xec40668283138d 0x83c22e837f015a))))) (q (q (q (q (w 0xc9c15c840f1116 0x212428781a682b7 0x112c5d2892b03a2 0x21b419581f50542) (w 0x94412a83ec834f 0x90e121884884a3 0x7a437186eb0925 0x11420c814b1202)) (q (w 0x218411584270466 0x2292115c0010836 0x7d416d880f13ce 0x143c02283d50f66) (w 0x420d85070a16 0x84c0dc868484eb 0x8ac13a84b90f66 0x3c20dcc0010836))) (q (q (w 0x2c6a115c0a70216 0xe6403e4275853e 0x113426b83bf0122 0xdcc46a806702ae) (w 0xfd4498805b08ae 0x8043c68867008a 0x23ac3e2406784ea 0x8c1148645111a)) (q (w 0x1db405b871d00a6 0x235417e883d0422 0x1eac401878d05ae 0x1ab412041578506) (w 0x49c4f683ed0046 0x229422284dd08d6 0x214c433835106e6 0x1f41cc88a48403)))) (q (q (q (w 0xefc048844d088a 0x374100815709c2 0x19c017803103fa 0xbe3c681d704ea) (w 0x222a018c8390421 0xe5c01140678692 0xa3424088048123 0x25420abc4d1099e)) (q (w 0x3a0fec30f016e 0x1de445e841706e6 0xc8c00442018a1a 0x3765ba80dc8013) (w 0x1da054c3190151 0x14cc05c40778026 0x61ff80008173 0x210a0a5c0450295))) (q (q (w 0x145c5e941c38386 0xa0618a8c4c84eb 0xce20cdc19b1099 0xc8c4ae429f8a42) (w 0x68602281a0854b 0xbba0a7c433029d 0x71c44442c58866 0x8fe28a823e85ab)) (q (w 0x80a16bc52f0799 0xd8c11542038802 0xb661818aee8457 0x9e2171c5190d5d) (w 0x146c19742798882 0xbbe29888c885cf 0x253a17cc52f08dd 0x144c07b4307887a)))))) (q (q (q (q (q (w 0xb8629982e081ef 0x21ca079c0f501e5 0x7344f840f5831e 0xc8e18783a6839b) (w 0x230a197cbaf17a9 0x146c16643338a26 0xce628d8844859b 0x268a1a4c515116d)) (q (w 0x6541fe434f8a26 0xd6e28e867286a7 0x7f202ac53300a9 0x2ebc07741fd8a66) (w 0xd76216898e81df 0xcda113c52d044d 0x147414543378a9e 0xdae28e8a428517))) (q (q (w 0xab20bcc44102f1 0x14b446642ad8cc6 0xe5e44a8568870b 0x22b205fc319017d) (w 0x14dc0114399864e 0xe9e2ae80228737 0x8a1d8c55f0045 0x84c01143b38832)) (q (w 0xeee25a80228427 0x8a1e6c4bb0045 0xe8401143d78892 0xe7e1cf80228743) (w 0x8a1ecc4470045 0x1614011439d873a 0xf962c0802287c7 0x8a1fec5830045)))) (q (q (q (w 0x15bc1d240238afe 0xffe2b784c0874b 0x9fa020c56f0081 0x15bc008427f8ade) (w 0xf4652583d08023 0x84a200c21309b5 0xedc26f84e30826 0x6ec2aa43b78656)) (q (w 0xf740a482108807 0x104e03c83d90046 0xc640298a9312bd 0x40e081827e882f) (w 0x2ca13fc2b90e55 0xc344cb441986a2 0x81c1868224884b 0x39620780e48873))) (q (q (w 0x198452780af0b51 0x17d412882950946 0x163c0a682c510fa 0x1c1423e8959031e) (w 0x1b9c53b88e30dca 0x18140e286ed0cb2 0xc6c28b85430de2 0x2be09384370a42)) (q (w 0xe6c0a483990de5 0x2a6a0a6c2b9064a 0x2acc3a8815f0b46 0x188438281bd123a) (w 0x63404743998376 0x40c445408f80a2 0xf6c28841038242 0xa2e14586e687b7))))) (q (q (q (q (w 0xf92221c1df12b5 0x112610984478766 0xd241da849509bd 0x18b4543852707c6) (w 0xe9c5c088a50d42 0xd4422485490762 0xed620780130426 0x2d44537895500d5)) (q (w 0x27741da406b911a 0x74410a43b58426 0x142c1d883a70893 0x27741f2844d8766) (w 0xed61d98213076a 0xf8403c80310ffd 0x13841bd83790542 0xd0c49a8a7e86f3))) (q (q (w 0xb621bcc4dd06f2 0x219c41e876d0a96 0x20fc0da817a87c3 0xf8438386dd0ede) (w 0x11ac1a8837300d2 0x45441f44578086 0xa7c3b788050f8e 0xc3408a445d8e0e)) (q (w 0x200c3e2883d0eda 0x2234468411588ba 0x1eb43e3883f0dca 0x1c1c14f85430ede) (w 0x2bcc06e802f1732 0x10c22b837b1262 0x1424283846b076a 0x1eb2017c4150a3e)))) (q (q (q (w 0x115e3d5872d0dba 0x5c54387410db9 0x117600c800f114a 0x215441f84370db1) (w 0x2f0a230c6dd0f1e 0x20fc05388d1159e 0x1b743b787ad0f8e 0xc0c3b6446f87c2)) (q (w 0x11ba181c9eb107a 0x1a41a8830308d6 0x4243738b8e88df 0x23da084c4370a26) (w 0x11d62898397872e 0x11e61d883a71701 0x144c2a5858915cd 0xf041d9844888f7))) (q (q (w 0x843d64449889a 0x26cc316447f8f1e 0xbf418b81190682 0x221444a8338890b) (w 0x221405487da8673 0x6d44f986f10dce 0x29c28b8259100a 0x84c034846f090a)) (q (w 0x11fc3c783730a4e 0x219c3f68a870f5a 0x126413783510ede 0x2a626b846309aa) (w 0xd4410984850db9 0x118c26a826f08d6 0x843aa448589ae 0x8402144938ea6))))))) (q (q (q (q (q (q (w 0x21d417386e6892f 0x29c24b87730856 0x121429184930636 0x124e054849908d6) (w 0x2b43e281950c29 0xcb4029839b05f6 0x4dc2988803006a 0x22343f081aa865b)) (q (w 0x20f405b88f90cda 0x29c08c832d04b2 0xcb609b85310eda 0x1f8430b85ff0e69) (w 0x1fa412c88030672 0xcb4237804102ee 0x135c231846b06a2 0x1eac1a183410152))) (q (q (w 0x124c3b680a70f1a 0xbf408c404180d2 0x1061a084d70082 0x105428880450929) (w 0xd0c020821308de 0x106231826f068a 0x1a8434080210909 0x9bc0348041114a)) (q (w 0x10605484630932 0x117436e822d0011 0x1a040e780210426 0x3c00c80171706) (w 0x1041b98181114a 0x135423184d70152 0x9bc23583510932 0xc9420a82f68083)))) (q (q (q (w 0x2a422e83b48153 0x74c0e8846b06a2 0xdcc00c800f002e 0x14c5c6400f84de) (w 0x200c05b830d0832 0x1db43c68adb10a6 0x462054c2c110ce 0xdcc03d83a505a2)) (q (w 0x2e64383854282ef 0x15ec0bb8510839f 0x13d203dc07b0182 0x1f1405480b701c2) (w 0xb04433876d15b6 0x1dbc0fe883e8153 0x2a40e7829f0dca 0x10c1bf852d022a))) (q (q (w 0x20e4168811908ae 0xed403d814107b6 0x106c26c840f0256 0x11ac1a887ff0e52) (w 0x3c2328467091a 0x49c6138c5280f7 0x1dbc3c78855100a 0x119c20780308153)) (q (w 0xde403d800f08ca 0x3c233804104de 0xee4150802e8063 0xbe020826f09c2) (w 0x214c41e8419059d 0x6ec235829f0eda 0x2254120407b832a 0x43e788530c2e))))) (q (q (q (q (w 0x61a8807b01f2 0xc8a03dc02f0061 0x2e640938b090376 0x21543e3883f0012) (w 0x1f12060c76f10ce 0x11ac0608001053e 0x1e3414f878e8003 0x11ac1a884570002)) (q (w 0x620d840f081a 0xc420a83b300f6 0xc60078465091a 0xecc41c848d0001) (w 0xc423282bd0a22 0x1442000c00f08ce 0xc423282bd005e 0x6000800f08ce))) (q (q (w 0x4007c26f1101 0x28d418b875c805f 0x7441a283788063 0x11242378415042a) (w 0x9bc017848d008a 0xba03dc0010082 0x2442017c07b0026 0x1e343e28803014e)) (q (w 0x2d643b6407b8eda 0x10a440240c18062 0xd443d9878d0dba 0xb04060802f08d6) (w 0x1e3c05f87ac81c3 0x201444685bf0c0a 0x1bc43b7874b0fda 0x145c2a1847b0dca)))) (q (q (q (w 0x456294846b06a2 0x17842ff80bf0f55 0x1e3405383390c2e 0x1fa43a3876d1006) (w 0x304070811510ce 0xbc23583510582 0x11ac14f8b86817f 0x16244ef885881c3)) (q (w 0x22aa08ac54b1732 0x4544298803078e 0x1ecc235854b01c2 0x21540048aa881c3) (w 0x3843b788670442 0x1e3c070c46b098a 0xbc05f806906e6 0x8d436e414186a2))) (q (q (w 0xfa4058875e82ef 0x1aac0d48ab3066e 0x6ec0ca888d0c42 0x15ac3e286f70dfa) (w 0xf1c210845108ae 0x214c40188a50a32 0x5dc3a38b870eda 0xdcc07081410a96)) (q (w 0x11ac1a880bf00d2 0x2fe017852904de 0x214a070ca511761 0x5062a5829f1656) (w 0xd4a070c0e11789 0x21543e387ad1732 0x14440a082a910ce 0x4423384650086)))))) (q (q (q (q (q (w 0x46235839d08ba 0x215441f830f1551 0x154401e41778ede 0xf1c5958b1f007b) (w 0x15440fe83ae8353 0x1d9c3df88370f4a 0x5de5cc81770352 0x5dc43381a910a5)) (q (w 0x7dc124811d0256 0x11a404e83e50a12 0x125406f846708ca 0xe94061846b0086) (w 0xd4408c837f0022 0x69c1b982a104de 0xbc1aa841b0656 0x4543c640118082))) (q (q (w 0xcac4b0409d8f1e 0x1eb45cc80e08187 0x50443388550f8e 0x440618149013a) (w 0xd440d383550836 0x46020802f08d6 0x138204ec17b107d 0x30e02082a10896)) (q (w 0x1b0c41384f913ad 0x2a1c316869b0a26 0xdfc1a08149114a 0xbc06180bf07c6) (w 0x9bc23583510082 0x2cac3c640c3891a 0x1544017835101bf 0x30c44040e190ce)))) (q (q (q (w 0xf8a08cc26f0022 0x2e1c1a08041017e 0x92c13784950232 0x214c07087c48283) (w 0x8a070c141170e 0x5061d987830292 0x5de0a4839b1141 0x22542b5803d0ad1)) (q (w 0x1b3c0e7846b0dce 0x149416f8b9906a2 0x5ee3c7800101c2 0x50401a81770f05) (w 0x1254231846702f6 0xf42b5414184de 0x5ee1cb86e7112a 0x23f20d4c30b104e))) (q (q (w 0x49c01ecb2b007a 0x6a43fe41cf88d6 0x2dd45cc846b039e 0x3840a080010a4a) (w 0xf441b400186a2 0xbc01a81771446 0x50423583510002 0xe6c011400181c2)) (q (w 0x86c4cc403d8292 0xdfc0a88a2907da 0x4ac33c860511c6 0x1b9437886e70046) (w 0x2aa42a183b30826 0xf441f85250616 0x21542338463024e 0x2dd40008805150e))))) (q (q (q (q (w 0x9bc23583730282 0x150a000c0e11732 0x50629282ab11b2 0x150c27884f306b5) (w 0xc5c0ef85db0dce 0x201442a8831086a 0x3043fb41a99732 0x6000800e839f)) (q (w 0x3e3fb83730c59 0x26d20e9c37300d1 0x1b9c44a856b0aa2 0x42358351104e) (w 0x11220fbc0e10a26 0x1a6c0fb821b8026 0x6400b81d502ee 0x74c62086e103a2))) (q (q (w 0x4246800f0082 0xdcc418400f84de 0x4262800f0442 0x9dc22d83aa801f) (w 0x12f44d682f901fe 0x1b0c0ec8679111e 0x81c37280290146 0x10a436c82ab0282)) (q (w 0x1eb441f8917062e 0x145c3a587ed100a 0x10a40bd40298a46 0x148c28b8917062e) (w 0x15ac2a887b48147 0x22d425f854281ff 0x28c0e780ff0dfa 0xf0401e85230052)))) (q (q (q (w 0x11ac1a88331068a 0x3c28b82c10082 0x7dc543400f81c2 0x1234137800f0c5a) (w 0x5241f140298002 0x1a6c014821a8147 0x6400b81d50146 0x1234020800f1882)) (q (w 0xdea000c26f0002 0x4137800f8022 0x4661e853e8003 0x104000834107c5) (w 0x112c12c84608003 0x104270831b0542 0x3842358351014e 0x45200bc2a10002))) (q (q (w 0x1dbc01780c305a6 0x3842358351002e 0x2fc1b980690002 0x2fc00040178002) (w 0x1b3c21481968033 0x22d442c8119005e 0x16242a585630dfa 0x4289846b06a2)) (q (w 0x613780e1002e 0x5c137800f0031 0x8143d1876e801f 0x1cda00bc8050a2a) (w 0x22c06681e301e6 0x2dc02986d10452 0x1eb441f876f0e0e 0x10dc40287ed082a)))))))) (q (q (q (q (q (q (q (w 0xa0c00b83dd024e 0x714368812b09be 0x19e42df86050c96 0x1b9437886ef111a) (w 0x10d4093807918a6 0x3c22280e5100a 0xdcc54388670a42 0x5e3c7876f06ea)) (q (w 0x5c1d983a707c9 0xdd41b98a87088a 0x504051883e802f 0x201421a831703be) (w 0x1454007835101ca 0x6600b883110ce 0x1b9c44288e306d9 0x10d418b81df0a86))) (q (q (w 0x148407288050352 0x1d2c00783510032 0x219c28a83df0fda 0x237200cc0171062) (w 0x145421a83170596 0xa8420784e28053 0x84c2908029100a 0xd4400b88310032)) (q (w 0x219c3f6874b001e 0x219c24c847e802f 0xa8400b800f09be 0x27cc300884e8033) (w 0x1eb400c88050012 0x148c3c781270a2a 0x5e433876f002e 0x40a00cc515176d)))) (q (q (q (w 0xa61938883135e 0x150c017c43d0f1d 0x84c1f240418a2e 0x314c30087d280f3) (w 0x19443e340bf80a6 0x8a441f8291016e 0x93c37181ef0572 0x18c402287f507f2)) (q (w 0x54c04f859f026e 0x18143ed864b071a 0x1fb43a586f10dde 0x2154029802f0582) (w 0x63c293801d017e 0x187c04587e68187 0xba4341808b8b7e 0x1fc1df87c706fe))) (q (q (w 0xdd4133803300ba 0x1143fa83f904da 0xc9441f8359016e 0x27cc49484eb0b36) (w 0x85c17e87ed0186 0x7405f885500a6 0x842019c18f0a4e 0x200a02ec215007a)) (q (w 0x2df420e88530862 0x3860a483fc8187 0x1cba007c00f0921 0x7142b0812d0b4e) (w 0x223409389550336 0x1bc430285bf0dca 0x1cbc2d3834c81ff 0x2f8439b4115836e))))) (q (q (q (q (w 0x2d405b815102f2 0x1512096c0530162 0x110a0a0cabb129a 0x113403c41798882) (w 0x2dca0bdc3b30426 0x18f43218ab50bba 0x13fc1e78ac0832f 0x7c0cb8209080a)) (q (w 0x22344478605071e 0x4dc2a286e50de2 0x84c270401f8856 0x106c5ba82d30542) (w 0x66e4a48478832f 0x6a642889ab060d 0x214c29380bb0f7d 0x65e0cb89f8836f))) (q (q (w 0x10020e7cb4102f5 0x20a42c48183001e 0x20dc18782d910ee 0x15444298203081e) (w 0x224c0d5400f8542 0x149c18780b70a86 0x5240cd803c83a7 0x20a419581d3106e)) (q (w 0x4dc04284b70932 0x1cec00782d30042 0x65429385130fba 0x1942007c8530352) (w 0x235441b80b7166e 0x15ac1a8836f1052 0x1bc437385bf112a 0x1ff4004805313e6)))) (q (q (q (w 0x154428987dd001e 0x3e42987bf0a4e 0x5b6150816d0405 0x66e02687651311) (w 0x21444d583070f7d 0x6a63c387a510a6 0x75624c80210425 0x1aa409b80b50349)) (q (w 0xc3c0b68836816b 0x33c33e416d8012 0x2c459c40cf831a 0xea41c6867d0f7a) (w 0x33e1908527019e 0x6240998b5108a9 0x2a342938649019e 0x11dc44685bf0c0a))) (q (q (w 0x21dc37286f106ca 0x165c497811b0132 0x144c3ee873b0642 0x50a04cc5510a4e) (w 0x1ac058813707a2 0x63422a811f024a 0x65433e8649038a 0x33e4468955151a)) (q (w 0xad4058809f0b69 0x2c63d2819501b2 0xcd419e81670ad5 0x1cdc0e681c50db6) (w 0xe3403581370162 0x144c3ee873b0752 0x18843c381950aa2 0x1b9c44a86f10c0a)))))) (q (q (q (q (q (w 0x149c372888d151a 0x6c2035c8530f4a 0x194436d81a3067a 0x4bc09b81470ba6) (w 0x2a342d88621032a 0x2c6372888d12aa 0x74c0ea80a3106d 0x2c206cc1950f9e)) (q (w 0x1cec067806b031a 0x1b943c385510fba 0x150c37886050b7e 0x214c3d285270a26) (w 0x1efc04c800e80d7 0x3e42987a50f0e 0x1b94446806b01b1 0x26429385130a86))) (q (q (w 0x214c3d287870f7e 0x3c23b848b0352 0x264007846b02da 0x1e1c3d288530f7e) (w 0x116402a400f8352 0x223441481a50656 0x65c38a86e503f2 0x80c41b830f016e)) (q (w 0x3e45ba89f90542 0x3c16987a50f0e 0xc840db400f90a6 0x1d9c42987a5001e) (w 0x118c390400f90aa 0x41e1405588ca 0x73a000c2a101ca 0xe9c452406b881e)))) (q (q (q (w 0x218410980008133 0xff41078aae8163 0xca432182091432 0x6b42fa8803060a) (w 0x1d1c3f48433059a 0x33e41e81490736 0x20bc40180c11539 0x30419489608183)) (q (w 0x19c435580cf10c2 0x1bf40a4888f03da 0xb642b5883d0dee 0x154441780a706de) (w 0x1db43d584870f8a 0x3c3c6802b10ce 0x3060a483bc8057 0x2dc212830d00e9))) (q (q (w 0x20f419280c080eb 0x1bf42b5835100ea 0x33e35886ab0b7e 0x22941d383d90079) (w 0xc94060837506e6 0x2dc0a6883c807b 0x179403a40c1815a 0x14c2ff86030166)) (q (w 0x30545ff80ce81b3 0x218410983dd078a 0x5443e9812b031e 0x374108805301b2) (w 0x121c09385191006 0xf441e83b3001e 0xacc069809a819f 0x1f140ca87e7013e))))) (q (q (q (q (w 0x184c3028a010c76 0x14cc35386b1111a 0x229415186b28137 0xf641ce809100fa) (w 0xecc1f283fd07ae 0xe9c48d40e58656 0x75c072850d0762 0x1fa4219809b07da)) (q (w 0x20f40608487024e 0xcac058832b007a 0x167204dc00f019e 0x13ec55a88870e22) (w 0x223430281ab0252 0x4dc21186a70d62 0xf1c2988ab7174e 0x1fa43c680c10136))) (q (q (w 0x1eac00785190e8e 0xae01588670eda 0x2a0204dc1490ec5 0xdd41b9802107b2) (w 0x2c61f183bd0932 0xf92067c3750695 0x3961d983a707b2 0x27aa07cc595043d)) (q (w 0x1dac2a181d50146 0xdbc05980c50dce 0x49c21b85270a2a 0x2cac1a881448167) (w 0x3c093848701fa 0x80437183b6818b 0x1e40358b830a1a 0x154406283b301ca)))) (q (q (q (w 0x7541f180910eae 0x2cc3b080f90ed6 0x10c007802b0a4e 0xeec0c040798ede) (w 0x13c401340b38f52 0x1d52013c59508e6 0x4ac0e9407980f2 0x113c108883b048e)) (q (w 0x62c058832b064a 0xff428587c3032a 0x152401340b18766 0xecc0a7849907ca) (w 0x16545a188fd0daa 0x30d2013c127090e 0x1b94373867911c6 0x20ec18780b70a86))) (q (q (w 0x272c21b85150f52 0xcd415b872e818b 0x22344cf894316a2 0x24f459586a7031a) (w 0x15441e38ba7026e 0x1eec3998001032a 0xbf4187831b0012 0x46e09384870a2a)) (q (w 0x4ac36881d30ff1 0x844302850b07ba 0xecc03586f107ca 0x46c5548b090a86) (w 0x10dc243851503aa 0x4ac368411b824e 0x1e64302850b07ba 0x1ac37883e50422))))))) (q (q (q (q (q (q (w 0x2aa42a183b30426 0x31408d87a1061e 0x14541bf81491396 0x9c0938437090e) (w 0x224405840c5801e 0x10dc24385150f52 0x9c06283e30932 0x25840044027801e)) (q (w 0x9c1098aa905fa 0x3c24380c507c6 0x9e02180790056 0xfbc4ec875f09d1) (w 0x4dc27e82b11452 0x7f417682e9025e 0x19e409380b70172 0x1b9c4718a050dca))) (q (q (w 0x1454292830f0a86 0x2e63d680b1886e 0x1d2c1bf8149107e 0x9c3c7800f0fda) (w 0x20c2062c0790056 0xcac1948351013a 0x2a1c14d8265077e 0xff405f83b1100a)) (q (w 0x218c1d980e5031e 0xf8c24c81d508fe 0x1e3c21b87ad0a4e 0xac03c8027018a) (w 0x77c0c94027801e 0x1464053836f0632 0x1e61cd80e08057 0x276007842f0839)))) (q (q (q (w 0x332062c3d7088d 0x38621b8053025a 0x274a08dc6590589 0x1a645418a3702de) (w 0x1bbc2df888511c6 0x14542a286f10dce 0x7941b189630216 0xc8409380a70b6e)) (q (w 0x7942ed411f886e 0x4ae1d983da8253 0xe5a097c31308e9 0x4ce243859706d2) (w 0x38e0b980e30365 0x23d2099c5150265 0x1eb43c9814386d2 0xda458e8ba6828b))) (q (q (w 0x1f120a3c4870b2e 0xcbc2e341438286 0x50c02141518c56 0x50e013800f10ce) (w 0x1d4c19081330f1d 0x4ba0b3c523083e 0x59c013412f86c2 0x3fa0b3c143001e)) (q (w 0x107c0a280ff832a 0x15f437885bf1576 0x1f1c08583210a46 0x51c3a5876f0fda) (w 0x9c007814302ce 0x2dc090883e8287 0x1ac06e4121815a 0x5160a182130086))))) (q (q (q (q (w 0x404032833f0ef9 0x16bc06881b101da 0x29407185a902b2 0x54514881509fa) (w 0x184c35588ff1402 0x1c0c37e86210bde 0x42c2b589870dee 0x1f142a8814506d2)) (q (w 0x1fa40218127004e 0x121c28c876d0e8e 0x56430800f10ce 0x103c26d829d02f5) (w 0x84c03540d18426 0x2a40f180fe80d7 0x3c21b852718a6 0x20143b787ed0e96))) (q (q (w 0x1f1c035810b0f5a 0x50c3b780270642 0x16fc55d40a98086 0x149c62986f101fe) (w 0x201408587ad086e 0xc84054846b01a2 0x1d2c3f687c70ede 0x3c0218143004e)) (q (w 0x2e5a054c01510c6 0x2c1c37e86ab0dea 0x49c0a1806b06d2 0x121c02184370a2a) (w 0x540548597001e 0xc845b540d1804e 0x165c00780430ed6 0x5406880270152)))) (q (q (q (w 0xda457488aa802b 0x121c093831d10fa 0x552054c597086e 0x170c0f58a2500ae) (w 0x13f41d186c90c6a 0x28e41f6817f00c6 0x53c0b8817516ba 0xa242de86130d56)) (q (w 0x17fc369828d0526 0x25dc17187030dfa 0x16641b48c39127e 0x50c01388670a32) (w 0x3c219847d024e 0x15e0218015031e 0x1dbc053828b0a89 0x11f4418831306c6))) (q (q (w 0x166c021800f0866 0x346013801500ae 0x34416089cf0f59 0x15c2cd8043001e) (w 0x18da068c027002a 0xfb40bf8063025e 0x5c40ba84e51472 0x1bf414486130d56)) (q (w 0x2a44bb80f50e06 0x11f409383691872 0x166c28a818f0866 0x10c00a805701a2) (w 0x56013800f0286 0xff2013c3cd09b9 0x15e1cd83b1073e 0x4a204cc3b10131)))))) (q (q (q (q (q (w 0xe62054c35f0912 0x1d1c3f487c5032a 0x57409c40d18a5a 0x19742d485b30246) (w 0x18414b880d0cc2 0x1f8459784fd00c6 0xa0453689f510ba 0x29c33a802b0456)) (q (w 0x14643a387e9062a 0x1db4085854b090e 0x1bdc38286ff06d2 0x1bf433887030bde) (w 0x163447987010d32 0x54296800f10ce 0xf1c04b899e80c3 0x3c405280d1000e))) (q (q (w 0x23fc5de85e91566 0x14b403087c50376 0x42c3a387e90f56 0x14643b6857906d2) (w 0x17bc37b87050c42 0x219c2c688f30e06 0x1d4a003c00f002a 0x1484007876f0212)) (q (w 0x1c18980150b22 0x47c3c7406186c6 0x542c880610fda 0xc4c411800f000e) (w 0x169a030c015000e 0xb5436888fb0262 0x2f1425884890c92 0x71c21b8515140a)))) (q (q (q (w 0x17ec1ab8abb0962 0x16fc30288e30d32 0x1bc437386ef111e 0xf1c20f853d0dca) (w 0x542c885210a2a 0x3c093810b0642 0x20fc0ad8804812f 0xc842c8800301c2)) (q (w 0x1bc430285bf0fda 0x15f437786990c96 0x1eb400a8521001e 0x15f43788605038a) (w 0x1e3c0938097086e 0x3c3b7810b1062 0x18400a80070a42 0x38e21b89b0812f))) (q (q (w 0x38a076c1470085 0x9fc3b140e38a2a 0xbf41e2875d081e 0x10dc13e88870d8a) (w 0x16443b080ed0086 0xda4290854b0692 0x1bf445a86f70e0a 0x3c28a80150622)) (q (w 0x1dec462878281db 0x15f407b88970f02 0x1a6407683210af2 0xd2437e8701116a) (w 0x25c2a583690622 0x1484007851500c2 0x18600a80070b22 0xc84099409790c6))))) (q (q (q (q (w 0x18404e80970ed6 0x5400780070a42 0x45c0ce87bc800f 0x12243e38557018e) (w 0x1fb43a583c701fa 0x29dc44286e5024e 0x1b9c4718a050636 0x1dbc00a852110ea)) (q (w 0x219c00784370a2a 0xdfc05c40618f1e 0xa8410183bf107e 0x1e3c00b87ed0e96) (w 0x1dbc433800f000e 0xdac32f406180c2 0xb0c24482990796 0x1ba411483ef0142))) (q (q (w 0x201402981df02f2 0x238c32581c500c2 0x1b9c3778605110a 0x145418d88750de2) (w 0x1fb43a580150a42 0x1e3c21b81270ede 0x186433800f000e 0x27640ed82510b91)) (q (w 0xe2c4ea80e701d2 0x20fc07980b10b8e 0x38409680cb045e 0x14c09387ed0e96) (w 0x223405f818d0312 0x18142df86e50cf2 0x2814377864b0de2 0x14842a186e711c6)))) (q (q (q (w 0x3c21b8515002a 0x60c00488050f5a 0x5c3c780611062 0x219c00780070ede) (w 0x10dc467401790c6 0x121c3b685890ea6 0x5400b854b001e 0xf8406f820280c3)) (q (w 0x152c007848706de 0x25e0038015002e 0x152c007821d1655 0x25c4178043002a) (w 0xf4a050c017000e 0x60c00080cf06e6 0x25c417832b0142 0x24e2000c007002e))) (q (q (w 0x6413887150406 0x162447986fd116a 0x5400780010a42 0x60038061002e) (w 0x152c00784870055 0x200c0308015002e 0x1e141f6402b8002 0xd442b586fd0d56)) (q (w 0x146419282b911aa 0x5c00a854b090e 0x10c06e800f024e 0x4003802b105e) (w 0x16fc03a884a800f 0x1d2015c6830cf6 0x305445586b10b7e 0x303c2b5409780a6))))))))) (q (q (q (q (q (q (q (q (w 0x28628c837103b6 0x13f41e4818917a1 0x25c3e981c50056 0x14ac02980d9016e) (w 0x152c09380a1061a 0x1eac0078487002a 0x1fa43a38007107a 0x10c00b80dd00c2)) (q (w 0x1c52003c0011006 0x2449086fd116a 0x18400080070b12 0x5c2438519002a) (w 0x1e4308001801e 0x27400a89e9001d 0x60008007002e 0x1543ec818707fd))) (q (q (w 0x294c14a40078e42 0x1994039823d01ae 0x584304860b0b52 0x5c412e816f094a) (w 0x28040d685f5029e 0x63c2198025152e 0x11f4417878d024e 0x14643a387e9042e)) (q (w 0x1aac38186130dee 0x179c37f86590dfa 0x152c000800f0b16 0x183200bc867002a) (w 0xfb412e84a500c6 0x53c59d8171140a 0x63c21980250bea 0x5c160878d024e)))) (q (q (q (w 0x1bfc30986ab0cb2 0x162c2f387030dfa 0x1d1c43385190a96 0x423e80150fd2) (w 0x2d1a00bc217001e 0xfc43af897902ca 0x6fc0de80d301aa 0x22740d78ab300e2)) (q (w 0x65431087050d56 0x1f1437b86fd0376 0x11f43d5852d1242 0x131406187470fd2) (w 0x3c28c80171006 0x54433858b0a96 0x1b439e40178002 0x21f451c83e712e6))) (q (q (w 0x64405486e50e0a 0x2f3c04a86ed0cb2 0xc4c29e86e711c6 0x27400a85210b1e) (w 0x423e8515098a 0x163c4878017001e 0x49c0008015002e 0xec45d402b801e)) (q (w 0x38c01586f1006e 0x5400b858f001e 0x1e3c3d68001031e 0x2f3c01d80ae8057) (w 0x1b9c18d88e315ba 0x63c3b78019043e 0x11f4015878f024e 0x274290800f0a2a))))) (q (q (q (q (w 0x5400b858f098a 0x89c1c840198002 0xae3e3888d0376 0x8fc146811b0dd9) (w 0x148459e8068806f 0x17dc09f403b8a96 0x129414a86610b86 0x95c04080630796)) (q (w 0x2a5c4438a550bfe 0x11f449f8c4f1676 0x642a584c5013a 0x10c0f3818f024e) (w 0x145400080150b1e 0x3e202ac00f002e 0xc5c02a40618636 0x11f401d80610ec2))) (q (q (w 0x27400a8521001e 0x6400084c5002e 0x19c014403b8086 0xc84437875d0206) (w 0x10c0f38521006e 0x145400080150b1e 0xa601d800f002e 0x1d6438980250ead)) (q (w 0x54290802900c2 0x400c8043001e 0x64021827d002e 0x400b85210b1e) (w 0x1eb2000c015001e 0x664504400f8056 0x6c200ac1ab034a 0x187431185e503e2)))) (q (q (q (w 0x2dc18089750c2e 0x6ec0ca8053061a 0x27c05287bc802f 0x9602582248033) (w 0x1a7a014c3df0001 0x1b9c44a892108d6 0x1c340d380090a82 0x1e2c28985210b12)) (q (w 0x17c121817b0002 0x1e34000878b008a 0x313c2a887748057 0x12043bd843b0ee6) (w 0x401585950966 0x90c0bd402b8f1a 0xde00080450026 0x54201dc0750035))) (q (q (w 0x194406680a5020a 0x223405b8425166e 0x14c37885bf0dca 0x149c05d87c28097) (w 0x15641180370f52 0x15421e82390a89 0xea02ac3210b2e 0x16fc400883b00a6)) (q (w 0x1c5437388950de2 0x2484235869f0012 0x1c5437388950b12 0x235400085130012) (w 0x12cc00489a506a2 0x88a01dc00100aa 0x18f427181d70506 0xdc423586690e8a)))))) (q (q (q (q (q (w 0x2694490854d15e2 0x1e6450980130882 0x2254325803b0f52 0x162438a86e70dde) (w 0x425980090a26 0x2b402786508077 0x20ec0bb814d040a 0x1b9444689550096)) (q (w 0x1f0c29389f300a6 0x1ea43a18b691002 0x24289803b006e 0xee00080550966) (w 0xbaa025c4811241 0x82c024819b0566 0x13e05b86d70196 0x1ed43de809f0fb5))) (q (q (w 0xe344fb8af10e3e 0x63c55e863b0a9a 0x225437885130c0a 0x10f42ca85450dce) (w 0x15600084b30012 0x225402a8abd0f25 0x10f42ca85450dce 0x144c25980090076)) (q (w 0x1ef201dc0010056 0x1f5c142856908ee 0x1a4c37b8abb11fe 0x42c2ef85eb0bfa) (w 0x218202ac05306d2 0x1544ce8013080e 0x1144d488cb0706 0x6ec296854b0e8e)))) (q (q (q (w 0x42c683690216 0x1044119871880ab 0x4f402a880300bf 0x1d1c0dc8253107a) (w 0x24c202ac0010f56 0x402288610026 0x30c41c286f680c3 0x1adc1a880610b16)) (q (w 0xc9425987ab11aa 0x5c56d883d0002 0x1f1402a84b31006 0x43d582c10a96) (w 0x12045918a1e80ab 0x1b8c1fc40618002 0x19e1d8809903f6 0x22a036c0010a22))) (q (q (w 0xba403e868300fe 0x31400e837f073a 0xaa428681e907fa 0xecc02280e500da) (w 0xc3402980c10f8a 0x429984b31006 0x114033812a803b 0x102c08e40678002)) (q (w 0x3140fd816307ee 0x19c28682bb07ca 0xecc022801d01ca 0xf441e87ab0002) (w 0x15401b886100c2 0x1f1a00ec02b0076 0x54a015c013133a 0x14c4b384991392))))) (q (q (q (q (w 0x63c022880502ae 0x24c3f3403b8002 0x52c09086b91672 0x192c32c863b0076) (w 0x1bb444685bf0c0a 0x151437286f10dde 0x10f429383210b36 0x17c000403d8002)) (q (w 0xec015886280ab 0x1bb4302864b0cb2 0x24a437286f10dde 0x105402a88050882) (w 0x1142c88003107e 0xe000878f0f5a 0x20fc3e38557002d 0x5ac000401791aa))) (q (q (w 0x151400786e48057 0x2a1c01588630b1e 0x1eb400b837306ea 0x2014004878f036a) (w 0xe00180010966 0x1044119803d0f8d 0x181432586590076 0x151437886ef0dda)) (q (w 0x10f41d983210b36 0xaec139400f8002 0x5e1d8809106e6 0x16c062839d12c9) (w 0x99c019850d077e 0xdd41fc82dd05b6 0x39454381fb04da 0x5c25988050f1e)))) (q (q (q (w 0x218c00080450766 0x218c00787ad006e 0x1eb43c78003006e 0x208a001c01d10ce) (w 0x1a7c000400f863a 0x5c025876a802f 0x1b9c44a8c4f08d6 0x1d743a984411362)) (q (w 0x1db428985890966 0x5e000854b0eaa 0x34424581dd04c1 0x57c069864f142e) (w 0x6f42e78bbd0726 0x17a448e81b10ea2 0x1bfc31087050cb2 0x1d1c2c6854b0dee))) (q (q (w 0x1f140dd81950a5a 0xc00b401d86d2 0x12041838756802f 0x1db43a980370ed6) (w 0x1dbc00180170eaa 0x7d400040038006 0xae1ea8000802f 0x2019c3fb0001)) (q (w 0xfd4000403787f2 0xf61f980008077 0x2025c48f0001 0xfdc00040558896) (w 0x17e246800080b7 0x2030c9fd0001 0xa4398406788da 0x1ce519800080db))))))) (q (q (q (q (q (q (w 0x203acab10001 0x4c000407f88be 0x2065aa80008027 0x2045c7190001) (w 0x104400040938966 0xa60148086812b 0x2043c5390001 0x1da40004045808a)) (q (w 0x1de03b8000812f 0x204ec86d0001 0x684000409f833e 0xe601c80008143) (w 0x2052cb870001 0x6e400040898112 0x2be11080008153 0xd1a000c1a70001))) (q (q (w 0x2c65b4878b16d2 0x2eaa05cc02f0c99 0x2fe4f9844100a6 0x24c3e580090eee) (w 0x144c29381c70392 0xc3ac87e90f2a 0x30631185c08127 0x854057839f0421)) (q (w 0x28422684dd0046 0x11443182130026 0x1fb400140a18766 0x2405f40038126) (w 0x24e0e381c90f96 0x1e0228095000d 0x2f6c057c00300d1 0x1d2c16f8028817f)))) (q (q (q (w 0xc41887ad0fda 0x2fe05f876f0b22 0x2fc4df8bdb0015 0x1c04340bf8006) (w 0xa66128028800f 0x1e0421e808d0f71 0x1ac0c585271062 0x22cc46f40c38006)) (q (w 0x16bc2d480ab024a 0xe343e3895506fa 0x1d2c3c7802f031e 0xd9c331881f1862) (w 0x181444288950d32 0x1bc437386ef111a 0x145c1b1890d0dca 0x62c2cd80c30626))) (q (q (w 0x2ae293800300d6 0x75c17980130079 0x161c337846b0902 0xc02285971146) (w 0x69201ec3630626 0xab40c28381017a 0x11c42d785d70cae 0x168c18287370906)) (q (w 0xd9c0ab84d30b52 0xb434c8659071a 0x223433c8605110a 0x1bbc3768107021a) (w 0x166c37286f10dce 0x63c220828d0b72 0x2014050804104f2 0xf43a587ed0f1e))))) (q (q (q (q (w 0x2bc189851706c6 0x272a01ec5270156 0x3d41cb84990e42 0x1ac0c5843d0902) (w 0x1060018045012a 0x17c011839f0d41 0x27c108803b089a 0x1141098013042a)) (q (w 0x7fc0c540a18766 0x1043cc84410142 0x1dcc18983630b2e 0xf43cf87ad1772) (w 0x189a01ec0bf0006 0x11404a87210932 0x1eac4e886f70e0a 0x20bc1b0858d0a36))) (q (q (w 0x200a020c003007a 0x20f44e88041003a 0x1eac3f4858d0432 0x20bc433851b06c2) (w 0x7601e878d0006 0x21c1ec824500b5 0x10604a80450e42 0xaac17f86750ed9)) (q (w 0x16642408041107a 0xc417806b10c2 0x16e01e8867003a 0xec011839f0149) (w 0x85404f8211089a 0xecc02282130026 0x166421f81fe8047 0x16c401802310c2)))) (q (q (q (w 0x219c1b0878d003a 0x76001803d105e 0xecc022821300b9 0x84c04f844c8047) (w 0x162011c023008a 0x92006c08b001a 0x254006402583c2 0x1fc03b8448801b)) (q (w 0x84c00980230542 0x341794023808a 0xc5ec803113d6 0xd3c42c803d803a) (w 0x22d44ca854b0a42 0x16241b7801b0dfa 0xf202cc00300d2 0x148442c871504ea))) (q (q (w 0x6c37e88b50b12 0xc02c879f06de 0x13402480c0807b 0x6ec03383010c2e) (w 0x20c405387ed0e96 0x3441f87c70006 0x1b9a026c78f0f5a 0x6d44f986f10396)) (q (w 0x1fb4290804d100a 0xc6c3d6878f0a2e 0x1dbc0018831014e 0x44c2648810809b) (w 0x1e8c012849f050e 0x1c40280530dae 0x13c41f820d14ba 0x315c2d886430d22)))))) (q (q (q (q (q (w 0x1814442864b1506 0x19e438281c10b7e 0x1bc437386ef111a 0x163c01780b90dca) (w 0xc6c053804d0316 0x1fb43a585210ede 0x1e3c00188310a2e 0xf600e803d0f5a)) (q (w 0x1364e589eb0a81 0x10405880310a89 0x30c437e88b5009a 0x1654289806906de) (w 0xf400180230316 0x25543e34041803a 0x2a0c3ed8c5700da 0x22141c6863b014e))) (q (q (w 0x1b9c44685bf0c0a 0xc6c43a86e50de2 0x145c01787ed0e96 0x62c0c785271062) (w 0x1eb43c780030046 0x7401e80410ede 0x9404185468047 0x1dc45240258632)) (q (w 0x11443082a100e6 0xea017c023003a 0x1144308013014a 0x1c4334403d8046) (w 0x2254385863d128e 0xb8430b86190416 0x162c003883d12ea 0xc41787e9098a)))) (q (q (q (w 0x1db4433854b0a5a 0x1eac3e281bb032a 0x25d2020c2170046 0x2184006883d054e) (w 0x20bc00e83310082 0x6543b688670006 0x8c3d587c50376 0x20f41c589c0801b)) (q (w 0xbc2628041000e 0x1db4001882f001a 0x1eac3e281bb032a 0x81401240078046) (w 0x1c0c17d895f049a 0x185c2f08647015a 0x15ac20a8395057e 0x29c1f082e700f6))) (q (q (w 0x4c01d846b06de 0x1fa400e804510c2 0x1eac433854b0a36 0x200c18c87c50f1a) (w 0x8c417876d000e 0x1c144b9400d8006 0xa1c14881c3093a 0x2a5c44e8a550dee)) (q (w 0x1d1c240818f157a 0x6ec0ca854b0fd2 0x10fc433858b0f8a 0x146c198800d0027) (w 0x1eac001882f10ce 0x8c00388030f1a 0x241419d889c801b 0x6ec0ca84810026))))) (q (q (q (q (w 0xf4433858b0f8a 0x1eac0038803001a 0xc41788670a36 0xff2003c0230f1a) (w 0xff2006c0070766 0x1c1d983b10122 0xddc41e4013803a 0xda012c37f0292)) (q (w 0xefc04c826704c6 0x1c0128045001a 0x8c417801d0f56 0x9a401b40078006) (w 0x4c003837b04de 0x219c00180450eda 0xb6441e40038046 0x142c03940078902))) (q (q (w 0x16fc59c8014801b 0x4dc37b8703111a 0x1f2009c0030a62 0x2143d64015804e) (w 0xc00ec7ed0e96 0x9600680988047 0x1ec438f85bf0051 0x2ec37887b90f26)) (q (w 0x165c28985230a82 0xa64e680278006 0x96c28085d90c91 0xb1c4c18453146e) (w 0x4dc1b38981141a 0x1d843a98021003e 0xa43ac87130eaa 0x1b9c4468885112a)))) (q (q (q (w 0x165c4e685410dca 0xda416f85230a26 0x36c5f7401f8006 0x2ec450a85ef1286) (w 0x1c0c28082af0712 0x1e2445f86170bc2 0x152c11d85671632 0xc5428d810b06d2)) (q (w 0x1022014c003014e 0x172c10483cf030a 0x1a3431f85a901de 0x225c07d868b0d12) (w 0x285455d80c918ae 0x1ad42f0869516a2 0xa411d87890c2e 0x1fa43a382df042e))) (q (q (w 0xc5409b85310216 0xa6001882f014e 0x541d0802507f9 0x15402b80a503e6) (w 0x16642c682f30736 0x1db43d5878d0052 0x5610b8089003e 0xc418801d0f1d)) (q (w 0x219c3b78089003b 0x11ac0194015802a 0x7e00b80550666 0x9ec59c818502a1) (w 0x8405b842b0282 0x17543d4878b0fca 0x7c61c80030216 0x225c3dd88b1070e)))))))) (q (q (q (q (w 0x22342df88950d32 0x1b9437886e70dde 0x165c1b488a30176 0x1d5a00fc10b10de) (w 0x1b14373889511e2 0x7c3a987630856 0xc1b485130b2e 0x26340ca892c803f)) (q (w 0x114c263880c804b 0x2ce4477887104aa 0x179434c85691152 0x186c30e88950caa) (w 0x65401281ab0c2e 0x2a41b482170f8a 0x2dc09b83090216 0x25a012c0030fd2))) (q (q (w 0xff41f1850709ae 0xa741d6809906fe 0x33402382310506 0x6ac30e85e50d32) (w 0x218402a87c5032a 0x2dc12980250b32 0x1d1c00b8369026e 0xc184810b0fd2)) (q (w 0x1db43c6883d0f56 0xc00a875b003e 0x964378026803f 0x1b9c44a889b0ead) (w 0x1d4c3b1842b0d8a 0xc2cb80250ec2 0x26ec23b82d8804b 0x1943e2855117e2)))) (q (q (w 0x17bc11580eb00c6 0x29c47c866d0cee 0x20bc3c6883d0216 0x943a387e90eda) (w 0xc00a8369003e 0xba41bf83e2803f 0x6ac275861d0cb6 0x12643e3819503a6)) (q (w 0x11fc0058137016e 0x1e3c41f842b0f5a 0x219c3b7886f0006 0xc00a875b003e) (w 0x16242c588608017 0x30c40c78696802b 0x1f8902 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,132505446981728),(1,102),(2,8389599272),(3,64682143584906221055549465),(4,109959283679257),(5,1646689),(6,138004884201673),(7,572025880273756233),(8,316950433453563861908549599324),(9,518611430649554932808096857865181852647428),(10,131950053417085),(11,14295834821),(12,262470491963644302907679088646),(13,1711437685778751580),(14,116556555034649),(15,38690238422653798990970921),(16,544996034964021289),(17,558512879952011289),(21,1925347),(22,1878047778756960261),(24,954873080286224469),(26,13423403111),(27,15839543492),(28,132506990485600),(31,991272),(33,40),(37,16175177933),(42,16175145161),(43,14698602622),(47,16175177963),(48,16577822916),(52,1736788),(55,4722911475053365747753),(58,127557846081737),(60,137453382910048),(64,120960776315081),(66,299612622483160863572188405766),(68,14430150857),(70,4612231018860465889339),(71,1932097571355172881),(72,122610244370528),(73,60450755624285828647559193),(76,138002400526456),(77,1004371992579325976),(78,120410819076192),(81,130856313143392),(82,132507057733752),(89,72241472142190670189953078),(90,65138459654905911637786148864142737414),(122,4612231016112089432105),(135,871548476862218111511825686545),(136,38690238454166900479508505),(138,3166831053069784294576761143482018683238268932),(140,1085497817156886624),(157,37783396506509883763925051),(164,122609975935072),(187,968391031161602144),(197,131955623403632),(232,128657491853511),(233,299616552193145461510748028953),(234,8892407073116298600489),(283,963886876610732116),(309,4237544503313436323885581404391463475304775705),(314,13872528070710259261465),(317,11437445230550092947478),(322,871548477895258297637496496160),(335,572025880273846376),(336,132505178546272),(338,84629271813875194875027476),(363,108202919603130170765549609),(370,8376952117346056291189497501507625),(371,15385147566806721536020),(375,255037713276658311368978759705),(377,16107864176),(385,14362026069),(392,1711437685778710625),(404,119311441666144),(405,119311307448416),(427,106390195064580722116984864),(430,732891635790322102017852645399),(442,121510330736736),(461,16577650814),(467,16846250110),(496,963840147299598421),(497,15973728382),(498,137455464202366),(501,8117553798962057125984),(513,38388006981262589779468343),(523,84627943648301887720202260),(540,812120101642940573180854738952),(554,65968943141580608564037695745023950854),(575,68177841995879),(591,163424709612943488351884935172),(678,1711438235534524523),(692,1711438235534458972),(726,262472306053458114634186244119),(728,1841997538375368710),(733,3481897),(735,3547417),(746,1261056276323049479),(754,3514649),(758,3416349),(770,3547433),(775,84628017489329074265554952),(778,2393542227302386202213211216969736),(785,3416379),(804,1783483732595408962),(805,3514697),(820,1769972933713297474),(828,3383639),(830,262470491963644309505084358662),(831,3800421132487614603289),(844,3514721),(848,128657491853366),(852,14462819345579271913478),(879,13872528070710125191209),(890,109959283744857),(898,3383679),(899,117661166936153),(902,572025880273756185),(918,109959283679286),(922,51513588684945884393682258783946219545),(941,14362271847),(974,103366958029716727928602697),(977,299617157098745611293919879193),(1000,67402079078055601664311369),(1015,1837537374759501890),(1043,13872496542763081982025),(1063,89464311009554755215458329),(1070,63477776523861256272513163484960849951),(1082,13872496543862660702233),(1090,3416405),(1094,3383607),(1095,3383655),(1098,3416445),(1105,13872514559911377248344),(1106,128657491853432),(1108,108203177889075699699343401),(1114,3449209),(1139,124825649627337668176429078),(1148,1531292598621872153),(1153,38690238463192242951258200),(1166,1414200105942573098),(1170,25692736069540179337207812),(1184,1878071421747208284),(1185,11437445230550093021225),(1194,11437512782895236112425),(1246,120960238485599),(1256,14020102026598940573788),(1261,113643749955257346237980760),(1269,117655865073749),(1273,113643491687329513744179241),(1296,89464311009550906924777497),(1325,1022577162761888692365320183849),(1345,10330573020586223763473),(1347,128657491853436),(1370,14499438109751106387972),(1373,10330573020586693566469),(1400,1711438235534524507),(1401,135804183290052),(1448,11437512780695071825939),(1496,11437553339481406758953),(1528,1860043274912604195),(1541,108203325431499792375685158),(1575,38690238463192243219791927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442389 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2c012c32b0101 0x20ec1878902804f 0x7a014c8610ed6 0x9c1a880290942) (w 0x106c000854b002a 0x224005832b00ea 0x74a00ac0030086 0x1ea409b87c3032a)) (q (w 0x1dac41d85130006 0x7e03a841b10c2 0x165428984810021 0x118c1f2401186a2) (w 0xac00b8af3006e 0x4404c88a5002f 0x540128375003e 0x1d6c03a841b0086))) (q (q (w 0x274000832b0112 0x8da008c0030016 0x340c5401593d6 0x14341d382f103a2) (w 0x5241cd805700f2 0x1d4a006c00b0652 0x22d429482750dbe 0x152c28985670dfa)) (q (w 0x1a41b780030b12 0x4641f580a4803f 0x9e02a82a109c6 0xf84014c46b0071) (w 0x20bc00582f3004e 0x1f12015c011003e 0xac00187ab0806 0x4400f882f0a36)))) (q (q (q (w 0x1b9c01482e6803f 0x29c021842b10ea 0x2c179852300d2 0x36001800d002a) (w 0x1d4c3aa81d509c1 0x15400582a1001a 0xdbc4a0400d85e6 0x3d43a940158b2a)) (q (w 0xc6c0a483e30932 0x5437389db13d6 0xdbc28d800d0b2a 0x36001800b00d2) (w 0x183c0d580491569 0x1eac0018137016e 0x16fc088859d0e22 0x1e343368677111a))) (q (q (w 0x20f418188f90556 0x1d1c17980270eb6 0x343b680a70fd2 0x44005801f00d2) (w 0x4dc47340158006 0x109c2b587ab0dee 0xbd4056878d0902 0xf8c2a8850d0932)) (q (w 0x5241cd87c500f2 0x1a41b7851b0652 0x4400f800d0016 0x15440038003002a) (w 0x343b680150f8a 0x1e008801f00d2 0x443184a108fd 0xc00388670016))))) (q (q (q (q (w 0x36011878e8003 0x1dbc43380010039 0xe9c00b4001800e 0xcac0128375150e) (w 0x2c0008007013a 0x1dbc00688668003 0x600380011062 0x223c3ce84fd05ad)) (q (w 0x43a003c0030cf2 0xc43b0400b851e 0x24c3ac40098012 0x54a006c0030a46) (w 0x4dc354818d00a2 0x5dc00440118006 0x2600180350e0e 0x302c27e87d107c5))) (q (q (w 0xc41386e5111e 0x1d743868802802b 0x59451040178002 0xbbc31185bb123a) (w 0x2ec40dd86170c36 0xc09b87c5003b 0xa141ab867c803f 0x163408585d50016)) (q (w 0xc25384ab06d2 0x1a6442e83111152 0x223c38288950bca 0x14a42fe85ff0c06) (w 0xda4216858d0a96 0x15a2005c003063e 0xd7409281690026 0xc7c005884f1442)))) (q (q (q (w 0x1d1c3d5876d026e 0x5c2c6800f0fd2 0x2e00183690086 0x16b2007c13b0f25) (w 0x4413d8a5b05ca 0x16c2008c26b0e26 0x2d4422a818d016a 0x4dc29487270eba)) (q (w 0x192433480110006 0x6c578825f0fde 0x8425584a7189e 0x10ac005854b026e) (w 0x1b944468001001a 0x1b9c44a86f10c0a 0x162428980430dbe 0x4142d8400b8006))) (q (q (w 0x1fbc00c82a51506 0x2bc409a813106e2 0x9ac4e8829f0a9a 0x1cb43cc871b0eaa) (w 0x16fc30288950016 0x3436f86f10dce 0x42c485130856 0x2e00180430a96)) (q (w 0x200c3d5801f0ed9 0x2e02180010016 0x1f1a008c0011009 0x1dbc0018137003a) (w 0x2c008878f0016 0x1ed2005c00b0f5a 0x13ec39a40138002 0x144c510817d04d6)))))) (q (q (q (q (q (w 0x165c09b842b0042 0x225400987570006 0x1bc4373888d0c0a 0x1bd4451806f0dca) (w 0x144c00685230b2e 0x4e00180010086 0x6540e980a30ff1 0x126409b875d0f6a)) (q (w 0xc21580010042 0x5dc0428068802f 0x401a871f0f76 0x6600587570006) (w 0x6ac1f1835d0135 0x5c00a8019032a 0x1b94378888d0c0a 0x3400980090a86))) (q (q (w 0x8421581370932 0x148c00580010086 0x1e4a004c0030a26 0x1e642148523011a) (w 0x32a006c0030002 0xdbc20b82c9124a 0x2214029802d014e 0x12c02f86a08027)) (q (w 0xf8c1f2809100c2 0x2cc4de8006802b 0x5dc3d087990932 0xc0058001006a) (w 0x1a840258036800f 0x54048850b074e 0x75c141800707c6 0x1e8410384390f46)))) (q (q (q (w 0x2fc4009879f02ee 0xd43d4800d0f26 0x1d5402984290016 0x1b9c37885bf0dca) (w 0x1cb44f986ef0c96 0x243cc85230a26 0x3c00180050002 0x4004872d0f32)) (q (w 0x332002c0030a46 0x18742dd85e506ba 0x1e00180530c36 0x17940478abb093d) (w 0x1cd42fe860317e2 0x42c00389550356 0x1bd429187c7032a 0x443f681370002))) (q (q (w 0x1401f876f0006 0x5dc04288308013 0x1fb433f883f0e96 0xc00080350022) (w 0x2c00280090ede 0x1600287ad007e 0x17940478abb0229 0x17fc3018bf10bda)) (q (w 0x25544a187350bfa 0xda400387c5032a 0x14c402187470fd2 0x42c0008803063e) (w 0x1e00180050eda 0x1e003800510cd 0x2b417d850d00f1 0xc643e281950c2a))))) (q (w 0x5241cd8069014e 0x14c33f883d02ee 0x14c401a878d026e 0x200c3b6800b000e) (w 0x1eac0018001000a 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h92 h93 h94 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u94 (R u92 Z1633 92) 94) 96)
  have u88 := (R u96 (R u94 (R u92 Z1643 92) 94) 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u91 := (R u96 (R u92 (R u90 Z1421 90) 92) 96)
  have u84 := (R u96 (R u92 (R u90 Z1431 90) 92) 96)
  have u76 := (R u96 (R u92 (R u90 Z1432 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1433 90) 92) 96)
  have good : Claims4 f s2442389 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4110,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1761,Z2615,Z3512⟩,⟨(R u7 Z338 7),(R u101 (R u71 Z2000 71) 101),(R u22 Z2768 22),Z3722⟩,⟨(R u7 Z725 7),Z2226,(R u57 Z2928 57),Z3878⟩,⟨(R u7 Z1146 7),Z2383,(R (R Z3259 u95 95) u128 128),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1839,Z2650,Z3589⟩,⟨Z444,Z2054,Z2811,Z3769⟩,⟨Z868,Z2242,(R u57 Z3000 57),(R Z3908 u93 93)⟩,⟨Z1355,Z2427,Z3318,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u101 Z1891 101),Z2667,Z3647⟩,⟨(R (R Z540 u76 76) u91 91),Z2117,Z2856,Z3794⟩,⟨(R (R Z964 u84 84) u91 91),(R u101 Z2304 101),(R Z3075 u28 28),Z3930⟩,⟨Z1571,(R (R Z2486 u80 80) u128 128),Z3351,(R Z4060 u93 93)⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),(R Z4162 u124 124),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,Z1931,Z2722,Z3691⟩,⟨(R u14 Z653 14),Z2175,(R (R Z2910 u88 88) u128 128),Z3841⟩,⟨(R Z1049 u5 5),Z2341,Z3172,(R Z3951 u76 76)⟩,⟨Z1727,Z2547,Z3433,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1787,Z2620,Z3521⟩,⟨(R u7 Z342 7),Z2025,(R u22 Z2772 22),Z3752⟩,⟨(R u14 Z769 14),Z2230,(R u121 Z2937 121),Z3882⟩,⟨(R u22 Z1183 22),Z2392,Z3265,(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1844,Z2655,Z3608⟩,⟨Z455,Z2064,Z2821,Z3776⟩,⟨Z880,Z2254,(R u57 Z3010 57),Z3916⟩,⟨(R Z1364 u28 28),Z2450,Z3322,(R Z4046 u91 91)⟩⟩,⟨⟨⟨Z155,(R Z4150 u124 124),Z155,Z155⟩,(R u101 Z1899 101),Z2679,Z3656⟩,⟨(R Z569 u28 28),Z2140,Z2869,Z3821⟩,⟨Z977,(R u101 Z2316 101),Z3105,(R Z3934 u124 124)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57),Z3385,(R Z4064 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4166 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u101 Z1936 101),(R u101 Z2736 101),Z3701⟩,⟨(R u14 Z665 14),Z2193,(R u57 Z2916 57),Z3860⟩,⟨(R u22 Z1089 22),(R u14 Z2345 14),(R Z3182 u30 30),(R Z3955 u76 76)⟩,⟨Z1733,Z2562,Z3443,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1813,Z2642,Z3531⟩,⟨(R (R Z386 u80 80) u88 88),Z2030,(R (R Z2801 u86 86) u126 126),Z3757⟩,⟨Z811,Z2234,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3888⟩,⟨(R u22 Z1198 22),Z2406,Z3270,(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1867,Z2659,Z3632⟩,⟨Z496,(R u57 Z2076 57),Z2832,Z3783⟩,⟨Z921,Z2276,(R u57 Z3014 57),Z3922⟩,⟨(R Z1470 u30 30),Z2460,Z3328,(R Z4051 u93 93)⟩⟩,⟨⟨⟨Z160,Z4154,Z160,Z160⟩,(R u37 Z1906 37),Z2700,Z3665⟩,⟨(R u14 Z602 14),Z2144,Z2884,Z3826⟩,⟨(R Z994 u28 28),Z2329,(R u57 Z3112 57),Z3938⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2511,Z3397,Z4085⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1941 101),(R u22 Z2757 22),Z3710⟩,⟨(R (R u14 Z678 14) u30 30),Z2217,(R u57 Z2920 57),Z3864⟩,⟨(R (R u22 Z1098 22) u30 30),(R u14 Z2349 14),Z3221,(R Z3959 u76 76)⟩,⟨Z1749,Z2567,Z3477,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4126 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1819,Z2646,Z3575⟩,⟨(R u1 Z398 1),Z2035,Z2806,Z3762⟩,⟨(R u1 Z830 1),Z2238,(R u57 Z2951 57),(R Z3900 u84 84)⟩,⟨(R u57 Z1251 57),Z2412,Z3278,(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4142,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u37 Z1879 37),Z2663,Z3641⟩,⟨Z509,(R u121 Z2093 121),Z2839,Z3789⟩,⟨Z928,(R u37 Z2287 37),(R u121 Z3039 121),Z3926⟩,⟨Z1565,Z2472,Z3333,(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4158,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u37 Z1910 37),(R u37 Z2712 37),Z3672⟩,⟨Z618,(R (R Z2167 u74 74) u122 122),Z2897,Z3830⟩,⟨(R u22 Z1025 22),Z2335,(R u57 Z3123 57),(R Z3946 u76 76)⟩,⟨Z1723,(R u121 Z2525 121),Z3425,Z4089⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R u7 Z1974 7) 37),Z2764,Z3716⟩,⟨(R u7 Z716 7),Z2221,(R u57 Z2924 57),Z3874⟩,⟨(R u7 Z1135 7),(R (R Z2379 u78 78) u126 126),Z3234,(R Z3986 u84 84)⟩,⟨Z1754,(R (R Z2592 u82 82) u122 122),Z3505,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4111 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1763,Z2616,Z3514⟩,⟨(R u7 Z339 7),Z2011,(R u22 Z2769 22),Z3724⟩,⟨(R u71 Z749 71),Z2227,(R u57 Z2929 57),Z3879⟩,⟨(R u7 Z1148 7),Z2385,(R (R Z3260 u95 95) u128 128),(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4131,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1841,Z2651,Z3591⟩,⟨(R u14 Z447 14),Z2055,Z2813,Z3773⟩,⟨(R u22 Z871 22),Z2243,(R u57 Z3001 57),Z3913⟩,⟨Z1358,Z2432,Z3319,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u101 Z1892 101),Z2668,Z3651⟩,⟨(R (R Z544 u76 76) u91 91),Z2126,Z2858,Z3795⟩,⟨Z973,(R u101 Z2307 101),(R Z3076 u28 28),Z3931⟩,⟨Z1572,(R (R Z2487 u80 80) u128 128),Z3353,(R Z4061 u93 93)⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),(R Z4163 u126 126),(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u101 Z1932 101),(R u101 Z2729 101),Z3692⟩,⟨(R u14 Z657 14),Z2179,(R (R Z2911 u88 88) u128 128),Z3854⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u14 Z2342 14),Z3179,(R Z3952 u76 76)⟩,⟨Z1728,Z2551,Z3434,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1788,Z2627,Z3524⟩,⟨(R u7 Z343 7),Z2026,(R u22 Z2773 22),Z3753⟩,⟨(R u14 Z771 14),Z2231,(R u121 Z2939 121),Z3883⟩,⟨Z1189,Z2394,Z3266,(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1845,Z2656,Z3610⟩,⟨(R u14 Z458 14),(R u57 Z2067 57),Z2824,Z3778⟩,⟨Z917,Z2260,(R u57 Z3011 57),Z3919⟩,⟨(R Z1365 u28 28),Z2456,Z3323,(R (R Z4047 u91 91) u124 124)⟩⟩,⟨⟨⟨Z157,(R Z4151 u126 126),Z157,Z157⟩,(R u101 Z1901 101),Z2685,Z3658⟩,⟨(R Z570 u28 28),Z2141,Z2875,Z3823⟩,⟨Z980,(R u101 Z2320 101),(R u57 Z3106 57),(R Z3935 u126 126)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z2497 57),Z3386,Z4079⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4167 u126 126),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u101 Z1937 101),Z2753,Z3703⟩,⟨(R (R u14 Z675 14) u30 30),Z2194,(R u57 Z2917 57),Z3861⟩,⟨(R u22 Z1092 22),Z2346,(R Z3183 u30 30),(R Z3956 u76 76)⟩,⟨Z1734,Z2563,Z3451,(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1814,Z2643,Z3534⟩,⟨Z387,Z2031,(R (R Z2803 u86 86) u126 126),Z3758⟩,⟨(R u1 Z814 1),Z2235,(R u57 Z2947 57),(R Z3895 u76 76)⟩,⟨Z1201,Z2408,Z3272,(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4139,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1869,Z2660,Z3633⟩,⟨Z497,(R u57 Z2080 57),Z2833,Z3784⟩,⟨Z922,(R u37 Z2278 37),(R u57 Z3015 57),Z3923⟩,⟨(R Z1472 u30 30),Z2461,Z3329,(R Z4052 u93 93)⟩⟩,⟨⟨⟨Z161,(R Z4155 u124 124),Z161,Z161⟩,(R u37 Z1907 37),(R u37 Z2703 37),Z3666⟩,⟨(R u14 Z605 14),Z2145,Z2885,Z3827⟩,⟨(R Z995 u28 28),Z2330,(R u57 Z3116 57),(R (R Z3940 u76 76) u84 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3401,Z4086⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u7 Z1962 7) 37),Z2758,Z3712⟩,⟨(R u7 Z710 7),Z2218,(R u57 Z2921 57),Z3866⟩,⟨(R (R u22 Z1101 22) u30 30),Z2356,Z3231,(R (R Z3982 u84 84) u91 91)⟩,⟨Z1750,(R Z2588 u122 122),Z3483,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4127 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1822,Z2647,Z3577⟩,⟨Z410,Z2048,Z2807,Z3763⟩,⟨Z833,Z2239,(R u57 Z2952 57),(R Z3905 u91 91)⟩,⟨(R u57 Z1253 57),Z2414,Z3281,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4143,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u37 Z1880 37),Z2664,Z3642⟩,⟨Z512,(R u121 Z2096 121),Z2841,Z3791⟩,⟨Z932,(R u37 Z2291 37),(R (R Z3050 u91 91) u124 124),Z3927⟩,⟨Z1566,(R Z2482 u128 128),Z3335,(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4159 u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u37 Z1911 37),(R u37 Z2714 37),Z3675⟩,⟨(R Z625 u5 5),(R (R Z2168 u74 74) u122 122),(R Z2906 u128 128),Z3833⟩,⟨(R u22 Z1028 22),(R u14 Z2336 14),(R u57 Z3124 57),(R Z3947 u76 76)⟩,⟨Z1724,(R u121 Z2529 121),Z3427,Z4090⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u71 Z1988 71) 101),Z2765,Z3718⟩,⟨(R u7 Z720 7),Z2222,(R u57 Z2925 57),Z3875⟩,⟨(R u7 Z1137 7),(R (R Z2380 u78 78) u126 126),Z3235,(R Z3987 u84 84)⟩,⟨Z1755,(R (R Z2593 u82 82) u122 122),Z3506,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4112 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1765,Z2618,Z3515⟩,⟨(R u7 Z340 7),Z2022,Z2770,Z3733⟩,⟨(R u14 Z759 14),Z2228,(R u121 Z2935 121),Z3880⟩,⟨(R u7 Z1149 7),Z2388,(R (R Z3261 u95 95) u128 128),(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1842,Z2652,Z3593⟩,⟨(R u14 Z451 14),Z2056,Z2815,Z3774⟩,⟨(R u22 Z876 22),Z2250,(R u57 Z3002 57),Z3914⟩,⟨(R Z1362 u28 28),Z2434,Z3320,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u101 Z1895 101),Z2674,Z3652⟩,⟨Z555,Z2138,Z2859,Z3801⟩,⟨Z974,(R u101 Z2310 101),(R Z3077 u28 28),Z3932⟩,⟨(R Z1577 u32 32),Z2488,Z3382,(R (R Z4062 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4164,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u101 Z1933 101),(R u101 Z2732 101),Z3694⟩,⟨(R u14 Z659 14),Z2188,(R u57 Z2914 57),Z3858⟩,⟨(R u22 Z1077 22),Z2343,(R Z3180 u30 30),(R Z3953 u76 76)⟩,⟨Z1729,Z2553,Z3437,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1791,Z2629,Z3525⟩,⟨(R u7 Z344 7),Z2028,Z2780,Z3754⟩,⟨(R u14 Z773 14),Z2232,(R u121 Z2940 121),Z3885⟩,⟨(R u22 Z1194 22),Z2401,Z3267,(R (R Z3996 u84 84) u124 124)⟩⟩,⟨⟨⟨Z61,Z4136,Z61,Z61⟩,Z1865,Z2657,Z3613⟩,⟨Z493,(R u57 Z2070 57),Z2829,Z3780⟩,⟨Z918,(R (R Z2273 u76 76) u124 124),(R u57 Z3012 57),Z3920⟩,⟨(R Z1366 u28 28),Z2457,Z3324,(R (R Z4048 u91 91) u126 126)⟩⟩,⟨⟨⟨Z158,Z4152,Z158,Z158⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z2697 u84 84) u124 124),Z3661⟩,⟨(R Z571 u28 28),Z2142,Z2880,Z3824⟩,⟨(R Z992 u28 28),(R u101 Z2322 101),(R u57 Z3110 57),(R Z3936 u126 126)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u57 Z2499 57),Z3388,Z4080⟩⟩,⟨⟨(R u7 Z314 7),(R u101 Z1938 101),Z2754,Z3707⟩,⟨(R (R u14 Z676 14) u30 30),Z2195,(R u57 Z2918 57),Z3862⟩,⟨(R u22 Z1095 22),(R u14 Z2347 14),(R Z3184 u30 30),(R (R Z3957 u76 76) u124 124)⟩,⟨Z1735,Z2564,Z3452,(R Z4099 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1817,Z2644,Z3572⟩,⟨(R u1 Z389 1),Z2033,(R (R Z2804 u86 86) u126 126),Z3759⟩,⟨(R u1 Z821 1),Z2236,(R u57 Z2948 57),(R Z3896 u76 76)⟩,⟨(R u57 Z1248 57),Z2409,Z3275,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,Z1870,Z2661,Z3635⟩,⟨Z499,(R u57 Z2083 57),Z2834,Z3786⟩,⟨Z924,(R u37 Z2281 37),(R u121 Z3036 121),Z3924⟩,⟨Z1473,Z2463,Z3330,(R Z4053 u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4156 u126 126),Z162,Z162⟩,(R u37 Z1908 37),(R u37 Z2706 37),Z3668⟩,⟨(R u14 Z609 14),(R Z2164 u122 122),Z2886,Z3828⟩,⟨(R Z996 u28 28),Z2332,(R u57 Z3117 57),(R (R Z3943 u76 76) u91 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3410,Z4087⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u7 Z1971 7) 37),(R u22 Z2760 22),Z3713⟩,⟨(R u7 Z713 7),Z2219,(R u57 Z2922 57),Z3868⟩,⟨(R (R u22 Z1102 22) u30 30),Z2366,Z3232,(R (R Z3983 u84 84) u93 93)⟩,⟨Z1752,(R (R Z2589 u82 82) u122 122),Z3500,Z4103⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4128 u126 126),Z35,Z35⟩,Z1830,Z2648,Z3578⟩,⟨(R (R Z436 u74 74) u89 89),Z2049,Z2808,Z3764⟩,⟨(R (R Z859 u82 82) u89 89),Z2240,(R u57 Z2954 57),(R Z3906 u91 91)⟩,⟨(R u57 Z1254 57),Z2418,(R Z3289 u32 32),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4144 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u37 (R Z1888 u5 5) 37),Z2665,Z3644⟩,⟨Z515,(R u121 Z2100 121),Z2843,Z3792⟩,⟨Z940,(R u37 Z2294 37),Z3073,Z3928⟩,⟨Z1568,(R (R Z2484 u80 80) u128 128),Z3337,(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4160 u126 126),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u37 Z1912 37),(R u37 Z2716 37),Z3689⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R (R Z2169 u74 74) u122 122),(R (R Z2907 u88 88) u128 128),Z3835⟩,⟨(R u22 Z1030 22),(R u14 Z2339 14),(R u121 Z3142 121),(R Z3948 u76 76)⟩,⟨Z1725,Z2537,Z3430,Z4091⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u71 Z1997 71) 101),(R u22 Z2766 22),Z3719⟩,⟨(R u7 Z722 7),Z2223,(R u57 Z2926 57),Z3876⟩,⟨(R u7 Z1139 7),(R (R Z2381 u78 78) u126 126),Z3236,(R Z3988 u84 84)⟩,⟨Z1758,Z2594,Z3508,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4113,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1773,Z2619,Z3519⟩,⟨(R u7 Z341 7),Z2023,(R u22 Z2771 22),Z3750⟩,⟨(R u14 Z762 14),Z2229,(R u121 Z2936 121),Z3881⟩,⟨(R u71 Z1174 71),Z2389,(R (R Z3262 u95 95) u128 128),(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1843,Z2654,Z3596⟩,⟨(R u14 Z453 14),Z2057,Z2817,Z3775⟩,⟨(R u22 Z877 22),Z2251,(R u57 Z3003 57),Z3915⟩,⟨(R Z1363 u28 28),Z2435,Z3321,(R Z4045 u91 91)⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u101 Z1896 101),Z2676,Z3653⟩,⟨Z557,Z2139,Z2862,Z3820⟩,⟨Z976,(R u101 Z2313 101),(R Z3078 u28 28),(R Z3933 u124 124)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3384,(R (R Z4063 u93 93) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R Z4165 u124 124) u126 126),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u101 Z1934 101),(R u101 Z2734 101),Z3696⟩,⟨(R u14 Z663 14),Z2191,(R u57 Z2915 57),Z3859⟩,⟨(R u22 Z1083 22),(R u14 Z2344 14),(R Z3181 u30 30),(R Z3954 u76 76)⟩,⟨Z1732,Z2560,Z3439,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1799,Z2641,Z3527⟩,⟨Z360,Z2029,Z2791,Z3756⟩,⟨Z776,Z2233,(R u121 Z2942 121),Z3886⟩,⟨(R u22 Z1195 22),Z2404,Z3269,(R (R Z3997 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4137 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1866,Z2658,Z3620⟩,⟨Z494,(R u57 Z2074 57),Z2830,Z3782⟩,⟨Z919,(R (R Z2274 u76 76) u124 124),(R u57 Z3013 57),Z3921⟩,⟨(R Z1469 u30 30),Z2458,Z3327,(R Z4049 u91 91)⟩⟩,⟨⟨⟨Z159,Z4153,Z159,Z159⟩,Z1905,(R (R Z2699 u84 84) u124 124),Z3663⟩,⟨(R Z572 u28 28),Z2143,Z2881,Z3825⟩,⟨Z993,Z2325,(R u57 Z3111 57),Z3937⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u57 Z2503 57),Z3390,Z4083⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1939 101),Z2755,Z3708⟩,⟨(R (R u14 Z677 14) u30 30),Z2196,(R u57 Z2919 57),Z3863⟩,⟨(R (R u22 Z1097 22) u30 30),(R u14 Z2348 14),Z3211,(R (R Z3958 u76 76) u126 126)⟩,⟨Z1737,Z2565,Z3458,(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1818,Z2645,Z3574⟩,⟨(R u1 Z396 1),Z2034,(R (R Z2805 u86 86) u126 126),Z3760⟩,⟨(R u1 Z823 1),Z2237,(R u57 Z2949 57),(R Z3899 u84 84)⟩,⟨(R u57 Z1250 57),Z2411,Z3276,(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4141,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u37 Z1873 37),Z2662,Z3639⟩,⟨Z503,Z2086,Z2837,Z3787⟩,⟨Z926,(R u37 Z2285 37),(R u121 Z3037 121),Z3925⟩,⟨Z1564,Z2466,Z3331,(R Z4055 u93 93)⟩⟩,⟨⟨⟨Z163,Z4157,Z163,Z163⟩,(R u37 Z1909 37),(R u37 Z2710 37),Z3670⟩,⟨Z612,(R (R Z2166 u74 74) u122 122),Z2888,Z3829⟩,⟨Z1023,(R u14 Z2333 14),(R u57 Z3118 57),(R (R Z3944 u76 76) u93 93)⟩,⟨Z1712,(R u121 Z2523 121),Z3424,Z4088⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R u7 Z1973 7) 37),(R u22 Z2762 22),Z3715⟩,⟨(R u7 Z714 7),Z2220,(R u57 Z2923 57),Z3873⟩,⟨Z1129,(R (R Z2378 u78 78) u126 126),Z3233,(R Z3985 u84 84)⟩,⟨Z1753,(R (R Z2591 u82 82) u122 122),Z3501,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4129 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1831,Z2649,Z3579⟩,⟨(R u14 Z441 14),Z2051,Z2810,Z3767⟩,⟨(R u22 Z865 22),Z2241,Z2999,(R Z3907 u93 93)⟩,⟨Z1353,Z2420,Z3317,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4145 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u101 Z1889 101),Z2666,Z3645⟩,⟨Z519,(R u121 Z2102 121),Z2850,Z3793⟩,⟨Z943,Z2299,(R Z3074 u28 28),Z3929⟩,⟨Z1569,(R (R Z2485 u80 80) u128 128),Z3339,(R Z4059 u93 93)⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4161,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u37 Z1913 37),(R u37 Z2719 37),Z3690⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z2170,(R (R Z2909 u88 88) u128 128),Z3837⟩,⟨(R u22 Z1032 22),Z2340,(R u121 Z3143 121),(R Z3949 u76 76)⟩,⟨Z1726,Z2541,Z3432,Z4092⟩⟩,⟨⟨Z334,(R u101 (R u71 Z1999 71) 101),Z2767,Z3721⟩,⟨(R u7 Z723 7),Z2224,(R u57 Z2927 57),Z3877⟩,⟨(R u7 Z1145 7),Z2382,(R Z3258 u128 128),(R Z3989 u84 84)⟩,⟨Z1759,Z2613,Z3509,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
