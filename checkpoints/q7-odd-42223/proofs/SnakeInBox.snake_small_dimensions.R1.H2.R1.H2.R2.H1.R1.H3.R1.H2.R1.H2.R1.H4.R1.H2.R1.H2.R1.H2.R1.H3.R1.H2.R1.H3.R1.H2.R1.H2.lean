import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 1859779) (lf 15638241481)) (node (node (lf 1302673) (lf 2064564) (lf 1302673) (lf 1302673)) (lf 130303739076749) (lf 14832738445) (lf 2056371)) (node (node (lf 87421443301523) (lf 1867855) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 119311441764553) (lf 3252619)) (node (lf 4228112407) (lf 7084401006900703232156) (lf 106390194929471084095471648) (lf 3514795))) (node (node (node (lf 13221568645) (lf 14362574934) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 130307900350637)) (node (node (lf 10805715085) (lf 12482895930) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 14027432137) (lf 16980598971)) (node (node (lf 10330573015638421438472) (lf 139652339056726) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9076653869361651826838) (lf 14967070931) (lf 3195157)) (node (lf 53328528744465) (lf 69823216705583) (lf 9445746396616225063072) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 119310502109321) (lf 13503584176538449985582)) (node (node (lf 12013756563) (lf 15302393920) (lf 12013756563) (lf 12013756563)) (lf 11879702697) (lf 119311307415701) (lf 1153060608667254972)) (node (lf 7969822190145161576584) (lf 1531963) (lf 139103322218701) (lf 3506487)) (node (lf 123708011454621) (lf 140200551833759) (lf 1062977070778040516) (lf 12214255623))) (node (node (node (lf 7379454313395251101828) (lf 15302230060) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 1925327) (lf 15906709713)) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 9076798002144061571222) (lf 8658083905)) (node (lf 103914386186389) (lf 103916399665325) (lf 69825364418591) (lf 3457353)) (node (lf 12013887651) (lf 106115691389089) (lf 8781695141208057757862) (lf 2064391)))) (node (node (node (node (lf 1597573) (lf 11275567144) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 117111747322053) (lf 1049465172316979368)) (node (node (lf 1433735) (lf 13087719478) (lf 1433735) (lf 1433735)) (lf 8707709974640019669132) (lf 647239) (lf 1126035161941164210)) (node (node (lf 118208171548823) (lf 2064591) (lf 118208171548823) (lf 118208171548823)) (lf 170427993604118) (lf 119311441666201) (lf 3416479)) (node (lf 12819112095) (lf 35738356244535) (lf 123710025212113) (lf 3539303))) (node (node (node (lf 11074183301) (lf 2064540) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 7896134315035445444742) (lf 15906676909)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 15101206673) (lf 16846250171)) (node (node (lf 119307817394327) (lf 139653010145376) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 9224371956933029675162) (lf 3178785)) (node (lf 10625756950164884619280) (lf 140200686117051) (lf 15772475619) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 16912810024) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331913224) (lf 8560262138234951729288) (lf 16040911023)) (node (node (lf 151734215417874) (lf 13423370312) (lf 151734215417874) (lf 151734215417874)) (lf 11879686289) (lf 972894631594852500) (lf 1720445434923302974)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 121510330736797) (lf 3522875)) (node (lf 123708011454609) (lf 9371806279240076607646) (lf 1062977070777794724) (lf 1597575))) (node (node (node (lf 95118293082253) (lf 12483723322) (lf 95118293082253) (lf 95118293082253)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 1153052362330144976)) (node (node (lf 117110136348821) (lf 117661166649416) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740197) (lf 1777753) (lf 141304359002337)) (node (lf 103914386137229) (lf 139100906021037) (lf 123710025162911) (lf 3178833)) (node (lf 24741763391523) (lf 141300197695649) (lf 1908841) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 12483526714) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 125907571875973) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 14228570166) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 1695943) (lf 16577781975)) (node (node (lf 118209782210711) (lf 15034122336) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841255) (lf 123709622395033) (lf 3547567)) (node (lf 14966579355) (lf 35738356211759) (lf 141302345474257) (lf 3482023))) (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 57729796874311) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 14295916691) (lf 141304224768221)) (node (node (lf 119307280490633) (lf 16913317990) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703145) (lf 139103322218715) (lf 3457321)) (node (lf 106113677910169) (lf 140200686117039) (lf 128108474425541) (lf 3506559))) (node (node (node (lf 110511187370117) (lf 105564659515436) (lf 110511187370117) (lf 110511187370117)) (lf 128105521160359) (lf 876623) (lf 9372022478413690945710)) (node (node (lf 117108257235091) (lf 1736899) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 1540282755513507910) (lf 9445881521099734106334)) (node (lf 120409073885339) (lf 9224227824150620029098) (lf 8265136760400524181660) (lf 3522881)) (node (lf 2617548835) (lf 11806492703664705601584) (lf 1612349146718330950) (lf 1736711))) (node (node (node (lf 112711552966797) (lf 13423247432) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 6241755205) (lf 1153052362061512880)) (node (node (lf 1237015) (lf 16913072200) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 5973401673) (lf 141304358772929)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 9371954918371161129118) (lf 3473751)) (node (lf 125905424130211) (lf 9445602264933595480224) (lf 7047028777) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 13423050824) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 8412634141899923931268) (lf 15906726117)) (node (node (lf 3288604689) (lf 16912924726) (lf 3288604689) (lf 3288604689)) (lf 11879702699) (lf 53331750395977) (lf 206716776808536)) (node (node (lf 18143619768329) (lf 17047388286) (lf 18143619768329) (lf 18143619768329)) (lf 7010591510958326464662) (lf 14967087323) (lf 3244303)) (node (lf 1318945) (lf 69823350956063) (lf 8302034753247350751392) (lf 3449251))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 57727112241189) (lf 99135754527527676485861384) (lf 1957999)) (node (node (lf 10134659219) (lf 13893107776) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 119311307530437) (lf 1153060609606910172)) (node (lf 6789122479188201341064) (lf 864792845495992488) (lf 139103053766813) (lf 3359031)) (node (lf 106113677893785) (lf 140200551866551) (lf 130307766132933) (lf 1278087))) (node (node (node (lf 110512261177481) (lf 13892943916) (lf 110512261177481) (lf 110512261177481)) (lf 128105521225897) (lf 1679555) (lf 16040960177)) (node (node (lf 86321931657349) (lf 1867843) (lf 86321931657349) (lf 86321931657349)) (lf 12148170915) (lf 135804653084887) (lf 9445881518900173848766)) (node (lf 981871590655615122) (lf 1548349) (lf 69825498701911) (lf 3162439)) (node (lf 12013838499) (lf 106115691421873) (lf 128108608413863) (lf 15033491552))) (node (node (node (lf 647199) (lf 14362771542) (lf 647199) (lf 647199)) (lf 1053944579064422562) (lf 14832738501) (lf 2023635)) (node (node (lf 47830836387863) (lf 14362001487) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571348) (lf 53332287234073) (lf 17248821441)) (node (lf 2214846491) (lf 103915996946589) (lf 53332690018337) (lf 3318163)) (node (lf 99517413531813) (lf 581699) (lf 128108608659625) (lf 10201194520))))) (node (node (node (node (node (lf 1106053) (lf 15302066200) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 1613893) (lf 15638241449)) (node (node (lf 1433745) (lf 17047126142) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 15906480269) (lf 1859795)) (node (node (lf 100615582834835) (lf 1867983) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 119311441764505) (lf 3293443)) (node (lf 6375596055) (lf 9298023808194401632412) (lf 106390194929471083827036192) (lf 3359079))) (node (node (node (lf 10000375941) (lf 15033663584) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 139104127639725)) (node (node (lf 14026940557) (lf 13893058618) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 15101206733) (lf 17114816747)) (node (node (lf 84122774184073) (lf 15302656096) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 16846151899) (lf 3522841)) (node (lf 53330676293657) (lf 69823216705567) (lf 15504023779) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 123156577386536) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 128107668906121) (lf 16040943847)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 12953460911) (lf 121510330671253) (lf 2089087)) (node (lf 7969822190145161560200) (lf 11584834534455803985946) (lf 123709890863261) (lf 3522871)) (node (lf 106113677861009) (lf 7084410014100092207262) (lf 1062977070778040484) (lf 12214919222))) (node (node (node (lf 7379454317793767399558) (lf 16912842796) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8560118009301034107016) (lf 1794243) (lf 17248919729)) (node (node (lf 117110136316053) (lf 13422420040) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 9076770979996205891734) (lf 70927023611969)) (node (lf 121506572230805) (lf 103916399665309) (lf 123710025195735) (lf 3490121)) (node (lf 15235113123) (lf 141300197744825) (lf 9076843046387410583718) (lf 2064519)))) (node (node (node (node (lf 1204359) (lf 11544002604) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 125907840344261) (lf 7449960491)) (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 778319) (lf 17114783975)) (node (node (lf 118209782161559) (lf 17046683727) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 123709622493385) (lf 3449251)) (node (lf 14966595743) (lf 35738356244527) (lf 141302345490653) (lf 3178857))) (node (node (node (lf 13221666949) (lf 17046929534) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 8486430125394151096454) (lf 16980484301)) (node (node (lf 11879587985) (lf 15302344762) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 8265082710607389065360) (lf 16846119099)) (node (node (lf 119307280507017) (lf 15436906598) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 1810525) (lf 3227943)) (node (lf 88521357631641) (lf 106115691372719) (lf 15504007331) (lf 3408255))) (node (node (node (lf 84122371432581) (lf 12081004588) (lf 84122371432581) (lf 84122371432581)) (lf 92919941079177) (lf 8560262142083443769480) (lf 17114718383)) (node (node (lf 151734014066692) (lf 1597519) (lf 151734014066692) (lf 151734014066692)) (lf 106114751733905) (lf 990909030104334484) (lf 14093889002892771967038)) (node (lf 102815008792731) (lf 1414164371814563866) (lf 139103053717661) (lf 3375425)) (node (lf 7084274890716363292816) (lf 1581121) (lf 1892455) (lf 13422878792))) (node (node (node (lf 112710479126669) (lf 12886376512) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664867) (lf 1679437) (lf 1153052362330144944)) (node (node (lf 117110136283269) (lf 123158724870216) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995749) (lf 53332287348809) (lf 141304359002305)) (node (lf 121506572181645) (lf 139100906021021) (lf 140202833862815) (lf 3342673)) (node (lf 24741763391493) (lf 7121298999747529801888) (lf 7047274569) (lf 94568200896536)))) (node (node (node (node (lf 1597603) (lf 12886179904) (lf 1597603) (lf 1597603)) (lf 8412526037914533249156) (lf 125908377247941) (lf 16040943787)) (node (node (lf 2214731789) (lf 117659958689846) (lf 2214731789) (lf 2214731789)) (lf 7449468971) (lf 1827023) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 1867988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100617327796375) (lf 1008925627905638600) (lf 3383707)) (node (lf 12819095703) (lf 35738356211743) (lf 141302345441489) (lf 3252619))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 99135754527527676485877828) (lf 139104127590573)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 14698602707) (lf 141304224653501)) (node (node (lf 119309428007061) (lf 17047715966) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 123709890977949) (lf 3522857)) (node (lf 123705863954585) (lf 140200686117023) (lf 130307497681093) (lf 3539327))) (node (node (node (lf 110512261111941) (lf 11543273516) (lf 110512261111941) (lf 110512261111941)) (lf 128104447402121) (lf 876635) (lf 16040960233)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 1540282755513507862) (lf 9445881521099734106302)) (node (lf 102815008776339) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3547567)) (node (lf 2886000675) (lf 11806492703664705601568) (lf 1612349146718330918) (lf 1736839))) (node (node (node (lf 774704907479523460) (lf 1474639) (lf 774704907479523460) (lf 774704907479523460)) (lf 129205167022243) (lf 14027432133) (lf 1153051262549885104)) (node (node (lf 30238247673875) (lf 139651399532616) (lf 30238247673875) (lf 30238247673875)) (lf 101716973625493) (lf 48934106505241) (lf 17249050849)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 9371954918370892693662) (lf 3490135)) (node (lf 99517413499043) (lf 9445602264933327044768) (lf 1621353597059530792) (lf 10201096216)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1278031) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56627600613411) (lf 8412670172895966150788) (lf 16980484331)) (node (node (lf 5436088337) (lf 105565599039546) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 53331750395921) (lf 17114833147)) (node (node (lf 10330573015638421454868) (lf 123159664394326) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 9076653869361651925158) (lf 14832853203) (lf 3293455)) (node (lf 35736342749209) (lf 34638576148527) (lf 9445746397716005191840) (lf 3473785))) (node (node (node (lf 1368199) (lf 11274936360) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 114912455614661) (lf 69826438324327)) (node (node (lf 10403094675) (lf 14228652096) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 121510330785989) (lf 1153060609606910140)) (node (lf 7969714099905612644488) (lf 864792845495992472) (lf 123709890928845) (lf 3408183)) (node (lf 123705863938201) (lf 140200551866543) (lf 130307766132901) (lf 11275395112))) (node (node (node (lf 110512261243017) (lf 14228488236) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 1794253) (lf 17248936169)) (node (node (lf 99516339658901) (lf 1867971) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 135804250415255) (lf 9408965512754617893054)) (node (lf 981886983952629915) (lf 35738222026797) (lf 53332690001951) (lf 3211591)) (node (lf 15235063971) (lf 106115691421857) (lf 131407143297191) (lf 1867783))) (node (node (node (lf 647215) (lf 15033860192) (lf 647215) (lf 647215)) (lf 1417261) (lf 15906480325) (lf 2023603)) (node (node (lf 47832447000599) (lf 14362992726) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 6510288921) (lf 3162371)) (node (lf 2214846487) (lf 139100905971885) (lf 53332689952801) (lf 3375457)) (node (lf 95119098552453) (lf 1614019) (lf 15638257865) (lf 13892780056))))) (node (node (node (node (node (lf 1204357) (lf 16912678936) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 1459208065542299714) (lf 128108474212521)) (node (node (lf 1695889) (lf 102266795671606) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 118207768879251) (lf 15436734566) (lf 118207768879251) (lf 118207768879251)) (lf 170428463505446) (lf 123709622509769) (lf 3350935)) (node (lf 10805829787) (lf 9298010295745849426076) (lf 106390194929469984315408416) (lf 3457383))) (node (node (node (lf 11074117765) (lf 1867932) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 98531217821735768159698950) (lf 16980484325)) (node (node (lf 10805715081) (lf 14228602938) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 15101206729) (lf 17114816731)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719541) (lf 14967070875) (lf 3195163)) (node (lf 53330676293649) (lf 106115691405487) (lf 15772459235) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 15302197288) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 8560262142083443769540) (lf 17114718443)) (node (node (lf 7748434236364146507923) (lf 16913006656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 990910679573217476) (lf 1720445434923434078)) (node (lf 1269787) (lf 1414164371881812010) (lf 139103322218653) (lf 3359035)) (node (lf 123705863905425) (lf 9371810785588751483038) (lf 1044961022799544484) (lf 12483354682))) (node (node (node (lf 42332338626565) (lf 139649520484396) (lf 42332338626565) (lf 42332338626565)) (lf 1400875) (lf 1925315) (lf 15906513073)) (node (node (lf 99516339626117) (lf 13893173320) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 9076798002144061472918) (lf 8657838145)) (node (lf 103914386186381) (lf 139100906021045) (lf 140202833862875) (lf 3539273)) (node (lf 8338730055520019054755) (lf 141300197744817) (lf 9076870068535266164902) (lf 17046757502)))) (node (node (node (node (lf 1335431) (lf 1474716) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 125908377215173) (lf 16040960235)) (node (node (lf 1695903) (lf 12214460470) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 909391) (lf 17114783959)) (node (node (lf 100615985488019) (lf 17047347326) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091751) (lf 123709622493337) (lf 3457285)) (node (lf 10671579287) (lf 35738356244511) (lf 123710025212065) (lf 3309935))) (node (node (node (lf 13221798021) (lf 94569274638376) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 8486466157489704943750) (lf 16980484269)) (node (node (lf 14027071633) (lf 16912957498) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 14430150867) (lf 9372081034554964132026)) (node (node (lf 119309428007063) (lf 2064612) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 191321265094732) (lf 3375401)) (node (lf 106113677910173) (lf 106115691372703) (lf 15772442787) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 100067101294636) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824393) (lf 647245) (lf 140203773485287)) (node (node (lf 86321931657363) (lf 1695939) (lf 86321931657363) (lf 86321931657363)) (lf 12953460905) (lf 990910679573102740) (lf 141304358756543)) (node (lf 102814874558611) (lf 105016045559979) (lf 139103053652125) (lf 3440961)) (node (lf 8265006124671624773776) (lf 70922862583841) (lf 61029942616103) (lf 1105999))) (node (node (node (lf 95118293049477) (lf 1474627) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 5436448837) (lf 1071986469257216176)) (node (node (lf 6641530511650192507012) (lf 15302459464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517816152213) (lf 6510288983) (lf 17249067233)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 140202699612375) (lf 3359063)) (node (lf 95119098552483) (lf 9445602264933595545776) (lf 7047274537) (lf 12080840728)))) (node (node (node (node (lf 873787397950718084) (lf 1278019) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113757855876) (lf 125908377182341) (lf 15772442795)) (node (node (lf 5435957261) (lf 123157516910646) (lf 5435957261) (lf 5435957261)) (lf 7449468967) (lf 1958095) (lf 16577650871)) (node (node (lf 7895918115861830975622) (lf 15436775526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 977398781112287384) (lf 3162383)) (node (lf 14966579351) (lf 69823350956087) (lf 123709622460577) (lf 3375481))) (node (node (node (lf 581639) (lf 105564391079976) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 99135754527523827993837576) (lf 130307497500845)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 14430134419) (lf 141304224522429)) (node (lf 119309428072601) (lf 101716973658265) (lf 139103053766869) (lf 3309867)) (node (lf 123708011454623) (lf 105015911309487) (lf 130307497681061) (lf 10201653272))) (node (node (node (lf 92919001391241) (lf 13087637548) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289445) (lf 12175328519692063703106) (lf 17248936173)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 1540279456911376406) (lf 9445881521099733975230)) (node (lf 120409073868947) (lf 9224218816401005428890) (lf 1826911) (lf 3195205)) (node (lf 11208532131) (lf 11806492703664705503264) (lf 1612345848116068390) (lf 14362001415))) (node (node (node (lf 918828891648401540) (lf 1695924) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053937981860438178) (lf 14832771277) (lf 2056439)) (node (node (lf 47830433718291) (lf 1736783) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 5973401625) (lf 17249050817)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 9371950412022486253726) (lf 3539287)) (node (lf 125905692565667) (lf 9445602263833815416992) (lf 15638257893) (lf 13087473688)))) (node (node (node (node (lf 10000343173) (lf 1695900) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 1630279) (lf 15906726061)) (node (node (lf 5436219409) (lf 13087752250) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 53331750363153) (lf 16980599019)) (node (node (lf 10330573011789929414664) (lf 15302574166) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9076653869361651925142) (lf 16846135515) (lf 3326223)) (node (lf 53330676293663) (lf 34638576148511) (lf 9445746397716005126304) (lf 3506553))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 57727649128487) (lf 110514274869385) (lf 69826438291503)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 117112149942421) (lf 1153060609606779068)) (node (lf 7969822190145161576596) (lf 864792845495894168) (lf 139103322218709) (lf 3424567)) (node (lf 106113677893777) (lf 140200551866527) (lf 128108474179749) (lf 11543830572))) (node (node (node (lf 6198790635083801870468) (lf 117659287601196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 1925325) (lf 16040927409)) (node (node (lf 117108525703317) (lf 2064451) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 9076798002144061571270) (lf 2105473)) (node (lf 981886983952621714) (lf 106115557187765) (lf 69825498701855) (lf 3227975)) (node (lf 11476983971) (lf 141300197744829) (lf 9076870068535266394310) (lf 1867911))) (node (node (node (lf 9961593105864873607174) (lf 1867956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538393350181) (lf 13758931085) (lf 2056419)) (node (node (lf 47832446984211) (lf 15033172047) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 5973286937) (lf 3195139)) (node (lf 4228128799) (lf 139100905971869) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 125905692598437) (lf 1630403) (lf 15638257833) (lf 14228324376))))) (node (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 1459208065340948484) (lf 15638012073)) (node (node (lf 1302663) (lf 12214362166) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 663631) (lf 1728691)) (node (node (lf 100615985504407) (lf 2064463) (lf 100615985504407) (lf 100615985504407)) (lf 170428463505430) (lf 123709622509721) (lf 3375365)) (node (lf 10805829783) (lf 1564735) (lf 123710025212121) (lf 3506535))) (node (node (node (lf 13221601413) (lf 15436316774) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 127008023060679) (lf 15906676941)) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 14027399313) (lf 17114816699)) (node (node (lf 88520954929289) (lf 16913268832) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974313) (lf 14698569883) (lf 3244315)) (node (lf 10625612834976808763408) (lf 106115691405471) (lf 15369789603) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 17114718439)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 990910679573217428) (lf 1720445434923434046)) (node (lf 1270064574955216914) (lf 1414164371881811994) (lf 139103053717709) (lf 3391803)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 1062975421309026468) (lf 12886007872))) (node (node (node (lf 86321394720901) (lf 12215287862) (lf 86321394720901) (lf 86321394720901)) (lf 58827831877675) (lf 1925339) (lf 17248886961)) (node (node (lf 117108525670533) (lf 14228717640) (lf 117108525670533) (lf 117108525670533)) (lf 103916265447603) (lf 9076798001593970114710) (lf 17249067261)) (node (lf 121508719763613) (lf 103916399599773) (lf 140202833862871) (lf 3195211)) (node (lf 1351717) (lf 141300197728433) (lf 9076870067985174806694) (lf 10470227992)))) (node (node (node (node (lf 1335443) (lf 12215091254) (lf 1335443) (lf 1335443)) (lf 8412526040113757855906) (lf 117111478853765) (lf 15906726115)) (node (node (lf 1695919) (lf 13893025846) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 1712335) (lf 17114783927)) (node (node (lf 118209782145171) (lf 14363033686) (lf 118209782145171) (lf 118209782145171)) (lf 135802505339063) (lf 119311307448473) (lf 3482023)) (node (lf 12819095707) (lf 69823350956091) (lf 123709890961617) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 12080971816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 1646665) (lf 15906480301)) (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (lf 26941189365801) (lf 14698586323) (lf 141304224768237)) (node (node (lf 88520954912905) (lf 17047519358) (lf 88520954912905) (lf 88520954912905)) (lf 101717107875993) (lf 123709890978005) (lf 3424553)) (node (lf 123705863954589) (lf 140200686117047) (lf 8634112179769926238370) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 102266124582956) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289447) (lf 745551) (lf 140203773452463)) (node (node (lf 99516071190675) (lf 1736771) (lf 99516071190675) (lf 99516071190675)) (lf 11879653521) (lf 1761367) (lf 140203773386943)) (node (lf 120407060603027) (lf 103916399583387) (lf 9298167940976811344076) (lf 3506497)) (node (lf 8265006124671624741008) (lf 11806208975238779502624) (lf 57731273252903) (lf 1695879))) (node (node (node (lf 112710479093893) (lf 1597620) (lf 112710479093893) (lf 112710479093893)) (lf 102815948431523) (lf 6241787981) (lf 1153052362329948336)) (node (node (lf 7822122132367603810436) (lf 126457259802696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447589) (lf 53332287348761) (lf 17249067201)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 8265145767599913156766) (lf 3424599)) (node (lf 99517145063587) (lf 9445602264933595545760) (lf 57731273269289) (lf 102264782405656)))) (node (node (node (node (lf 1089541) (lf 1597596) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 7822338331541218279556) (lf 9224444023324234498218)) (node (node (lf 5435957257) (lf 15302311990) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 1712209) (lf 1144050110474928310)) (node (node (lf 1253401) (lf 2064596) (lf 1253401) (lf 1253401)) (lf 135802505322663) (lf 1008925627905540248) (lf 3211535)) (node (lf 14966841503) (lf 69823350956079) (lf 9445746397716005191888) (lf 3424633))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 99135754527527676485877768) (lf 139104127393965)) (node (node (lf 1812111379) (lf 12885549120) (lf 1812111379) (lf 1812111379)) (lf 26941055115281) (lf 14698569875) (lf 139104127525053)) (node (lf 119309428007049) (lf 106115288604825) (lf 121510733455517) (lf 3309873)) (node (lf 88521223381137) (lf 105015911309471) (lf 125909316706469) (lf 1277959))) (node (node (node (lf 110511187435657) (lf 109962706092076) (lf 110511187435657) (lf 110511187435657)) (lf 128104447385737) (lf 1695949) (lf 16040960209)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 12617996333166656798742) (lf 9445881521099197104318)) (node (lf 837756402579759250) (lf 9224227823600260169882) (lf 69825498701915) (lf 3227973)) (node (lf 11476967587) (lf 11806492703664571285536) (lf 13208364209916567142438) (lf 14362402902))) (node (node (node (lf 647185) (lf 1736884) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 15906513101) (lf 2023651)) (node (node (lf 30238650343447) (lf 1736911) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571364) (lf 6510288969) (lf 141304224555201)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1843297) (lf 3178845)) (node (lf 125906229436579) (lf 565315) (lf 128108608659657) (lf 109961363914776)))) (node (node (node (node (lf 11074084997) (lf 1736860) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 56630687899719) (lf 139104127639781)) (node (node (lf 9731940489) (lf 109963645616186) (lf 9731940489) (lf 9731940489)) (lf 16040468655) (lf 12396576851988690042896) (lf 16980599003)) (node (node (lf 10330573015638421454856) (lf 16913186902) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9076626847213796245654) (lf 14832853147) (lf 3178773)) (node (lf 35736342700049) (lf 69823216705591) (lf 9445746397715736690848) (lf 3539321))) (node (node (node (lf 1122313) (lf 14228455464) (lf 1122313) (lf 1122313)) (lf 57727112241161) (lf 119310502125705) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 121510599237781) (lf 1139548160517701820)) (node (lf 7969822186296669536392) (lf 864792845361676440) (lf 123709890928797) (lf 3473719)) (node (lf 123705863938193) (lf 140200551833775) (lf 130307497435301) (lf 1474695))) (node (node (node (lf 7379382255801213173892) (lf 123156845821996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118005452542083208) (lf 1794255) (lf 17248919785)) (node (node (lf 99516071190661) (lf 2064579) (lf 99516071190661) (lf 99516071190661)) (lf 12282388643) (lf 8191327264458147414166) (lf 8658083937)) (node (lf 103914654638235) (lf 139101174472891) (lf 69825364451415) (lf 3342663)) (node (lf 12013854883) (lf 106115691389105) (lf 9076870068535266394278) (lf 15436144742))) (node (node (node (lf 1187975) (lf 15436513382) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 15906611405) (lf 2056403)) (node (node (lf 47832447049751) (lf 15034081376) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163456660) (lf 123709622509781) (lf 3227907)) (node (lf 6375612447) (lf 139100905906333) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 99517145063557) (lf 1728707) (lf 128108608430249) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225644984ed1129 0x244249ac40d0989 0x1ffa49bc90f09da 0x23aa49cc4ed09f6) (w 0x23a249dc91b09e2 0x24ee49d84ed09ee 0x156e07f855b09a5 0x5249ec2210ba5)) (q (w 0x75c13a846588ca 0x17f41158260927f 0x6fc0d780909283 0x1a8c35284689287) (w 0x14d42a38468928b 0x1d463888750928f 0x437fc7010dfd 0x1bf43d187168e03))) (q (q (w 0x1d324a4c00100fa 0x25363cb894b8f32 0x3c108494f87a6 0x2e418f4951800a) (w 0x1ce24a9c0150466 0x255e3a589558f52 0x1a223c1c7a90f05 0xdf440c4959896e)) (q (w 0x25761c4889e92b7 0xa2c14381d704f1 0x18a410385c284f3 0x1f4382871c92bf) (w 0x23b238ec75f0e0b 0x3a417e49618c06 0x90c0f385c292c7 0x1966156865d0cb2)))) (q (q (q (w 0x5232ec5ed11dd 0x12c426349658056 0x12b426e496781a2 0x25ae27a88e892d3) (w 0x1a224b6c7a90e95 0x18c416a8469095e 0x239446488f110e2 0x25c620985c092df)) (q (w 0x11a24b9c7990edd 0x1cf24b8c6af12e2 0x25d63d6873d8f32 0xbfc16d82d912c9) (w 0x17142e186b305ee 0x25de2a586be92cb 0x25c24bcc4ad09c1 0x25c633e869d0d3e))) (q (q (w 0x35c4bdc0eb0029 0x169c2da82fd12fb 0x232430f896f0d66 0x16d647382d50f96) (w 0x1a224adc95b0d7d 0x251c2d285c10976 0x23244b885b512b6 0x21c447382d511ca)) (q (w 0x7dc105801492df 0x171c25d895a92ff 0x232434484b112fe 0x1afa4c0c8e70f96) (w 0x16c44a384cb05e2 0x16d44c086830b4a 0x239c16a88e51192 0x132a2d8c96f10e2))))) (q (q (q (q (w 0x11a420985c705e6 0x1a7434f86af0d62 0x15fa2dac67d0cfe 0x23ac0d1896f8ab2) (w 0x1df44ad852b0a7a 0x17b434c87970e16 0xc9c41c869311de 0x23cc34a88e909ea)) (q (w 0x23942da85b10d1e 0xc9445a88e71192 0x1b7443883290fee 0x2fc08945b18c4a) (w 0xb6400a495b831a 0x105400a498185b6 0x260434449838b8e 0x16942e384150976))) (q (q (w 0x173434c4985928e 0x1e9c3cb83050d8e 0x1d34389870b0e72 0xd641e989878e96) (w 0x26142d186bf11de 0xe5430182010b86 0x22d419e84fb0346 0x1b9c37a88eb11e6)) (q (w 0x1b743e587f70de6 0x16d431285b11116 0x2324472887111ce 0x105425880149313) (w 0x168c2e3868903ca 0x85c110826511de 0x1ce43a28305068a 0xe241e8874b0e26)))) (q (q (q (w 0xbbc42b889f056a 0xd641bd836505ce 0x1a2239cc7cb1192 0x1694174897f0962) (w 0x1ce435f8947130a 0xccc19a88b51072 0x222c36e87cb1312 0x239c2da86250b62)) (q (w 0x1ce646488e510e2 0x23be473854b1031 0x1a624c4c7990f2d 0x17a41e8898b929a) (w 0x170c15a838909d2 0x215c45a889f098e 0xdc41b282f105de 0x23bc35f835906f6))) (q (q (w 0x16c444586dd1072 0x21c447385b50c4a 0x19e433b88c911ca 0x180c2e145b18e72) (w 0x1ce433b85b10402 0x16c647688710c4a 0x1e9a2dac6a10d11 0x25fc17d47398f52)) (q (w 0x21c425880e311df 0x1f2c464868711ce 0xd1a4c6c8ed0b62 0x25fc44f80c5028a) (w 0xbe417d835906ca 0x260a4c7c7cb1192 0x1a1416d82d912fe 0x134c07180f1131e)))))) (q (q (q (q (q (w 0x232449d862511ce 0x23a447685b10f96 0xbfc16d897e9277 0x131c35a898385f2) (w 0x1d1c2bb893a9323 0x1c2c3b787ab0e12 0x1b742ac86c90f5a 0x1c2643888e9131a)) (q (w 0x26423a1c7110e85 0x239c07184ad0a06 0x1f2c464870910e2 0x23ba384c8ed0b62) (w 0x143426386870962 0x239c43880e30a7a 0x23b42d887cb1192 0x38c1b889828edf))) (q (q (w 0x1f2c46488e710e2 0x23ca3d5c8ed0b62 0x23ac38488ef8dce 0x257444547098ede) (w 0xc723b7c2d505ae 0x23cc445868f0206 0x25fc44f838f0712 0x232417c82fb06ca)) (q (w 0x24ee3b783870f96 0x16c449d80e311cd 0x1c243d588b511da 0x25b43d3470990e2) (w 0xd4c05d897e8f4f 0x1a841b282f905ee 0x23241c3838f113e 0x523b7c76f0f96)))) (q (q (q (w 0xbfc01181e105b6 0x81c145828505ee 0xf4c15a835910ae 0x1e5c385874d07aa) (w 0x20e40d184fb0d32 0x1894301866711d6 0x1f2c46485e90de6 0x23b4438876f0dba)) (q (w 0x78638487f70b62 0x105417d80d70029 0x25942e486850b4e 0x1a2426d898e8e17) (w 0x1c4c2db85170e8a 0x1ad43a584cb098e 0x12c415a82f907aa 0x20e442b82db01ae))) (q (q (w 0x1c2c100820712fe 0x1bcc31288eb0346 0x21c43b786dd0f96 0x25c438487f70b62) (w 0x239447688e703c2 0xb644bd41e19192 0x7860f088ee89b7 0x1c2616d80d705f1)) (q (w 0x25fc17b84db05fd 0x22d41b888e70e12 0x16c4476887103c2 0x138a0f0c7cb1192) (w 0x1e043bf44db895a 0x23c2385c74f0b63 0x14f426341e183c2 0x1d3e34d86ba8e27))))) (q (q (q (q (w 0x17123b7c54b0d79 0xbea3bfc6830972 0x64c08a47978cf6 0x1d9a3d5c31b063e) (w 0x1f422a87170f46 0x1d9e1cf86c888ab 0x1cb244fc19102b1 0x1ce43bd48ef92aa)) (q (w 0x80412f493b8d8a 0x20d24aec605066a 0x4fa4b2c333066a 0x20e24b6c0e30a1e) (w 0x1ba445f496192c2 0x22743e2801492e3 0x25ee25880c4913b 0x2424c1c0d10029))) (q (q (w 0x23b24c6c7d311ee 0x524c7c8710402 0x7e443048d191a2 0x264e34086be9323) (w 0x265628780d1027d 0xbe24cbc6330d75 0x266e16d8999819e 0x502392c7a30e49)) (q (w 0x1a34270499d8a1e 0x169c4c184c8933f 0x1a744a349838d06 0x106a4d0c6bb0d82) (w 0x106e225844908e6 0x1aea239c4af098d 0xb6417b49a38c5a 0x269e0f782f6934b)))) (q (q (q (w 0x9824d4c2bf0121 0xc624d5c2bf0452 0x62404849ad8756 0xc624d8c29d135f) (w 0xc824d9c22505be 0x26b41d589b58cf6 0xe9c04849ad8452 0xfec1fe8448874f)) (q (w 0x1b4a4dcc015136f 0xc7a1d7c3af0d1e 0x17124ddc22505be 0x19d41a949bd881a) (w 0x12c426449bf863a 0x270e4a683d69383 0x2716213869109c5 0x1ae24e3c6470da5))) (q (q (w 0xdec17b49c98d36 0x11ec23c86b89397 0x273e31285c2939b 0x170a4e8c1f31395) (w 0x275610389d38c66 0xdec4ebc1f305f9 0x276e2d185c093b3 0x2424eec1f104bd)) (q (w 0x9bc14249df8546 0x278e114809093c3 0x279613081d504c5 0x279e1d883b30121) (w 0x27a62a583770d79 0x1a744f5c69f08d1 0x27be34184c693db 0x27c611483b50631))))))) (q (q (q (q (q (q (w 0x277a4f9c3b90639 0x277e1a983550312 0xe9a4fac5590d91 0xedc4df43a5874a) (w 0x24ca1d3c2dd0296 0x131a4dfc6a10d4e 0x3744fbc54b095a 0xe544df835293f3)) (q (w 0x9bc1aa49fb870e 0x27fe1cf88c693fb 0xfaa500c6251181 0xef40484a03859a) (w 0x80417d43bb8776 0x28161ad88ac877b 0xd4a503c3b506a1 0x169c2e14a0986c2))) (q (q (w 0x1d3e375874e9417 0x281a506c40d0b81 0xedc1a94a0784da 0x281c048814b8296) (w 0x283e1cf8306940f 0x10ca508c6f31221 0x15c2509c435012e 0x178a50ac1910a4a)) (q (w 0x285e21389c50d06 0x1af430d862b13d5 0x17fc21449eb8d82 0x109c27145ff885a) (w 0xa7c0484a198216 0x129c0484a1b8156 0xb441618090943b 0x271e34d89c6943f)))) (q (q (q (w 0x2886028840f0891 0x1702511c0e10991 0x289e30c8a258b4a 0x170a514c2c10121) (w 0x12bc2624a2b83e2 0x28be2b286d0945b 0x1772518c1070121 0x19a2519c6430b52)) (q (w 0x189435c4a358c36 0x1b442b38428946f 0x191c34589450bba 0x80c20a85c4928b) (w 0x28ee20688189473 0x168c20685f70b89 0x28fe1b886bc947b 0x2092520c3710e9d))) (q (q (w 0x168c41489cf0bea 0x25144154a43904a 0x204c37286e11046 0x1ee436e89a106e2) (w 0x20a4406881d102e 0x251641285a3103e 0x13dc263853d1045 0x17c44a2869909d2)) (q (w 0x104c2de85bf1032 0x8044048829081a 0x205c4bf80d70962 0x207c40687b9104a) (w 0x20ac36f8698928b 0x1a242e0868b0bd2 0x251c411869d0c3e 0x132426584e90a7a))))) (q (q (q (q (w 0x25fc25880d7128a 0x205c3dc89811486 0x207c414880d103a 0x132a4a2c8250b46) (w 0x11a44a38a43895e 0x3ac2e3861f0c62 0x168c4a284150416 0x20a4406881d102e)) (q (w 0x204a4a2c81f104a 0x18944144a4586e2 0x25f42654a47904a 0x19f434185a7130a) (w 0x1ee452385c70cee 0x20a4406881d102e 0x1f9a4bec81f104a 0x13a427e84c701c6))) (q (q (w 0x20824c2c81f101a 0x1a642788985095a 0x20642f586b90dba 0x27b44a28827081a) (w 0x20a440f88250826 0x204a4c2c817103a 0x13dc1b886990dca 0x14f4261882305fa)) (q (w 0x205c20a89811052 0x20642f5880d0f72 0x209440f897d081a 0x26124c0c945104e) (w 0x20a44be89810c4a 0x16fc4c2497d904a 0x25fc06b84b10996 0x1ee4412881712fa)))) (q (q (q (w 0x26824c0c81f101a 0x205c36e86e5148a 0x28ec2644985903a 0x261434c84e909ee) (w 0x14f44a388230c3e 0x12c406b85ed1302 0x25f4100897f1012 0x209440f8945104e)) (q (w 0x205c3dc880d1052 0x104c2624945903a 0x2606101825e92fb 0x70c165833707e5) (w 0x28ee28f8158930b 0x291623f861108d1 0x83e10780070429 0x290a10ac7a90ed9))) (q (q (w 0x11e44f6476d8a6a 0x105a4f5c9eb0d76 0xcc1844a43897a 0x8841824a478062) (w 0x109c2fb85e29493 0x1a62525c5a30d22 0x42c18f4a4d89fa 0x294627b8698949f)) (q (w 0x171423d8021082d 0x28e4101825f0b86 0x168c2fc8a2a94a7 0x295620885c49457) (w 0xc1252bc6f31251 0xa2a1cdc21d0736 0x85c2ea4a5980e2 0x29761ad83d094b7)))))) (q (q (q (q (q (w 0x171a52fc1eb0491 0x89418d4a618826 0x2996093825a94c7 0x482533c5f90b85) (w 0xe1c18d4a698092 0x29b6085831c94d7 0x20aa537c10b09c5 0x43c18f4a7186fa)) (q (w 0x29d606d882a94e7 0x170a4a5c94b0e5d 0x11f42e34a778bea 0x29ee10382fc94f3) (w 0x29f6100833105ed 0x1702397c7990e5d 0xc723ccc40b0c02 0x2e44a9831f054e))) (q (q (w 0x254e3408675001e 0xc6a4e1c9c30d31 0xa6413b4a7f8456 0x1c3e38787309503) (w 0x132a398c19102b9 0x2a0e33f84c50266 0xbe2542c0e91055 0x38c17c4a8781d2)) (q (w 0x2682545c3711513 0x24344f6847b14e2 0x1a6c441891911c2 0x268454284ca9343) (w 0x238448c89470cfe 0x1a6c441890d0d3a 0x1c5e38b807c9343 0x25fa388c7110e45)))) (q (q (q (w 0x171c265888301ae 0x1f9433f867d0826 0x238448c894713da 0x1abc34d890d0d3a) (w 0x1a6c44147239342 0x251c5428918928f 0x25fe07d8306928f 0x27b607b80f31291)) (q (w 0x1322542c36f05fd 0xbf2546c2fb0d0e 0xbea547c4c90d0e 0x26ba548c3190496) (w 0x26be18f831d054e 0x1332549c49d086d 0x14a254ac53f0a16 0x14042634a978a6a))) (q (q (w 0x152c2634a99895a 0x2a7613a83569537 0x2a7e16b836105f9 0x2a864bf895707a5) (w 0x145a551c33105fd 0x2a9626584cd095a 0x29400e812f00bd 0x13942598570954f)) (q (w 0xcac4d64aa989c6 0x1aec28d8a44935b 0x291633f83ff0d7a 0x23abc7930ead) (w 0x79237dc7a10df6 0x9bc1414aab84de 0x80c2e14aad83da 0x2ac634a8688955f))))) (q (q (q (q (w 0x1382559c7c50121 0x14c4c04ab581e2 0x2ade01f82449303 0x2ae624a848f0ce1) (w 0x1b5e36c86750dad 0x50236cc0550161 0xf040484abb8216 0xb2c4d44abd877e)) (q (w 0x1eec2f887ca9353 0x197632e8838957f 0x19742f885eb108d 0x2b061c38a488cbb) (w 0x2b0e1d683ab0121 0x146e28d851909b9 0xc6a562c6390d8d 0x40c09c4ac78452))) (q (q (w 0xc6c08389e29593 0x842e249e3863a 0x2b2e08284e08043 0x19c2566c03f0895) (w 0xd4a567c5fb0c8e 0x1392568c51d0a3e 0x1ca226fc4df0cf2 0x69c272c7150f42)) (q (w 0x139403e41a780fa 0x1ca60ac835289cb 0x2b4e341867f0c2d 0x137a559c8a31565) (w 0x1a3c1914ad58216 0x2b5e01c803b0fca 0x2b6628e85190da9 0x2b6e34a81110639)))) (q (q (q (w 0x1c9a56ec7390f29 0x1bfe0a380010dfe 0xd42393c27103c9 0x9bc1a84adf8d52) (w 0xb2415e809095c3 0xb26087831c857b 0x26c2571c5a703c9 0x1ea43a249b18156)) (q (w 0x1d263a987488e8b 0x96a3d4c2210489 0x1bf40004ae5809a 0x1a4421385dc8dfb) (w 0x256e01c895a95cf 0x2a9a50ac4931429 0x1a6c4a34aa7806e 0x10ae1fe842a928f))) (q (q (w 0x10a2328c4950ca1 0xff4216442987fa 0x15ce2498572885b 0x15d22b7c4930add) (w 0x10042d745758926 0x10661fd84188b5f 0x8d22b8c4930ae1 0xec11842358076)) (q (w 0x8ce01d82328463 0x452089c0390225 0x123c25541158072 0x18e01b80628957) (w 0x17202fc03700bd 0xdc030405d806e 0x105e1fd841680c3 0x286a4e8c2d913a1)))))))) (q (q (q (q (q (q (q (w 0xd42104a1b892a 0x108e01a84228843 0x101a212c0350849 0x123431f440787ee) (w 0x10161fb84048c7f 0x190224fc487093d 0xcc1114641891a 0x257602d895c8447)) (q (w 0x27624d5c32b1355 0xb744f849d985b2 0x17fe1fe85fe93e3 0x290a510c50f1441) (w 0x12bc54b4a4387f6 0x285e3488a16952f 0x260a20dc9b70835 0xfec4f549838802))) (q (q (w 0x27ae16e8a06936f 0x27b2503c00914a5 0x444a949ed8062 0x278e19789e292a7) (w 0x6a000c7030001 0x1c3400d47038e0e 0x1c1e38c807c8037 0x1f2386c71500f9)) (q (w 0x1e443b0407d8e36 0x1c663c887848e2b 0x1d8a00dc7910035 0x1e043b9471b8f02) (w 0x1d1e3d287468ec3 0x1d62399c7530e65 0x1e8438647538f42 0x1c863d187208e1b)))) (q (q (q (w 0x1bf23aac7a30ea9 0x1e4c3ae46fd8f46 0x1cae3c9872a8eb3 0x1f2000c7790001) (w 0x100400a407d8ef2 0xfee1fd80148803 0x5222cc4590029 0xff400a43ff87fe)) (q (w 0x118e231801487fb 0x523aec8cb0029 0x232400a4763919a 0x1de642a80148ee7) (w 0x523c0c8370029 0x236c00a478591c2 0x1e4e40b80148f23 0x523d0c8d50029))) (q (q (w 0x22cc00a47a390de 0x205e44480148f4b 0x523fac7f50029 0x235c00a483791be) (w 0x460088468802b 0x11a2004c00908d1 0x1f2423440138026 0x10861fc842088d3)) (q (w 0x1092211c3f90845 0x1224210442587f2 0x108e24484228843 0x1d8a212c4890849) (w 0x124421547638f9e 0x10a624884288857 0xff2216c4910859 0x1f343ae43fd807a))))) (q (q (q (q (w 0x11a63e784688ebb 0x290a2ffc4910bfd 0x1a7c54b47c98056 0x1dce3e587728f9b) (w 0x1e023bcc7bd0ef1 0x1f943c247818f76 0x1e463ee87908f0b 0x1e823c9c7b90f25)) (q (w 0x1f4c46847a18fae 0x1e8e3df87a28f73 0x205a3d2c7c70f49 0x1ed43fa47bd8f86) (w 0x1f4e3f188368f6b 0x27aa00ac7d90029 0x2c4a947d986ce 0x4c00482128feb))) (q (q (w 0xa1c141861d0c52 0x9bc3b180908427 0xfec265426d84da 0x20de00887b8902f) (w 0x179242ac15508c5 0xd522f0c5e10cee 0x1aac231885505ca 0x21be34384ca8bcb)) (q (w 0xd52444c67f0991 0x1aac2f288b385c6 0x54c06245e58a3e 0x40617284b10202) (w 0xd4a058c04d0161 0x132a464c6ab10aa 0x132a465c47f08f6 0xb8c23148cd88fa)))) (q (q (q (w 0x169434448d185ca 0x1384348842a91ab 0x13dc3fb48d789be 0x13f43ff48db89f6) (w 0x25ac3fb47ff89e2 0x13d440047f78ffe 0x1ed23ffc9391236 0x1e8246fc01509f6)) (q (w 0x23fa470c7b509ea 0x1fea48dc8e509ee 0x4a49cc8ff09f6 0x8ca4a9c26f15be) (w 0x19d4349835104de 0x25ae16e8319063a 0x4e44f880550121 0x27ae06881030202))) (q (q (w 0x290e25486ed0b41 0xa0a529c67f098d 0x105a141c36700d2 0x2a5e2e285c308f6) (w 0x202c574c35b1021 0x122438e842495d7 0x8640f482448e3b 0x2bbe3b084d495db)) (q (w 0x4c41b4af18e82 0x4c0088792906f 0x4c008889c95e7 0x4c00887b495eb) (w 0x297615a8a5c95ef 0x2be600880130ef1 0x182c000873504d1 0xb6c06982f88003)))))) (q (q (q (q (q (w 0x21dc4e887b904d3 0xb643e9473586fe 0xb640f982f695f7 0x4400487a495fb) (w 0x243d14aff8026 0x1a7c580c0130022 0x1b0435e861b0c56 0x443c84b0390ea)) (q (w 0x2be60048af8960b 0x482583c8590c56 0x1152584c0450342 0x1b02585c5570aba) (w 0x2457a4b0d8c5a 0x1c1c3ac842295eb 0x127424c8b0a961f 0x2c2e15382328933))) (q (q (w 0x4c00480110f79 0x21d45804b11911e 0x2c4e1c789f49603 0x2c561cb83990e0d) (w 0x2412579c00915e5 0x22e457f4b178bce 0x85c078832295ff 0x2c6e1be86bc9633)) (q (w 0x1afa41bc009106d 0x170258ec69d0c3e 0x1b2258fc40b0bee 0x443c043a38746) (w 0x1b22590c0090026 0x18e42ef4b23871e 0x2c8641e8b20964b 0xf521d1c55d0745)))) (q (q (q (w 0x1afa593c2b9033e 0x1b9c4634b298c66 0xe2c1e84b2b8dea 0x1bcc47e438b8566) (w 0x2cb6156824291fb 0x2cbe243848b0b05 0x2cc61ff84010d11 0x202a599c6e71215)) (q (w 0x295a59ac37b06fa 0x25c44634a578dce 0x1bac37b892892e3 0xbfc16a833c966f) (w 0xc9417c4b3985fa 0xdf44094b3b85aa 0x1241224b3d86e2 0x2d061c78a5c967f))) (q (q (w 0x2d0e42f82071245 0x661218019048d 0x1fec34e869f15ed 0x1140cf812095ef) (w 0xb5419282f6968b 0x1a7434f8b00968f 0x2d2e31288249693 0x21f25a6c62510c1)) (q (w 0x245824b4f8c4a 0x2c16481862b0026 0x9225a8c62b15fd 0x18945824b53856e) (w 0x2d5634e869f160b 0x2d5e34e869f15fd 0x1f9a5acc62b0d81 0x2457b4b5b86fa))))) (q (q (q (q (w 0x2bde34f869d0ff6 0x244a41bc8f7106d 0xbcc39a4b5d8c4a 0x1c452c8177040a) (w 0xf5442d881f055a 0x68c3cf87511682 0x13ec45d8699071e 0x1a7c41b8a110dea)) (q (w 0x24645ae86bf0d3a 0xf4a39ac8a50dce 0x1cd443b4a598346 0xe3c0d1894e8e6b) (w 0x1bd427d88bb0d32 0xd6437389191422 0x20da39ac8a50e6a 0x2c7435f894f8d3e))) (q (q (w 0x243c31c8ae696bf 0x1d2c39c8b130d8e 0x68c5af835907a6 0x1b9c45d8919071e) (w 0x18942d18b1f0dea 0x244c47389151422 0x1cd42f485f10bda 0x2d743604735914a)) (q (w 0x2d7e2aa86c896bb 0x21dc5b0c37d103d 0x1cd63fe873516ba 0x4c00480110fa5) (w 0x7441234b5d9212 0x1b401741d18492 0x2d96300841696c7 0x1c1a5b3c5a70b8d)))) (q (q (q (w 0x8641214b69833e 0x10452f41e983d2 0x1cd639a89168083 0x20fa52fc4b30d11) (w 0x1f6c22a47358e6a 0x1f0246cc90111b2 0xb6c3de47c1948e 0x121c245857c948f)) (q (w 0xdbc1b6880a96d7 0x2dbe27e88e696db 0x2dc6411837910bd 0xd2a5b9c7370575) (w 0xe7c363434b873e 0x16ac11685de96eb 0x2de62fd8b778d26 0x2dee15a81a307ad))) (q (q (w 0x11525bec303048d 0x1b425bfc7b7102a 0xd1a5c0c6450d46 0x34c3dc417982f2) (w 0x5e41e94b8381ca 0x60c2bf4179871a 0x168c4af417b82f6 0x12dc16d86888307)) (q (w 0xde406982fc871b 0x43c25a89c4970b 0x203c07287bc970f 0x81c10587789713) (w 0xbe417f82db05b2 0x20341b9884a9717 0x24ee49d857c86e7 0x257a5c6caf10611))))))) (q (q (q (q (q (q (w 0xaa41184b8f8b4e 0x2e4e2ac86c49723 0x13225cac221048d 0x10342e28b978d06) (w 0x3e407a89489733 0xb7c17083fa81eb 0x2e6e13981e49293 0x2e7616a8329063d)) (q (w 0xc6c18e822f1461 0x1062196c32d1586 0x2e7e2638a318056 0x175c5d0c7190e7d) (w 0x29aa5d1c2211492 0xa40774a6b842e 0x2e9e3718a58974b 0x9d2514c2cf1451))) (q (q (w 0x5341a94ba983ba 0xb8c5704bab85ca 0x2ea61508ba895c3 0xc12242c4a10909) (w 0x6741e944a192aa 0x10541fd4bad8726 0xb6c16c85c7175f 0x13225d8c2fd0d0a)) (q (w 0x180c4e74bb38a1e 0x132c2df86be976b 0x2ee61008aa2976f 0x132c34f841315e9) (w 0x10543b64bbb976e 0x187c318889d15ea 0xbf45d882db05b2 0x28da3e2c8a30f8a)))) (q (q (q (w 0x1a1c2634af59342 0x22742588bba9763 0x2c743e2820b03ee 0x21a4408854b06fa) (w 0x1f1645188ad1156 0x2eee078855511ad 0x2eba5dec5a30bc5 0xbec54682db05b2)) (q (w 0x2e3620f8b8c975f 0x1d843c34bbf8442 0x26dc33e85c09783 0x22925e1c6250d76) (w 0x3a440847c58f8a 0x1f163e288a510d2 0x1aea5e2c18b0ae9 0x1d842684bc78d3a))) (q (q (w 0xf525e5c7871793 0x14d435e4bcd8346 0xb420b4bcf8d3e 0x19a414f865097a3) (w 0x103c511429f8ce6 0x2f5629a84c697a7 0xf525ebc5a90d11 0x12b42624bd9834a)) (q (w 0x2f465e885c097b7 0x2b6a5eec1f91395 0x138c5548687032e 0x1d842694bdf89be) (w 0x44a5f1c74117c3 0x138c26e81950172 0x1afc33e85c28173 0x2f960f382fc8227))))) (q (q (q (q (w 0xb7c349822d0645 0xa9c0cb83c497cf 0x24d25f4c4e1063e 0xa412f4beb895a) (w 0x6941eb4bed803a 0x19e42644bef8572 0x168c2d3823497e3 0x2fd606e84cc97e7)) (q (w 0x1c443998b7d023d 0xb6416d889c96fb 0x1dd43a18308913b 0x3ec2798b8c97ef) (w 0x3c420e84e2971b 0x25543c183090baa 0x1b440cb86d297f3 0x28745fdc6470d16))) (q (q (w 0x2e445734a1d959e 0x1d2567c5a31496 0x2ff60b8816d0902 0x177a0d6c1ad0121) (w 0x9725ffc6430b52 0x2b9a600c2cd0662 0x6b2601c6430b52 0x18ac35f41ad837a)) (q (w 0x17d40c141bd8a9a 0x30162fa89da8307 0x301e373868b138d 0x4fa395c72b0e0d) (w 0x15ba604c143030e 0x41c0a04c0b832a 0xec43694c0d865e 0xec450e464f8c9e)))) (q (q (q (w 0x2fec34589c7143e 0x1a4c19649c78d36 0x1c4e2868712865b 0x136a327c68b0c9d) (w 0x303e08586950a06 0xc82608c1031329 0xafc5618091020e 0x132a165c3370596)) (q (w 0xde44b143218cfe 0xbec1b6833c9827 0x24076436d85fa 0x2ec2944c158022) (w 0xccc4cc4c17896e 0x7dc4d2499985b6 0x29e62418a78934b 0x297e352868d14bd))) (q (q (w 0x306615182a703c9 0x306e35086ab16b9 0x13e602484f90241 0x307611886930465) (w 0x2bca18cc9b50631 0xb5c504481d903a 0x7c41fe85e2936b 0x29ca504c5a30406)) (q (w 0x29c12f4a7385c2 0xb7c1fe40a784ba 0x307e003823295e7 0x308609e801d0281) (w 0x308e16f822d063d 0x309606e850f0999 0x13e20c6c18d0229 0x1b8c4fa44f98346)))))) (q (q (q (q (q (w 0x30a602c8262984f 0x1b42615c05b04c5 0x1e92616c4950926 0x192c3694c2f85b6) (w 0x184413a4c318762 0xdc01d82609867 0x30de1518274986b 0x131c26280d707f5)) (q (w 0x30ee1b78b3a9873 0xd4a4e7c201139d 0x30f635082d706ca 0x269a61fc36305f1) (w 0x7fc3c249a785b2 0x80c1314c4183de 0x1b1a029c0531887 0x6321cbc3970c7a))) (q (q (w 0x1a0c26540bf817e 0x298a0c6ca3901ce 0x7ec131463d85be 0x982026c2c5009a) (w 0x1352531c25d003e 0xec18f4bc19782 0x11e420c4c458072 0x22623c4c9098e)) (q (w 0x6342d285490a6e 0xffa0c6ca39082a 0x139a624c1ef03fe 0x64c18d4c4b832e) (w 0x127421c4c4d863e 0x3146078897a989f 0x127624e81a50b09 0x314e25a810f09cd)))) (q (q (q (w 0x132a62ac21509a1 0x89c2ef4c578832 0x1a1c26e4c598b56 0xddc2a686c098b7) (w 0x8a41da831a98bb 0x17c12f4c5f85ba 0x2b6c04840a7814e 0xf42144adb9586)) (q (w 0x1eae62287aa8853 0x2ef2630c61f0d75 0x80c3d14bbd8bf2 0x39c06a87a298c7) (w 0x10343028a2481ab 0x26063028980944b 0x2ef20fdc1fb15c9 0x1afa572c22b0d26))) (q (q (w 0xd7c35083531476 0x319e33b85c298cb 0xd52634c21509a9 0x1423388c9186e) (w 0x5560aa82e5001e 0x23260cb85210ae1 0x243400980110f09 0x31ae1108b8c986f)) (q (w 0x172636c40d0991 0x2940304c6f8152 0x31ce0ff82fa98e3 0x19dc54b4c7581be) (w 0x31e61b88bc298ef 0x30de4868009186d 0x10b2215c03d0855 0xf42ff442d807a))))) (q (q (q (q (w 0x227616b889c8bff 0x40260dc6a91835 0x216457c410181a2 0x2d363168b4c95f3) (w 0x2e0a4b8cb3712e1 0x2db41b94b3781d2 0x2db63128c0486e7 0x314a5c1c5fb1805)) (q (w 0x1a545394c038d2a 0x2c1e3168b0694e7 0x2c4a38ec0350e39 0x189c3cc4b138dc6) (w 0x2c7e2d18b1e8f33 0x2e6a5c2c2db1709 0x168c53b4b9b85c6 0x29be34a8a6e94ef))) (q (q (w 0x14a602c6ef1861 0xb140fd40538c0a 0x556355815483f7 0x2b3a162c0050fe9) (w 0x17e450447f58bee 0x28662848a189413 0x26ba4c0c981140d 0xb8c4a949af988a)) (q (w 0x281e40d8b7e92a7 0x27aa4e3c6e7138d 0xc407a49eb865e 0x1266245849881eb) (w 0x2b3e01d803d0bc1 0x5525bfc5ad1735 0x1a5450c41558016 0x27ae00589ea9433)))) (q (q (q (w 0x2e6e19b80550271 0x30c64d085350d71 0x2834206850f172d 0x314e34185c0972f) (w 0x1876317861d16b9 0x2aaa592c2171649 0x2aae17185ab03da 0x2d720d4c4e50351)) (q (w 0x8c2272c6270c32 0x19f42d583af0c9e 0xebe34585e10bba 0x1ab2327c0db187d) (w 0x1ab6598846508c6 0xc6c0f282a30789 0xe5444b4c3f989a 0x12d45654c7b925e))) (q (q (w 0x31f630d86ba9597 0x31fe29c861b1621 0xd4a56fc61115bd 0x31fa640c6ab02a2) (w 0x18642e14c7f88fe 0x22ce35488b29907 0x2c42642c6190b8d 0x11e45b24b118d3a)) (q (w 0x1aea5b2c5c70b86 0x14e42a68c7f1622 0x1b52588c8990dea 0x1f43c64c7f8cfa) (w 0x291e16c8a46990f 0x322637786450dad 0x2262645c61b0d81 0x7dc17e4c8d8dea))))))))) (q (q (q (q (q (q (q (q (w 0x1b043128896991f 0x2c465888c8d1132 0x304a646c2731165 0x11dc3354c91840e) (w 0x105443744778ce2 0xbdc16c8b889927 0x2b744fa4b8985fe 0x1b741f48734992b)) (q (w 0x1aac46889fc87d3 0x1afa4fec36702a2 0x325e1bf86330d3e 0xc1264cc2d705f1) (w 0x28403a4c9b873e 0x175264ec17102ea 0x13c434c87950f06 0x327e2f78221083e))) (q (q (w 0xbf2549c0471525 0x11fc35e49939326 0x18d40094ca18d76 0xa1c31782129947) (w 0x18dc31180128427 0x30640c780908c5f 0x1c400985ad1166 0xb8c0f68aad0506)) (q (w 0x3400389fd06ce 0xa0430b41ed84de 0x1f641e38c190556 0x16b445986a9031e) (w 0x1a400983a50776 0x27f41b382e300e2 0x1a6137800d000e 0x2982140c6211945)))) (q (q (q (w 0x84a141c1f50c6a 0x1c4fe82bd03da 0xd540c78069001a 0xb8c137836706a2) (w 0x84e350876e83db 0x254a15ec2271555 0x27f41b3807100d2 0x7b2034c00d000e)) (q (w 0xd9c14481f30d42 0x7cc440826f00d2 0xd9c13780690512 0x1a4317861c80d3) (w 0x1a6006800713fa 0x245a08dc1810235 0xcc44d34181895a 0x153429c801283db))) (q (q (w 0x187607983088513 0x18d630182cd1571 0x117c2308b051211 0x1a6c3738c2c8c6f) (w 0x180c1008c008fb3 0x254e1be881c9167 0xdc45a38ba51675 0x7cc102876293fb)) (q (w 0x2aae0748c3a94c3 0x124c36b83d90e9d 0x18dc24a86f50cde 0x88458b474f891e) (w 0x19f42488495042e 0x6943824aad8cea 0x2ae6194864e834b 0xbe258bc207153d))))) (q (q (q (q (w 0x2ae440e4ba586ca 0x118422b81a30ff6 0x154255cc2d508be 0xca417c864f01c6) (w 0x300616a845f08ae 0xa14145802304d9 0x23ec6018a61153e 0x300449c857f0ab2)) (q (w 0x1afc333852b1572 0x21424986a10d76 0x18dc3e78491011a 0x8e1bd88ff0dca) (w 0x1cd4156816b04f1 0xc9c3fd81cf179a 0x272c17e8c130652 0x23ec40e8c0314c2))) (q (q (w 0x8c4518b13071e 0x214230849308ae 0x124422f808f011a 0x23fc37283cb0c6e) (w 0x8e16a890906f6 0x2432046c68f0fb1 0x8e484808d0046 0x1afc046c54b1039)) (q (w 0x9b637386ba82d7 0x91a248c69514d9 0xca417c4493843e 0x40c18f47cf85aa) (w 0xb5419482fa8fb3 0xbdc10587628ff7 0x12823b1c709134a 0x223c3ca839f155a)))) (q (q (q (w 0x1b7c3b183250d32 0x14f448d88a311fe 0x180434086a1107a 0x18d4360890d0bd2) (w 0xdc43a786690d76 0x18dc24784950dea 0x21d4481890911ee 0x115c04686c08943)) (q (w 0x23dc31b845f08c2 0x8c42c408d9212 0x16c45248b41111e 0x1e744aa87390ea2) (w 0x23fc52887950f3e 0x2394482808d0de6 0x21d42f486010bea 0x1a84451838f0dc2))) (q (q (w 0x242439184a11172 0x275416940239206 0x125441e80230cda 0x18dc0478085091e) (w 0x128443a89031212 0x8045da40238cfa 0x242433e8023010b 0x115c0b588751206)) (q (w 0x23dc31b845f08c2 0x254c48440239212 0x115c22f846110ea 0x77411840238046) (w 0xc244778244811b 0x5ae06d8a84811f 0xffa169c0df05fd 0x7dc10584578962)))))) (q (q (q (q (q (w 0x118635086be88bf 0xfaa247c0db0f9d 0xccc54443eb8372 0x128620f84d0892b) (w 0x106231ac1ff05a5 0xe241e84637805a 0x1d8e1be848e8e9f 0x2f8a41ec3690d7d)) (q (w 0xb7418f48598ab2 0x223e5a686be90eb 0x152c29a85471039 0x152429b8b5c9147) (w 0x160a45cc9171052 0x1332237c57f08de 0x152c40748e5881a 0x218a47bc8991122))) (q (q (w 0x24d247dcb4d0c52 0x2bc13048ff8a02 0x260405349038152 0x28c2482c5a31412) (w 0x242626284c7139a 0x2436262802b098d 0x2412109c36b0425 0x285427049058bf2)) (q (w 0x168c3148a0c9237 0x250e01189429273 0xe92048c0230121 0x8c4ef43a58046) (w 0x260601189b692a7 0x29124dbc023143d 0x8c55449df8046 0x26be01189ae943f)))) (q (q (q (w 0x279a4f1c02313c5 0x8c1dd49e78046 0x28c60118abc8777 0x2b0a4d8c0231361) (w 0x8c0094a458046 0x27ae01189ea8027 0x22008c0230021 0x8c51440098046)) (q (w 0xcb6011832c9453 0x271a530c0231785 0x8c0d649c78046 0x29b60118bde835b) (w 0x63250ec0231439 0x8c56d418d8046 0x2aa60118c14950b 0x1a2165c0230595))) (q (q (w 0x8c14040698046 0x18be011862e8503 0x26a2556c02318f1 0x8c14449a98046) (w 0xa2625688fe8047 0x251c3588a531231 0x23fe2578b208d63 0x177a4a3c54715fd)) (q (w 0x7541184ab98c8e 0x24a42a2882a957b 0x24442a2881e9587 0x2bfe4d0876e95b7) (w 0x2f0e01c803b0631 0x138a5efc64b0121 0x2db25f1c039007a 0x152c4114c01881a))))) (q (q (q (q (w 0x30563738a369827 0x2ca25a8c61b16a1 0x39c2664c1986fe 0xb743444c2d881e) (w 0x19a263cc6a71877 0x1eaa651c6470bf6 0x14f45f547ab845a 0x129465145058a0a)) (q (w 0x27ce16e89f297d7 0x109c32385fb075d 0x169c34443af8dde 0x329637589e89947) (w 0x329e2a386311391 0x32a6008801307f5 0x10542098cab88d2 0x32be004820c995b))) (q (q (w 0x52658c5f111d9 0x32ce00880090026 0x1a22579c2e115e5 0xdac1a94cb5896a) (w 0x32de65685c486a7 0x22e265cc2290121 0x2bcc5de4cbb9146 0x151c6594cbd8456)) (q (w 0x330637386bc997f 0x168c51c8cbd0d11 0x1a8c46a4cbd8bf2 0x178c5318af29987) (w 0x2c42662c6850456 0x2c4644c880f06ee 0x193632685a90bcd 0x17fe2f385ff0bbd)))) (q (q (q (w 0x4fc4d8802904b5 0x4e2663c04f1842 0xc7c6628bed1362 0x13c197822b0632) (w 0x332e0db81429993 0x239a666c0570121 0x32b2667c90f09d6 0x8944ee4cd191aa)) (q (w 0x334e11685e293bb 0x19aa66ac6a51959 0x335e33480af815e 0x25025fac54b17e9) (w 0x4c3c84cd99452 0x24266dc0090022 0x443da4cdd836e 0x338628189f899bf))) (q (q (w 0x2d8a4e9c1fd13a5 0x6c40484b6381b2 0x8242e34ce38386 0x11e42a74ce5882a) (w 0x33a611582ca99cf 0xc7a511c4151445 0x2942675ca6d15e6 0x33246754ced8be2)) (q (w 0x18842e34ceb8bfa 0x33c64fc880e99df 0x4a679c1b70275 0x337a67ac6a30d4a) (w 0x151c66fc0090026 0xc2fe8cc899ef 0x33ee0a680c499f3 0x33f606b80eb1661))))))) (q (q (q (q (q (q (w 0xf14356818f12f5 0x1eaa67fc361040a 0x3a44fb47ab801e 0x334e2d58cd293ef) (w 0x312680c69d17ad 0xb8425a810f1236 0x31450a8c029237 0x26ba50ac4b5021e)) (q (w 0x341609a8d03836e 0xc8a683c02302e1 0x3426349822f076a 0x342e06680d90f71) (w 0x343606680d90f41 0x3362681c1291a05 0x182687cc4d0256 0x33c3dc4d118102))) (q (q (w 0x272c10281f30f9e 0xf1400f8d109397 0x344606d864f05f6 0x182689c6a10d75) (w 0x2040c48139003e 0x105c0168a769a2b 0x5da68bcb6d0c4a 0x1a74004854d00de)) (q (w 0x17d42f1406f8d3e 0x21a41ad884a9a33 0x31141168b309a37 0x1a4c16e88750d42) (w 0x308e3498c229a3b 0x342a583c61b160d 0x18b435f4d1f81ba 0x2c040a887cc8c5b)))) (q (q (q (w 0x15cc35f861b0c56 0x52c43b85030a96 0x1062690c2dd0d42 0x1bc5418cad08fa) (w 0x3740bb869d0d3e 0x1ce4589406f8a96 0x140c34c88790f2a 0x21c443488770be2)) (q (w 0x1b942748d21105e 0x262c5a04d219106 0x21c4434884b0be2 0xdfc1b58883105e) (w 0x220437284e91a42 0x247c58988ac9317 0x2db423c8d169a43 0x2c5415983d49a2f))) (q (q (w 0x345c5944b158e0e 0x208458988109a47 0x262e4c5880c9a4b 0x21da587c489161d) (w 0x21ec4c58d278a1e 0x34662d18d189317 0x21f24c5c98b10d5 0x21dc2878429177a)) (q (w 0x308c67c87a29a53 0x8ac349810b14e6 0x8ac3498d29065e 0x82c3e94cf99316) (w 0x34a617d892d03ee 0x2dc4695cb411151 0x34a25b8ca870c9e 0x1a4c5ce8d2d8206))))) (q (q (q (q (w 0x1d8c06d832905aa 0x344409c4d2f99f2 0x36c19482d5063a 0x1e5439c8d209a23) (w 0x36c6968d109a63 0x1a4c19482d51a06 0x34bc1178cf90ec6 0x34ce16a864e9a23)) (q (w 0x183425b87990021 0x168c4ed80c50bba 0x11040c782110d5a 0xf1421f844300a2) (w 0x1a4c622831d0272 0xde4696822d045e 0x344424782fb0c9e 0xca416a8d0301b6))) (q (q (w 0x34bc67c87630d26 0x33c06f8b309a23 0x31141b286a10f9e 0x1e4a696c32905aa) (w 0xbea697c0cf01be 0xad44054d359a2a 0x34de1ac836107a2 0x34e62818d11103d)) (q (w 0x1a4c6118d2d1a49 0x34b63ca87390652 0x349269dc2b507ad 0x34b409287cf06ca) (w 0xe0a696c7950e72 0xbec69b881f19fe 0x1b946228d2f0f9e 0x8bc611879f0ea2)))) (q (q (q (w 0x1a4c18e8387173a 0x212467c832905aa 0x33e46888d391a5a 0x40c0928d28845f) (w 0xca416a8d2d045e 0x8be69c8d1119f2 0x245c2f8850f11e1 0x33fe37284e90d32)) (q (w 0x20ac688822f1289 0x34ac42f422f9a22 0x34ae3e7837b06ca 0x8be688822f1045) (w 0x34b60fb820b0f49 0x8be688822f1025 0x8bc1158d0f1739 0x33e416a8329188a))) (q (q (w 0x196c30b422f8d26 0x196e30f86bb0b82 0xc8c1a882a10465 0x343e15a83d099f3) (w 0x196a688c53902e1 0x1c2a68023082e 0x4a20bc36b0d42 0x5dc58e806b80d6)) (q (w 0x75c34484b3082e 0xdac350820f03b6 0x5440358176841f 0x83c5bf8d070046) (w 0x1a5418683b50122 0xdac350814b001a 0x1ae3198b668047 0x83e31286010b85)))))) (q (q (q (q (q (w 0x105e34c85ed1229 0x333232dc62b1601 0x309c43c4b7f806e 0x9cc0de8012984f) (w 0x1a841a9835102a2 0x1ce46134ccd86d6 0x5445804c278f2a 0x186c613838706a6)) (q (w 0x1a841b586bf037a 0x333467c43538a96 0x333631286be984f 0xfe4469855909a1) (w 0x1a8416e8c2699f3 0x341e281881e984f 0x34be3b188210ec6 0xbe469bc0e3103d))) (q (q (w 0x2b746924d3986b2 0xd943e74d25928a 0x1d8c40f8d2501c6 0x34be69784cf1a7b) (w 0x34bc48f8503122d 0xd8c4564d3f9316 0x1f3c6a0c8291626 0x1e5439c891701c6)) (q (w 0x262c6978d3f19fe 0x2f265e487b09a5f 0x2c4c41983631011 0x1f3c2ac841f1792) (w 0x143c07188411072 0x262c274883f0a06 0x20e61178d2f108e 0x1d444888b711045)))) (q (q (q (w 0x1b842f686990f3e 0x262c19482d509d2 0x20e4421822f124a 0x21065858b9c9073) (w 0x40c38c8a5b0631 0x7dc26887a50ee2 0x27d41c388c10416 0x156420f8bc90652)) (q (w 0xbec423c5ed0dbe 0x143c07188bd116a 0xb5427488bb0a06 0x22fc41a898b0652) (w 0x20e611788391186 0x249649987631055 0x24241cc8391316 0x13c02a83ff1896))) (q (q (w 0x285411282a70272 0x311418e831f1a06 0x262e0858695065e 0x28561e2829d04c1) (w 0x296e5e18cb90631 0x4e2585c1ab19b9 0x30d25b8c055036e 0x1afc04886630cbe)) (q (w 0x1a841b5876f074e 0x205a1d3c54b13e2 0x107c21a465f87fe 0x107c5e48b128cc7) (w 0x205e438886910f2 0xcbc06e8b71074d 0x21dc2818817101a 0x20e411784e910fe))))) (q (q (q (q (w 0x1a1c685898a874f 0x1a5428184e71376 0x10ac41c8879065e 0xe9c2ac8555045e) (w 0x15646838820986b 0xe9e69383a7186a 0x21e261ac81710fd 0x318a61acc350ab2)) (q (w 0x180c514826313ba 0x15644104c4b90fa 0x41c0958c4a98c7 0xcbc1d380390206) (w 0x107c5e443a79072 0xe9e1d388809793 0x2dc409c81ab0121 0x21aa625c04f01b2))) (q (q (w 0x36c4c543a7874e 0x37c17d498b85aa 0x10ac4c5881e9973 0x20e411785030a12) (w 0x340e3b1892c99bb 0xd945e48b130f89 0x13a4496898f123a 0x38c17d820105f2)) (q (w 0x337428982d5065e 0x24ac6318839074e 0x38c17d82011a06 0x20e4197822f0a26) (w 0x263e1d38cdd05aa 0x341452d83171429 0x36c5b881390356 0x1ee218bc2d5065e)))) (q (q (q (w 0x277417d80cf01be 0xcbc48986050402 0x2856287805b05aa 0x263e1d38839131e) (w 0x296e0f781ff0f41 0x318e0f781ff0f71 0x33760ff82010f21 0x16c6998607062d)) (q (w 0x36c4094317865e 0x230407183bc9a07 0xe9c16a898f1176 0x14a1d3c839065e) (w 0xac40d440539452 0xac61e983d10132 0x208a4c7c3a710f5 0x804491498b9316))) (q (q (w 0x262c28980e305f6 0x262e16a832f0856 0x34160f781ff0029 0x263c4c583171045) (w 0x8be1d3822f1072 0x40c0928d0505f5 0xe9c4c782d5045e 0x2462117c839065e)) (q (w 0x28a44f243178a06 0x2d426a43a78c0e 0xbec100892e816b 0xb5450a851301c6) (w 0x8bc441832f062e 0x307c030422f9072 0x6ac464813b0646 0x137c343808b0102)))))))) (q (q (q (q (q (q (q (w 0x1a542158a6f143e 0x2bcc53741ab8216 0x2dfc67943178d0e 0x13561db83b50122) (w 0x135241cc36b184d 0x6ac50f8839007a 0xb74350814b0d2a 0x228c40f41ab86d6)) (q (w 0x186c23d88fe89ab 0x2fd42a586bf098e 0x160a41cc6a106d6 0x16b4580409d813a) (w 0x14642a3840f07f6 0x10ac27084c70992 0x136c2568689007a 0x2032464c6951236))) (q (q (w 0x13b447fc69906a6 0x8bc35088c910f2 0x21dc16e86e30b96 0x2204194882f0bda) (w 0x85426948c98652 0x156427686990f2a 0x2324078810b10f2 0xca441785ed0dc6)) (q (w 0x262e06e880c9193 0x232619488771192 0x10f42b8818b0275 0x138426384c90a32) (w 0x1a5426d84ad0856 0x263e56e8698887b 0x285637184ed1626 0x21e421ec10b0879)))) (q (q (q (w 0x21dc43485ed142a 0xca42e5822f105e 0x262c43b48c99192 0x232619488c915bb) (w 0x21aa5bfc601172d 0x26ba464c8c90652 0x42c09f813d014a 0x14457940a58d2a)) (q (w 0x307e2f68a1495e7 0x207a613c36505ed 0x3492679c8770ec6 0x33cc48b4d0b8ec6) (w 0x33cc37188fe99e7 0x2e9411780a50bda 0x21e247fc8c905ba 0x8bc05288ff09da))) (q (q (w 0x23fe46482dd174a 0x33cc47f88391011 0x193c4144839845e 0x20e416e888111ff) (w 0x180422248399192 0x38c4c54d27881a 0x20e641c8cf31317 0x21e44348c1f105d)) (q (w 0x172c117843d1a16 0x1f1260fc83919e6 0x21242f6891f142a 0x172c1178c1f087a) (w 0xc7221ec83919e6 0x42c256831717d2 0x3740708d250d2a 0x33cc464822f087a))))) (q (q (q (q (w 0x2bcc215443d9072 0x42c53680a5027e 0x27043d248398d2a 0x230410581f7081a) (w 0xb5417d8847116a 0x22f427688bb10d6 0x23242e5822f1072 0x21aa423c43d106a)) (q (w 0x10f6423843d1a06 0x21ec4118763124d 0x1a4011443d887a 0x4ec02583fd17ce) (w 0xf42138091036e 0x6ac4fc8a1f1a12 0x52c34a810b1236 0x22041b582dd0d42))) (q (q (w 0xb741178879014a 0x340426a84c68047 0x8c406404b895a 0xb741a988768357) (w 0x20340d58881099e 0x6ac01189448357 0x21dc5cb88708047 0x17a42f8887d169e)) (q (w 0x8c27686991102 0x23fa011c6e30356 0x6ae16e8329174a 0x24b447884b118d9) (w 0x6ac01143539a52 0x8bc4fc88768047 0x2c4c43c41ab9102 0x20340d584d590d2)))) (q (q (q (w 0x6ae3ca87390046 0xca40528d0b1a61 0x8c11781ab05aa 0x6ae31285c08047) (w 0x21fc4388c0110f9 0x220443b86e319da 0x2d02423c023087a 0x243c42d8b130f4e)) (q (w 0x245a3d3c6e3114a 0xca40528d3d06a6 0x8c676884705aa 0x20bc011c6e3045e) (w 0xb545d28d0a86a7 0xca405288490652 0x8bc011835305aa 0x134a1a9cadd0047))) (q (q (w 0x42c49b88210ab2 0x8544138d1d01e2 0x211e4a283290f2a 0x42c5368c2307f9) (w 0x2c4c45248c98d26 0x274446487a691ff 0xca442387b9122a 0x36c06f80e3122e)) (q (w 0x10f41178353019e 0x36c40448478046 0x8e011884706a6 0x21aa1a9c26503c9) (w 0x37c1fe48478046 0x246e29a89469193 0x230249bcd01098e 0x1a4c49b84b11a5a)))))) (q (q (q (q (q (w 0xb5419480e305f6 0x230c42388c51176 0x8e21e822f0046 0x40c4bd443d90f6) (w 0x5140fb820b002a 0x1d141c783471246 0x34ac5d2874b1152 0xd6417d86e11086)) (q (w 0xca416a80e305f2 0x22fc21e8911124e 0x42c53640238046 0x211e253844a887b) (w 0x2cc21b4c3691095 0x98c0a082030206 0x28a402a81b713ca 0x1a84622814b0122))) (q (q (w 0x180c19782dd18be 0x6de30180228297 0x30d20a5c36b0295 0x7c459848c3999e) (w 0x1a1c2588bb5188a 0x6342638a5313de 0x52c46180dd0a96 0x6dc197842b087a)) (q (w 0x52e43e822f0046 0x6de08180cd027d 0x2245e188750789 0x21d601c803b010e) (w 0x26e406c8c0900a5 0x16c0db860513ba 0x8bc0a5887d065e 0x14e011832f10ea)))) (q (q (q (w 0x40c0a080ad135d 0x112420889b91292 0xcbc30289dd0896 0x14c40640d980b6) (w 0x52e06e8a9a80a7 0x8bc029867910ee 0x6de01b813e80a7 0x112e20686050891)) (q (w 0x112a029c0531019 0x42c675444b80b6 0x230e1158693065e 0xaac04880551995) (w 0x1a1c2ff8c4d0636 0x3742a5814b13de 0x8ac349832f10ee 0xcbc34988751186))) (q (q (w 0x2034117802300a6 0x3841fe405390d6 0x14c44045ff932a 0x180c489405390f6) (w 0x41c4d78c0c9187 0xb3e1978a29059e 0x24de0678103027d 0xb3c13189e519b9)) (q (w 0xcbc49b82d51186 0x30fc1a681e49187 0xd36112863d0b4e 0xcbc43a88c300a5) (w 0x2a5a461c22f0046 0x80430182fb01be 0xb541978913128f 0x8c02988c30cee))))) (q (q (q (q (w 0x10f44dd88c89187 0x10f6197810b1072 0xb3c20d81ff04c5 0x36416a832f0c0e) (w 0x24dc43a843d085a 0x8bc011832f00a6 0xec1fd40d99186 0xcbc4ae89dd0822)) (q (w 0xcbc49b84490836 0x1a542168c750c0e 0x14c16a88c301b2 0x3661178023065e) (w 0x7bc62483fb0991 0x4fc17d8c750072 0x313466c42cf81c6 0x364349822b10ea))) (q (q (w 0xcbc1178937059e 0x36602982d50046 0x2e742008253152d 0xbec17b8123069a) (w 0xdc16a832f0402 0x1e6a129c05b009e 0x94c489434d8e2a 0x94e01180d900a6)) (q (w 0x33c08189af0279 0xb54197822f04a6 0x8c06c805500a6 0xb54197894684a7) (w 0x94c489867700b6 0x94e01180d900a6 0x7bc1008457188d 0x13c01b80e305f6)))) (q (q (q (w 0x364129841b80b6 0xb54011832f045e 0x8245b1402380a6 0x8c44140538822) (w 0x1322011c023124a 0x33ea06ccc47005a 0x7dc3dc4209896a 0x94e3ca8698845f)) (q (w 0x1e5421ec9551491 0xe5438ac41708af 0x20fc37180231122 0x20e669682fc8f37) (w 0x22423cdc79b1175 0xe3c4424875872a 0x7dc3c048c3872a 0x13a43cd48c98416))) (q (q (w 0x24961ca84568f37 0x27d23cdc79b1229 0x2041e349378e72 0x120403ac2a300ea) (w 0x19fc062448186aa 0x22924a3c14d1756 0x216c3dc835b0412 0x1d24aec12d0266)) (q (w 0x33340b683550a9a 0x247c4a386a1029a 0x21743d0835b114e 0xbf410581f712ba) (w 0x4cc011835914f6 0x216a03ac12d026a 0x1e7c3a883d1056a 0x33b447348a78dc6))))))) (q (q (q (q (q (q (w 0x243c3718509114e 0x1d603a813314f6 0x1d603a837d122d 0x5b4017851f19cd) (w 0x24b2036c06d02ee 0x1d448948a786fa 0x1b203ac0230672 0x1d4452e885b1a46)) (q (w 0x1ee42f88a510f3e 0x1a0437188e7114a 0x1b616c82db05ae 0x14242fb8a550f41) (w 0x4dc09a813300da 0xb6416d82e70d0a 0xce403a891305d2 0x8c43a879b0046))) (q (q (w 0x5c433f848080db 0x5344a380c502da 0xbf410581f70f72 0x29ea03ac7a706c6) (w 0x1ee203ac07506f2 0xb6c16c87a700a6 0x133c489807505ae 0x4b409b81350266)) (q (w 0x133c28980230672 0x272036c83f00da 0x1b445d40758132 0x27630d8b2080db) (w 0x348a096c2d70b69 0x2e42099ca7b0d02 0x4de2f185dd03aa 0x2442173c1511a21)))) (q (q (q (w 0x1c5448a406d80da 0x1206172820885d3 0x8ec1ea857b0d91 0x5ec38e84350866) (w 0x81442d417b893a 0xb6445287b914ba 0x9a417c82ff05ae 0x1d4448b823b86fa)) (q (w 0x239c2f88a510f3e 0x1ce447f449d81b6 0x8ec17c874b05ae 0x1424487891706fa) (w 0x82211dc0db093a 0x1d4452e4209820a 0x1b411d8876893b 0x1b601188750dbe))) (q (q (w 0x82211dc2d71749 0x1b445d420985ca 0x1062036c911107e 0x241ff457b804e) (w 0x132c008801308d2 0x120c30d857b0eda 0x1bc35f8177199a 0x143c09a833906fa)) (q (w 0x132a19cc54b01ba 0x19fc34f8483995a 0x21f438acccd163a 0x1e6e28188788e3b) (w 0x21c443485f11429 0x152c38e836b0f36 0x1e6e036850f01ba 0x21bc016862d0421))))) (q (q (q (q (w 0xbfc38a868105b2 0x1e9e2a5837d150e 0xce43d3879b105d 0x1e6e03680dd0046) (w 0x33fa43ac503123d 0x226443a8395192a 0x8c3cd88490dbe 0x1e9c435479b80da)) (q (w 0x1b43cd80dd0672 0x1e6e3cd88c50046 0x37419c87a710f5 0x249c3cd802300da) (w 0x343c59a406d8f36 0xcc185479b86b2 0x1b440f40318062 0x6760ce81a48617))) (q (q (w 0x6962fb85a313a9 0x20641ca8c9519d9 0x8c40788091042 0x1b7c287850300da) (w 0xc2e03688130616 0x208a43ac535197d 0x822036c06d0616 0x19ec62d4209819a)) (q (w 0x168c09b820e8617 0x23fe21386910bee 0x14a4a3c0231121 0xa54182405380a2) (w 0xffc01d8d1892bb 0xbf40fb820b07fa 0x36c10482d7025a 0x8262d1869106fa)))) (q (q (q (w 0x26563438ab5060d 0x33b442d849d0f3d 0x8244738133114a 0x4ce1be80db11fe) (w 0x1d641ea82b91629 0x1b24210855d0af2 0x1c643a587ad0baa 0xc1439f89550e7a)) (q (w 0x17b449282e919da 0x1f441ca89150442 0x4cc489420991ea 0x133c0118209072a) (w 0x21dc4a389170dbe 0x82633d89948267 0xf52099c133107d 0x87411e875f033a))) (q (q (w 0x172c26883050846 0x262420b8ced0d32 0x1eb43a887430ec2 0x15641ca87b30f62) (w 0x23d448789f509da 0x251c1ca86df0fa2 0x4ce40f883f0266 0x326a174c1f313c1)) (q (w 0x4cc45d44178442 0x8842f685d28267 0x157630d8b00893b 0xdfe1be837f1095) (w 0x1aec29c861b106d 0x193a2bcc6bd1942 0xb944ac464f85ae 0x326c4ba86c8928f)))))) (q (q (q (q (q (w 0x25d60c7815892b3 0x5ea208c4110b91 0x2d7c4ca417b843a 0x1a4402589550e72) (w 0x251441380e30f2a 0x32b2025c9f9101a 0x24944a249958a6a 0x8c67883950096)) (q (w 0x4cc03689f90dc6 0x4cc03689f91012 0xc1c0bd83048097 0x1ce43a8871b0b62) (w 0x1e543cf879d12aa 0x13dc2f88ced08ae 0x14ac201840d11e2 0x24b407184c70992))) (q (q (w 0x22641ca86e31102 0x12b4267806d0046 0x12c424804b0266 0x1a8447b8ccc8097) (w 0x2d345cb417b86ca 0x221444585e91682 0x26240bd8ced0d32 0x1b8c3d987ad0ea2)) (q (w 0x221222bc89701c6 0x225c22b8b1302f6 0x20c44498867112a 0x5ee02581330046) (w 0x115e1be854b0e29 0x17a42068b4f13b5 0x33b434c887f10e2 0x1eb43a189891492)))) (q (q (q (w 0x21e427689f50f66 0x2082418c3950dc6 0x38c22b8945192a 0x20c61ca86e31062) (w 0x874587823d17b1 0x156c2688ced0d32 0x1d844c483051492 0x1ec43d687510e86)) (q (w 0x156427689f50f66 0x20c448e87db0ab7 0xe5402586e30266 0x18ac04e417b82f6) (w 0x152c33f84af0d7e 0x20bc404837d0296 0x276099806d02f6 0xe543f0855b123d))) (q (q (w 0x27442486e31132 0x16d2025c0230096 0xfea04ec5ab05c6 0x25d41aa417b85b2) (w 0x2d4435f455b86a2 0x2cf443548318a96 0x19fc2578831110b 0x4cc03688c50296)) (q (w 0x2eec36441338096 0x12c0998812912b 0x4ce27584a08097 0x2442275c1e7156d) (w 0x186c65948f78096 0x12bc35f81bd124b 0x52c2a5837d0cfe 0x23dc43d806d1046))))) (q (q (q (q (w 0x12e02589270096 0x203c1be82691711 0x7bc0ff87bc80db 0x203c036837d04d2) (w 0x1ef6433806d866a 0x41409f805b11ad 0x23de19a80cf096a 0x44a173c36b05cd)) (q (w 0x122c36541138c06 0x296c17f46cb891a 0xcd41be80db04d2 0x1e924bac8791042) (w 0x2cf44d3899b0c6a 0x1ee463182d28c6b 0x270619a89a71336 0x2746025887716c2))) (q (q (w 0x7324e7c5a3139d 0x27560a18c090156 0x2f6a4e8c9d1122d 0x17f44e749dd973e) (w 0x186c1738b00939f 0x18b435f81bd1a36 0x143c19a813500de 0x1be2a580dd06b2)) (q (w 0x1a0443781bd0831 0xb9e17f82f903fe 0x12c287806f10fa 0xd6406e854b0e2a) (w 0xb5c692406f93a2 0x1bc40683351a72 0x1be02589d10a06 0x1e8a316c54b0e39)))) (q (q (q (w 0x28ac33d814518a2 0x2ef42698347031a 0x1d243b0887d169e 0x1ec443f85e9042e) (w 0x205c50a89590f66 0x18b41b5886909aa 0x15641ca84290dc6 0x13a43de8975031b)) (q (w 0x12c281850f0046 0xb9a26ac9d101ba 0x37419a845706fa 0x143c26a82e78a96) (w 0x349222bc04b13a2 0x203407183350476 0x2744281806f08ae 0x6f42ae406f8096))) (q (q (w 0x152c33f84af0d7e 0x115e1ac880d0296 0x1a1c16b814b15d5 0xcd417f82f903f2) (w 0x52e1ac845701c6 0x13b443e840d0319 0x3744fc8bf510f2 0x12c4e8806f0296)) (q (w 0x636406802310ce 0x13c20d810502f5 0x38c0a1813d006e 0x62c2b8417b866a) (w 0x135600588f688af 0xb3e19a841b059d 0x96c21585d904c5 0x49c0ff8bd313aa)))))))))) (q (q (q (q (w 0xc2c2708be307f6 0x1354167867b05b2 0x131c29a817b08ae 0x38c25689f90992) (w 0xb9c6924127866a 0xcd411d806f024e 0x6344e880e30096 0x1d2c4aa8306824f)) (q (w 0x50c078819907a6 0x1b8c093805b12da 0x8c0a5806d072a 0x38c025833500de) (w 0x2204036c18d13a2 0x19ec5f183fa80df 0xbe438489a703fe 0x49e25684c905fe))) (q (q (w 0x10ac0fd85d90099 0xff40848bd3039a 0xb6418584e10706 0x1354167867b05ae) (w 0x49c0b385530a32 0x1324263817b08f2 0xcd40718503095a 0x269c0ff87d2809b)) (q (w 0x49e1ac82ff0e12 0x24b4156820104b9 0x1d442f482170e9e 0x22b43d98a1512b2) (w 0x1564414864f1a42 0xe5419a86e3123e 0x38c19a81271132 0x8c036806f009a)))) (w 0x26c9d10096 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(12,10920940892388331929605),(13,128450877253388956818538501),(16,8560320698771720708229),(17,1144037463540818073),(24,170428463505415),(32,89464347790447414392070149),(37,9371954901325375021183),(38,76775054551649224091246657),(41,8449514104402369257605),(46,756688309946753156),(47,900803498022609028),(48,900812294115631236),(49,900812294652559497),(52,102815948365981),(53,9335083933375451660451),(58,106390194929471083826782225),(62,14942214005766452543494),(66,1139536614974202025),(70,819750801170038951),(71,31434100636496944452255752),(72,95668115996806),(78,9335160513813053661347),(82,65289927187904619238072468),(83,574464631308560197744541761668),(87,9445804952208547651729),(88,62870636635070970534658181),(90,12617969311017995509779),(92,609131789255712101706524459157),(95,117658147291287),(106,959365687549337749),(108,68916741670855888258506900),(122,1764762774112797123438590556241924),(128,959369535638675603),(137,76473265985273359773278372),(138,963857191877664914),(141,84628054283725385901482004),(150,9335160511064274591925),(153,12618036870511575359561),(155,609136625549358428175966994597),(170,986391685037916307),(181,7121271974300132548761),(188,96725650700945114033250335),(192,16913195219),(193,127008962420909),(206,123616244075262640916799494),(210,9335092958718527447213),(211,193137990638882247014325813254),(212,237708063293524588112805756934),(213,1139538264443338948),(214,869290396399935622),(219,7969822186296669536391),(222,1139548158437064861),(232,10920940892388331905032),(240,17248616520),(244,89464347821974261319671843),(246,869298094323605667),(260,93699942347398217105653815),(263,1139536614974365860),(265,1153060607123480733),(266,3383639),(273,10847144907794660253730),(279,8449563648396853657732),(280,819750800968704162),(281,1035923583082487970),(282,1035927981531652258),(285,1139513522411446420),(297,226507986108504),(308,846777897163399315),(310,1148557009979539644),(316,584378427639960483573290868876),(320,1067479020399337635),(321,8449626716386507464867),(324,1031445275377049801),(335,77380624464303882124443856),(344,435582699254038252131107073691030923706374),(350,1040434329870999715),(354,75868581511854835132178579),(356,74356870862036485904154771),(357,609124836751509062139663032454),(361,6936804533563036999813),(372,71333560175307484032245923),(389,999917878962077875),(395,7969961814379738636420),(396,855785096552431766),(400,1130524467044843668),(406,69822587350213885338714246),(412,5131986960083306749767266713444505),(421,11585127267881558818842),(422,3088713),(425,8338730053320861573163),(436,1139514622124392492),(438,450664884761036087379555975316),(441,12953559084),(447,139100905775148),(453,96718788228420168709431337),(454,9224480046622621212819),(459,14093889002892301967407),(461,1396148323769245737),(465,14093889002891899265055),(466,869299743993495686),(467,60755311598652198971572358),(471,9408879927316784357544),(477,1148522920890466438),(478,8449437547608159887508),(500,636367678935053050150688981144),(501,58337681405931764137042073),(509,887298196832829572),(510,109412279795844),(511,950348591616016516),(512,1022406185653944452),(514,178125984563269),(515,178125984538628),(520,8707908163812029923461),(523,11437553339481406758953),(524,1026932878649892996),(528,179226167279687),(529,179227241021511),(530,179227241136199),(532,14362935495),(533,15436677319),(534,15436792007),(542,1860043275114045481),(549,69218973125754597615673497),(554,2150158270771006118235229424582662),(556,923326993851793540),(559,8449568168490229342342),(560,1139540462862303419),(561,986377388634980484),(562,1058434982672908420),(564,128657491853447),(567,106390194929471083827011616),(569,990912329042010260),(571,1153052362061488304),(576,7932942211147155800211),(577,70730610047153344779796628),(578,8707854107422362206348),(583,846777347407585433),(584,7932955736791659724953),(585,89464348038147043567673352),(586,7859182273494592667801),(588,2576128492272047016320048250077190),(590,1612349146650828841),(591,1513254010118275088),(592,12618036868861905264713),(597,1008921229187940496),(621,9076770979996407218326),(623,999917878962077846),(626,138554371776730),(629,10921215660898096848934),(636,84628386370172851560062996),(642,9335083949321189236937),(653,9076793500193768792262),(685,619035913036677177452637946002),(695,1008928926708973726),(696,1144037465621479582),(697,1144037465621446814),(698,1144036915530088606),(700,9445872513898197254301),(701,1026932878649893005),(727,1053968771944571042),(728,3514721),(730,9335160511064274591922),(752,1071984270166769830),(754,66801232054392092378579076),(767,4320650957624447180485462869581960),(782,1396146123604959251),(791,1139541012483776675),(794,76471642469111448349122624),(795,1026932878649893029),(798,9076653869361651851427),(799,1648378493627318318),(800,1648386740300103726),(806,9408947492308324499622),(808,1144045712696983726),(812,732932745024293793421989322790),(813,1139541013557887156),(814,126457260343401),(815,66498779121444518171295876),(817,812120101642945084477399400456),(854,5152356035463125016166069095678084),(856,9482770507297128644734),(869,1720445434923180094),(875,1153061708313116862),(876,62870636635070971071570060),(893,14351864145614343290884),(894,14499438098204019703812),(895,222849155601905810708910620676),(896,14647012050793696116740),(897,124521868339641412000743429),(898,15089787958356128956422),(899,14610172612439680614406),(900,959370087072440467),(901,2892097),(902,14351918195407746891782),(903,3481897),(904,3547417),(905,9335065928325273952404),(906,9335083946572275744916),(907,14462598659850004201478),(908,3481959),(909,3514697),(912,3219733),(913,139105067114622),(914,3219739),(915,71032730632416633300484259),(916,5071142200200959281524266887250066),(917,10883930309550351187974),(919,3449129),(920,1004422576154566802),(921,3547433),(922,66498742336053757865033856),(924,3383679),(926,3449143),(929,3547447),(930,3383611),(931,3416379),(932,3547451),(935,96718788228420168709496880),(936,3547457),(937,3187015),(938,3219781),(939,3252549),(940,3252551),(942,89070240825423),(944,3514711),(945,1139511323186667673),(947,14093889002891697938487),(950,1139531116543770772),(951,9445872513898264363165),(953,900808995714924616),(956,774708206148550700),(959,8560320693827207323812),(960,756693807639068712),(961,3383655),(962,1144003375592931454),(968,125355198398596),(969,89070912028804),(971,1112490275178315924),(972,125909249663177),(973,792358096674418482998611001385),(976,963859390498111574),(977,98966919331972),(978,864780198695960640),(979,76472417232362544083214484),(980,89464348038150891455676424),(981,609136322690525066581593317528),(986,729666712316706840),(988,116559105376388),(992,20805238791),(994,1523770),(996,950371684984594581),(998,1139532766214004890),(999,846777347407552660),(1001,138549337931908),(1004,74355727132375418844422291),(1018,69823915659915026832359586),(1019,117661167190105),(1021,824258248618221716),(1023,123159664853081),(1038,128657491853468),(1048,626473225785868121846104432704),(1051,128657491919052),(1052,567034573368836689217998438464),(1054,9335178530961013301421),(1056,4990042272649342409390900605296790),(1059,8560262138234951311496),(1066,8080516166485946712196),(1068,11474446824332237398038),(1079,990909029164671124),(1082,9335106466769972928608),(1090,139101107363904),(1092,1130522268021588116),(1095,1139548159443697708),(1098,63475018331581814569512828184115527703),(1102,99517815881786),(1103,1004422574141300882),(1105,139103926198485),(1107,125357010624669),(1113,1031430429688012966),(1116,16913350877),(1121,837769594772398143),(1124,8449424029661579591720),(1125,1067470223769706644),(1126,8117526774615312072845),(1128,986391134744920196),(1130,9224480051571094864050),(1131,67103352950441143751065734),(1132,68912682833143240375648272),(1133,109961364119641),(1135,8264871011734195830873),(1136,7895936130260004798553),(1138,8449599696438547783828),(1143,2548009),(1149,15906676780),(1150,141304223498319),(1151,76473081517829874771214504),(1153,8560230603689764896913),(1154,4990044760014843469300282594361490),(1156,5192923331760982463072209833967816),(1158,990910679573217413),(1165,9335106465120168443968),(1170,9335119977568653639776),(1178,8449599696438547857609),(1179,15237587135461891694654),(1180,8560329707623531749549),(1181,316951037510550711913650258000),(1182,13208364209916567019561),(1183,52594619603403980974112900),(1184,8523224525002375504008),(1185,1013405584475791494),(1186,3080348),(1187,9224480046622621261971),(1188,887309743919513732),(1189,2629929),(1190,3088705),(1191,1139548710139232460),(1192,1026915284316102803),(1193,619026846056096037842839535750),(1194,3383607),(1195,2629943),(1196,38690312124035309609869350),(1197,100065961246871),(1198,1396176911541395503),(1199,1044961022799421613),(1200,128106526998568),(1201,7859159751647963676829),(1202,833265447134036008),(1203,990910679572750483),(1204,9076798002144061595846),(1205,3854123346672659976590779779186838),(1207,871548477969045276132096270368),(1208,1157564200911634496),(1209,3449175),(1211,9335178530960543547549),(1212,9076798002144061595798),(1213,7859114700806403817619),(1214,8449599696438547857613),(1215,1396163717401862169),(1216,1153060608667066556),(1217,567045152502920110435027959940),(1218,9445602264932320223377),(1219,97021019962570644346355767),(1220,3449209),(1221,14295441557),(1222,116559910781072),(1223,210565067505752),(1224,1026920232185536556),(1225,76473265944723370471096468),(1226,9335106469518751998149),(1227,9445872513899338105005),(1228,869298094323474579),(1229,846777897163366547),(1230,64382716314346937428131976),(1231,9408839395470833500310),(1232,140754468954238),(1233,1153060609606516909),(1234,1031427681110368419),(1235,846777897163497635),(1236,869292046204256390),(1237,8560158545546373832840),(1238,869295345141883030),(1239,74355727132375418508853392),(1240,105015240040582),(1241,7010591510957722460310),(1242,9224227823600461521050),(1243,106114751643782),(1244,574469467638996418572978274436),(1245,9076626847213192241302),(1246,8560320698775009566884),(1247,16845856894),(1248,954866487243645081),(1249,38689463546787970540765216),(1250,8523368657784919367830),(1251,9408979015304679530630),(1252,1153061709319864540),(1253,5131974573126832366460157688127641),(1254,1153060609606656197),(1255,1139537714687156393),(1257,9335097462319832473769),(1259,6936791021115491508372),(1260,1139510223138218132),(1261,1062977070912282820),(1262,564567156804174040833103331528),(1263,1153060606989271211),(1265,609123930057148854766536884358),(1266,8560118009301034098824),(1267,1148524020670529670),(1268,9445872513898264404125),(1269,64382199801014222205427859),(1270,1582191373794443236556237485244420),(1272,6899911046515867852950),(1273,9408947465916891193494),(1274,14093889002891899494462),(1275,9335025397028340801693),(1277,56826413405896539013374007),(1278,626461740068109465145184551058),(1279,9371810715761507786807),(1280,139104127287360),(1281,7121298999747529744544),(1282,1135009365041324077),(1283,47152018080079915230937104),(1284,74357461333478982599090322),(1285,1062977070777532579),(1286,8707908163813708046537),(1287,1396185707433091094),(1288,141304224448608),(1289,99135754527523827993837585),(1291,70126220906306276448059542),(1292,8523364151435908800665),(1293,1076457628526428294),(1294,633902378359527612239668691078),(1296,8560248627436069265541),(1297,8449581680390569140357),(1298,8707921674611717644457),(1299,129208187396292),(1300,97318121750662),(1302,990912329042010308),(1303,77380661420849021799112923),(1304,1148522920622030982),(1305,1108014716520554694),(1306,9445872507302671352016),(1307,1153060609606852828),(1308,8560320698775009304709),(1309,995382389537726610),(1310,1040457422299799716),(1311,9445872513898734166197),(1312,1148557009039663285),(1313,9408852908468805566609),(1314,869299743725060230),(1315,819754649997312054),(1316,1396172513494884393),(1317,1040457422434017446),(1318,1693423835615404057),(1319,74356870835014338048475289),(1321,1130524467246309524),(1322,8560320698774203957381),(1323,141304223744096),(1324,96718788372538105765789721),(1326,96718788228421268221042729),(1327,1148542164492017842),(1328,1153060608398893244),(1329,8560118009301034123397),(1330,455615133428830169469295992983),(1331,8707903660214080315556),(1332,84628054328766330044620820),(1333,9076626847213795401767),(1335,7969961829224420925593),(1336,1144053406258077822),(1337,968375087236694163),(1338,1144013821423296638),(1339,129757876101284),(1340,1031448573240443021),(1341,8449455562006669402260),(1342,8449478083853298319529),(1343,74357461157846844609806505),(1344,1053944579265757355),(1345,9261256434031359631513),(1346,532372554352735999789439778950),(1347,7859159753297432559773),(1348,7859159753297432559769),(1349,76472417272896590869577881),(1350,65289853454972069885542548),(1351,65289853454974268908798100),(1352,3854113441943309170948760694587529),(1353,812120101421584147896101838865),(1354,8301994210404001357972),(1355,70126147164364328548991108),(1356,990910129817329812),(1358,5071181814282179479670321510105242),(1359,842272647731773588),(1360,316938946591989954306904424473),(1361,7121289988698977632404),(1362,67707963425188350933532820),(1363,109961968525449),(1364,70730204146705234585125013),(1365,959372835784401053),(1366,9445872504003733495989),(1367,8707908163813707686021),(1368,9224389968582155886770),(1369,837765198806908986),(1372,9408947490659057287334),(1373,65289927187904618030112904),(1374,819750800968704165),(1375,109962438172777),(1376,1396220894757969961),(1377,1144053408405110880),(1378,1720506457886023742),(1379,74355948497810652570968233),(1380,55617339931263982684496008),(1381,9076798002144061104275),(1382,8560262142083443769353),(1383,130857454854279),(1384,8154447273364238590130),(1385,1071986469458567338),(1386,8191327264457341984921),(1387,855784546460819582),(1388,9445881518899032973502),(1389,139103053709408),(1391,8744815141316982169778),(1392,9224227824150619988131),(1393,8449410519962276364451),(1394,1040457421293019305),(1395,8781695141208057897161),(1396,837755296960454701),(1398,89464347821972611783745544),(1399,1932092624492609558),(1400,1400667868462891030),(1402,1153060608197492862),(1403,1139548708125474840),(1404,1053962173263740972),(1405,1135006623913361540),(1406,846777897163530403),(1407,9445872493555621273726),(1408,128657491853492),(1409,1153060607593250996),(1410,139104127631578),(1411,139104127500332),(1412,84628386437713650757304337),(1413,783714856385847430),(1414,1153060607593250989),(1415,30830265051100522454581254),(1416,12953501750),(1417,14093884482798926438459),(1419,1031427131153162388),(1420,9076653868811559428119),(1421,9445872513898734067869),(1422,1139539913710731452),(1423,1062976521022054601),(1425,14093889002891697987643),(1426,9076843046387409870887),(1427,96718788228421267012919313),(1428,9335178527112722612397),(1429,141304223744064),(1430,10921269685947455553572),(1431,12987084341976047935520),(1432,75566940325728392431321220),(1433,141304223744079),(1434,139100905971756),(1435,99516675235989),(1436,58035376132517817715196052),(1437,869298094457921684),(1439,89464347903035205851840537),(1440,96718788507646094385455145),(1441,1008905833407053868),(1442,84628054292737532555853841),(1443,869298094457921700),(1444,139105066909876),(1445,16980484252),(1446,16980484140),(1447,16980484276),(1448,1139541012483932224),(1449,89464347776934416151093256),(1450,16980599021),(1451,1139548708125802560),(1452,1153060607593390268),(1453,1139514621721509912),(1454,138554170360012),(1456,139102449541301),(1458,71335072983983906331328644),(1459,1062975419295498403),(1460,980472087565787576298069237766),(1461,12987084341976316444751),(1462,139103724937412),(1463,116561655046169),(1464,55616823408919120069165201),(1465,14905257468874591666192),(1466,14093889002892771680311),(1467,1071984270166646947),(1468,1071983718397567139),(1469,792320314347832161332831264793),(1470,71946574860353840919886549875855400968),(1471,8707894644217054699668),(1472,1153061708850094302),(1473,129208120172745),(1474,815246651317002387),(1475,8523368657784315240595),(1477,8449455563656137965612),(1478,3800421132487614578713),(1479,1044961019779457187),(1481,14093889002892771991639),(1482,89464348038150891925479432),(1483,71335183677954748685951124),(1484,70126147119328882098208916),(1485,58336906516562834594365585),(1486,9076622342513851834518),(1488,2941239),(1489,33249297426078882578489385),(1491,96718751479049958346686489),(1492,128654404575399),(1493,9224227824150619857043),(1494,96718788372538105631531039),(1495,567041827846105093127747567750),(1496,990910679572963476),(1497,7859258841836089974932),(1498,1139536614974103716),(1499,5132068668962636007108238560764052),(1500,8449478083853298245780),(1502,9076838541686392299686),(1503,31133086873886977576738838),(1504,1616840650576674838),(1505,104465954168967),(1506,1144036915530088609),(1507,1153060608667377852),(1508,14130669882906088497225),(1509,1616843949178806342),(1510,96718788372538105765691417),(1511,1153060607526346940),(1512,584377824689863854081204355237),(1513,7969952822025367265413),(1514,9335038908376978964628),(1515,9224480051571229081778),(1517,990910679707459780),(1518,9334881263146218397865),(1519,1148549307223376006),(1520,1932095923094741014),(1522,846776247694557221),(1525,9445881513402145972425),(1526,8560118005452541960325),(1527,96718788372538105631416337),(1528,1112507869512106132),(1529,1031449121452834983),(1531,188569935462422),(1532,8377244298097395597140238956683302),(1533,1153061709118496927),(1534,465517444485211665817465389188),(1535,1108014716520554662),(1536,1139537714687418569),(1537,999917328065290387),(1538,1148555360443310255),(1539,140204712976574),(1541,1008928926708973719),(1542,65288746528717261757423752),(1543,968391031162069145),(1544,64382716314359581811826824),(1545,1139533865859850336),(1546,1148557009979482332),(1547,9224371956933029175443),(1548,9335178527112722489501),(1549,16845996219),(1550,1112484776747786402),(1552,7969822190145161576581),(1553,1040432681274597526),(1554,8117526769666905841817),(1555,9334894775594569318564),(1556,70125113957525223174865041),(1557,70125113957525223174865049),(1558,8117540287063193264261),(1559,7084364974254185283648),(1560,9445872506202085826686),(1561,1067448780742549666),(1563,1144042962843959422),(1564,544758907139085341769740632196),(1565,9224480046622017282231),(1566,1139515171880214682),(1568,9371761233896812986494),(1569,70126146975193350909526149),(1570,1107986675685277831),(1573,455614528965879823710009999493),(1575,812120101421584147895967424520),(1577,1062977070777917636),(1578,1860038329056813126),(1579,564567156693471053444235296900),(1580,9076870068535265927331),(1582,9445872506201146138781),(1584,9445872513899741094076),(1585,954862638147608722),(1586,5132033995760096718173271728816274),(1587,1112518865903722660),(1588,1860035030454681622),(1589,3800421132487614603289),(1590,8449581680390569533588),(1591,941344691298836612),(1592,900812295256481924),(1593,6789217068525546537093),(1594,6789217068525546578053),(1595,74659729681894429093560452),(1596,9408947487359112798391),(1597,1144039661892018239),(1598,1153060609606901948),(1599,9445881518899435651262),(1600,8080529691580627828893),(1601,1058473471150669988),(1602,1058471821681655972),(1603,13540261456164526620678),(1604,1148547112495489214),(1605,1153060608600146108),(1606,1058449279075770522),(1607,8449455562006669320340),(1608,8449568151997353664669),(1609,8449599694786998206597),(1611,9335083946572678275229),(1612,846779546632364180),(1613,1396185707433091110),(1614,544755279439118144216222564484),(1615,4722830401464919580713),(1616,1153060609606656188),(1617,9224480048271284650147),(1618,9408979025750845300893),(1619,9445881522747860492493),(1620,8634058123378244501636),(1621,1053962173263945860),(1622,1053968221517553861),(1623,579421832369809290518511001762),(1624,125357748199465),(1625,1053965472738410592),(1626,9224480046622352752787),(1627,70730720768154582065520804),(1628,6789217068525211033733),(1629,15705284821),(1630,619044377104023640624369950889),(1632,1148557009979408572),(1633,9408947492308190380210),(1634,609136625549169268745078964393),(1635,4381473423100591276289134458617989),(1636,4990047236498757693006849277739141),(1638,1139548160047939772),(1640,619044377030187124733630783666),(1641,9076843046385531412643),(1642,9408970009756571443397),(1643,1153052362330144913),(1645,128658163056844),(1647,1053962173263577112),(1648,1139528917520195737),(1649,869290396399902854),(1650,8707894651364685750405),(1652,609136321915757308587025834118),(1654,1693423835145642025),(1655,8671001163216125796516),(1658,140204578537635),(1659,76473192162267170082062360),(1660,12618536786563089236035),(1662,619044376439724661944037318790),(1664,9335160516013486391474),(1666,8264956589474239889504),(1667,119311441297561),(1670,7895936133009253769302),(1671,96718788228421268288151593),(1673,1153060608666992827),(1674,4056954869442127651517530127909012),(1675,9335092958719869878472),(1677,837768498280669245),(1679,89070979195029),(1683,8449581680390435315910),(1684,9297987774998799089810),(1690,33234574290473839209801235964479324308),(1691,99516272550037),(1693,96718788228420167769858080),(1696,945862359314350732881200603201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21aa036c4af17a9 0xcd431a406f809a 0x2314025806f009a 0x33c17d404d809a) (w 0x341417f406f85b6 0xcd406d837d1336 0x134025887b1046 0x52e34282fa824f)) (q (w 0x1360268127124d 0x2462093c0e11305 0x186c61b4167809a 0x1b452986bf037a) (w 0x38c2a587a70672 0x117c264417b86fa 0x7ee2068a8f031b 0x636206818d1479))) (q (q (w 0x8c0b3817b1055 0x1e12011c04d1106 0x269c4cd8c4105a6 0x220c0118a71066a) (w 0x82c17f4023809a 0x1aa4241416781be 0x24ca0bdc67f0d56 0x1b22011c04d0046)) (q (w 0x186c66f404d8aae 0xb9e68b8a36859f 0xce6350836b0af1 0x44a20dc6310d7d) (w 0x19b2089c6250402 0x2f7222bc6250c06 0xbe222fc2d5064e 0x208a241c2d5064e)))) (q (q (q (w 0x153420d44d586fa 0x1242f882488837 0x34c07287d28aaf 0x12d408784e08abb) (w 0x29ec342895e89c3 0xd8410382f68af3 0x18b616b8c268bb3 0x1b1a31ac1f71415)) (q (w 0x255439c8c9b164a 0x58e0b18c8c8c9f 0x29fa26ac4d5124d 0x80446446e38d26) (w 0x20240ff87928e3b 0x119c35487288f4f 0xd5e05d83568e53 0x1c723dec1ef0fa5))) (q (q (w 0x205e1b2862d1336 0x4b42ad852706a9 0x76c20045278d42 0x23de02a81429193) (w 0x242053cbed014d 0x257e3038a291852 0x43608681490189 0x28a44af822904b9)) (q (w 0x124123495f8c0e 0x25d6059870092db 0x20a2111c1d30445 0x66c5b4455d8aba) (w 0x5fe0bf81a893a3 0x293a0d4c60f0b5d 0x2c6408f460f8d2a 0x41c4b5893e93ab))))) (q (q (q (q (w 0x75c23181590116 0x266c5e1862d01be 0x30f419487cf06a2 0x1d8c16e86a106ca) (w 0xda61b28368927f 0x2324b5c2d5148d 0x11f42bd408d8542 0x139631284e48543)) (q (w 0x7b20b5c33302d5 0x1a4c66941ed86e2 0x1936345864c8af7 0x26824f0c68f13e5) (w 0x14f443a46b18d62 0x138634a84e090eb 0x2e6a141c5a70505 0x14e464b49ef8386))) (q (q (w 0x24e62fa893893e7 0x2faa4fcc68f18f1 0x1a6c6604a0b8dda 0x287e19a8c74942b) (w 0x33b2174c36105d1 0x143c5e94a2b8dca 0x293e01a8b0e948f 0x432528c3291335)) (q (w 0x19ec662410d85c2 0x1eae16f87aa8cf7 0x312a52dc69319d1 0x34a44404a6d8006) (w 0x84e109833894e3 0x32f219cc0031991 0xc6634a7f8d26 0x2a6e0c98d14951f)))) (q (q (q (w 0xfa24acc39f12b1 0xb5c29343e9846e 0x2ad60c98d348a4f 0x3292358c69b0d61) (w 0x7d40354ab78d36 0x176616b85d880d7 0x1eaa556c6f51559 0x1a4c19c47ab8d26)) (q (w 0x2b762788bc88673 0x5fa293c3650a4d 0x5fe1e983d10132 0x2cc2240c10f0901) (w 0x2a7a575c0090026 0x2ea418c4a9f83f2 0x119222fc45f064e 0x269c5e180290176))) (q (q (w 0xc9c22f82f705f2 0xd9416b8351187a 0x78c2d7445f8d42 0x42c40241e38c2a) (w 0x19e44d745af923e 0x7fc3de4615818a 0x2bce2f588ec8f7b 0x2c3e06f820b05f5)) (q (w 0xdf4263868705f1 0x131258ac0e90a96 0xb41fd4b19995a 0x29dc2e0857b1643) (w 0x20f2592c5a30bea 0x49c5cc483d8d42 0x10343028127937a 0x2d7e2d28c82967b)))))) (q (q (q (q (q (w 0xbfc17b82d9166d 0x2da64868c3896c7 0x1ce44aa8895141d 0x2e263a583d2912b) (w 0x1a60348b37162d 0x1a225c8c6ab1959 0x189c2e04b9b8d56 0x2e961b18962973f)) (q (w 0x2e925ddc2d51921 0x189c2e44ba585ae 0x139c4ad85289793 0x16d417283fc92b7) (w 0x253e34e894e8b6b 0x2a1a586c37b1619 0x1a7c58c4a8786fa 0xd5258cc67f0d3a))) (q (q (w 0x15541044bd38c22 0x16d604e85b48413 0x202a42cc85912fd 0x212a1b0c36306c2) (w 0xd861b0880d06ce 0x17400f801d1731 0x103422484450152 0x13142048caa803b)) (q (w 0x13bc42c405d921a 0x7e419e436781f6 0x1a841b286be83f3 0x13be277896e90b3) (w 0x124616a83290921 0x215422f810702b1 0x24fc52889a701be 0x1d8c1b2823b187a)))) (q (q (q (w 0x1ed222fc3291786 0x2f223dac00b0006 0x2f442e1493f8816 0x2946502886292df) (w 0x20725e4c6a917a5 0x189435d4bd18c36 0x234c3ea845497a7 0x1f5610582fc88ab)) (q (w 0x149444f4bd581ca 0x1b4c2b58bde913f 0x11525ecc6ed0daa 0x5f408d445591f2) (w 0x1a6c35388ac8237 0x20a42a1892682fb 0x2f760088aea8a87 0x2f725efc37b132d))) (q (q (w 0x1aec3068bdd88d2 0xe2444c4be39942 0xbf40fc82f897cf 0x2fa62958b5883f3) (w 0x27364e6863113b5 0x1eea5f5c2590679 0x2fb616a8c45064e 0x2c1202cc059088d)) (q (w 0x15b44ad44478c36 0x28c45ec495b8966 0x87c07a4bd98d1e 0x15d207ac1d1048e) (w 0x1b9c4d145238a46 0x5d405081709347 0x2fd627387d68143 0x97a140c2810b8d))))) (q (q (q (q (w 0x1a6c60a4c098c06 0x307e0f8825c982b 0xb225cfccad173d 0xb941ab42c985c2) (w 0x309e2578bdc86af 0x25fa614c0fb123d 0x321c3204c358712 0x17ac2ea4c3f891a)) (q (w 0x338c0114c41883e 0x180c1314c47838a 0x12bc0ae4c498402 0xca428b4c4b8962) (w 0x1a22626c2d505f6 0x116c35284190b6e 0x316e352852898a3 0xfea5ebc6a317ad))) (q (q (w 0xff262fc087021a 0x31d651e81f70416 0x1f4a63cc54b1259 0x2f540fb88d50962) (w 0x152c3478bdd18f2 0x14dc16a89630a92 0x320c3518cba9907 0xb541938c729907)) (q (w 0x321e2f6871c98e7 0xb5463c8cc31975 0x3a45384c798d1e 0xb5463c84b10a96) (w 0xbbc642892c991b 0x19fc25d8bdd191a 0x15246418c790d06 0x1a3c16a854b0a6e)))) (q (q (q (w 0x152652888c48977 0x2eac56b802d1191 0xee43538ba513f2 0x132c16a86c306c6) (w 0x572464c4bb01d2 0xffa4fcc177030a 0x2f5456b8a5183ee 0x1a9c5d28bab1192)) (q (w 0xb5436183630772 0x204031802e9193 0x18a0b2cc4b02ca 0x18e0b7802f037e) (w 0x594031806717b1 0x23241948327152a 0x3a416a8bd50cfe 0x18e20a820b0976))) (q (q (w 0x110c5ee8a79005d 0x17143478517190a 0x82c2668063082a 0x12c42578b31082a) (w 0x3a4341867f095a 0xca425d868f05aa 0x43c2b28c4c805f 0x31440a7897b18b6)) (q (w 0x103420a83fb195a 0xbc26584c71986 0x12ec34782d501d2 0x198a017c92d0fc6) (w 0x201448f88f10092 0x1e7438d89311092 0x290a087c7f700c7 0x1b745c0856f1286))))))) (q (q (q (q (q (q (w 0x10a4326810f0d32 0x100c20684b90fee 0x12b431a8b670bd2 0x119c35188d50c22) (w 0xc3451881e504ee 0x1a3c16a83bf0782 0x232419483270976 0x7dc2d3800d1776)) (q (w 0x1b4a087c92d005e 0x59655286ed0ca6 0x132c6618cd50d11 0x179c152827682df) (w 0x8b421481e50c9a 0xa962d3868f147a 0x2f74186c6270b8d 0x5bc257867f195a))) (q (q (w 0x3a416a868f0976 0x12e62068c848783 0x5962e381650b89 0x7743768c0b0645) (w 0x191456986db0da6 0x16e633f868f0b72 0x1b4c36e80630d31 0x100c2dc85c30c1a)) (q (w 0x12e43fb865d02ca 0x12b425782a50782 0x7dc087816f0cfe 0x2eec464802f0b4e) (w 0x1a3c16a80e9125a 0xbe19483270976 0x106c58e8c27176d 0x18e1be896301d2)))) (q (q (q (w 0x43e25d837d1429 0x229c17c402f805e 0x3a416a802f02cb 0x2c84258816e854b) (w 0x12ec15281f70b6e 0xbc62280e905f6 0x2942152c68f05aa 0x12c40b283c18416)) (q (w 0x311425d82a50996 0xb5401782fb0d1e 0xe24524402f81d2 0x6de01c81b682cb) (w 0x576350869f02b9 0x134c26880ff149d 0x12e635086bc854b 0x18ba25dc0e91025))) (q (q (w 0x16de36086bd0d3e 0x17f42dcc68b1571 0xd1414986c68c1b 0x12ec43542938742) (w 0x1a7448d84cb0743 0x152c3f344bb8cfe 0xb5419383bc8c23 0x18be3528a2e877b)) (q (w 0x212326c53519ed 0xd7c68946538d0a 0xd1410b83528cc7 0xd4e3a48743060a) (w 0x19c236dcb150fcd 0x1aa45c848a7894e 0x235616c89d69193 0x25b24a1c0fb18d1))))) (q (q (q (q (w 0x1804530496d8bde 0x22561cf889493af 0x132c46580090831 0x28be33f869f0d3a) (w 0x441fd83ff0989 0x290e23480130012 0x112c51c81f107f9 0x32a2225cb3d0c0a)) (q (w 0x274a204c40f0812 0x7dc5b249d38c06 0x70c1d24a4f800e 0x171a528c3f507da) (w 0x52e20a820b0296 0x138a54ac6ef17a5 0x1b8a082c4b5020a 0x1cc233dc5fd0cf6))) (q (q (w 0x181420846e38a4a 0x26ec2ff813e8823 0xcbc34a810b181e 0x299a2ffc05b0a06) (w 0x1a2c5eb47318b46 0x2a963008a0c94cf 0x258a4a1c41f1285 0x1aea55cc2d903de)) (q (w 0x18a41c24ad38dea 0x12c414083fe870b 0x189c00442818d06 0x1db40044ad78c32) (w 0x309258acb1d082a 0x245259ec40d0a96 0x1cac1114b6581d2 0x5e41468099047a)))) (q (q (q (w 0x1d3c1e98305068a 0xe243a887430e92 0x40c420831c8133 0x88e19482d5001e) (w 0xa02146c7151255 0x2b22140c4af097a 0xeb44d444bd819e 0xbfa38ac3f507de)) (q (w 0x1a34369472b81d6 0x24ae16b8a7c9083 0xa32564c67718fd 0x24c42a5837d16ca) (w 0x2e5a146c915104e 0x8042e4482781c6 0x24c637389c8922b 0x49a5b2c601104d))) (q (q (w 0x131a093c40d0a1e 0x307a5b3c4ad0a06 0x13c6214b91844a 0x294619b8a50972f) (w 0x21fa5d2c62b18b9 0x142455d428d851a 0x2ca4656832090ff 0x26b2190cb1d13e6)) (q (w 0x1ae2094cce30252 0x2c3dc4abb8c36 0x11a25dbc00d0006 0x25dc0de8c8115be) (w 0x1f8c3c981bd86d6 0x2acc33a82dd176e 0x2c043807f0112 0x2ede3e1800d0006)))))) (q (q (q (q (q (w 0x34001800b0f25 0x263454387be9777 0x1e4c044808700fe 0x1f8c006800b0006) (w 0x2acc16e8bb7061e 0x1f0c043807f0112 0x1efc03187dc976f 0x1f8c4c686a10a96)) (q (w 0x1fc044808705ba 0x3400580030f26 0x21c03f8ab3176e 0x31125dbc7c30112) (w 0x1f0c001896b064a 0x43c3c9496b8f7e 0x1e143f187c3067e 0x43e00680030016))) (q (q (w 0xec01c8b9d0f7d 0x43e11b810f0f86 0x1f0c0878bed0f7d 0x34001800b0f72) (w 0xcfe16a87be821f 0xec01c810f063e 0xcfc191410f8f86 0xe408786c3078a)) (q (w 0x1f0c04480870076 0x43e4b58bb70682 0xc00588e10d31 0xa342f68695001a) (w 0xcfe3e1810f0d26 0x328429c861b08d1 0x43c33a86bb0d7a 0x1f8c5dd83770dea)))) (q (q (q (w 0x25ae1bf897688d3 0x1d445a088fb0f26 0xc9c3dd833f0f3e 0x1f743f1898d0652) (w 0xf143708bc30f7e 0x1a3c3f284690f4a 0x2edc1a0810f0cea 0x34001800b0f86)) (q (w 0x43e044808700fe 0x19dc341897f17e9 0x1c7419a8bb50f6a 0xe40058a490f76) (w 0x1f743df803d001a 0x1b242aa89550fc6 0x1c4a19fc739021e 0xcf4025867901c6))) (q (q (w 0x168c56785f90bce 0xf401d833f0fbe 0x1f8c3ee87bf0602 0x1fc0448087131a) (w 0x1b1c31c83cb0d86 0xf639c810f072a 0x302219fc5f5159d 0xa3452487bb0e3a)) (q (w 0x1b1c31c803d067e 0xec01b800b072a 0x25543ee87bf021e 0x22ca01ec7950e72) (w 0x1894632403b8076 0x2acc44e86a1037a 0x1eec5248387073e 0x43c001800b0076))))) (q (q (q (q (w 0x26343f187dd0f7e 0x255403f8089010e 0x28ec59482748077 0x30f40de872906a2) (w 0xe7c559889d0d42 0x34001800b070e 0x43c044808700fe 0x1b1c31c833e821f)) (q (w 0xdc401d87df021e 0x1f743df803d0f8e 0x224043898d0fc6 0xee3ca873900fe) (w 0x1e4a01ec0e31771 0x34001800b0a96 0x224043898d0fc6 0xec3c28a1500fe))) (q (q (w 0x3400580030fc6 0xec1be87928077 0x1efc00680030016 0x13c43e5403b8fc6) (w 0x38c5b388e50fae 0x21c4c687dd0f7e 0x43e274807f0112 0x238427e85050f95)) (q (w 0x1f74001800b11be 0x224043898d0fc6 0x6f600687b500fe 0x2afc2f589cf0fbd) (w 0x1f8c3ee87bf0f96 0x1724643828c867f 0x10342f4862516da 0x1f743df800b067e)))) (q (q (q (w 0x224043898d0fc6 0xccc0e6433f80fe 0x6dc09d854b0a7a 0x13a40de80e3021e) (w 0x263401d833f0d32 0xdc01c87bf0fc6 0xde044808700fe 0x1e4a01cc6eb147d)) (q (w 0x1694677403b966e 0x1a344ad407f840e 0x22602487a8810f 0x268a087c6f5147d) (w 0x180c339413b8d36 0x191c31741b7859a 0xdf43df41bd8d16 0x18943ee433f8fc6))) (q (q (w 0xcfc01b86dd0d82 0x1864334433f8fc6 0xcfc2a287e288d3 0x1e1455b87b8867f) (w 0x1b9436f87e30f8e 0xc005833f002a 0x343c98037001a 0x1a5a001c0030016)) (q (w 0x17d4146400b8b96 0x564a0828c801b 0x194201bc5cb0855 0x172c216433f8b96) (w 0x10b62d1828c8857 0xa32282c5a90519 0x177414645a38c8e 0x17762f1828c8b53)))))))) (q (q (q (q (q (q (q (w 0xa322efc5df0519 0x179c14645e18bc2 0x8d62e582348bc7 0xa32119c5cb0465) (w 0x17dc14645e78bf6 0x17de349828c8beb 0xa322fdc5cb0c11 0x17f414645f98bf2)) (q (w 0x1826348828c8bfb 0xa3230cc68b0519 0x16ac146422b8456 0x18be321828c8b57) (w 0xa32321c6490519 0x8b41464427884e 0x89e113828c845b 0xa322edc5db0519))) (q (q (w 0x292c1464647938a 0x194650b828c8c93 0xb12345ca3d0519 0x172c32e42c58b96) (w 0x1a465bb828c8cbb 0xa32349cb790519 0x2e1c1464697963e 0xcb6196828c8e27)) (q (w 0xa32394c9c70519 0x2db4146478597f6 0x1ea6603828c8f4b 0xa323daca770519) (w 0x2e0c14647bb97fe 0x1f0e3fa828c8f7f 0xa323e3c9db0519 0x287414647cb95ce)))) (q (q (q (w 0xa7e2e5829e8faf 0xa320c1c1830519 0x2ef414647dd9412 0x1f8e50c828c8fbf) (w 0xa3215ec2bd0519 0x24e414647e5920a 0xce619c828c8feb 0xa322bdc57b0519)) (q (w 0x29fc14643af875e 0x2386505828c91bf 0xa32482cc010519 0x296c14647ab8f56) (w 0x2506680828c9273 0xa324c6cc230519 0x69414648ff91fe 0x4de09b828c834b))) (q (q (w 0xa324d1c9cf0519 0x27414642e785ce 0x6360c6828c813b 0x6a24e2cae50519) (w 0x316414641a98b96 0x273e592828c938f 0xa324edca330519 0x16d4146464f8c9e)) (q (w 0x27364e6828c8b6b 0xa322dcc5b90519 0x31d4146460d8c1a 0x19ee33d828c9413) (w 0xa32505ca670519 0x172c0f147318e62 0x88e2e5822283c7 0x1b5a0dec1bd0519))))) (q (q (q (q (w 0x162146c64b0762 0x12e202cc607094e 0x68c27744a786ca 0x1ee423288a28b97) (w 0xc3dc865f0006 0x285c01d87a2942f 0x76280801c8077 0x197a01dc03b0fa5)) (q (w 0x11943c98cbb1a3e 0x140426e4a178006 0x27a45aa86c09433 0x175250ec3770a96) (w 0xa6c1184a338842 0x24600180908463 0xe924c1c0031305 0xc4a943a58006))) (q (q (w 0x26de00189b692a7 0x278a50dc0031435 0xc4f349e38006 0xeee00183ba93cf) (w 0x26c2518c0031461 0xc52249b18006 0x235e00188d69477 0x179222cc00308b1)) (q (w 0xc1ff45e58006 0x1196001846487ff 0x118a4dcc0031371 0xc20044638006) (w 0xfee00183fa8803 0x2152468c00311a1 0xc59848558006 0x29160018bae947b)))) (q (q (q (w 0xcb2514c0031451 0xc4a4432d8006 0x1ca600187289293 0x1f5a0d6c0030359) (w 0xc54247d78006 0x296e0018c389497 0x1ab2165c0030595 0xc4d446ad8006)) (q (w 0x299e0018cfc9353 0x24e253bc00319c5 0xc32f49398006 0x7ee00181fa8cbf) (w 0x257a0c6c0030319 0xc5b4495f8006 0x273e00189ce94ff 0x2baa1d3c003074d))) (q (q (w 0xc2254a858006 0x2ace0018b208897 0x2c2a44ac0031129 0xc2044abf8006) (w 0xf0600183c08813 0xa02567c003188d 0xc09342818006 0x29460018a50824f)) (q (w 0x1c52094c0030251 0x182434440038006 0xccc5454715895a 0x91413e82469517) (w 0x2b960718b6684fb 0xc62573c1070121 0xf944d48aeb820e 0x28ec1f943e5866e)))))) (q (q (q (q (q (w 0x19ec02a8a3a9617 0xa7451883c28cf7 0x19ac66b81970776 0x18641e1c6d30da2) (w 0x2c861b58976963f 0x17fe2ff8037181d 0x16ac2fb82df0d11 0x27c05486d8964b)) (q (w 0xeac51d89e514ee 0xcdc112863d0596 0xb2e287844a813f 0x1a74282862f0c2d) (w 0x17b448289228757 0x21d402e444b9086 0x14162d3808480bb 0x152c1be81131245))) (q (q (w 0x44e43d8911124e 0x1aec65085351249 0x249c4948a57142a 0x1b6628086468c7b) (w 0x1b42089c1131045 0x140c0524a578b46 0xca416a8b0e9653 0x2cc631287b4961f)) (q (w 0x88a3eac0df0fa9 0x135443d4b558d1e 0x249c34d86c30c7a 0x17c452644d59222) (w 0xd946098ccc8c7b 0x248c493887b0d42 0x9941a24b699222 0x1a7430f85a50c2e)))) (q (q (q (w 0x112c34c4265871e 0x18f447582890ffe 0x1b1c31c826510ea 0x1d343a287391312) (w 0xd6c1c78b410e96 0x20044888b691152 0x135449486e10096 0x210c1e589271246)) (q (w 0x3a4411404b8226 0x2d0c59c426590f6 0x217c1bd83cb04ca 0x44c488887b0096) (w 0x4ec0114113924e 0x217c1bd83cb0226 0x8e43d89270096 0xfa2025c6f516b1))) (q (q (w 0x1a7c49241138666 0xdc402586bd0d82 0x22fc49386f510f6 0x34556404b8046) (w 0x32cc4928bc68277 0x12c411854d0a72 0x8c45f83710dea 0xfba011c92710f6)) (q (w 0xdf457f404b832e 0x282406b818c84cb 0x112e26082fa87d3 0x135625883c10efd) (w 0x132a2a6c42d0d11 0x1dfe2068b990efe 0x1ffe006842d0b71 0x32b2400c5a70801))))) (q (q (q (q (w 0x2a4409c482394be 0x26b44f78a771476 0x2af2421c2d50652 0x26dc3eb429b8536) (w 0x6323ebcc050f0a 0x19641f9485f8a1e 0x2b2414686d714ee 0x70e0e188f68cb3)) (q (w 0xb640f7833105f5 0x16ac113860c90eb 0x183630089bc844f 0x1f6243dc42d1549) (w 0x38c17d47d985c2 0x181e3038c2a9153 0x286050895302e1 0x2e630484270171))) (q (q (w 0x26b200ac67b0029 0x19ee53b822914ca 0x3b6007800701d9 0x22fe206850f1305) (w 0x1a7c34e8cad0975 0x193e1cf864e8977 0x23ae244848d0ba1 0x283247bc4f10941)) (q (w 0x1b2a488c601117e 0x2cba365c6e1072a 0x248e27d81a30dca 0xc22492cbcb11d5) (w 0x135a493c5d71742 0x122c24480fb17ee 0xd361a6843289af 0x10ce30484270bb9)))) (q (q (q (w 0x19fc34e869f00b9 0x1bd41668a509253 0x1ca4485498386be 0x1ca637288b70dbe) (w 0x4c00880090eb9 0x2946318869693df 0x123434d86c51215 0x14d44f74a5f8916)) (q (w 0x2a4630f8a0c94cb 0x27ba51ac62f1469 0x23840de861b0c56 0x8c36e86e11216) (w 0x142c01141bd8e52 0x1bde37b80228a17 0x8a0e0c1c10045 0x1ba401146f18de2))) (q (q (w 0x1bce37980228dd3 0x8a29ec53d0045 0x1be4011450d8a1a 0x161e2c380228df3) (w 0x8a2a2c5450045 0x6ec01141bf837e 0x14fe29f80228377 0x8a376c6ed0045)) (q (w 0x14ec01145418a82 0x128e25180228a77 0x8a2c5c58b0045 0x159401145678ace) (w 0x15ae2b580228acb 0x8a2b4c5690045 0x163401145898b12 0x129625280228b1b))))))) (q (q (q (q (q (q (w 0x8a2c9c5930045 0x165401144a98952 0x163e2c780228b2b 0x8a2c8c5910045) (w 0x141c01145118a22 0x13fe27f80228a0f 0x8a0e3c1c70045 0x14c4011452f8a5e)) (q (w 0x14ce29980228a63 0x8a2b1c5630045 0x6cc01141b5836a 0x6be0d780228367) (w 0x8a0e4c1c90045 0x168401141c5838a 0x165e2cb80228b43 0x8a2cdc59b0045))) (q (q (w 0x1664011459d8b3a 0x8e2cf80228b33 0x15ba2b9c5770ae5 0x15dc2b8456f8aee) (w 0x12ae2bb84aa8ae3 0x153a28bc5770a2d 0x15dc2a8454f8aee 0x154e2bb85528aa3)) (q (w 0x7320e7c577039d 0x15dc28941cd8aee 0x15de29e8ada8a27 0xa322cfc083159d) (w 0x142c494428d8dde 0xe195800291c3 0xc820e1c3370385 0x142c02e43218a96)))) (q (q (q (w 0x5619b801480bb 0x2e7a195c3370cf5 0x152c031467b88b6 0x2262f7808880c7) (w 0x2aca494c4f31285 0x12b417f84c903b2 0x38c54583331332 0x13b43fc845511ea)) (q (w 0x1ec03c807709f6 0xdc4228844f089a 0x14f435e494389d2 0x1b42567c8e11593) (w 0x2b3c47a4adb8ace 0x1bd443983711286 0x2d0e34e8c7c9287 0x2da637a887306e2))) (q (q (w 0x1af4650853113dd 0x27bc2a08b5896db 0x2da45accb6d0d3e 0x2db637a887306e2) (w 0x26844f78be91275 0x1234243869d0d3e 0x14d447a493b8916 0x1af46508b6913de)) (q (w 0x1bd44a18b6d1276 0x2d6249dc87306e2 0x1ca42f384a5146a 0x21cc1b8893b0dba) (w 0x248c62a877a8e53 0x140428587f911f2 0x122c24484e90a1e 0xa245488a649277))))) (q (q (q (q (w 0x236422a842d14a2 0x1dc245848909a2 0x113c226807b00f2 0x248c3bd821508a2) (w 0x115639488b709f6 0x11543748265140d 0x1ec03c80770ff2 0x242c228844f089a)) (q (w 0x250e1be8a0688ab 0x113403d807900ee 0x2402532c451089e 0x2da60718b59831a) (w 0x2dde39488b71276 0x2de6266861b0811 0x115647a8b7708a9 0x1b45bbc5710a79))) (q (q (w 0x131a5c1c0e316ce 0x22825bbc06d16ee 0x85c0ee89590a4e 0x122c2bd85dd111a) (w 0x282448041dd8b56 0x3ac06b803b03ba 0x1ca445b81bd01d2 0x2d620dec45511ea)) (q (w 0x1ca445b88f51276 0x2da43fc41bd837a 0x23d43a1893b12fe 0x223436583950f66) (w 0x18642fb88f91216 0x77639488b70c12 0x21cc0ee85e70379 0x77665688f4837b)))) (q (q (q (w 0xeac2fb808d0bc1 0x340ee89db0c5e 0x21cc31280850f4a 0x263c3654455885a) (w 0x17dc47c888d09e2 0x22da2bdc6e10c12 0x12d44a0413b8276 0x7dc01d81dd05b6)) (q (w 0x21cc3d28b31005a 0x236422a84290c12 0x1ec226844f00f2 0x7760de845100ee) (w 0x236222ac9a310e5 0x113422780791662 0x1b2e228807700f6 0xb6c344857b0275))) (q (q (w 0x82c0fb8463096e 0x115441d86cb0be2 0x236421681dd0d3e 0x113403d807900ee) (w 0x238c4398451089e 0x186c4f7413b837a 0x4ec59941bd8a6a 0x1aec0de86bc83bb)) (q (w 0x1a6c47a81dd1942 0x21cc4a1813b1216 0x1ec03c844d089e 0x23aa09dc45100ee) (w 0x12820dec13b0bd6 0x4ec47c84f10916 0x1dc438c81bc83bb 0x129433941bd83ba)))))) (q (q (q (q (q (w 0x17b441d84471452 0x1ae20eec13b0bd2 0x1fe429e80e316f2 0x21cc27484f511ea) (w 0x315222ac6e90d36 0x2492250c48b0912 0x6f447181dd08aa 0x4ec47c848b0912)) (q (w 0x6f62b2856b0dd2 0x14c42c6804b0ae9 0x148c0c5804a83bb 0x135a025c1dd0d7a) (w 0x20ec44684f50442 0xccc19883250ff2 0x23e443983710096 0x297a025c1bd0276))) (q (q (w 0x2b3c35e88e315ba 0x77629e813b0916 0x23d222aca6510e5 0x22dc370845503ba) (w 0x6f448588f90096 0x6f625082528097 0x2362025c8fd0095 0x1b8448589c90c4a)) (q (w 0x142c47185eb037a 0x1ec03c807709d2 0x4ec228844f089a 0x1b42129c8fd0a7a) (w 0x189432b89090cf2 0x26844e484a1894a 0x14f42cb86e11216 0x14f42508596896f)))) (q (q (q (w 0x12dc22a81dc8943 0x77647a88fd04a6 0x2362129c53d11e9 0x22da22ac5e9155a) (w 0x23e402581dd16da 0x1e403b84548097 0x1144227844d00f6 0x122c244892510e6)) (q (w 0x23e402584ed0276 0x23e427681bc83bb 0x12c0ee88b70dca 0x103431289148097) (w 0x17ac41d88e311b2 0x23d402585e90bda 0x113403d807900ee 0x4ec4398451089e))) (q (q (w 0x6f62f6813a8097 0x4ec3d7871911d5 0x115654a890083bb 0x7743628a5f1216) (w 0x20ec0de848b091a 0x77645b887306e2 0x1b7c48589a108a9 0x22dc1b886f503ba)) (q (w 0x1e0c47541dd90e6 0x4ec0de86990f2a 0x6f641d81dd0dca 0x23d43fc8ce1140d) (w 0x1dc0de81dd89f6 0x113c226807b00f2 0x7720dec04b08a2 0x113403d807900ee))))) (q (q (q (q (w 0x7760258451089e 0x23642d28a9111c5 0x1a644f785e90bd6 0x23d44c485470a6a) (w 0x1dc2958b6b0efa 0x113c226807b00f2 0x11560ee813b08a2 0x23d446c828911c5)) (q (w 0x1e403b86990bd6 0x1144227844d00f6 0x11540ee813b0096 0xbfc012875c8917) (w 0x36c1348177134e 0x1fe440d833506fa 0x16c459789230332 0x21cc22a848b0f3a))) (q (q (w 0x77637281dd037a 0x7fc55180e5140d 0x113403d807900ee 0xdc40de8451089e) (w 0x39643981dd116e 0x3943ae8269140d 0x113403d807900ee 0x7b41b88451089e)) (q (w 0x6f40ee88b70662 0x1e65b6807790e6 0x1dc02584ff11e9 0x131c07181ca80f7) (w 0x61c47a84ad13ee 0x2b4252803709be 0x4ec439859b0b2e 0x23f403d80790096)))) (q (q (q (w 0x13f41a640ad80ee 0x3962448487149a 0x17602e88e11575 0x17447185eb01c9) (w 0x2f6c5c184030ff2 0x1ec09d8873095a 0x1b842b1856911fa 0x12c05685671216)) (q (w 0x23d403c88b700ee 0x1a342b38b808097 0x1dc129804a80f3 0x1de2138a188097) (w 0x80410580e318dd 0x1a2c0c68449088a 0x17d428583e9081a 0x2b625489e680f7))) (q (q (w 0x396251853b0b2d 0x241a09dc4ad13b9 0x1484262404b8096 0x102422241878a32) (w 0x142c2b184270f7e 0x10b4411418d894a 0x1ba0dec4ad1416 0x8044c841dd8402)) (q (w 0x9a63018b8e84a7 0x2cec17982c513f9 0xd360098cae858b 0x1b0401483750419) (w 0x2aa407686310b8e 0x19f429e86f70996 0x1a7434f8cad0cfe 0xfa42868b1887d3))))))))) (q (q (q (q (q (q (q (q (w 0x180c0d543e98a7a 0x1a7434f8cad0cfa 0x32b433e81aa888b 0xea0d5c69d0d3e) (w 0x112600880130012 0x24226c5470995 0x1a7c34e867f0052 0x44009803a889f)) (q (w 0x1a7434f8cad089e 0x219c4c7876688a3 0x49443c831f0ab2 0x7540768a830a06) (w 0xfa4434820d0dbe 0x19d4340837706ea 0x17a422287230d42 0x2c64274844f0356))) (q (q (w 0x11442a384cb05ea 0x1a7434f8cad0cfe 0x2d041bf880c81db 0x1a643cf875110d2) (w 0xbd407684bb0dc2 0x6ac2f487230d42 0x151c2658b1909d2 0x1a7c656867f08a2)) (q (w 0x35440640ed8d3a 0x21a45a0884b00d6 0x19fc26587230d42 0x1b7434e869f195a) (w 0x11442a380ed0d82 0x1e7c3a881ab0b76 0x19fc26583a10d32 0x1b7434e869f195a)))) (q (q (q (w 0x17a42dd80ed0d82 0x151c58c84e90356 0x35c22c406b88a2 0x1bd4035412583ee) (w 0x113c33f84cb024a 0x1b0434e869f195a 0x16ec228854701da 0x132c092882f0356)) (q (w 0x19fc22784510a8e 0x111434e869f195a 0x1ac58285c680d7 0x1a7c34e867d195a) (w 0xbda076c94f00d7 0x2842092c68116c2 0x6ae03588e709ee 0x297442d86670515))) (q (q (w 0x6ac34c879f0ea2 0x29e445288bb071e 0xbc436081130dba 0x170c2f481250d42) (w 0x11e4391806b0816 0x3b433e86310b8e 0x1ac5da883e8227 0x2d82089c1130cfa)) (q (w 0x171c23c899300d6 0x44c076867d0c62 0x222076c06b10ee 0xb14448841711de) (w 0x1c8c37a800d18ba 0x1a7c41b862503ce 0x1ff435088a50d3a 0x82c0fb87b91332))))) (q (q (q (q (w 0x804035883f06e2 0x1804473411381da 0x44e556806b0226 0x27141158a730851) (w 0x14007820c824b 0x83625185a08357 0x21da119c1d50465 0x27b2089c06b0226)) (q (w 0x12c38342c58096 0xc7e025870c85e3 0x1c5a03ec04b00f9 0x12c38243758096) (w 0x69e02581a68743 0xac20cec04b0339 0x12c0bf42b18096 0xfa602589d082ff))) (q (q (w 0x26207ac04b01e9 0x1ac43b404b8096 0x28ac4a68b408133 0x1bcc45288e710b6) (w 0x1a5c370806b0d42 0x3b410387230c4a 0x2645b0800d14c2 0x1a7434f844900d6)) (q (w 0x21dc100883e8817 0x12411187fc888b 0x105c12488e71122 0x1d344aa872f0f32) (w 0x216c15a8b410e96 0x17b404c8207114a 0x1b8422282370816 0x1ac35086750cfa)))) (q (q (q (w 0x112422c80ed03ce 0x26634e869f0e46 0x102e041833f0cdd 0x44c04c806b1175) (w 0x1ac10588768133 0x7dc43b411381da 0x3b403581130132 0x14fc2a2891680d7)) (q (w 0xd8c0b18b368133 0x2f3438584ee81db 0x1b8448b85450346 0x12041dc890f1232) (w 0x14ac1e582b5067a 0x2eac1c3883f01da 0x1ff441b86a906c6 0x5b4051866e8227))) (q (q (w 0x6b41d283e307be 0x216c17c81131176 0xa8c5e4820114f6 0x5341aa86131756) (w 0x3b417e81f70f72 0xd8c35482d717aa 0x9b41e340a3906e 0x2ff404c80810a9e)) (q (w 0x28c4cc848f157e 0x2eac1aa8bc90546 0xbf40fb87b9029a 0x1aa40768bd514f6) (w 0x21dc41b836305ae 0x17a42f68b1e8133 0x9c431182848147 0x44e07188d481db)))))) (q (q (q (q (q (w 0x2a8a01cc69b0071 0x12b403b416386e2 0x22c61940778c12 0x420acc1590ab6) (w 0x6b60358b1d0836 0x9b664e88cd02e9 0xfc2138c61914ad 0x11a2142c1c905a2)) (q (w 0x17dc34442a38c5e 0x189449743a585aa 0x9e44a843c792ee 0x73c0ae80830156) (w 0x11f40ba8177030a 0x1a7434f84cb186e 0x19fc03586af0d42 0x1bd43798b39078e))) (q (q (w 0xdf42a580e904ca 0x220c48c8237022e 0xdc444140ab9056 0x2cac03586250d76) (w 0x179c0c6415d918e 0x12b430484271432 0x12bc2978934831b 0x1e64513834d04cb)) (q (w 0x103403d868b0fea 0x14fc4a243c7885a 0xf8e5af8cb687bf 0xff21f8c5250ae1) (w 0xccc09e445183ee 0x169c527445581c6 0x6960d2887688d3 0x21640aa80990aa1)))) (q (q (q (w 0x1f2a04cc87706ca 0x27d4363890f0c72 0xe3c5a0874b0e72 0x18d45598099114a) (w 0x1f1c0d2885b10ee 0x1b8448b8625041e 0x239c3cc85e91176 0x17b4489842d0be2)) (q (w 0x28d42988836834b 0x83e03586f3146e 0x1e640d284a5122e 0x17c448988e7085a) (w 0x83a0d2c5e90bda 0x245c03586f3139a 0xb9a107c00d094a 0x83c48b806b0de6))) (q (q (w 0x14c42a08448841f 0x1aac0a880a088f3 0x83e10789128143 0x1b52240cb610d75) (w 0xc12243c68d0ace 0x1226110808911de 0x1ee2245c0830955 0xccc4cd87d5134a)) (q (w 0xb12246c2d706ba 0x2bb40f582af056e 0x884024808912da 0xdc40358bd2855f) (w 0x245c1b889c0856f 0x12de3738212891f 0x2f7a25dc06b146d 0x2ec44f44d79342))))) (q (q (q (q (w 0x242290c069162e 0xfd20dac1b50392 0x109c28d41c9954e 0xca44e545238c12) (w 0x153e16a891706f6 0x1aea2a8c56709b9 0x12022b4c06b06ca 0x244c48b862500d6)) (q (w 0x15ae4a5896c8903 0x59e4cd81670f71 0xe240b2895714b9 0x59e4d281668af7) (w 0x59a2c6c5391635 0x6fc04845bb8666 0x188e24088768c27 0x244c0d287ff1231))) (q (q (w 0xacc1c883d08ccf 0x19ce5d68bef05e2 0x77234bc53d0d71 0x43404841dd866a) (w 0x1aa608180cd16e2 0x1abe06781031085 0x2c3c12f82c10469 0xcd4003804f172e)) (q (w 0x167c4d740078402 0x2d7a160c87f0216 0xe2455046cb8402 0x28ec5638a4a8e0b) (w 0x142c20c47078d2a 0x3c06b8a7f0996 0x18144de470b800a 0x18944bb89188e1b)))) (q (q (q (w 0x220c1be892f00d6 0x1c8e21685de8e2f 0x50a394c5031445 0x86437e472f94ee) (w 0x3ce183830501e6 0x3dc17887591465 0xb6c65a475d81f6 0x1e4c102872a8efb)) (q (w 0xae45ca47998e12 0x1e6657e87988573 0x1efe06b80eb08b1 0x9f6123827d0575) (w 0x15f423880c90e05 0x160a032c49b00ca 0x32400d8093012a 0x1c8437e8065080a))) (q (q (w 0x1344211875b0eaa 0x33e426980fd054a 0x1ebc39c87610b62 0x8e411f89f50f62) (w 0x156427684cf0be2 0x88401986df06ce 0x24da00dc219043a 0x1e2c2f940338dbe)) (q (w 0x21aa032c4230ea6 0xdac1be87c50096 0x1e5a025c35906ee 0x1f7c19a80e30402) (w 0x201448b892d1102 0x12c4a240939092 0x12e3a180310dbe 0x21f404ac06b1999))))))) (q (q (q (q (q (q (w 0x269c0ff865e8193 0xcd4071870905fe 0x25442288031226 0x24c295804b0192) (w 0x1d84268841d0b9e 0x1a6400d85590f62 0x1ecc3a18305042e 0xcc3ca84ed13ea)) (q (w 0x192025c6df06ce 0x1dec025857d0862 0x1d8426885cf0036 0xc1434c85590f62) (w 0x1e544fa87b30e86 0x6e36f84ed0066 0xce1b283711135 0x244a025c6f5056d))) (q (q (w 0x8ec4d3820114ce 0x19616b86a10c5a 0x19419889650fe1 0x260c43540658066) (w 0x205a032c0650fda 0x1fa441a88450666 0xf2032c065105e 0x1fbc44d88ab0066)) (q (w 0x1944348833114a 0x1b0c18084cf0016 0x2e00d8395073e 0x198c25c861b0c99) (w 0xf61af87fd0dea 0xd7c16b8a8b0b75 0x24e37a8a6080cb 0xb5c54540c986be)))) (q (q (q (w 0x21c211cc87d1226 0x8e403280c90c02 0x28045b2403d807a 0x1fc445d88b51182) (w 0x4cc3e2803d10d6 0x17b434c8795042a 0x156427686df0016 0x2e00d839f072a)) (q (w 0xc2434c85cd1725 0x25cc3a187950f5a 0x1b7c2698775042a 0x3ec032c55909da) (w 0x2bb437e400b8016 0x32612082bb03d6 0x15fc2be809b034d 0x1a841b4888e8137))) (q (q (w 0x69e5a78ad28267 0x12e43318ad1088d 0xb5c37a81eb86be 0x8e6350835f034e) (w 0x18bc2f089a30119 0xb5c214891b06a2 0x3455288590066 0x280445d886b085a)) (q (w 0x133c18082391182 0x4c0ac42398d42 0x3ac58a41598022 0x2c11c87c4847f) (w 0x6c1cf8395070e 0x8e615f8a768017 0xfaa120c00b1101 0xd7424a42a58666))))) (q (q (q (q (w 0x29c215dc91705ae 0x245c199899b01c6 0x18a40aa84e4857f 0x18e42f08a0d1412) (w 0x2e4c10b85e911e2 0x1eb418486990c7a 0x8544b987430f2a 0x194269842d0eea)) (q (w 0x212415f880501f6 0x245c16b835d14fa 0x9043e2892d118a 0xe542ac84ed0dbe) (w 0x196005801b073e 0x280a120c41d09a1 0x294c35e42bf866e 0x58a19bc53d0dee))) (q (q (w 0x7b43c987a701be 0xccc1b8899b1012 0x2a6c288813c82c7 0x8ec17f83c90326) (w 0xa740b182371a6e 0x71c37b83ef07ea 0x1b0c18083710666 0x58e406882900ca)) (q (w 0x1e4c48981f71661 0x64e06f80e3019e 0xbf440583591a1d 0xd2a0f6c2d913b2) (w 0x5c2af86ff0002 0x86452e876716ea 0xec07f80fd043a 0xb6c18383051022)))) (q (q (q (w 0x20540f682fd05ae 0x61ca879b0f6e 0x7b6286853d12cd 0x81c10289130076) (w 0x26043d2421991aa 0x8440aa84470de6 0x14f426641558076 0x82c01689130a1a)) (q (w 0x8ee286806c843b 0x75c0fb855b1226 0x1a8410e8155001e 0x202c5a0881105ae) (w 0x64c3cd80010432 0x20a40328237087a 0x25541ca86e1101a 0x1d443ca87390e8a))) (q (q (w 0x58c40989450f3e 0x20440bc82b08003 0x269c3168359166a 0x5561ca87b703de) (w 0xa5417f835902fd 0x326c3b38b7501be 0x18b403788110076 0x1be1ca81170f6e)) (q (w 0x8043d381ed1225 0x202419a815500de 0x1d1439c87510002 0x25143ca879f12aa) (w 0x20a40b188130dc2 0x60328117101a 0x1942bb86f30971 0x1e544aa8a0f1022)))))) (q (q (q (q (q (w 0x43f380fb128a 0x2554507881106ca 0x1f9c07d89450f2a 0x640688290002) (w 0x1452037c5750b39 0x5562ce859b094a 0x18e42e686090e45 0xffa0b1c2170bd2)) (q (w 0xe020bcc4b1081e 0x12c41ff417f84f6 0x7140d980908327 0x876302877e8433) (w 0x13fc256868d0aa1 0xcac02a8b0a8563 0x521afc32f04b6 0x13c3d140159272))) (q (q (w 0xd9e16a82e105be 0x207a1f5c02b1291 0xb8468f879301c2 0xcac189813905be) (w 0xcbc1b382cd04b6 0xd9e28c856e8627 0xfec62f81010709 0x31dc63385c50d66)) (q (w 0x278c42186770cf2 0x15409581310122 0x2e441318b970452 0xc4c197860304ba) (w 0x21f2080c3dd07ce 0x1bd4496413181c6 0xcbc1f386070202 0x1abc0b587928203)))) (q (q (q (w 0x98c301892c84bb 0xafc37a8a3b00aa 0x404094832f059a 0x48c37a8a708203) (w 0x15451d83190206 0xc4c19783e504b6 0x70c573813c8253 0x20820e1ca77065e)) (q (w 0x89408582bf9a1a 0x40409482290386 0x15438382be870b 0xc4c19783850282) (w 0x8a40e18a77044a 0x97215fc1010252 0xcbc0808c21044a 0x976094822914ee))) (q (q (w 0x97612e86f51101 0x10ac1fd80590ee5 0x38443b4313899e 0x89400a831301be) (w 0x4040e18103057e 0x8a412e81070122 0x2f0462041018252 0x404189c41f09e2)) (q (w 0x85c15f825d01e2 0xcaa080c0150252 0x261404841298472 0x2baa11cc107062a) (w 0xcbc1af89a907b2 0xe08081290006 0xc11481010471 0x16c28881408473))))) (q (q (q (q (w 0x1541268b0a84bb 0xc0948101065e 0x406301887c8007 0x98c30181311225) (w 0x8e40018139059a 0xc62001c32f0252 0xcbc12580551476 0x154c52141298006)) (q (w 0x4c6232846308b2 0xcbc4d68a770271 0x92e08180d10473 0x50e0e3850d0285) (w 0x1ef2126c20310f9 0xc08082d51516 0x1abc43b42bf8496 0xcac63188768657))) (q (q (w 0x279215fc003057e 0x288460689b91352 0x26ac53b832f0a1e 0x542ff842b0496) (w 0x8e407187a28657 0x1e843b9831301e2 0x85c12580150bfe 0xb34195832f04c2)) (q (w 0x26a41d68aea8497 0xc19781d513ca 0x2474189887086bf 0x41c4d48261042e) (w 0x80c014823901e2 0x17fc195824b03fe 0xd7c0018015065e 0x164c02c85128497)))) (q (q (q (w 0x9840588315130a 0x42c4d480910856 0x9411c81c3020e 0x54197802d0052) (w 0x92c4d58a770006 0x33440f4015857e 0x1ee40818239004b 0xafc1af824b002a)) (q (w 0x13242478876802b 0x40c00f8ab307fe 0x5409481230256 0x36448940b18006) (w 0x95c04f86790256 0x48c00180b103e2 0xe00a805b0252 0xc641db8b5f04ed))) (q (q (w 0xa6451482c7020e 0x8940f88ae31722 0x21c200ac32f05be 0x13c3b9809f83ba) (w 0x27c47640b1802a 0x8940f7825e813f 0x1dcc06f8c72819b 0x244a06fc32f019a)) (q (w 0x2c43b981ef1152 0x21c416a80df009e 0x1bb434b40b1865e 0x8dc4b080b081bf) (w 0x24204fc09f0163 0xc72091c15313e2 0x24406283b70cf2 0x48e17089f10246)))))))) (q (q (q (q (q (q (q (w 0x24741de80e3121d 0x3444bd412990f2 0x70e68f8b708257 0x27840ad4239901a) (w 0x300c0c7852507e2 0x42c25a86a9018a 0x92e19780a50a0e 0x26ec3d18a6d1019)) (q (w 0x8a434a82c90922 0x4a4085832f0632 0x71418889ae84af 0x42c1978c21151e) (w 0x4a428382570d2a 0x1540e2814084bf 0x65c01b8ad4838b 0x26bc048825d04c3))) (q (q (w 0x183c114822b038a 0xcbc283825f062e 0x95c09486950216 0x8ac1308090838b) (w 0x15418b860f0452 0xcbc0a08c2100b6 0x97612b81290216 0xcbc1888a8f062d)) (q (w 0x97e12b81290216 0xb04130c6cd0c45 0x257c01b42998d2a 0x183c1158189057f) (w 0x4a412f80a50052 0xb0612b825d065e 0x29bc25982610ae1 0x17fc0c481c50582)))) (q (q (q (w 0x4a412f860f0456 0x98612b825d065e 0xa413082bf15a9 0x97405282570312) (w 0xcbc12f860f0456 0xa6456540298252 0x95c4dd803707fa 0x1a5408580a5025e)) (q (w 0x183c11585ff04ba 0xa4094832f04be 0x29bc08283fe814b 0x42c4dd8029014a) (w 0xa619781290d2a 0x19fc51e8a1f10ed 0x1a54197810b1376 0xa42818687096a))) (q (q (w 0x341c01440a58252 0x80c489412f8252 0xcbc114829d04b6 0x13c014850304ae) (w 0x29b4097425d8252 0x4a4085832f04ba 0x1e4c0e18a30825f 0x26ec09784630ae2)) (q (w 0x139c0cb81c5065e 0x4a40858695014a 0x9412540a584ae 0xb841978a730452) (w 0xa428180a504ae 0x17f419c40258252 0xdc1158a7307fa 0x26ec0148509004a))))) (q (q (q (q (w 0xcbc094810b0d2a 0x26c4126825a804b 0x13c43b80e10272 0x16c4ce4029865e) (w 0x2c4c0c48add0162 0xc1978869078a 0x13e01288830ab2 0x143c4388add13e9)) (q (w 0x24402a859f0282 0x1b942ac804f076e 0x263434788771106 0x94197800f1376) (w 0x167c4f5404f870e 0x25ec0c78091078a 0x1f64347887701a2 0xcbc02787a305c2))) (q (q (w 0x3042001c0290006 0x17dc56e809f00b6 0x13e012832f0fb2 0x2b74058805b074d) (w 0x156402787a3131a 0x21a443b88831626 0xc04583b5077e 0xe012832f0052)) (q (w 0x4f409c805b0a25 0x203455f8d1f0053 0x8a401284cf065e 0x432027c003044a) (w 0x35404887a30962 0xcbc406823914da 0x8a4112804f00ab 0x133c01440038006)))) (q (q (q (w 0x2afc68f832f004a 0xc64114880d00aa 0xe19780031366 0x28a400a8b970f45) (w 0x13e3018029865e 0xc081810710fa 0x40400a82388007 0x14bc0ad4055865e)) (q (w 0x131c09181bb0366 0x344258897b027a 0x1e8c17088770a1a 0xc1978101002a) (w 0x41c027401580aa 0x21da00ac0150206 0x41c0d98c210a1a 0xc19781010052))) (q (q (w 0xe43e8015000a 0x5604081850c29 0x3074062818f0631 0xa6007808b0cf2) (w 0x244c2e086550901 0x63c06286830b52 0x143c014831d0446 0x184220843f0886)) (q (w 0x33c00a8139027a 0x41c04082d5000a 0x29d409e40158652 0xc7411985f68053) (w 0x8bc489404f8632 0x4e409e80510a1e 0xca416a82fb156a 0x560c48015020e)))))) (q (q (q (q (q (w 0x5402ac0db1a6d 0x13c02a82fa802b 0x22c19482d5002a 0x167c0e64015820e) (w 0x14f455984cc809f 0x178a02dc50d03da 0x2cd441440618852 0x1594298859c813f)) (q (w 0x1be40da83f2814b 0x31629a8a2c8163 0x33e38480eb0ef1 0x2182080c1950ae1) (w 0x25a2083c0e903f6 0x40621386470202 0xb541948b351511 0x43642588630217))) (q (q (w 0x142c03d842b1a4d 0x1bb42434123894a 0x269c06784828253 0x169c38640cf864e) (w 0x33e59a80ce825f 0x4e62f384330f55 0x216c16a8a871015 0x15dc3798b1a82b7)) (q (w 0x165a0d9cb131016 0x14f428586f3094a 0x258a0ddc5550ab2 0x10ca0e1c80b166a) (w 0x71611685ab0bce 0x216c43182d50385 0xbc40541cd9096 0x5e60bc84cc805f)))) (q (q (q (w 0x88e29e850b14fe 0x1a7c1088409089d 0x202a114c06b0d3a 0x2aca117cb0712ee) (w 0x1db4119cccd12a2 0x33c114822f0a6a 0x56c0e682ef05e6 0x8a6425885b10c6)) (q (w 0xb5434484af045d 0x8a40ed815b05de 0x212c42d8863039a 0x10242268af88453) (w 0x8be33f869d0d3e 0x13bc29582330995 0xd440eb82230346 0x1ce42d881b3109e))) (q (q (w 0x13d434c87950f3a 0x17b4432885d0dc2 0x17dc3478695061e 0xbbc11782290cf2) (w 0xb540ad81cd05e6 0x218c067882d0fd6 0x2144425885b021a 0xb542a68860819f)) (q (w 0x56e59a86be821b 0x6a40ad854b1015 0x70a0adc84b10b6 0x216c16a815b03b6) (w 0x151c57c415b9096 0x18e031880a8353 0x216c344810d02b6 0x14f2086c84b05aa))))) (q (q (q (q (w 0x2184666852b0b96 0x16c40d9884f06d2 0x29343ca879d0e72 0x17ac42e810b0fd6) (w 0x1b8408685f70d2a 0x33c42b802f10ca 0xbe428884b10b6 0x19e442582d500c5)) (q (w 0xbe430885b005e 0x218c017806b10c1 0x2fc0458a9c805f 0x14fc4054063822a) (w 0xa5c14883d0819f 0x43627f8bda8217 0x1bbc14681b50b39 0x56e1868af8822b))) (q (q (w 0x6ce25685010201 0x216c4258aab1015 0x1ac2a6402f805e 0x70e2f88b3e836b) (w 0x1faa0e6c06b0d79 0x13fc286885d1252 0x33a0edc02f109a 0x37440540cf89ee)) (q (w 0x13f43f580dd96ce 0x33e06784f110ba 0x3054379806510c9 0x8a6017884d0976) (w 0x37442e886310c2 0x8be1e082fc81bb 0x3043bc81df0ffd 0x14a44ad8037037a)))) (q (q (q (w 0x10bc28b856d0d1a 0x12bc20a802f01ba 0x1bc436a41bd8d4a 0x25fc61a838710a2) (w 0x212a0efc02f109a 0x169c0b7823385b2 0x1d0420f8aee8473 0x213c0b781df085a)) (q (w 0x8e43bc88550182 0x12bc2b28529019e 0x13fc42e80fb0d4a 0x213406e87eb08e6) (w 0x12ec43140c1805e 0x5be2f58a4d0dba 0x18640b781db0f29 0x1fac23981bd0182))) (q (q (w 0x1e52060c41501ba 0x3ec20f816f18d2 0x213430c868d10ba 0x29fc42541bd805e) (w 0x1de20edc4af0b4e 0x76c34480bd0466 0x1a9406084c1037a 0x105406e87eb019e)) (q (w 0x8a443140bd895e 0x20b44d1884a8183 0x6f6526863d0bd6 0x10d40e980430589) (w 0x51420e834b1426 0xa542aa852909ce 0x1b1c36480f102c6 0x1ce438d83071936))))))) (q (q (q (q (q (w 0x1e543ce89550e8a 0x30442e8853037a 0x10e017884d073e 0x10c0e9c6dd0975) (w 0x234442788630087 0x10c42741db8d02 0x1a242d986bf06d2 0x33c0ed886300d6)) (q (w 0x105420180dd0fd6 0x10e05e8865095e 0x13642b186df1129 0x5140b787cd0f2a) (w 0x12bc2178749068e 0xe7c060885d0c12 0x3743f5802f109a 0x3041ac8ccc8183))) (q (q (w 0x74c0de879f0cea 0x3332060c0dd0fd6 0x2194060884f06d2 0x218c0218675017a) (w 0xb8c3444043995a 0xf040ad40bd8b4e 0x132c34184b1095e 0x212c021880b01d2)) (q (w 0xd6417a83528087 0x19f435886c1073e 0x29fc484847b05b2 0x43427f84c70276) (w 0x10c43040c1895a 0x232c31b82fc819f 0x6441f8410d8996 0x12b428188d68277)))) (q (q (q (w 0x219455b8862828b 0x2134280885d00ca 0x56e42d850b005e 0x3720b7c7bb0811) (w 0x80410e40dd8a96 0x2e2c021833d10ae 0x3a406e8861163a 0xbc1e5884b06fe)) (q (w 0x218c405885b0a96 0x10e1c8895c805f 0x1e206ec50b04c9 0x13fc26340798dda) (w 0x18240d94191895a 0x21041b386d6837b 0x13220e9c08b0762 0x1cba0edc40f01d6))) (q (q (w 0x15e19980e300ae 0x6f20efc6f7159d 0x12b405c821d80da 0x21440ad880a8453) (w 0x41c425415b805e 0x21441b9815b1016 0x146c54c4107805e 0x2e421381bd0c12)) (q (w 0x6a20adc4ad075e 0x2c1c35d86c10d3a 0x6a601788510dea 0x6a42338535019d) (w 0x218c017885106e2 0x216c425810710ae 0x33e4648cd0805f 0x2302083c4ad0a2d))))) (q (q (q (q (w 0x25dc465865f047e 0x152c340868705b6 0x23020d4c0e91572 0x6a60d489630402) (w 0x9b423e895113f1 0x1a845ab806b0d3e 0x6f6016854b0cfe 0x25dc23d85bf0831)) (q (w 0x5da0dec02d037a 0x197c0138b39026a 0x258c5d882d905b6 0x10bc0d481bd16c6) (w 0x20c2013c0e90a96 0x9c3b684cb0cfe 0x9e435854b01d2 0x6a6350806b1155))) (q (q (w 0x7343608a2f13d1 0x4c1ff41bd8a96 0x2c743b684cb035a 0x6f20d6c54b162a) (w 0x152c37a8b0301d2 0x132c08384cc839b 0x258c16c865e820f 0x327465685bf029e)) (q (w 0x106c074823f035a 0x1ac4bb854b163a 0x10bc0e68026835b 0xdf41bb886a804f) (w 0x21e2013c027039b 0x3182119c86700ca 0x1bd424042398d3a 0x9e01388bb10ee)))) (q (q (q (w 0x239c37a89d71225 0x8fe45d8377004e 0x1bd411f81ad1181 0x1a7c20484ca835b) (w 0x21aa125c67f0d3a 0x2c0a0d6c1ad0dea 0x6b43b7824b01d2 0x21c20d6c23f0a96)) (q (w 0x22d437a81bd01d2 0x73411f8027035a 0x17dc3498060804f 0x4fa030c5ab045a) (w 0x12aa09ec13d18e2 0x6bc30940af815e 0x1ac2a28c18827f 0x6be27f8894835b))) (w 0x168c33589b70785 0xdec7850c32 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,85770430505015),(1,824257699197952065),(3,70126146961678702662951015),(4,128657491853445),(5,1139480531223371831),(6,15638241382),(8,128657491853459),(9,128657491853475),(10,824258248886706329),(12,10920940892388331929605),(13,572010484828979255),(14,574473397164648714003390202008),(16,8560320698771720708229),(17,9445732883617782431840),(18,100616656592982),(19,139099764924480),(20,628938828740449428253057400958),(23,1409068),(24,170428463505415),(25,1139514621720789050),(27,13423403111),(28,1148557007965921461),(29,10872832132),(30,1139516821146763288),(32,89464347790447414392070149),(33,1396176911742722095),(37,139103590424757),(38,14093889002891899527230),(39,76773873820419668957143137),(41,8449514104402369257605),(42,12147957909),(43,534854479687639169636777533585),(44,905332389907341457),(45,76472417146783704796004448),(46,633901772789754620306704113760),(47,900803498022609028),(48,1071974371340607590),(49,340321251180721301172892841599815923196050),(50,69825498636343),(52,1031427131153162397),(53,16980599013),(54,1139531116745236628),(55,5192925798573748424815567262957664),(58,106390194929471083826782225),(59,999917329072070758),(60,140203504885856),(61,8449568162992670687328),(62,1823983139865886726),(63,1058471819668267181),(66,1139536614974202025),(67,631424986016823653483358371992),(68,89464311009554755215458329),(70,100067035119783),(71,31434100636496944452255752),(72,11678236816),(73,1139538264443068604),(74,139103590645948),(76,5132034006641240828010319928516705),(77,479138842240240407300536357140569369280518),(78,9335160502266637869158),(79,103915996807212),(80,66499000599488435621961876),(81,633902378359559156679586947113),(82,77380661434344975260450912),(83,574464631308560197744541761685),(85,1144053402029072409),(86,1148532816898154592),(87,633897239908289924001361887329),(88,7121298997547969658976),(90,12617969311017995509779),(92,534855084482626399623435165798),(94,9224480048271284723875),(95,117658147291287),(96,4828459826667067251975271470651340763095851063),(98,1139531116745236676),(100,294105285288936106559319028288153299979883729609949190),(102,70124486763725866201800840),(103,609135718375319831090558361778),(106,959365687549337749),(108,68916741670855888258506900),(110,1031444725486919776),(111,9408979025752388968544),(114,9445732883618118344800),(118,76473228907113437369499811),(121,7971754517009027080008749750992900),(122,3300651863962746514136990435403236947538280452),(128,42207978878740724331364488897117339745),(130,9076770979995400216723),(131,66498779292607692693209185),(133,11806492728953674367023),(134,39383004309275765649627078342993133716),(135,1139548159443738805),(137,7859159751647628124313),(138,9408839397669386854496),(141,10330573032681254363156),(145,8449572673190710648928),(146,69218382699329952165290086),(147,8560320691627378376857),(148,1148555358362910816),(149,7859114700806605160595),(150,9335160511064274591925),(151,8449568162991865888931),(152,623987069653133492836201693281),(153,139102986395692),(155,609136625364764877852272533606),(156,559609653068653588497762025574),(157,139652943274081),(158,534850550051423518200377278596),(159,95668317429856),(161,64382421166437909448949856),(162,8191322759758336958614),(165,71335072925416768129892485),(170,633892403614634591978979000416),(172,340321750046937242369882306108242934333595),(173,35893517131680726056814531462898172001),(174,1144053408941981760),(177,1031442519617773607),(178,11437445232199628939305),(179,8449563652246419710105),(181,869294244891959449),(183,609136625069684537114636894310),(188,66498890031627179731992724),(189,9261296970277437530260),(190,17114816570),(191,7084401006900703100973),(192,16913195219),(193,125906229502054),(195,1004423127924121796),(198,968391031362732128),(200,990910129816895584),(201,117112149655684),(206,15089873537195483340806),(210,954868682642497577),(211,1139548157631758516),(212,16980598842),(213,810742502202318995),(214,1139536611417235552),(215,68625756527886999768176113346253643831),(217,628947896938628286511726772321),(218,9335160512713541959782),(219,9445795941159391469737),(221,9335011878527105228887),(222,9445881521099062968422),(223,88521223315552),(224,106113677893728),(225,10920801276951391404057),(226,968384433085505638),(227,106113677860960),(228,633885753526385422555801624713),(231,7084274890716094791777),(232,10920940892388331905032),(233,633902378359559148433317421153),(237,7969952822025367494789),(238,1031423831812808851),(239,9335011878531535175776),(240,17248616520),(241,125359560679527),(244,89464347821974261319671843),(245,9445872482560639459506),(246,1139527813981954144),(252,475425801314538005363451691156),(253,69218973125754596944683156),(260,93699720981945936117219383),(262,9445723876418326364256),(263,14227914848),(265,140754468429981),(266,3383639),(268,95668317397088),(270,5152358502277330008620602806288481),(273,76472417308923737345785952),(275,140199075274854),(276,42208120850655887430619996884168392801),(277,100616656707686),(278,100616522457190),(279,69218788545712873377267858),(280,819752450236145826),(281,963870387896049761),(282,819750800901554279),(284,1153060608600219836),(285,9335038906723684483168),(288,1540340480276627543),(297,99517145063468),(308,1031423832081375395),(312,1153061709118423142),(316,584378427639960483573290868876),(318,50516667690580357299973053040809869320),(320,69218862436267560658968708),(321,1031441426414936227),(322,9445602264933595226208),(324,1031445275377049801),(329,115464000905005951101657135),(333,819752450236145829),(335,77380624464303882124263527),(336,125357748953229),(337,9445791439210440949862),(338,58337681405930114869600409),(343,49183545469678380495379195807093956631),(344,1148536116775272544),(347,1153060608197271733),(348,732891939128577146498091982856),(349,1135013221520285849),(350,842268249416818790),(354,163424709612943488351884935172),(357,69219342060636069860417682),(359,9335119974269178806296),(361,6936804533563036999813),(371,77380587633863379367034982),(372,8707705475438841536675),(376,1783450743219552262),(389,999917878962077875),(399,1751925545827958790),(400,76473007658781140608852116),(406,7121267469050499432550),(411,76472528043437973946138720),(415,1144045712696524903),(422,70730204146705235658997925),(427,9224227823599723126931),(432,12685107244),(438,450664884761036087379555975316),(442,1765436344710070278),(447,139100905775148),(453,96718788228420168709431337),(454,9224480046622621212819),(459,14093889002892301967407),(461,1396148323769245737),(464,1841997538375368710),(465,14093889002891899265055),(466,9224389965831564861542),(469,1139540463868788838),(477,140200551866512),(478,1031424932129874068),(480,1031440325292630162),(483,574473397201542202148795498592),(495,206723018825824),(497,8560320698775345209508),(500,14610114065644726198278),(501,108314177724565),(509,108312768168068),(510,109412279795844),(511,116009349562500),(512,124805442584708),(515,178125984538628),(516,1053962173867958469),(517,633902075611577389165680140391),(520,8707894637617837539461),(523,11437553339481406758953),(524,1026932878649892996),(525,9335178527111715979421),(528,179226167279687),(530,179227241136199),(531,118210990497894),(532,14362935495),(533,14362927207),(534,15369789542),(537,8560307181928007909478),(546,125908309811240),(547,16980484314),(548,15705260236),(549,65592084914379326806704292),(551,9335183021914646159493),(552,8449505101601697841284),(554,65289853441459620326613142),(555,9335124483916388761769),(556,112710814679172),(559,9334908288042853114009),(560,1139540462862303419),(561,120407396073604),(562,129203489095812),(564,8707894648615839637667),(567,106390194929471083827011616),(569,990912329042010260),(571,1153052362061488304),(572,139103926198368),(576,17181606069),(577,846777347407683732),(578,8707854107422362206348),(579,9445881521097653338208),(580,31132533358964879061712921),(581,941364485729673313),(582,8449563654995400106137),(585,89464348038147043567673352),(586,7859182273494592667801),(588,2576128492272047016320048250077190),(590,1612349146650828841),(591,1513254010118275088),(592,5192928284428645702608016933298272),(593,14027432032),(594,14027399264),(595,1153060607593242805),(596,14026940512),(597,941364485729419361),(603,140204712616093),(604,1153060607593251003),(605,140754468774108),(606,55617340025843423485517960),(618,8560320693827207323829),(619,9445872502351244664958),(621,9076770979996407218326),(623,999917878962077846),(624,999917878961954963),(626,15906676954),(629,10921215660898096848934),(631,871548477969045276132028710937),(636,84628386370172851560062996),(639,119311441764448),(642,1139536611954204835),(643,119311441272928),(645,119311307448416),(646,119311307055200),(651,977398780306587745),(653,9076793500193768792262),(656,8449613191292363579547),(657,8154447287659701805158),(659,626472017155079312757448999058),(663,121510733455456),(664,139103053766752),(665,121510732996704),(669,121510330736736),(670,139103053717600),(671,121510330343520),(672,139103053652064),(673,138553297838176),(674,139103053258848),(676,1135012671697289277),(678,9224480048271284650086),(679,954863738464608409),(683,10920801280799883427865),(685,619035913036677177452637946002),(686,138550613131413),(689,122610245099616),(690,140202699612256),(691,140202699579488),(692,9445872506202756702389),(693,97020097382142339266691097),(696,1144036915529629793),(697,1144036915261194337),(699,16980353120),(700,8560320677882140926100),(701,38689426549713732821688361),(707,122610379333728),(708,122610379268192),(709,141302211256416),(710,9445872513898666959005),(711,121510599204960),(712,141302076940384),(714,119311038685280),(715,9445732885817342951520),(716,8191345279406278180960),(717,9445732885817342558304),(718,9445732885816805687392),(720,9445723876418527690848),(721,17114718310),(724,9076870068534930620518),(725,15235047526),(727,1135007721545449496),(728,3514721),(730,626472017155182905445623824486),(731,9445872497403912102051),(732,1148545463496261734),(748,1031427131354554541),(749,131404995551334),(750,9076843043636752203878),(751,9076870068534930358374),(752,1071984267951915110),(754,8154447272264659714180),(755,15638012006),(762,128108474212454),(763,16577388646),(764,128108473950310),(765,1049464070926041191),(766,15637749862),(772,16577650790),(774,1031448573777617060),(776,1139532216055037976),(780,17114783846),(782,1396146123604959251),(785,2097364),(791,16040943718),(794,1062977070777671843),(798,1693423833534767129),(799,1648378493627318318),(800,1648386740300103726),(801,16040452198),(803,7969961829224621981798),(804,1031442525658071142),(807,8377244302933504334685852137906231),(808,70125667499472766603804774),(809,1139536611954286761),(812,3300858780900046853081017605382643974089809958),(813,1139541013557887156),(814,109962437927015),(815,8117526748223207784580),(819,7822284269647817392169),(825,8032626523360409320044445011615750),(829,8634121187518869840077),(837,1031441426146426982),(840,1071984266945257574),(843,9445872513899808071776),(854,628949711360244752949959606404),(869,1058473471150301353),(875,1153061708313116862),(876,7933059333877948137574),(877,76472528043433025674084376),(881,122608030015634),(884,141304359002208),(886,17249067104),(888,141304358510688),(889,17249050720),(891,141304224292960),(892,17248559200),(893,14351864145614343290884),(896,14647012050793696116740),(898,316938946591980946557893869593),(900,959370087072440467),(901,564567156693471053442960220256),(903,3481897),(904,3547417),(905,7969961824275611672678),(906,9224389968582357172326),(907,139654956556414),(908,3481959),(909,3514697),(910,1031423831544315944),(914,3219739),(915,71032730632416633300484259),(916,8449577176790941769861),(917,7859159753297432445061),(920,1062975417483559014),(921,3547433),(922,66498742336053757865033856),(924,3383679),(926,3449143),(929,3547447),(930,3383611),(931,3416379),(932,3547451),(935,96718788228420168709496880),(936,3547457),(939,3252549),(940,3252551),(942,487301631483995552752106627066691789651974),(944,3514711),(945,1139511323186667673),(950,1139531116543770772),(958,9224480046622352777363),(960,756693807639068712),(961,3383655),(968,125355198398596),(969,89070912028804),(972,7859159753297432518812),(976,963859390498111574),(977,98966919331972),(978,139103590449254),(979,6678464537692285845544),(980,140204712640614),(981,7896035226495378194534),(986,129757741351014),(988,116559105376388),(989,1108014716520022118),(990,1135006623242428562),(991,959379432719794325),(992,20805238791),(993,69218936178212807294337126),(994,1523770),(996,950371684984594581),(998,1139532766214004890),(999,846777347407552660),(1001,138549337931908),(1003,77380661420849019315822694),(1006,74357387276285060783947878),(1009,7933045818130055766118),(1010,4990039799489383772207118158020710),(1019,117661167190105),(1021,824258248618221716),(1023,140203101831270),(1024,125909316288644),(1038,128657491853468),(1043,71335183677954748686180505),(1052,567034573368836689217998438464),(1054,1139540462862295213),(1056,9445881521099197046974),(1059,8560262138234951311496),(1068,1139540462862295221),(1071,69218862391235961693569126),(1079,990909029164671124),(1082,869294245227552916),(1085,1062975420436652134),(1090,139101107363904),(1092,1130522268021588116),(1095,1139548159443697708),(1098,8377170021392622506956550096511031),(1102,99517815881786),(1105,139103926198485),(1107,9445804950007443751057),(1113,1031430429688012966),(1116,16913350877),(1119,8449631219985866236036),(1121,837769594772398143),(1124,1130529414847176891),(1125,1067470223769706644),(1130,846776247359135892),(1131,8191327264458147430550),(1133,109961364119641),(1135,75566313294082264026914918),(1136,1139548708729856096),(1138,8449599696438547783828),(1147,1540287703718486089),(1149,15906676780),(1151,76473007667795487293243494),(1153,8560230603689764896913),(1154,1139536614101950566),(1158,990910679573217413),(1160,8707894644217054699652),(1171,33249297426078882108588054),(1173,8449478083853700997289),(1176,140204713017564),(1182,13208364209916567019561),(1183,1044961021390299300),(1186,3080348),(1187,9224480046622621261971),(1188,108314177724548),(1192,1026915284316102803),(1193,75564800543957035869487248),(1194,3383607),(1196,4722938491703327645734),(1203,990910679572750483),(1204,9076798002144061595846),(1205,9335178530960543293484),(1206,89464311009550906924777497),(1207,71335183677961896250147016),(1208,1157564200911634496),(1209,3449175),(1210,14647376859956772913156),(1212,9076798002144061595798),(1214,8449599696438547857613),(1215,1396163717401862169),(1219,97021019962570644346355767),(1220,3449209),(1221,14295441557),(1226,9335106469518751998149),(1227,9445872513899338105005),(1228,869298094323474579),(1229,846777897163366547),(1231,9408839395470833500310),(1232,140754468954238),(1233,1139536611954204774),(1234,1031427681110368419),(1235,846777897163497635),(1242,9224227823600461521050),(1243,12953460894),(1246,8560320698775009566884),(1247,16845856894),(1248,954866487243645081),(1249,38689463546787970540765216),(1250,1031433178601300070),(1251,9076870068531105128550),(1252,1153061709319864540),(1254,77380587633865029775368294),(1255,8707894635969509474406),(1257,1139536614974136489),(1258,46527969795707083714686640330471841800),(1259,1153060608197337276),(1260,1139510223138218132),(1261,1108014716520284262),(1263,1153060606989271211),(1266,8560118009301034098824),(1268,9445872513898264404125),(1273,1139536614504374429),(1274,14093889002891899494462),(1275,9335025397028340801693),(1277,56826413405896539013374007),(1279,9371810715761507786807),(1280,139104127287360),(1282,1135009365041324077),(1284,69218862391245859177250918),(1286,8707908163813708046537),(1287,1396185707433091094),(1288,141304224448608),(1290,140204712886460),(1291,959355791340617860),(1293,131403519107230),(1294,1153060607123529885),(1297,8449581680390569140357),(1298,8707921674611717644457),(1299,129208187396292),(1300,11879653534),(1301,1693406791104733225),(1304,140200551833744),(1306,9445872505653202387046),(1307,1153060609606852828),(1308,8560320698775009304709),(1311,9445872513898734166197),(1312,1148557009039663285),(1314,69218973125745250625945748),(1315,959382182840967301),(1316,1396172513494884393),(1318,1693423835615404057),(1320,1139536613565079654),(1321,1130524467246309524),(1322,8560320698774203957381),(1324,96718788372538105765789721),(1325,66498890031626628634001540),(1328,1153060608398893244),(1329,8560118009301034123397),(1332,84628054328766330044620820),(1333,9076626847213795401767),(1336,1135008273113710738),(1339,106114550341785),(1341,8449455562006669402260),(1344,1053944579265757355),(1346,75566940577960761782321298),(1348,7859159753297432559769),(1350,65289853454972069885542548),(1352,76473229105300961589108937),(1353,812120101421584147896101838865),(1355,70126147164364328548991108),(1356,990910129817329812),(1359,842272647731814548),(1362,1062975421309165769),(1363,109961968525449),(1365,959372835784401053),(1366,1139538264443068597),(1367,8707908163813707686021),(1368,9224389968582155886770),(1369,108312969625746),(1371,1148557007496159389),(1374,819750800968704165),(1376,1396220894757969961),(1377,1144053408405110880),(1378,1720506457886023742),(1380,9445872513898264363104),(1382,8560262142083443769353),(1387,130307497607301),(1388,9445881518899032973502),(1389,77380661420849021799030880),(1391,8744815141316982169778),(1392,9224227824150619988131),(1393,8449410519962276364451),(1394,990910129817165977),(1396,837755296960454701),(1398,89464347821972611783745544),(1400,1400667868462891030),(1401,125357748199527),(1402,1153060608197492862),(1403,1139548708125474840),(1405,1135006623913361540),(1406,846777897163530403),(1407,9445872493555621273726),(1408,128657491853492),(1409,1153060607593250996),(1410,139104127631578),(1412,84628386437713650757304337),(1414,1153060607593193645),(1416,12953501750),(1417,14093884482798926438459),(1419,1031427131153162388),(1421,9445872513898734067869),(1422,1139539913710731452),(1424,9335178530960543539357),(1425,14093889002891697987643),(1426,1126015367845797990),(1427,96718788228421267012919313),(1428,64987621946024667106189460),(1429,141304223744064),(1430,10921269685947455553572),(1432,139103590187110),(1434,139100905971756),(1435,99516675235989),(1436,58035376132517817715196052),(1437,869298094457921684),(1438,9335083942723179487385),(1440,96718788507646094385455145),(1441,140754468823228),(1442,84628054292737532555853841),(1443,869298094457921700),(1444,139105066909876),(1445,16980484252),(1446,16980484140),(1447,16980484276),(1448,1139541012483932224),(1449,89464347776934416151093256),(1450,77075773324007489383063655),(1453,1139514621721509912),(1454,138554170360012),(1455,129208187396260),(1459,990910129816936596),(1463,116561655046169),(1465,14905257468874591666192),(1466,14093889002892771680311),(1467,628950012743284556450109833364),(1469,792320314347832161332831264793),(1470,71946574860353840919886549875855400968),(1471,8707894644217054699668),(1474,815246651317002387),(1476,15200693613227263098912),(1478,3800421132487614578713),(1485,9076816018191502762162),(1488,2941239),(1489,33249297426078882578489385),(1490,1153060606586658973),(1491,96718751479049958346686489),(1492,128654404575399),(1496,990910679572963476),(1497,7859258841836089974932),(1500,8449478083853298245780),(1503,31133086873886977576738838),(1506,1144036915530088609),(1510,96718788372538105765691417),(1511,1153060607526346940),(1512,1139541012484030620),(1514,8449455562006669271173),(1517,990910679707459780),(1518,9224480051020600803506),(1520,1932095923094741014),(1521,633901773896685379813031510194),(1522,846776247694557221),(1523,1135007166018084923),(1525,8597047531194147020952),(1528,1112507869512106132),(1529,1031449121452834983),(1532,8377244298097395597140238956683302),(1547,9224371956933029175443),(1549,16845996219),(1556,1135024757532729367),(1558,8117540287063193264261),(1559,7084364974254185283648),(1560,9445872506202085826686),(1562,11437373174605591011353),(1565,9224480046622017282231),(1566,1139515171880214682),(1567,38085258972452033805811718),(1568,1612345297286537254),(1572,8449437547608025669768),(1575,812120101421584147895967424520),(1577,1062977070777917636),(1578,1860038329056813126),(1579,564567156693471053444235296900),(1582,9445872506201146138781),(1589,3800421132487614603289),(1590,8449581680390569533588),(1597,1144039661892018239),(1598,1153060609606901948),(1604,1148547112495489214),(1605,1153060608600146108),(1607,8449455562006669320340),(1609,8449599694786998206597),(1612,846779546632364180),(1613,1396185707433091110),(1615,4722830401464919580713),(1616,1153060609606656188),(1617,9224480048271284650147),(1619,9445881522747860492493),(1622,1053968221517553861),(1624,125357748199465),(1628,6789217068525211033733),(1629,15705284821),(1638,1139548160047939772),(1645,128658163056844),(1647,1053962173263577112),(1648,1139528917520195737),(1650,8707894651364685750405),(1658,140204578537635),(1677,837768498280669245),(1683,8449581680390435315910),(1693,96718788228420167769858080),(1696,945862359314350732881200603201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11220e6c4ff12d1 0x1a5c11fc69d0d3e 0x1c0407f82f08497 0x209437a8a1c81ff) (w 0x9364608913125a 0x6ba12bc7171055 0x1cac3c941af895a 0x8dc4d387090f4e)) (q (w 0x97630d865a84b7 0xe2a12fca310da9 0x986159821f0ad6 0x496092822b0fc9) (w 0x1ec2132c06b05cd 0x158407c86c917c2 0x10ec2cb40f989ea 0x1a342b386e912d2))) (q (q (w 0x172136c53d17b6 0x12b425285970ac6 0x21c4440805d8a7a 0x13d443c887709fa) (w 0x220437984e909f6 0xe7c1a2428d89f6 0x2d742a2881c8523 0xa542a08542852b)) (q (w 0x3ac25f8130852b 0x2a44f282348263 0x11dc25589030106 0x7f401740a98ce2) (w 0xa7603589968533 0x178215fc5ab0801 0x23b448e84270b46 0xb062f885e90ffe)))) (q (q (q (w 0xb1e2dc867d0379 0xb264788649123d 0x4c004801107f9 0x12bc23f8a8485cf) (w 0x31b447286870962 0x7d60fa802e85e7 0xf1a17ac9f3005d 0x10a42f0430d8a16)) (q (w 0xc463dd862f0c12 0x117415184a512dd 0x10cc48f4313885a 0x85c2f488f1085a) (w 0x17a455682210be2 0x2f8c29c8b4a862b 0x1bd41b88a3f0d76 0x19f434285e1125a))) (q (q (w 0x24743048433084e 0x8842f483151962 0x10b443e4315842e 0x247218bc5e90bba) (w 0xb2218cccb1084e 0xc6418b40938126 0x24e2f885e90126 0xb2649683771049)) (q (w 0x192448f83771041 0x1e944ca8264862f 0x23c437a831d8976 0x24c16487bb062e) (w 0x85c11085f10bd2 0x182443c4093862a 0x24e11083150126 0x23a448f89050ccd))))) (q (q (q (q (w 0x14d41758ccc862b 0x199c65688710e2a 0x23c40358b310f4a 0xc5430486490f76) (w 0xbae2f885e9085a 0x244c0c685010451 0xbac658891d125a 0xc0404981170582)) (q (w 0x242049c2170442 0x1e440848051108e 0x41432885ab0c86 0x142430484330bc2) (w 0x32c4401891d0632 0x1df422840518bd2 0x2cc43d2802d10e2 0x19242ee88f100d6))) (q (q (w 0x243a082c42d0c12 0x414474891f120a 0x88410b809300a2 0x95a028c5f10bd2) (w 0x16e402886f300ca 0x88421682170bd2 0x194186820e8127 0xc4c23c41099266)) (q (w 0x103425d862500ca 0x16e402882570f4a 0x88421682170bd2 0x16e402882370212) (w 0x88421682170bd2 0x1be418686668213 0x424049893300ca 0x17a410b82370b72)))) (q (q (q (w 0x24e110842d00a2 0x18bc03286f30639 0x10a42dc85e111e6 0x17a410b809311e2) (w 0x10b402884cf0be2 0x1bbc3eb40938442 0x31543a541098c32 0x13b4372835907a2)) (q (w 0x155428c85650d7a 0xb1c1388387088e 0x230449686e70f52 0x19f42f0841d0212) (w 0x88410b85b90b46 0x32c4028823d0bd2 0x3a400041098126 0x8f6239887d041f))) (q (q (w 0x131c266867902dd 0x85c11e887d041e 0x244c28585e90442 0x42449780651962) (w 0x20b7c0510126 0x244c0b780650a7e 0x1440498109125e 0x21f416b81ea80a3)) (q (w 0x2032049c92d0dea 0x22040d187ed19c2 0x1b9c0de410990ee 0x24c20b7c69b169e) (w 0xc43341bd8a8e 0x14f425d887c8007 0x1a6436e86e51102 0x22042f4816e83d7)))))) (q (q (q (q (q (w 0x28940de8b0082df 0x21f437388771862 0x17ac5a7882f10e2 0x2204361816f0bda) (w 0x10ac02c807282df 0x333414484cb02d2 0x21ec0358547090a 0xd5a02cc40d0c4a)) (q (w 0xe04045819704ea 0xa2406a8c170ae6 0x2c0429a876d199a 0x7f410187a300b2) (w 0x314c2e485a7105e 0x103455285ed144e 0x189403585e910f6 0x346c3278b8880b3))) (q (q (w 0x42438a82e510d2 0x2c1ca88790c12 0x1e8c0c988df10ce 0x20bc4e98aaf03e2) (w 0x17ac2f8842d1662 0x17a41e5805910e2 0x1ac43b88830dc2 0x1a5a005c87d0c4a)) (q (w 0x21dc312800b0de6 0x5bc440887d00d6 0x2c0f588768017 0x329c6188b008017) (w 0x220443b8b4f00b3 0x162039c6c310fa 0x14f435f40598d86 0x30c05d84ca81ab)))) (q (q (q (w 0xc3c128833c8187 0x4261378ae115c6 0x5a6285853d18ad 0x1fb20b7c6110ff9) (w 0x2560b7809516b6 0x64c21487dd025d 0xba097c4ad0962 0x1bcc51b416f961a)) (q (w 0x1ff429e8803032f 0x7ac035880283d7 0x25440141eb900a 0x17d452a4095900a) (w 0x81c01741f18416 0x80e3158cde83fb 0x200a107c5450fcd 0x1bcc34d820f146e))) (q (q (w 0x8f62d28aa4841f 0x1f9c57b86f51749 0x4b40f1835484a3 0xb3c35d412d85ae) (w 0x1bd41b882511942 0x43c29c87e684eb 0x323a087c27504a2 0xe843b5425185b2)) (q (w 0x43e087880484eb 0x1e243a180fb0611 0xb1e3c1893c8583 0x111a167c5ed0f2a) (w 0x24bc01c8a410a6a 0x1b9436f82eb9182 0x1a64496887d1226 0xc362f684fb059e))))) (q (q (q (q (w 0xe7c060826d125d 0x129c52484ff0f8a 0xb0429e8743123a 0x21f449e89130f12) (w 0x17b434c86dd125a 0x1e0c24e40c18442 0x2474379805c84db 0x176496891311da)) (q (w 0x30427484fd09ea 0x254186826d0f2a 0x289c29d8b5c8183 0x180420680dd0512) (w 0x65a186c8f1123e 0xc3e29e819780d6 0x15dc25d430d861a 0x245c18ac6f30627))) (q (q (w 0x1cb218bc4fd061a 0x188a18cc5ed058e 0xcbe48b832b8de6 0xbc33a85211369) (w 0xabc3e284e311ae 0xc2464d838701e2 0x22043c487431492 0xac427f8933127a)) (q (w 0xc6446e891f095a 0xdc2f68221012a 0x304197830d085e 0xac6060832f061e) (w 0x1a6443b86dd0901 0xc3e03e8b72861b 0x8842f682c10ba5 0x1e543c185d28583)))) (q (q (q (w 0x220c02c88808673 0x171c34285a506da 0x2c2462780c70806 0x8dc01788fb061e) (w 0xfdc21a40598092 0x79c02c82af07f2 0x1244b68089051e 0x16607b82210602)) (q (w 0x189415b88850d75 0x2d3c11e408980d6 0x574044887100e6 0x139431a813081ef) (w 0x31b456c80d701d2 0xa2434685010c02 0x220449988f1095a 0xe1c02c80f7123e))) (q (q (w 0x1c6c3e08a490612 0x1e243c387110e86 0x24f436e86e50dbe 0xc64167830d0d32) (w 0x30416082b109f6 0x8842f68301012a 0x136c636803680b3 0x3de28184ad0d1a)) (q (w 0x10345bf818709c9 0x155447b88f10a1e 0x38c07b891f0cb2 0x245c44089330666) (w 0x21e2098c5ed118a 0x21042aa887111ee 0x16943228c89154a 0x220c0398b4f10d6))))))) (q (q (q (q (q (q (w 0x4c4035808910ee 0xbac48940738442 0x3c4039892d10fa 0x1d845248309070e) (w 0x1b7c3c487870e86 0x1a6449e86dd0dca 0xc6402c82210bda 0x6c450d81d28113)) (q (w 0xccc1f783ed14ee 0x1a6c37583710072 0xa940f38b2c8073 0x222098c36f02d6) (w 0x22611085ed0672 0x24744968ce11049 0xa2448b415d9226 0x247a0c3c91f11e2))) (q (q (w 0x61a0d8c921096e 0x15542c0852b199a 0x25140ae81b109be 0x19cc1ac87c5137e) (w 0x1e243c187510f2a 0xe5437284e9093a 0x6743ac841d0712 0xe842f682b9012e)) (q (w 0x16407880350722 0x13b4210875f0726 0x1dea01ac08909ee 0x24f204bc5ed058e) (w 0x6762f6873f0e32 0xc243c487330069 0x25c11085ed127a 0x209c48c4035833a)))) (q (q (q (w 0x78437386011106 0x84c4a240978c4a 0x1b9c04b892e8363 0x38c07b40978362) (w 0x24b44408933122e 0x3c404b80f7923e 0x1e0c3ca87c50612 0xe541c480350bae)) (q (w 0x13dc02c82210bda 0x29240ce808909da 0x6745244035833a 0x220415d88c4812f) (w 0x12b451189108363 0x22ec45a88bd1402 0x45c0d8803d1182 0x24bc01c88c0807b))) (q (q (w 0x3dc595807310fa 0x3c401e87c5082e 0x31b201ec2210612 0x23c448b80e3095a) (w 0x1ce4968881123e 0x24f43c387610079 0x13a402c85ed0e5a 0xd404484ed09ee)) (q (w 0xd604b8387033a 0x38c54683c10991 0x9b401a403d8666 0x230404988aa806b) (w 0x23145008aa48113 0x1a5c3114093916a 0x3de01a86f31342 0x188c22380e30475))))) (q (q (q (q (w 0x16407b862510fa 0x22207bc0350de6 0x292464d8387072a 0x1e2429e87430976) (w 0x8842f6893d0c46 0x3dc044c0350de6 0x25c1ca893281ef 0x8320d8c0350dda)) (q (w 0x19143258b5d0432 0x131c23986790da6 0xd3c09541d38a1a 0x2efc3e982fd01e2) (w 0x19a427882730b7a 0x105427288f10c2e 0x38c48f80350246 0x162449682d700b2))) (q (q (w 0x1b4c36b867717e2 0x14bc29d8b5d0c8a 0x24cc0be88ad03a6 0x6c41c383950712) (w 0x16407180350a1a 0x23c420f8ba28257 0x17b4095892d0246 0x48e48b891f006a)) (q (w 0x79c01f83190489 0x14340718a450286 0xccc11085ed0902 0x48c46286f900b2) (w 0x3dc440892d006a 0x1a0c52388be81ef 0x1e603c8bdc8247 0x21a444186a70251)))) (q (q (q (w 0x25c0b28387072a 0x4a601a80f7033a 0x2202095c0350df1 0x11d458040898112) (w 0x166c01186a30d4a 0x2244418567090e 0x3dc2838097070e 0x4ac02c8035038e)) (q (w 0xc22044c12910d6 0x91c01f814101e2 0xc641c383f3055a 0x141c11085ed012e) (w 0xccc01a81c701ee 0x2512094c0590112 0xab412181e702d6 0xfd41b789448257))) (q (q (w 0x255438787950256 0x71c19981290e7e 0x16401a82210bda 0xe244ff41298112) (w 0x50609480970257 0x8e428f854502b1 0x30f425385691942 0x24cc4df84d706ca)) (q (w 0xd404b838705ae 0x24bc0a088af0112 0x5ae63e847882b3 0x231401984a70d42) (w 0x56404b83951136 0x22401a81290282 0x3c420e89268067 0x4a6346899f09ba)))))) (q (q (q (q (q (w 0x1074185851b00f1 0x17b439f87190bae 0x166c01184750442 0x1a3436882ab0432) (w 0x141c0198567090e 0x2b0401a805901ee 0x17b4094867f090e 0x159c02c85070442)) (q (w 0x8e01a80f70066 0x159c37481810251 0x3dc28382210bda 0xce0118059006a) (w 0xdc21786f300e5 0x88418480f109be 0xd407b8507099e 0x1e6011819d00b2))) (q (q (w 0x22ea094c0e30321 0x24644898395091a 0x22402c8129114a 0x162c07b8033012e) (w 0x8e011803500f2 0x4ac0e383330051 0xc2401180f11936 0x2240ce80970066)) (q (w 0x16401a80f70a0e 0x3ec41040238442 0x1bc446240298fce 0x2d4434b403392e2) (w 0x1a5a01ac8c50d36 0x1154440869b04ba 0x188c2868035038e 0xc2407885650066)))) (q (q (q (w 0x88464d80330dae 0xe1c011863902ca 0xd63ca89551492 0xd402cc2571265) (w 0x8843ca89551936 0x7044f48734806b 0x20ac37b89a11586 0x2adc39a40799266)) (q (w 0x2012044c1c10a8a 0x159c01480891852 0x1e603c80330dae 0xcc34d84871179) (w 0x1fc409588c501f6 0x8dc01a8079070e 0x5941a080230c72 0xe1c11083091936))) (q (q (w 0xce3ca89551492 0xd6022807516f9 0x231203ac3f90ba9 0x326c0b28b2b0dde) (w 0x1e6110879512aa 0x51c024827d0691 0x1c94229860b093e 0xdd461f87370ed2)) (q (w 0x11bc01a807d063e 0x8841ce87330b06 0x91439b80c8806b 0x46403e8375048e) (w 0x1b5c2aa80350342 0x18e430e84fb00f2 0x1e7c39987450046 0xe6c0b2879d0b62))))) (q (q (q (q (w 0xc043e083091936 0x2554524839d070e 0x1e543c180750066 0x201201ac5ed0442) (w 0x5943f887e7156e 0x1ff401a879512aa 0x12b45fc4035806a 0xd4055880680eb)) (q (w 0x8843ca89551936 0x255464d80351266 0x24ca01ac2210f2a 0x1e544aa8c9b0e2e) (w 0x255464d882b0442 0x21aa03cc2210f2a 0x26c2958b2b1636 0x45c64d879d0b62))) (q (q (w 0x1f04524839d006a 0x204c110839b0602 0x25540b288c50d36 0x22603c80330f2a) (w 0x2242aa8b2b0dad 0xe1c64d80230c72 0x59446282211492 0x22603c879512aa)) (q (w 0x13b445d8ce11179 0x59446288130112 0xd4019879512aa 0x208455b890e8113) (w 0x25e34d86eb1082 0x1a3411080750f29 0x1ccc0988879122e 0x255452483870f3e)))) (q (q (q (w 0x25c41482210f2a 0x8c31c84e909da 0x1e544aa8a49070e 0x4c444040758bda) (w 0xe1c3cf87331052 0x8843ca89551492 0x25e01a80890bda 0x14ac35e83771019)) (q (w 0x1bac36b85550136 0x8c31c869b0072 0x22403a8097022e 0xe74019803500f2) (w 0xe6c52487c1070e 0x1e744aa85b102ca 0xfea019c3010f2a 0x26644d2803d082a))) (q (q (w 0x69c01ac33302ce 0x76c3c8403980d6 0x125425682d9007b 0x244c48e88ed1332) (w 0xe6039803910fa 0x34430b81d708c9 0x31b45118b010b8e 0x12b42a385350d6e)) (q (w 0x1ac144840d0246 0x21dc43e887110f2 0x13b4039803906e2 0xe6274863909ee) (w 0x1ac29e8b4f0d71 0x1d644088770dee 0x3c401f81e7011d 0x38c22a8143148a)))))))) (q (q (q (q (q (q (q (w 0x1d41998371122e 0xb240e382210bda 0x244c071833680f3 0x1d2044c87d125a) (w 0xe403c8089006a 0x1fb201cc4e90046 0x13d418b4075851a 0x43c2f6869909f6)) (q (w 0x1e62f6869900ea 0x18f41b881df11d9 0x200c496891309f6 0x1a6401c807500f2) (w 0x17201cc5ed0066 0x13ec31e84f5062e 0x17b4019869909d2 0x1ff436d880480bb))) (q (q (w 0xc0403a833d00ba 0xcc34c84e9046e 0x57202ec0390bda 0xbc1bd89450642) (w 0xcc34c84ed0af6 0x1e602e80e30bda 0x230445a888503f5 0xe427480e300f2)) (q (w 0xcc34c84f700ba 0x2cf44a240798bda 0x13dc03c887d10e2 0x1742f680330d32) (w 0x14f40cb887c80f3 0x16c17e408980f2 0x23e071837b13b2 0x15ec46088851071)))) (q (q (q (w 0x38c5d8808f005e 0x1e429e81ed0112 0x17b4019869909d2 0x1ee203cc05d0072) (w 0x14c06d8b8513b2 0x284427b88e7128a 0x244c2bd802f040e 0x1e445d88770c46)) (q (w 0xe42f680330d32 0x13b4039405380ba 0x171a039c4e909ee 0x222403f8bf105e6) (w 0x81c071840d0246 0x247c1ef812880f3 0x1cc03c88f109e2 0x24b448b857b005e))) (q (q (w 0x17402988c51102 0xcc34c84e90072 0xfec26440338bda 0x259c48683fa8073) (w 0x14e28184ad17b6 0xbea02ec29d005d 0x1c9a039c20105ae 0x80452240798b5a)) (q (w 0x226174802e80ff 0xd42047c04516a5 0x1a3456d40978d42 0x28629c80a08137) (w 0xba055c379005d 0x7cc01740c9840a 0x3de319802e81b7 0xba087c27b0705))))) (q (q (q (q (w 0x1c401741198516 0x4a6143802e80e3 0x9da095c279005d 0x9ec108413184f6) (w 0x51e137802e8283 0xba0acc27f005d 0x9ac017415d8c42 0x5f64ec802e82cf)) (q (w 0x2ea20c0c27b1501 0xa0c017419784f6 0x68653d802e833b 0x346a0d3cb17005d) (w 0x15e401741b184f6 0x74e2ec802e838f 0xba0efc83d005d 0x16dc01741ed83f2))) (q (q (w 0x7e646a802e83e7 0xba0fdc27b0a91 0x9ec4a8407980f2 0x60e0c1802e840b) (w 0xba103c2bd005d 0xa04017421195fa 0x6ae13d81aa8427 0xba10cc27b0699)) (q (w 0x44c017423984d2 0x8ee672802e8227 0xba076c0ed005d 0x1e64017423d8a9e) (w 0x26613d8098848b 0xba123ca9f005d 0x6b4017406980d2 0x9e13d8026835b)))) (q (q (q (w 0xba031c27b00c5 0x3240c9402f8212 0x4260bc84c68193 0x3260fc80c905f9) (w 0x5e607580d70d59 0x32643780c90995 0x3de0fe80f70b8d 0x1a5a12bc60316bd)) (q (w 0x1122134c69b169a 0x6f63618c31037a 0x128c0728bc50b41 0x396486841908b6) (w 0x1312135c44b0b89 0x35c0d040e581ca 0x1a140d0426d85b6 0xc22137c0eb0476))) (q (q (w 0x122c33642738eba 0x1a74451816e84ef 0x244c5a68b350d76 0x207202ecb3500ba) (w 0xacc249416f8aca 0x9ee19484bc84f3 0x20a41b2816b094d 0x2f420b5c6dd0dca)) (q (w 0x285435d8ca10a32 0x153213ec6e704e2 0xd9413e427f896a 0x20ac00088208503) (w 0xa1e30c86090507 0x1b62140c6a10501 0x268c412428b895a 0x207c12d809f021e)))))) (q (q (q (q (q (w 0xa761b28828851f 0x96e40f825b051e 0x10cc2dc8283101d 0x75440c85e70272) (w 0x79c01d82bf0aae 0x326417b87e701d6 0xb5c14e8a890e12 0x25143cf8733103e)) (q (w 0x3ac01d4139856a 0x21ec40c428381ae 0x90c2f888251696 0xbe417d810f03ce) (w 0x207c10b822d0506 0xad44a2879f0e66 0x204c12d88090272 0x5bc138428f85aa))) (q (q (w 0x1a5c415862b0c36 0x1b7437286e11342 0x1d4440f83d11052 0x5be15a89450f3e) (w 0x186416a828f0635 0xe3c1c4882b101e 0x2044574816f070e 0x96c40488130272)) (q (w 0x4e404f82448273 0x238406a4139903e 0x207c03b882113ea 0xa0a06ac6c90aaa) (w 0x642103c247040e 0x80441242458aee 0x91e40f828305fa 0x9f41228ba71055)))) (q (q (q (w 0xe2461a88291042 0x1a0416b881115d2 0x1d443ca8955048e 0x207c14189450f3e) (w 0xc9c40783350fce 0x9143728a58848f 0x20441c48c351042 0x1e544aa881f06ca)) (q (w 0xd644a2879f0ea2 0x203c123882904b7 0xa0c19a83270fce 0xe3c4154247903e) (w 0x20a41b287a91022 0x204c1ac816f070e 0xe3c3d4882a84fb 0x2044574816f070e))) (q (q (w 0x65c12089da82df 0x208405f81bb0646 0x88c09d84fb00ee 0x1f9c2ab88190bce) (w 0xe5440785f70652 0x1e7c3998795042a 0xad440f8283128a 0x30f4140882b05ae)) (q (w 0x2fe123880902de 0x155c0d182231031 0xa0c4a2879f0e66 0x153406c4215903e) (w 0x2084256850300ee 0x203c032813b050e 0x8543f3845f00b6 0x25c61e80bf07aa))))) (q (q (q (q (w 0xad44a2879f0ea2 0x1a840b582811056 0x5bc16b82fd03ce 0x207c14182471012) (w 0x3640368100812f 0x208425685030a9a 0x16c4078065050e 0xf5410a87e70652)) (q (w 0x5ac0f38097070e 0xa0435082fd1056 0x1e7c3a8816f05ae 0xad440f8283128a) (w 0x9f441482471012 0x204c09c82471012 0x16c0c1882480b7 0xa1c370864e80b7))) (q (q (w 0x89c40788111056 0x207c19382070bfa 0x25e2d589450f2a 0x2fe40f809f0225) (w 0x13e41c780d51031 0x31c36e86f31056 0x2d340be805d142a 0x2044414809f1976)) (q (w 0x8b403c81e5028e 0x202405f87e7067a 0x207c40980db012e 0x1e7c38887950e72) (w 0xb642d58139128a 0x5bc414409780b6 0x195465d8858817f 0x18429389df0c5e)))) (q (q (q (w 0x440785f7074a 0x1a8441587151042 0x9f405f88290502 0x16ac007881f1026) (w 0x3e04b805b05b2 0xe543708ac5138d 0x89c407882b050e 0x3c40483270bfa)) (q (w 0x25143ca873900b6 0x3e40688130272 0x1b84414857715e9 0x20a202dc6dd0dca) (w 0x540274061862a 0x46a00acb5504f6 0x1bec178871f0196 0x23c5e680410e02))) (q (q (w 0x2cc00a87e709f6 0x1e4c10f821b007e 0x7dc10582430492 0x16c40a87b703ce) (w 0x1ccc388875100c2 0x17b440689450f3e 0x204c40482b5001e 0x1f9c1ac8b7a802b)) (q (w 0x202400a87fb05fa 0x1d44030805b077a 0xb5440989450f3e 0x183440c4015901a) (w 0x25143cf871109f2 0xa0c0fb85a7018e 0x207c07187e71026 0x332027c061101a))))))) (q (q (q (q (q (q (w 0x13c40483270c06 0x68c27d8121007e 0x31c07182830fce 0x1c44030881f002a) (w 0x204c40689450f3e 0x20242828828802b 0x203440f8283009e 0x96c32982fc807f)) (q (w 0x9ca027c2011052 0x2df40248045052e 0xad40118221179a 0x13ec02788090bda) (w 0x16c00787b70346 0x1e543c1895500c2 0x20344a2879f0ea2 0xfc00a880f1026))) (q (q (w 0x79c14e82fc809f 0x884408824305ae 0x3c2f682b502ca 0x1e7c399879512aa) (w 0x203c409880d128a 0x43a00ac03f002a 0xbfc03982fb0ca6 0x544048201066a)) (q (w 0x203401f804f0fce 0x180c04f81c6802b 0xbf201fc80d002a 0xcc40782d5013e) (w 0x20340fe81a71022 0x16c007803f1012 0x1a2201fc0151026 0xb54109819d19ea)))) (q (q (q (w 0x203434781fd0506 0x2032027c81f0476 0x13c030c5a70506 0x13e01f8015103e) (w 0x18601f8061103d 0xd84464802f0d11 0x1662017c1fd03a6 0x29a421c8199092e)) (q (w 0x1554404804909f2 0x20441c782390d92 0x1c4438d84fd005e 0x1e7c3ce88190e72) (w 0x130c26085e90f2a 0x25143f38403081a 0xb542e385c30426 0x20340fe80e30506))) (q (q (w 0x13c41580610476 0x54409805b103e 0x2042027c03f018e 0xbc20684c1112a) (w 0x12b42e385c305b2 0x20840fe80e30506 0x20ac0308001101a 0xfc00a805b103e)) (q (w 0x13c40789450f2a 0x1a3434440019026 0xb642d3819d19ea 0x3ac14180290426) (w 0xa64406881f01c6 0xcc1c48809060e 0xfc00a805b001e 0x203c4a2879512aa))))) (q (q (q (q (w 0x60008813009e 0x74c0448beb0c69 0x204440680e30506 0x5440f804f0002) (w 0x209400a88fb007e 0x3e04180568003 0x328a00ac4b10781 0xadc406402985b2)) (q (w 0x209441480010dea 0x20144bf891e8003 0xfe0e08000805f 0xa0a027c0e90001) (w 0x15e0f6833d0422 0x202dc37d0001 0x1ce26380618a7e 0x17dc46f8a39025d))) (q (q (w 0x27142fc822b085a 0x27e1bb8000812f 0xb2c06884b11765 0x1ac44740b3881a) (w 0x32e2c68000817f 0x2066c71d05f5 0xdf442440d586de 0x40c09e40d98002)) (q (w 0x31b400a812681b7 0x3c196401581c6 0x7c010400f85aa 0x186c498401f8d0a) (w 0x1f3422440218aee 0x18ac0c481cb02be 0x14f406f850d0b3a 0x1a6c37986231592)))) (q (q (q (w 0x4fc00041038042 0x18ac22480a5021f 0x40c04186f30042 0x40c0de86228207) (w 0xa52081c0210de6 0x55a052c59d014a 0x43a089c3650e16 0x40c37986d70c96)) (q (w 0x2963798021014a 0x40e5648b1b0225 0x298c42280c1112d 0x5fc19d816102d2) (w 0x63c04882a70206 0x199433086d70776 0x9a43e684af0cae 0x9c40aa8ac901be))) (q (q (w 0x163c51b84a90b2a 0x8422486f30d36 0x112404380a50946 0xdc2c784a30042) (w 0x1bcc13880a5094a 0x31ac47640878d36 0x298c48e8845112e 0x5fc19d816102d2)) (q (w 0x63c0488103054e 0x14a422440c19592 0x9a433286610182 0x55433c83bb01be) (w 0x18e404d86d10dae 0x16541388021010e 0x28dc25284a90946 0x1bcc34d80a50b1e)))))) (q (q (q (q (q (w 0x1a3c12f4087841e 0x1b5c32b89c88137 0x21c28686228183 0x1bcc05284a90136) (w 0xdfc00040878d36 0x2961b580008137 0x2c1404385871261 0x21e01080870aca)) (q (w 0x244a06fc5651609 0x1bcc66d85650942 0x189404380210d36 0x14c449840878c56) (w 0x842244103810e 0x150449841038206 0x24c2043c0870206 0x11e2081c02108f2))) (q (q (w 0x2b4060410f8042 0x43c04386f3022a 0x86010810301be 0x27c37982950d81) (w 0x1a0435c4087960a 0x30662e8000815b 0x37e25285e71469 0x1bcc2a283771915)) (q (w 0x37e37980de8207 0x21e04381030001 0x244a081c5ed1089 0x43e22e861b0496) (w 0x102c0e541138de6 0x8342cb818b1452 0x18ac01084790de6 0x7943df41158946)))) (q (q (q (w 0x954127818105f6 0x72c037411b84b2 0x8437980e50a1a 0x13fc08a406f810e) (w 0x20c045806f15ca 0xdf408d866f067e 0x11e405686c100ba 0x19f4251829f0bf6)) (q (w 0x188c34b86a10cfe 0x44c224862b0de6 0x8643e80870042 0x18ac48988e10d2d) (w 0x43c01086f30892 0x8637983130de6 0x14f423c80df12dd 0x1894216800d0a82))) (q (q (w 0x8601086f30976 0xcac29e805b0d81 0x8443e86f3088e 0x1a7c37980ca8043) (w 0x6fc000406f8042 0x12ec037887c810f 0x8637980210a62 0x25f2037c6430cd5)) (q (w 0x22543ca40ad8a76 0x1d402781908197 0x37e073800080eb 0x1d2053c225014d) (w 0x45c3fb8b6f09f6 0x1d627d8b6f00c2 0x782072c1b90001 0x23fc44c40e7881a))))) (q (q (q (q (w 0x8dc4458893112e 0x692087c5ed0be2 0x17c447841138796 0x109c3f1801c822b) (w 0x8dc08984ad022a 0x7602c85ed0bd2 0x1e442918c2d0001 0x7140c687130366)) (q (w 0x7448988ed0a02 0x762f685f70be2 0x2ddc062802b08c5 0x7140d987130222) (w 0x8428086d900ee 0x17dc48988ed095a 0x2acc4a4827e8057 0x1e9459881d5005a))) (q (q (w 0x74015806b020a 0x17b42fb85f10bd2 0xae48281a4803b 0x24742f888e90796) (w 0x44602c85ed003a 0x247a08ac5370001 0x247a00ec01d0222 0x23a448e81a5120a)) (q (w 0x4462f685f10796 0x9da08dc02111e1 0x4dc14d8abd0bb6 0x1e943128b310826) (w 0x8dc08d88f1020a 0x1a2a082c42d0c12 0x44c0828427026e 0x18242f885e9046e)))) (q (q (q (w 0x17b4216801d0222 0x274029410580b2 0x2564455892d0452 0x63408085550a46) (w 0x23b4256850100ee 0x44430481051226 0x1b8400e810f00a2 0x7602c85ed0be2)) (q (w 0x194029c0211259 0x27600e8059112e 0x692080c5f10235 0x4042f683cb00f6) (w 0x84440410580ca 0x1640328105021f 0x2262082c09d003a 0x222c2f683cb0056))) (q (q (w 0x16404e81050be2 0x27616e8b9a8057 0x21c443d86251101 0x16408985ed0be2) (w 0x1e94073831c820b 0x17a421488f113b6 0x132a073c5ed0be2 0xa0c1d281118a3a)) (q (w 0x7c427281f70326 0x39c43d840d0d16 0x10b42fb84cf020a 0x7401581130bda) (w 0x1a7c1d240e780b2 0x2d040384105895e 0x2c4c3d980010ea2 0x151c24288591156))))))))) (q (q (q (q (q (q (q (q (w 0x244c37084490812 0x2089c4470042 0x1eb458988ab1642 0x1a7420e84d112e6) (w 0x6ec223811313b6 0x44e01084ed1226 0xbf2090c05b0d7d 0x4845a6814100b6)) (q (w 0x2c94141876d081e 0x44c257869f0a6a 0xb5448985f7046e 0x21f402c892d0227) (w 0x7401580e711da 0x762f485f10bda 0x3a015c5390001 0x14040ad400f8a1e))) (q (q (w 0x39e44b8065123a 0x12b428087130079 0x3ac0a0403d838a 0x4be5558000824f) (w 0x143c071821d1239 0x16444b80e700ca 0x2d1c3d5812681cf 0xc94007803d1676)) (q (w 0x1bd41b8805d01ce 0x8dc43e892d1226 0x23042f888ed0bda 0x2007c053003a) (w 0x12c48b40538a66 0x7445d8877001e 0x24e216809281cf 0x38c28683331489)))) (q (q (q (w 0x7dc1768178824f 0x1e942fb868b1102 0x32ec2654137881a 0x27409b84af08ce) (w 0x1034257842d0bee 0x61c2808522826f 0x4dc44c8065123e 0x283427280dd0f4a)) (q (w 0x4de02c842d081a 0x104c31780af0545 0x1bd43d28625063a 0x24c09b88f10202) (w 0x17c42f6800f01ce 0x8ea007c01d0bd2 0x7dc4de401d82ba 0x9d424f40938b4e))) (q (q (w 0x4de0bb800081cf 0x131a09cc68105f9 0x4ee257850d0a5e 0xa12057c0af0cd1) (w 0x284223413d8df2 0x22ac0d48b2105ae 0x3a41ac802706b6 0x2bfc48940279226)) (q (w 0x286361836b0dce 0x1a64276828b1239 0x3c402888ed1226 0x262418383051456) (w 0xe243a5874d12aa 0x14637280330e9e 0x50410281d70ab5 0x38c523853505fa))))) (q (q (q (q (w 0x200c25689f715ca 0x13a427684fb123a 0x28ac34c88ed1226 0xd940d486e5046e) (w 0x3a645582d7125a 0xf4463d80a10001 0x21f4074879f0ea2 0x14445586e50602)) (q (w 0x111a050c92d056a 0x1b4405184a70a32 0x186443e85a30dce 0x6a4050800f0bda) (w 0xad41e580511156 0x9c43e4051925a 0x82013c92d0002 0x9e496802700a2))) (q (q (w 0x18fa028c56700b1 0x125c56640a18216 0x15540788583023e 0x179c03b84270c8e) (w 0x2b2051c501095a 0x289c173867b0d06 0x103425286011a4e 0x162056c0dd0a16)) (q (w 0x2e9c50840dd8dda 0x1afc235823e81d3 0x239a085c52b0a5a 0x34300863b0932) (w 0x161424b866d1226 0xacc18f87770216 0x2c9c5e68639055a 0x2c8c36383a3009a)))) (q (q (q (w 0x1e7439c87510b62 0x13ec34c87950f3e 0x1f445088b4d0346 0xe3c31186dd119e) (w 0xd64361800f122e 0x2842026c8a506b6 0x1d344c4830d09f6 0x188c007804d01d2)) (q (w 0x245c452838f0d86 0x18243be87b8801f 0x10b4487802d03ee 0xcc00d87a51662) (w 0x1d8c000401b80d6 0xe3c370801b1122 0x25448b832f10ee 0x32e43dc404d9226))) (q (q (w 0x77419a85050d0a 0x13441f8445010a 0x245c43b80951226 0x112435a8c16809b) (w 0x24fc17b8b3701de 0x78419383bd0822 0xc1434285eb1122 0x2144d185050d96)) (q (w 0x58c0358625088a 0x155448789130bd2 0x2c8c36389f50d32 0x1d344aa87391312) (w 0x2e9c27d883f0e96 0x21dc0268117001e 0xe3c48b86e1065e 0x1122026c3410c46)))))) (q (q (q (q (q (w 0x1ac17a841b04ae 0x3c41f82531226 0xd0443b8359122e 0x3e026835b0002) (w 0x6b441f801b1121 0x25448989c1047a 0xd6c43b8001001e 0x1b841c7804d06b2)) (q (w 0x2f54000400f922e 0x1a420d80988037 0x11a400d803b0002 0x1a840108625199a) (w 0x229416b891706ca 0x3e4898877001e 0x155c124804501cd 0x13e45a280e68037))) (q (q (w 0x6c0f382fd018e 0x1b9c48b401b89f6 0x1362d18058808b 0x188a034c3630001) (w 0x3e0078059008a 0x19ea022c6e700b1 0x25ac000408588ba 0x1a5461d4099969a)) (q (w 0x247444b88ab095a 0x39e2a58000818f 0x36a023c0470571 0x133c21440d181a2) (w 0x2ca012c025138a 0x8446240b38246 0x2ae055800081b7 0xeaa074c00f1175)))) (q (q (q (w 0xd7449540ef8c36 0x762d2801c8217 0x52a08fc19314b5 0xb422740eb81d6) (w 0x4fe2d28a908247 0x520a0c42d03e1 0x1b8459140158a1e 0x52e3558946828f)) (q (w 0x1a0aac6e11681 0x1a1c11740078c06 0x56e370839682af 0x342092c0250249) (w 0x1a840964005800a 0xc601880f281a3 0x25e2079c69b00b1 0x1a3c02c412d8a02))) (q (q (w 0x57e346805882bb 0x1620b0c6a300b1 0x186402c41638d4a 0x5ae377805882d3) (w 0x1620b7c3b900b1 0x192c02c41778d9e 0x5fe1d4805882f3 0x1620c0c56d00b1)) (q (w 0xecc02c41878762 0x62e37880588313 0x1620c6c6d300b1 0x1b0c19f40598da2) (w 0x6663618570831f 0x20d2c6c30791 0x53c000414d829a 0x5260a48000829f))))) (q (q (q (q (w 0x20a8c1510001 0x34c000407180e2 0x19e033800081a7 0x20b8c1710001) (w 0x5cc000417582ea 0x60b6800082e7 0x138c0b6c1950331 0x6540368198835b)) (q (w 0x12b414580770172 0x2e608a847280db 0x10d20cac52f08e5 0x2d9a0d9c41f09e6) (w 0x262c03941b99316 0x4b446b40738a1a 0x12b427f815f00a2 0xd641ad81f8825b))) (q (q (w 0x6f60078ba7009e 0x229a0dfc0a50d7d 0x18ac06041c18bce 0x1bd413289128183) (w 0x273431780ae838b 0x1ac18e8625001a 0x97435d40af8042 0x2c0c2a385351692)) (q (w 0x27c07386c0838f 0x197a0e5c6f5038a 0x2400980e7009e 0x72c315861b0022) (w 0x1bd40e2809f038e 0x1bd40e2809f179e 0xa2c0b68076838b 0x1bd44eb879080ef)))) (q (q (q (w 0x304004416d838a 0x5b637a816d1686 0x1bd45a180c10025 0x2d0c0608010838b) (w 0x3060e2816d0dea 0x1a7c37a802b0d79 0x1ba015c09f0182 0xb9c2d4406f8586)) (q (w 0x5a433e816302c2 0x2040d2813c8183 0x10b41d240818106 0x5b60ae8058827b) (w 0x19c413184a900bd 0x37606e816c834b 0x5b60c481870121 0x61e28680e31489))) (q (q (w 0x4c00883ff0071 0x14bc28680e30012 0x4602984e48013 0x732009c2d51561) (w 0x244a028c05102be 0x2302008c01100c2 0x3a013c897004e 0x1644336405380c2)) (q (w 0x47a0e2c0110cd6 0x61c075805303ee 0x38c0ca892d09ca 0x14e010800f0a1a) (w 0xbf2075c14d02e1 0xa8409b418780d2 0x2ca46a0891e832b 0x72e07182d50f9e))))))) (q (q (q (q (q (q (w 0x13ec4e183590035 0x39c572401b8346 0x840078065123a 0x38c3e78896839b) (w 0x73602d81cd001e 0x44e0328113112d 0x2474280803d00d9 0x1a642f481030226)) (q (w 0x25400786e109f6 0xf60108845039a 0x179c05181131239 0x13ec0d1800f0dc2) (w 0x2f341cc801a80db 0xb5435f8b4d056a 0x11bc44b81a90a56 0x19458984ef0b06))) (q (q (w 0x16c00786e10376 0x68c39987510fb6 0x1b4081815b09f6 0x1c443ce85b10042) (w 0x1ce40e680950f3e 0x6e422803d0f2a 0xe541a881e3018d 0x28e455800f070e)) (q (w 0x17940a9819909c1 0x22406881e30802 0x2d3434a801303be 0x2f3415682b500ae) (w 0xf2c455889d0146 0x12b442280950dc2 0x47a009c00f123a 0xe3c0de805781ce)))) (q (q (q (w 0x2240d480128113 0x247428084ad03b6 0x16c4010806d0036 0x1e7c3ce87510e22) (w 0x2540078845007a 0x1da009c05b039a 0x4c496401b8a46 0xf60f782fc8027)) (q (w 0xb5402d804f05f1 0xb6401e406d864e 0x2260a88446807b 0x28e1ca86e1130d) (w 0x2474073804f1531 0x84007889700ca 0x3c009806d125a 0x22442c4013925a))) (q (q (w 0x39c1c388c3187a 0x12b4031832280db 0x2b7c08681970cf2 0x21640a6815903ae) (w 0x39c3508c3d06a2 0x13c16a82fd0f9e 0x3c03688ab00b6 0x4c496838f070e)) (q (w 0x1afc34e812a80c7 0x73c0418b4d00db 0xa8409b8175030a 0xf541ad82ad0192) (w 0x39c37083cb174e 0x45c007804f00b6 0x43435f40898346 0x225c327867d0d0a))))) (q (q (q (q (w 0x24743048483095a 0x28ac2f48af3108a 0x1ce44c489f50d32 0x3c370874b0e9a) (w 0xb409a82fe818f 0x232c1508419026e 0xb602784cb098e 0xb4064c4af088d)) (q (w 0xb602d800f01ce 0xbe426581350329 0x1afc340867f14a6 0x31c0448095005a) (w 0x13c02d80e71156 0x22601088ed001e 0xb5c42c80c90219 0x13c02d80e70112))) (q (q (w 0xb435f4089801e 0x13a403a8a53012a 0x39c02d804f0112 0x24b4007801300c6) (w 0x39c05286bc8027 0x5cc05d8136805b 0x59c09181cf08b2 0x4a408c80830116)) (q (w 0x68c1ea82ad00da 0xf2c09986e1012a 0x1c4073809b0d7e 0x1afc4348b49071e) (w 0x18e073809b0266 0x1b61ac84610361 0xe3c43486a1037d 0x254031806d174e)))) (q (q (q (w 0x1e7c3a880e70372 0x226009887c80e3 0x201448f85af0289 0x1340b5818c8117) (w 0x31e1c488688177 0x13fc37082090d91 0x32618380f1025a 0x2fc0f980890089)) (q (w 0x22041ad80ed1146 0xf541e982ad06b2 0x21e406481a30dca 0x255439c875112fe) (w 0x21a400587950f3e 0xb6417181d9051a 0x12e205fc3cb01d2 0xf2c07480e7008a))) (q (q (w 0x39c07440c986b2 0x3240448ccd0796 0x912064c68106b2 0x3241e981a301be) (w 0x1e7c3a883cb01d2 0x1e544aa897f10f2 0xb943d1828d0016 0x11401640bf817e)) (q (w 0x8437280bf072a 0x219c44080e90d02 0x21f2016c3cb05ba 0xec06f80e71926) (w 0x31c43382e105be 0x840d186e507a6 0x1d441e580e90362 0x2204146800b0f3e)))))) (q (q (q (q (q (w 0x26c0e3402d805a 0x220401683cb01d2 0x26c03180448137 0x3a408b8021169a) (w 0x2c3cf87510796 0xb60168881051a 0xb4340805b0d79 0xa0c649892c80c7)) (q (w 0xb6416d803b01d2 0x18c04dc02d0796 0x2fe0558b3880c7 0xa0c64980130089) (w 0xb416c82db0076 0x26c03183cb01d2 0x18e5f388ac8027 0xf2c07480e71259))) (q (q (w 0x45456b409b8026 0x82c34284150b8e 0x4c16c82db0076 0x26c01683cb01d2) (w 0x109454988f08027 0xc43ad891f0516 0x3c446e83030442 0xb6c57d402d81f6)) (q (w 0x5b406080ba8063 0x2c0204dc169009a 0x11402e40bb895e 0x244a02ec92d0112) (w 0x2ac3e740c7809e 0x16c49640c981c6 0x1e440ff82ff01a3 0x200c19a82d905b6)))) (q (q (q (w 0x211206fc0c70026 0xf2c16a80df004e 0x34417c402780ba 0x1af202ec027018e) (w 0x22407980e7008a 0x244c02e82ef125a 0x17406882fc80bb 0x3262013c027018e)) (q (w 0x5dc2ce405d809e 0xfd40c489b68113 0xccc06a80e507de 0x9c12640c782d6) (w 0x3460bf818c804f 0x32e25685030195 0x2122013c02710f9 0x14ec00440df8042))) (q (q (w 0x39630586408013 0x12427989d512d9 0x18402784c681db 0x176034805c81e3) (w 0xf42079c04f17c9 0x70a081c24314d6 0xbf2086c04913aa 0x1ef201ec03d185e)) (q (w 0x1a417e89fb029a 0xfea089c30100c6 0x26fc068411985b2 0x48e198884881a3) (w 0xdc406c80331159 0x1bd448b412986ba 0x6bc017412b8902 0x4b64568955073e))))) (q (q (q (q (w 0x2f6a099c1ad09b9 0x226209acbb107d6 0x3f407f4137825a 0x254c0a6803a81fb) (w 0x1dc08a828881ff 0x3545dc4077804e 0xf8a0a2c027009e 0x70455e84290302)) (q (w 0x16a402c808305a2 0x5ac04d80c10bbe 0x340428169009a 0x9a04dc027085a) (w 0x24c3e141518306 0x13c05f41538bea 0xbf205fc02703fa 0x28e4100803d0026))) (q (q (w 0xf6013842d0bf2 0x1f4c00e88b91925 0x9b402781f90342 0x60c440401d804e) (w 0xb41624159804e 0x5c5078c9b0736 0x5e16b8031115a 0x2143278c1b1159)) (q (w 0x2bb400b8715001a 0x1e744aa87330e36 0x12431e87950f3e 0x1dc00bc8f10be2) (w 0x1b7c032891f0c12 0xb6013842d09f6 0x1de0138c930061 0x20404885bf00dd)))) (q (q (q (w 0x524061800d0df2 0xbf410587d3029a 0x18401f817100ee 0x13c1288899005a) (w 0x9c0a2884901aa 0x9a016c1450136 0x247c304801702a6 0x10b427d86df00ca)) (q (w 0x5e01388491132 0xfe013800d16bd 0xb6440802d02b1 0x22b45d3864f0e95) (w 0x182438a8c1b03f6 0x1b840098065123e 0x171420988c5072a 0x9c100842d0bf2))) (q (q (w 0x99c3c680a080df 0xa445ba829300fa 0x1d1c3d680f9033e 0x1cec39e87050e96) (w 0x247c01788ad026e 0xf40c8835900d2 0x1b843f08117009e 0x4434588c5072a)) (q (w 0x804398889900de 0x174096402f804e 0x40403a86990f2a 0xcf4424801700f6) (w 0x226408b86e1005e 0x5e0138151118a 0x1a2421484b11411 0x21406085a90e2a)))))))) (q (q (q (q (q (q (w 0x5a4216800d009a 0x4c00b802f804e 0x5e440802d118a 0xbfc281820b0f41) (w 0x38c4cd803504a2 0xbea016c0270666 0x8040ee85c50232 0x10b42fc8a39066a)) (q (w 0x71201ac02701c6 0x24188862f0462 0xf8c10581f7023e 0x143401a842d001a) (w 0x9c071813b00f6 0x10a439483fc8013 0x16a434382db05b2 0x34026802f002a))) (q (q (w 0x560138169085a 0xf601380e310bd 0xd743ca864f1159 0x247c01686990c12) (w 0x2403286df09ee 0x2264216800d0136 0x212401e88f10be2 0xb64408027006a)) (q (w 0x2e44568031019d 0x182444a8a230992 0x1e5448f84ad0a06 0x5436f8a2b00ca) (w 0x23c444c80e30012 0x9c01a8849007a 0x2204402802d118a 0x12bc04e4009802e)))) (q (q (q (w 0xb62068026802f 0x9a026c201004d 0x180c013405d8c4a 0x1de2d2802680df) (w 0x9a03dc5c3004d 0x16fc013407d882a 0x24631880268103 0x9a04dc627004d)) (q (w 0x7dc013409d8c02 0x30610580268143 0x9a061c5c5004d 0x12ec01340cf8c3e) (w 0x40658e802681f3 0x9a08bcbb9004d 0x1e94013411f94c2 0x4ee4d28026825b))) (q (q (w 0x9a0a2c19d004d 0x22cc013414989ca 0x54e0d38026829b 0x9a0acc289004d) (w 0x288c0134167995a 0x5c6482802682d3 0x9a0b9ca97004d 0x1c74013417596fe)) (q (w 0x5fe22b802682ef 0x9a0c1cc49004d 0xf040134185877a 0x5ee0bd80268313) (w 0x9a0cac9cf004d 0x3401341978f6a 0x6664728026801b 0x9a0cec68b004d))))) (q (q (q (q (w 0x2cc401341a1885a 0x6a65288026834f 0x9a0d6caa5004d 0x4fc01341af944e) (w 0x6c626a8026827f 0x9a0ddc1dd004d 0x333401341bd87c6 0x1e0038026837f)) (q (w 0x9a025c04b004d 0x21ec013406b80d6 0x6d60da80268383 0x9a0abc157004d) (w 0x50401340bd817a 0x49609280268283 0x9a0e3c2f3004d 0x8ec01341cd83ea))) (q (q (w 0x1fe03f8026839f 0x9a07bc0f7004d 0x9ac01340298052 0x2ce059802683a7) (w 0x9a04bc097004d 0x9b401340cd819a 0x75e137802683ab 0x9a0edc251004d)) (q (w 0x95c013410b8216 0x6de0db802683bb 0x9a049c093004d 0x324c0134025804a) (w 0x7e00f802683bf 0x9a056c0ad004d 0x49c0134085810a 0x4f609e8026824f)))) (q (q (q (w 0x9a0f0c801004d 0x2fcc01340af815e 0x240978880804f 0x35c088838c825f) (w 0x5040a487d30326 0x68401681c10126 0x30406140d7801a 0x5c098407d80fa)) (q (w 0x79401f81bd0c86 0x684050822d0d22 0x54400682d50bee 0x17dc1938124802f) (w 0x1554278808a807f 0x2624591863d0d32 0x5543a5874d0e72 0x4f42f88c1b115a))) (q (q (w 0x23c401f81931092 0x21406b801700fa 0x17dc0d0800d02a2 0x4bc01788c50dc2) (w 0x26004888105aa 0x56200bc6ab0179 0x604294401b8036 0x2e42318517029e)) (q (w 0xbe0c98163022a 0x1afc1fd84c302f9 0x2d340358b3503aa 0x1f60358098807f) (w 0x21aa045c1a70011 0x21e438a80130056 0x19402681a100d6 0x22c04a804d10ce)))))) (q (q (q (q (w 0x2acc09640998012 0x2f60d581d90173 0x68405e871510f1 0x1f4433806500d6) (w 0x26600480990116 0x684304877d0171 0x15a05cc0a100d6 0x30405080b90a2e)) (q (w 0x24045809902e2 0x3da02bc0090042 0xfe5a681cf007e 0x5c4045c045015d) (w 0x15e02b80090133 0x1c54009802b1161 0x1ac0d0806511a6 0x15c3f9888711ba))) (q (q (w 0x26402b88dd0042 0x6d202bc05711ba 0x17dc0c987a305c2 0x6845a681cf007e) (w 0x1e405d8b248133 0x51416f822d039a 0x68401f806b0132 0x12c40c481a680f3)) (q (w 0x1b204cc06b027a 0xad44e180af81ce 0x21c443585f10346 0x7040158099105e) (w 0x1b7c03c806b012e 0x1e602b809509f6 0x2d3c16a810517b9 0x68403c8091019e)))) (q (q (q (w 0x15c00485f700d6 0x6d4009886a80f3 0x25e22484af020a 0x1e600480790041) (w 0x26402b40b991ba 0x1e603c886d0172 0x22a004c8dd0011 0x1e603c80090382)) (q (w 0x1e404880cf012d 0x2542fb81a10056 0x65202bc0570012 0x9203cc1970356) (w 0x118a012c0570166 0x12bc0a5801702d2 0x18242da8132802f 0x24602b81a10a06))) (q (q (w 0x19451580cb10f1 0x219c417887110d2 0x2204bc6df10d6 0x5a404840b980fa) (w 0x140c30484ad002e 0x2200bc0570342 0x31410c40918056 0x179c0ce81a9027e)) (q (w 0x2402b802d0a1e 0x1e5400540bb8172 0x21a4438889509ee 0xd436f886b10ce) (w 0x140c00d84ad0122 0x2f6004801700ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846764701211852940),(1,810740851927425078),(2,534854479650705150191821070483),(3,815244451555352679),(4,16913178726),(5,206720266338369),(6,1908838),(7,1736769),(8,15906611296),(9,12013019161),(10,959366236700917862),(11,76472491149946523898134625),(12,10920940892388331929605),(13,65289927318518900613496929),(14,1135024216703672364),(15,127555362431109),(16,2072672),(17,60480052191273),(18,117110270664806),(19,124806784991399),(20,1126035160867184803),(21,16980123750),(22,14295834821),(23,4442375126108719805281411768762465),(24,138550613270660),(25,576517381112127529),(26,959366237774880870),(27,13423403111),(28,65289853518010367826083972),(29,10872832132),(30,959377233696464998),(31,1139534964834345004),(32,89464347790447414392070149),(33,1396176911742722095),(34,17249050750),(35,732891939128613180793608806417),(37,16980123829),(38,12148088997),(39,14295670933),(40,968391031161602144),(41,828761847506927681),(42,12147957909),(43,14295433318),(44,9445859000902036996222),(45,16980091061),(46,2072813),(47,900803498022609028),(48,14832803936),(49,1135009372893093951),(50,69825498636343),(51,9731940485),(52,12685107381),(53,2072827),(54,76473265944718964639113261),(55,1908905),(56,7647094889571114568827714306580545),(57,117112082473056),(58,13422501913),(59,1925347),(60,71333929092174009420529709),(61,129757943185572),(62,16980287532),(63,7969952807730374058132),(64,15906414757),(66,127558517170381),(67,10805715040),(68,633897541549340921010334974048),(69,139101643718758),(70,100067035119783),(71,89464347776934416151158801),(72,14295769190),(73,1044952225028677795),(74,1245208),(75,35394752345119312301772341380557824097),(76,1139527815995498598),(77,1941709),(78,1908937),(79,16980123837),(80,12148056227),(81,11843381709104963133495),(82,16980091067),(83,4706014259680241662268149599502485),(84,42540123653067608339101475412367958113),(85,12685058092),(86,14295834720),(87,76473265913193767247519789),(88,7121298997547969658976),(89,117111478624409),(90,12617969311017995509779),(92,14295023660),(93,959377233629479014),(94,64987621937009767847084129),(95,7859177766045801971756),(96,12148056197),(97,127558517031076),(99,106115020038270),(100,959367338091814956),(102,6789217068524137234472),(104,9445840982102460817534),(105,12147925139),(106,12953559221),(108,103915996905512),(109,12885688384),(110,9224444015624162623584),(111,11275075624),(114,1648386740299612203),(115,16980353237),(116,1736896),(117,8117414171977224192147),(118,27040902729818920201233019461042686059688780627993),(119,139103992889446),(120,972894631594729568),(121,959370086871089189),(122,3300651863962746514136990435403236947538280452),(124,17181941980),(126,1764733060227308270370662765346820),(127,619026846056096038393065111684),(128,139103993299132),(129,29233333591775865902526847865372139788508504334372),(131,66498779292607692693209185),(132,8117540287063193305236),(133,106115422920873),(134,3300891446511098657377077017462672064084443161),(135,1474656),(137,623976490260971300465163100215),(138,14832853205),(139,869298094323605652),(140,887308644407984260),(141,13422559304),(143,140754468798652),(144,1139548160517701813),(145,1135013221386068008),(147,7859182269645160915040),(148,58337644480909620011655223),(149,14228660405),(154,8117540288163510411443),(155,68626506977039312049167136883668410464),(156,1130506872711053460),(157,103366442524835),(161,64382421166437909448949856),(163,1720444882952659003),(164,1941722),(166,106115020169382),(169,102816485113900),(170,11806488200064876781609),(171,950362887616102546),(173,1720444883556638767),(174,16577388670),(175,16577650814),(176,16846250110),(177,16846119038),(178,11437445232199628939305),(179,128657491927237),(180,972894631594500229),(181,17248559230),(182,106115691053182),(183,105015911309438),(185,8560307180278673342596),(186,1062966623537930388),(187,99516876472360),(188,16040452222),(189,1130524467044769940),(191,1139541561568526505),(193,828761849051029640),(194,100617462030484),(195,842272648067317908),(197,141300197212256),(198,9445859000902036734078),(199,1076488965479981159),(200,990910129816895584),(204,990910679573143700),(208,1859686),(210,348488692965929847513697894121290916200544),(214,129757540425929),(215,15772483780),(216,1044954424857485493),(217,812120101642940573180854738952),(218,1139545959749271654),(219,1153051260939149481),(220,120960709206169),(221,99517144965267),(223,139104999932092),(225,10920801276951391404057),(226,1071984269495500896),(227,619044377325407089156490338452),(228,633885753526385422555801624713),(229,63475748493367927227701458516187029569),(232,10920940892388331905032),(233,574472490544070969979357773988),(234,959370086870835244),(235,8707822572877779083308),(237,103366241050772),(238,15771967652),(239,990909028023566469),(240,15234908292),(244,89464347821974261319671843),(245,10201333784),(257,9335119983066211352600),(281,963870387896049761),(282,819750800901554279),(304,2596403466980801157546858453999641),(316,89464348038156389416509448),(321,117110136389781),(361,6936804533563036999813),(376,1783450743219552262),(390,206722413953112),(392,1058473469204021350),(464,1841997538375368710),(500,14610114065644726198278),(509,108312768168068),(515,178125984538628),(523,11437553339481406758953),(532,14362935495),(547,16980484314),(548,15705260236),(561,120407396073604),(580,31132533358964879061712921),(596,14026940512),(629,10921215660898096848934),(631,871548477969045276132028710937),(639,119311441764448),(645,119311307448416),(646,119311307055200),(686,138550613131413),(728,3514721),(763,16577388646),(772,16577650790),(814,109962437927015),(881,122608030015634),(896,14647012050793696116740),(903,3481897),(904,3547417),(906,9224389968582357172326),(908,3481959),(909,3514697),(921,3547433),(924,3383679),(929,3547447),(932,3547451),(936,3547457),(939,3252549),(958,9224480046622352777363),(960,756693807639068712),(994,1523770),(996,950371684984594581),(999,846777347407552660),(1001,138549337931908),(1019,117661167190105),(1021,824258248618221716),(1082,869294245227552916),(1092,1130522268021588116),(1116,16913350877),(1133,109961364119641),(1147,1540287703718486089),(1158,990910679573217413),(1194,3383607),(1210,14647376859956772913156),(1215,1396163717401862169),(1221,14295441557),(1228,869298094323474579),(1249,38689463546787970540765216),(1282,1135009365041324077),(1291,959355791340617860),(1301,1693406791104733225),(1318,1693423835615404057),(1336,1135008273113710738),(1363,109961968525449),(1369,108312969625746),(1400,1400667868462891030),(1416,12953501750),(1426,1126015367845797990),(1429,141304223744064),(1434,139100905971756),(1436,58035376132517817715196052),(1446,16980484140),(1478,3800421132487614578713),(1488,2941239),(1491,96718751479049958346686489),(1503,31133086873886977576738838),(1510,96718788372538105765691417),(1528,1112507869512106132),(1568,1612345297286537254),(1589,3800421132487614603289),(1613,1396185707433091110),(1615,4722830401464919580713),(1629,15705284821),(1693,96718788228420167769858080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472822 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x140c00d8091012d 0x2f4004801700ae 0x1df416c8038802f 0x1c540b4801701c6) (w 0x6842818609095a 0x8cc004806b00ae 0x3bc0468310802f 0xe603581208037)) (q (w 0xe429a801b0891 0x68402e800d010a 0x15c01a803d0012 0x360048021002e) (w 0x2ea00bc0e70371 0x77a00dc0570166 0x6c045403581c2 0x15c00a800d0012))) (q (q (w 0xd4231400d801a 0x14d459281b505c2 0x17dc0358057095e 0x140c09a8714802b) (w 0x1e201ac0570342 0x1ac01a8429088e 0x3400a80250172 0x24073801b0012)) (q (w 0x5404c8008802b 0x3648b8009801a 0x26643c0817705a5 0x3200ac0d90276) (w 0x2600480e90056 0x4ec17f80c10fa5 0x3aa006c99900aa 0x30417f401b81a6)))) (q (q (q (w 0x36199800c804b 0xae16d80d305f1 0x6b201ac4b102ad 0x45465d80770292) (w 0x13c06a80350996 0xe648b8881005a 0x71a014c1630051 0x5d40d7888917e2)) (q (w 0x274016850f1316 0x1840278198807b 0x6c426540558a16 0x1de154818e80af) (w 0x1bd404e809f023d 0x40410140398072 0x1aea03cc06b0d7e 0x216035809f00ba))) (q (q (w 0x39c02780350995 0x75c0f0408b805a 0xfe5a6803f03aa 0x21644086f50109) (w 0x1ff2046c0610371 0x44044409180ea 0x5b425481b70ce2 0x242008c2cd0316)) (q (w 0x2401b87f700a2 0x246010891e8113 0x38c03f82d903a5 0x784061817307f6) (w 0x13401c806f000e 0x21419980150376 0x1dc00440158012 0xbf455984ca80ef))))) (q (q (q (q (w 0x13c00d81db006a 0x243200dc2d700c2 0x13fc25681a5038a 0x1a6418686dd0dbe) (w 0x2e344aa891f0f2a 0x22b410b80771936 0x7740a682cd00ea 0x134085833100de)) (q (w 0x23c442488050bd6 0x2404280390096 0xe402588f080ef 0x3cc095407f810a) (w 0x201445681c305ae 0x2411080850096 0x1a64094879f0e66 0xe436f88db0066))) (q (q (w 0x8dc03f85eb010a 0x3c204bc00900ee 0x21409584ff095a 0x25c0f58c6b0122) (w 0x1de004807f00ee 0x2c4204bc04b1131 0x12c006407780ee 0x13ac0a1400d810a)) (q (w 0x1c3c09580e3024e 0x4a436f84170e7e 0x17bc11082370666 0x2141b8835d115a) (w 0x1dc00a800d0012 0x45a006c07f1622 0x21419880390392 0x541ed8010802b)))) (q (q (q (w 0xb3404283310306 0x7c17d401182d6 0xfcc0418aa700be 0xb340c180110162) (w 0xe4026833100de 0xa2008c16b010a 0x21d40a4809b0f92 0x8d40af807b0186)) (q (w 0x2e340bc891f004e 0x53416682170152 0x2124091804d00de 0x1fc025816b100a) (w 0x2400680850072 0xf840338000802b 0xb6c01886e302da 0xbf417f8059031a))) (q (q (w 0x21406a80d10272 0x22e40b381068003 0xbc1c3818d02c2 0x40f380c10912) (w 0xe406a804f03b6 0x31ac48f815f010a 0x4ac004816b00fe 0x21401186390096)) (q (w 0x21402588050012 0x37a000c00d002a 0x2bc44bf40118022 0x4008401581f6) (w 0x1440954011801a 0xdc03f8c6b0122 0x7ac00480850072 0x25c008800d0002)))))) (q (q (q (q (q (w 0x31c0424001810a 0x92000c001001a 0x4ec01587d30aba 0x419280d50096) (w 0x364358001810a 0x25427d80710015 0x1b1431c817e8023 0x125c03683d7055a)) (q (w 0x156427785830a56 0x17403e801110f2 0x1e5439c81a30dbe 0x1e742d8879f0ea2) (w 0x8427d800d0016 0x34ea008c0951102 0x44417807d015e 0x68c005879f0ea2))) (q (q (w 0x17436f84fb001a 0x3a404a88810042 0x2cd401f400b8002 0x16c07381be8023) (w 0x96462801f80d6 0x2e9a013c0010016 0x22641ac83950146 0x4c27d818505fa)) (q (w 0x7c0278009009a 0x2c01380bf0053 0x25d2015c001012a 0x23c01d82f10436) (w 0x79c06083990486 0x76c0ad8bcd0082 0x1ce43a887331672 0x270c3ca879f06b2)))) (q (q (q (w 0x17b415a8699009e 0x1b7c3f088dd1092 0x2404a81a309f6 0xa4015801f0002) (w 0x7e0058095004e 0xa60c280a70505 0x4dc015c04f030d 0xc637080950026)) (q (w 0x1e5401883270051 0x1bc08d85eb0d32 0x1d4010800b009a 0x1b8404a801f015a) (w 0x3fa014c009004e 0x6c05080c1010e 0x4c015817b00d2 0x405f401b809e))) (q (q (w 0x9240f3802a8063 0xc40aa82b5115a 0x1ccc08d80df0092 0x197434c879f0ea2) (w 0x9c00986e10052 0x7c01080ad00ea 0x3a4004800b012a 0x204265400b8002)) (q (w 0x39c17e86bf006a 0x7e02d806b009e 0x3e2013c2d70055 0x2c4628b2b01ce) (w 0xa600080e90002 0x39c015c04501f1 0xa400788810016 0x44055801c801f))))) (q (q (q (q (w 0x42200ec00f0023 0x6bc0498cbb00ae 0xb6027802d013a 0x21240c281131131) (w 0x3c01483d31a76 0x5740b7810c8063 0x79c026833d1092 0xd6450282fd05f2)) (q (w 0x1d4438887330062 0x2c2f58a4d0f3e 0x40148013001e 0xb447840318012) (w 0x13ec0d1801f0062 0x13c01486e50026 0xba01cc01d001e 0x1e40ef808b03b6))) (q (q (w 0x2014073805b003e 0x3c005804f0072 0x22640318014805f 0x10dc2368406802b) (w 0x1c6c3ab80410366 0x1e7c3ce83e90e66 0x1f840188a4d04c2 0xa415a841f0bd6)) (q (w 0x3b2018c0090092 0x1c4439983cf070e 0xe600480130ea2 0x19fc31c855501b9) (w 0x100c26585d111ee 0x1d943ba87890366 0x540c288490092 0x64448f85eb083e)))) (q (q (q (w 0x224030801b11e2 0x13c017800b00aa 0xa4009800f003e 0x3942e8403b8012) (w 0x2dc3b883430e32 0x1c043c7811d016a 0xf341f483a101ea 0x9e40e8819f0336)) (q (w 0x1d2439980390082 0x124018803b0e22 0x5740c28849056a 0x247c2f5841f002a) (w 0x23c445687e111ba 0x7c0c88089140a 0x18400e80550036 0xbc007800b009e))) (q (q (w 0x2e00480290026 0x3a4005802f03d5 0x464061400b8002 0x1bc19a81e1019a) (w 0x2c0dd8007009a 0x19400140078012 0x39c015882f10f2 0x2204005800d002e)) (q (w 0x1ce40a388688007 0x6fc3ca8559014a 0x39c51588790056 0x2204438806b002e) (w 0x2c01e800d0006 0xa006c0110007 0x2122007c001004a 0x79c0134011800e))))))) (q (q (q (q (w 0x79c1ac81028027 0x1fec3e781cb02ba 0x2c00180e30652 0x90a00ac00305aa) (w 0xcc11087c50026 0x1d4439980151132 0xad43ca879f0e72 0x23c42f580111456)) (q (w 0x3400180e3005a 0x2c004800f0dca 0xb6c0ef8a16801b 0x38c00f80e705b2) (w 0xe006800b0006 0xd4039400d821e 0x38c001800701b2 0x242003c00b001a))) (q (q (w 0xca444c8c9f011a 0x36c00386e100a6 0xc056811b001a 0x3e00080090016) (w 0x8840b28ba11881 0x3240a988990f8a 0x2c004800d01c6 0x7a400c80fc8023)) (q (w 0x1d0c3998043008e 0x8845df8c410f12 0xad427885ed0046 0x1453840138012) (w 0x4c44c832905aa 0x3c028891f0022 0x237405680370236 0xc28680db0fc2)))) (w 0x1c11b800d01c6 0x8400080090016 0x407440038006 0x6)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z905,(R u101 (R u65 Z1704 65) 101),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z320 71),(R (R Z4032 u26 26) u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1121,(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨Z520,(R Z4120 u50 50),Z520,Z520⟩,Z1341,Z2251,Z3322⟩,⟨(R u7 Z722 7),Z1547,Z2459,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3972 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,Z1787,Z2786⟩,⟨⟨(R u71 Z362 71),Z4054,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),(R u120 Z2049 120),(R u121 Z3138 121)⟩,⟨⟨(R Z572 u28 28),Z4146,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1392,(R u101 Z2313 101),Z3413⟩,⟨Z776,Z1568,Z2487,Z3866⟩⟩,⟨⟨⟨Z155,Z3991,Z155,Z155⟩,Z982,Z1859,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z430 65),(R Z4073 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u120 Z1215 120),Z2158,(R Z3210 u122 122)⟩,⟨Z597,Z1447,Z2369,Z3578⟩,⟨Z800,Z1598,(R Z2588 u122 122),Z3905⟩⟩,⟨⟨⟨Z190,(R Z4011 u50 50),Z190,Z190⟩,Z1021,(R u101 Z1896 101),(R u120 Z2897 120)⟩,⟨⟨Z481,Z4102,Z481,Z481⟩,(R u121 Z1277 121),Z2219,(R u60 Z3271 60)⟩,⟨Z684,Z1531,Z2401,Z3656⟩,⟨(R u65 Z854 65),Z1638,Z2643,(R Z3935 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3960 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,Z1749,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z328 71),Z4037,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1127,(R u37 (R u7 Z1971 7) 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z526,(R Z4129 u62 62),Z526,Z526⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2258,Z3331⟩,⟨(R u71 Z739 71),Z1554,Z2463,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3978 u14 14) u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,Z1813,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R u120 Z2057 120),(R u121 Z3149 121)⟩,⟨⟨Z579,Z4152,Z579,Z579⟩,Z1423,Z2325,Z3469⟩,⟨(R Z780 u14 14),Z1583,(R u121 Z2525 121),Z3881⟩⟩,⟨⟨⟨Z161,(R Z3997 u62 62),Z161,Z161⟩,(R Z996 u28 28),Z1868,(R u120 Z2839 120)⟩,⟨⟨(R (R (R Z463 u14 14) u26 26) u42 42),Z4080,(R (R (R Z463 u14 14) u26 26) u42 42),(R (R (R Z463 u14 14) u26 26) u42 42)⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R (R Z3234 u59 59) u61 61)⟩,⟨Z626,(R (R Z1472 u25 25) u61 61),Z2373,Z3596⟩,⟨Z804,Z1605,(R Z2593 u122 122),Z3914⟩⟩,⟨⟨⟨Z287,(R Z4018 u26 26),Z287,Z287⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u120 Z2906 120)⟩,⟨⟨Z485,Z4106,Z485,Z485⟩,Z1316,Z2223,Z3293⟩,⟨Z695,Z1535,Z2415,Z3689⟩,⟨Z865,Z1651,Z2647,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3964 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z913,Z1754,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4041 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z3039 121)⟩,⟨⟨Z538,(R Z4133 u42 42),Z538,Z538⟩,Z1378,Z2267,Z3339⟩,⟨(R u71 Z746 71),Z1558,Z2475,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,Z1824,Z2796⟩,⟨⟨Z386,Z4065,Z386,Z386⟩,Z1184,(R u121 Z2100 121),Z3187⟩,⟨⟨Z587,(R Z4160 u62 62),Z587,Z587⟩,Z1431,Z2358,Z3512⟩,⟨Z790,Z1588,Z2570,Z3885⟩⟩,⟨⟨⟨Z182,Z4002,Z182,Z182⟩,Z1005,(R u37 Z1880 37),Z2858⟩,⟨⟨Z470,(R Z4086 u42 42),Z470,Z470⟩,(R u120 Z1228 120),(R (R Z2191 u41 41) u59 59),Z3258⟩,⟨Z635,Z1495,Z2377,Z3619⟩,⟨(R u1 Z814 1),(R Z1628 u28 28),(R (R Z2615 u49 49) u59 59),(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z293,(R Z4022 u26 26),Z293,Z293⟩,Z1056,(R u37 Z1910 37),(R u120 Z2910 120)⟩,⟨⟨Z493,(R Z4112 u62 62),Z493,Z493⟩,Z1326,(R u60 Z2231 60),Z3300⟩,⟨Z701,Z1539,Z2432,Z3721⟩,⟨Z894,Z1656,(R u60 Z2667 60),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3968 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,Z1761,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z342 7),(R Z4048 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1158 71),Z2022,(R u60 (R (R Z3077 u28 28) u59 59) 60)⟩,⟨⟨Z551,(R Z4139 u42 42),Z551,Z551⟩,Z1388,(R u101 Z2304 101),Z3385⟩,⟨Z758,Z1563,Z2483,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z974,Z1844,Z2806⟩,⟨⟨(R u65 Z415 65),Z4069,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1199,Z2145,(R Z3205 u122 122)⟩,⟨Z593,(R Z1442 u124 124),Z2365,Z3572⟩,⟨Z796,Z1592,Z2579,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z186,Z4007,Z186,Z186⟩,Z1014,(R u101 Z1890 101),(R u120 Z2889 120)⟩,⟨⟨Z477,(R Z4091 u50 50),Z477,Z477⟩,(R u121 Z1270 121),Z2202,Z3262⟩,⟨(R Z647 u69 69),Z1500,Z2388,Z3642⟩,⟨(R u65 Z845 65),Z1634,Z2630,Z3926⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4026 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1075 u69 69),(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨⟨Z500,Z4116,Z500,Z500⟩,(R Z1337 u122 122),Z2241,(R u120 Z3310 120)⟩,⟨(R u7 Z707 7),Z1543,Z2442,Z3756⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),Z2677,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3954 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1712,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z321 71),(R Z4033 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z522,(R Z4121 u50 50),Z522,Z522⟩,Z1358,Z2253,Z3325⟩,⟨(R u7 Z723 7),Z1550,Z2460,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3973 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,Z940,Z1788,Z2788⟩,⟨⟨(R u71 Z364 71),Z4055,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),(R u120 Z2051 120),(R u121 Z3142 121)⟩,⟨⟨Z574,(R Z4147 u50 50),Z574,Z574⟩,Z1393,(R u101 Z2316 101),Z3439⟩,⟨Z777,Z1569,(R u121 Z2516 121),Z3868⟩⟩,⟨⟨⟨Z156,Z3992,Z156,Z156⟩,(R Z992 u28 28),Z1864,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z431 65),Z4074,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1217 120),Z2161,Z3211⟩,⟨Z598,(R Z1468 u25 25),Z2370,Z3579⟩,⟨Z801,Z1600,(R Z2589 u122 122),Z3906⟩⟩,⟨⟨⟨Z192,(R Z4015 u62 62),Z192,Z192⟩,Z1022,(R u101 Z1898 101),(R u120 Z2900 120)⟩,⟨⟨Z482,Z4103,Z482,Z482⟩,(R u121 Z1279 121),Z2220,Z3274⟩,⟨Z685,Z1532,Z2409,Z3658⟩,⟨(R u65 Z856 65),Z1639,Z2644,(R Z3936 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3961 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z910,Z1750,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z330 71),Z4038,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R u37 (R u7 Z1973 7) 37),(R u121 Z3036 121)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R (R Z1366 u28 28) u59 59),Z2260,Z3333⟩,⟨(R u71 Z740 71),Z1555,Z2464,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3979 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,Z1814,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z368 71),(R Z4059 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),Z2059,(R u121 Z3150 121)⟩,⟨⟨Z581,(R Z4153 u50 50),Z581,Z581⟩,Z1425,Z2329,Z3501⟩,⟨Z785,Z1584,(R u121 Z2529 121),Z3882⟩⟩,⟨⟨⟨Z178,(R Z3999 u26 26),Z178,Z178⟩,Z999,Z1869,(R u120 Z2841 120)⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z4083,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,Z1225,(R Z2168 u122 122),(R Z3236 u59 59)⟩,⟨Z628,(R (R Z1473 u25 25) u61 61),Z2374,Z3614⟩,⟨Z805,Z1606,Z2594,Z3916⟩⟩,⟨⟨⟨Z288,(R Z4019 u26 26),Z288,Z288⟩,Z1050,Z1905,(R u120 Z2907 120)⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,Z1319,Z2228,Z3294⟩,⟨Z696,Z1536,Z2418,Z3696⟩,⟨Z876,Z1653,(R u60 Z2655 60),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3965 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z914,Z1755,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z336 7),Z4042,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z540,(R (R Z4134 u42 42) u50 50),Z540,Z540⟩,Z1381,(R Z2270 u124 124),Z3341⟩,⟨(R u71 Z748 71),Z1559,Z2478,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,Z1839,Z2797⟩,⟨⟨Z387,Z4066,Z387,Z387⟩,Z1187,(R u121 Z2102 121),Z3199⟩,⟨⟨Z588,(R Z4167 u62 62),Z588,Z588⟩,Z1432,Z2359,Z3515⟩,⟨Z791,Z1589,Z2573,Z3886⟩⟩,⟨⟨⟨Z183,Z4003,Z183,Z183⟩,Z1006,(R u37 Z1885 37),(R u120 Z2886 120)⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,Z1229,(R (R Z2193 u41 41) u59 59),Z3259⟩,⟨Z637,Z1496,Z2379,Z3620⟩,⟨(R u1 Z823 1),(R Z1629 u28 28),(R (R Z2616 u49 49) u59 59),(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4023 u26 26),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1067,(R u101 Z1932 101),(R u120 Z2911 120)⟩,⟨⟨Z496,Z4113,Z496,Z496⟩,Z1328,Z2232,(R u120 Z3304 120)⟩,⟨Z702,Z1540,Z2433,Z3722⟩,⟨Z895,Z1657,(R (R Z2670 u50 50) u56 56),Z3946⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3969 u14 14),Z61,Z61⟩,Z921,Z1763,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z343 7),Z4050,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),Z2026,(R u121 Z3132 121)⟩,⟨⟨(R Z569 u28 28),Z4140,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1389,(R u101 Z2307 101),Z3388⟩,⟨Z764,Z1564,Z2484,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,Z1845,Z2817⟩,⟨⟨(R u65 Z418 65),(R Z4070 u42 42),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1206 u56 56),Z2148,(R Z3206 u122 122)⟩,⟨Z594,(R Z1443 u124 124),Z2366,Z3574⟩,⟨Z797,Z1594,Z2580,Z3900⟩⟩,⟨⟨⟨Z187,(R Z4008 u42 42),Z187,Z187⟩,Z1017,(R u101 Z1891 101),(R u120 Z2890 120)⟩,⟨⟨Z478,(R Z4092 u50 50),Z478,Z478⟩,(R u121 Z1271 121),Z2206,Z3263⟩,⟨(R Z649 u69 69),Z1502,Z2389,Z3644⟩,⟨(R u65 Z847 65),Z1635,Z2639,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4027 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨⟨Z503,Z4117,Z503,Z503⟩,(R Z1338 u122 122),(R u60 Z2242 60),Z3317⟩,⟨(R u7 Z710 7),Z1544,Z2444,Z3758⟩,⟨Z902,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3958 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,(R (R Z1733 u42 42) u50 50),Z2689⟩,⟨⟨(R u71 Z322 71),Z4034,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1124,Z1957,(R u121 Z2943 121)⟩,⟨⟨Z523,Z4123,Z523,Z523⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2254,Z3328⟩,⟨(R u71 Z733 71),Z1551,Z2461,Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3974 u14 14) u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1791,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z365 71),(R Z4056 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),(R u120 Z2054 120),(R u121 Z3143 121)⟩,⟨⟨Z576,Z4148,Z576,Z576⟩,Z1421,(R u101 Z2317 101),Z3443⟩,⟨Z778,Z1581,(R u121 Z2519 121),Z3875⟩⟩,⟨⟨⟨Z158,(R Z3993 u50 50),Z158,Z158⟩,(R Z994 u28 28),Z1865,(R u120 Z2834 120)⟩,⟨⟨Z436,(R Z4077 u62 62),Z436,Z436⟩,Z1220,(R Z2164 u122 122),(R (R Z3232 u59 59) u61 61)⟩,⟨Z599,(R (R Z1469 u25 25) u61 61),Z2371,Z3589⟩,⟨Z802,Z1603,(R Z2591 u122 122),Z3908⟩⟩,⟨⟨⟨Z260,Z4016,Z260,Z260⟩,Z1023,(R u101 Z1899 101),(R u120 Z2901 120)⟩,⟨⟨Z483,Z4104,Z483,Z483⟩,(R u121 Z1280 121),Z2221,(R u60 Z3283 60)⟩,⟨Z686,Z1533,Z2411,Z3660⟩,⟨Z859,Z1641,Z2645,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3962 u14 14) u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z911,Z1752,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z331 71),Z4039,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z3037 121)⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,Z1372,Z2262,Z3334⟩,⟨(R u71 Z742 71),Z1556,Z2465,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,Z1817,(R u120 Z2794 120)⟩,⟨⟨(R u71 Z369 71),(R Z4063 u62 62),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R u121 Z2093 121),Z3155⟩,⟨⟨Z582,(R (R Z4156 u50 50) u62 62),Z582,Z582⟩,Z1426,(R (R (R Z2354 u14 14) u42 42) u62 62),Z3508⟩,⟨Z787,Z1585,(R u121 Z2532 121),Z3883⟩⟩,⟨⟨⟨Z179,Z4000,Z179,Z179⟩,Z1002,(R u37 Z1873 37),Z2843⟩,⟨⟨Z467,Z4084,Z467,Z467⟩,(R u120 Z1226 120),(R Z2169 u122 122),Z3247⟩,⟨Z631,Z1475,Z2375,Z3616⟩,⟨Z808,Z1616,Z2601,Z3919⟩⟩,⟨⟨⟨Z290,(R Z4020 u26 26),Z290,Z290⟩,Z1051,(R u37 Z1906 37),(R u120 Z2908 120)⟩,⟨⟨Z487,(R Z4108 u50 50),Z487,Z487⟩,Z1322,(R u60 Z2229 60),(R u120 Z3298 120)⟩,⟨Z699,Z1537,Z2420,Z3716⟩,⟨Z891,Z1654,(R u60 Z2656 60),(R Z3942 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3966 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z916,Z1758,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z338 7),Z4043,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z3041 121)⟩,⟨⟨Z541,(R Z4135 u42 42),Z541,Z541⟩,Z1384,(R Z2273 u124 124),Z3382⟩,⟨(R u71 Z749 71),Z1560,Z2479,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,Z1842,Z2798⟩,⟨⟨(R u1 Z389 1),Z4067,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1193,(R u121 Z2106 121),Z3200⟩,⟨Z591,Z1434,Z2361,Z3524⟩,⟨Z794,Z1590,Z2574,Z3896⟩⟩,⟨⟨⟨Z184,Z4004,Z184,Z184⟩,Z1009,(R u37 (R Z1888 u5 5) 37),(R u120 Z2887 120)⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,(R u121 Z1265 121),(R (R Z2194 u41 41) u59 59),Z3260⟩,⟨Z644,Z1498,Z2382,Z3633⟩,⟨(R u65 Z840 65),(R Z1631 u28 28),(R (R Z2618 u49 49) u59 59),Z3923⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4024 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1072 u69 69),(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨⟨Z497,(R Z4114 u42 42),Z497,Z497⟩,Z1331,(R u60 Z2233 60),(R u120 Z3305 120)⟩,⟨Z703,Z1541,Z2434,Z3724⟩,⟨Z897,Z1658,(R u120 Z2674 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3970 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1765,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z344 7),Z4052,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2029,(R u121 Z3136 121)⟩,⟨⟨(R Z570 u28 28),(R Z4141 u50 50),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1390,(R u101 Z2310 101),Z3390⟩,⟨Z768,Z1565,Z2485,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z977,Z1848,Z2824⟩,⟨⟨(R u65 Z421 65),Z4071,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1212 120),Z2152,(R Z3207 u122 122)⟩,⟨Z595,(R Z1445 u124 124),Z2367,Z3575⟩,⟨Z798,Z1595,Z2583,Z3902⟩⟩,⟨⟨⟨Z188,Z4009,Z188,Z188⟩,Z1018,(R u101 Z1892 101),(R u120 Z2892 120)⟩,⟨⟨Z479,(R Z4099 u62 62),Z479,Z479⟩,(R u121 Z1274 121),Z2217,Z3264⟩,⟨(R Z651 u69 69),Z1527,Z2392,Z3645⟩,⟨(R u65 Z849 65),Z1636,Z2641,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4028 u26 26) u50 50),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1087,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,(R Z1339 u122 122),(R u60 Z2243 60),Z3319⟩,⟨(R u7 Z713 7),Z1545,Z2456,Z3760⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),(R Z3951 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,(R (R Z1737 u42 42) u50 50),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z327 71),Z4036,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z525,(R Z4128 u62 62),Z525,Z525⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2256,Z3329⟩,⟨(R u71 Z736 71),Z1553,Z2462,Z3791⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3975 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,Z1799,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),(R u120 Z2056 120),(R u121 Z3144 121)⟩,⟨⟨Z577,(R Z4151 u62 62),Z577,Z577⟩,Z1422,(R u101 Z2320 101),Z3445⟩,⟨(R Z779 u14 14),Z1582,(R u121 Z2523 121),Z3880⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,(R Z995 u28 28),Z1867,(R u120 Z2837 120)⟩,⟨⟨Z440,Z4078,Z440,Z440⟩,(R u120 Z1221 120),(R Z2166 u122 122),(R (R Z3233 u59 59) u61 61)⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1470 u25 25) u61 61),Z2372,Z3591⟩,⟨Z803,Z1604,(R Z2592 u122 122),Z3910⟩⟩,⟨⟨⟨Z284,(R Z4017 u26 26),Z284,Z284⟩,Z1032,(R u101 Z1901 101),(R u120 Z2903 120)⟩,⟨⟨Z484,(R Z4105 u42 42),Z484,Z484⟩,Z1315,Z2222,(R u120 Z3292 120)⟩,⟨Z694,Z1534,Z2414,Z3663⟩,⟨Z864,Z1647,Z2646,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3963 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,Z912,Z1753,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z332 71),Z4040,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z3038 121)⟩,⟨⟨Z535,(R Z4132 u42 42),Z535,Z535⟩,Z1374,Z2264,Z3335⟩,⟨(R u71 Z745 71),Z1557,Z2472,Z3825⟩⟩,⟨⟨⟨Z87,(R Z3981 u26 26),Z87,Z87⟩,Z961,Z1818,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z370 71),Z4064,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1183,(R u121 Z2096 121),Z3186⟩,⟨⟨Z583,(R Z4157 u50 50),Z583,Z583⟩,Z1428,Z2356,Z3510⟩,⟨Z788,Z1586,Z2537,Z3884⟩⟩,⟨⟨⟨Z181,Z4001,Z181,Z181⟩,Z1003,(R u37 Z1879 37),Z2850⟩,⟨⟨Z469,(R Z4085 u42 42),Z469,Z469⟩,(R u120 Z1227 120),Z2170,Z3257⟩,⟨Z632,Z1481,Z2376,Z3618⟩,⟨Z809,(R Z1627 u28 28),Z2604,Z3920⟩⟩,⟨⟨⟨Z291,(R Z4021 u26 26),Z291,Z291⟩,Z1054,(R u37 Z1907 37),(R u120 Z2909 120)⟩,⟨⟨Z488,Z4109,Z488,Z488⟩,Z1325,Z2230,(R u120 Z3299 120)⟩,⟨Z700,Z1538,Z2430,Z3719⟩,⟨Z892,Z1655,Z2657,Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3967 u14 14),Z35,Z35⟩,Z917,Z1760,Z2748⟩,⟨⟨(R u7 Z341 7),(R Z4044 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),Z2011,(R Z3050 u124 124)⟩,⟨⟨Z546,(R (R Z4138 u42 42) u62 62),Z546,Z546⟩,Z1385,(R Z2274 u124 124),Z3384⟩,⟨(R u71 Z751 71),Z1562,Z2482,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,Z1843,Z2799⟩,⟨⟨(R u1 Z392 1),Z4068,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1194,(R u121 Z2109 121),Z3204⟩,⟨Z592,Z1437,Z2362,Z3550⟩,⟨Z795,Z1591,Z2577,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z185,Z4005,Z185,Z185⟩,Z1012,(R u101 Z1889 101),(R u120 Z2888 120)⟩,⟨⟨Z476,Z4090,Z476,Z476⟩,(R u121 Z1268 121),(R Z2195 u59 59),Z3261⟩,⟨(R Z646 u69 69),Z1499,Z2385,Z3635⟩,⟨(R u65 Z843 65),(R Z1632 u28 28),(R Z2619 u59 59),Z3924⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4025 u26 26) u42 42),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1073 u69 69),(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨⟨Z499,(R Z4115 u42 42),Z499,Z499⟩,(R Z1336 u122 122),(R u60 Z2240 60),Z3306⟩,⟨Z704,Z1542,Z2435,Z3742⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),Z2676,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3971 u14 14) u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z1773,Z2784⟩,⟨⟨(R u71 Z361 71),Z4053,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1165 71),(R Z2034 u56 56),(R u121 Z3137 121)⟩,⟨⟨(R Z571 u28 28),(R Z4145 u62 62),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1391,(R u101 Z2311 101),Z3412⟩,⟨Z775,Z1566,Z2486,Z3864⟩⟩,⟨⟨⟨Z141,(R Z3990 u42 42),Z141,Z141⟩,Z980,Z1853,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z424 65),Z4072,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1213,Z2156,(R Z3209 u122 122)⟩,⟨Z596,(R Z1446 u124 124),Z2368,Z3577⟩,⟨Z799,Z1597,Z2586,(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z189,Z4010,Z189,Z189⟩,Z1020,(R u101 Z1895 101),(R u120 Z2896 120)⟩,⟨⟨Z480,(R Z4100 u62 62),Z480,Z480⟩,(R u121 Z1276 121),Z2218,(R u60 Z3270 60)⟩,⟨Z681,Z1530,Z2394,Z3651⟩,⟨(R u65 Z851 65),Z1637,Z2642,Z3930⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4029 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z512,Z4119,Z512,Z512⟩,(R Z1340 u122 122),Z2250,Z3321⟩,⟨(R u7 Z714 7),Z1546,Z2458,Z3762⟩,⟨Z904,(R u101 (R u65 Z1703 65) 101),Z2683,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
