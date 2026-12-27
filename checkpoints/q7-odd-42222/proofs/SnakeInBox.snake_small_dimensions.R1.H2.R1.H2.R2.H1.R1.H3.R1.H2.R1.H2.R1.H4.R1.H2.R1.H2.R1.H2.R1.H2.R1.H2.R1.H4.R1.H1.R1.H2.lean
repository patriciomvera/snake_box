import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102266661453876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 140200686117023) (lf 139104127590573)) (node (node (lf 647199) (lf 125357748158536) (lf 647199) (lf 647199)) (lf 90673421238059478307602444) (lf 8560262138234951729288) (lf 3482023)) (node (lf 30238247673875) (lf 103915996881045) (lf 136904298930391) (lf 3359063)) (node (lf 12819112095) (lf 9150449853405299277976) (lf 130307497681061) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 869299194305118384) (lf 1859795)) (node (node (lf 14026940557) (lf 15034122324) (lf 14026940557) (lf 14026940557)) (lf 11745452199) (lf 123709085524113) (lf 3473689)) (node (lf 7896026205551422750854) (lf 105015642742935) (lf 9150593986187843141784) (lf 3539313)) (node (lf 88521357631641) (lf 68723839311931) (lf 128108608643239) (lf 100066027552796))) (node (node (node (lf 40133852209157) (lf 15033909306) (lf 40133852209157) (lf 40133852209157)) (lf 8486322024707295297670) (lf 125908377182341) (lf 16712007896)) (node (node (lf 7748434236364146507923) (lf 1835120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 119311307415701) (lf 3424565)) (node (lf 6789122479188201341064) (lf 35737953542185) (lf 123709890928797) (lf 10470088732)) (node (lf 8264866511433774596240) (lf 139100906021045) (lf 57731273269289) (lf 98967321215016))) (node (node (node (lf 6198790635083801870468) (lf 138551351017536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521225897) (lf 99135754527523827993837576) (lf 17114579134)) (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 999917878962077846) (lf 3473729)) (node (lf 33537319477269) (lf 136901614297257) (lf 123709890961569) (lf 1835143)) (node (lf 8338730055520019054755) (lf 9298010295745849426076) (lf 136904835899593) (lf 98967589650476)))) (node (node (node (node (lf 1204359) (lf 12080242740) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 140200551833775) (lf 1957999)) (node (node (lf 1302673) (lf 138551887888456) (lf 1302673) (lf 1302673)) (lf 130303739125925) (lf 1486246156383649858) (lf 3326217)) (node (lf 47832447000599) (lf 846776247694688404) (lf 136903762043033) (lf 3514795)) (node (lf 12819095703) (lf 105016045559987) (lf 128108474179749) (lf 116558433779736))) (node (node (node (lf 13221666949) (lf 15033876534) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 869298094524989600) (lf 1024121)) (node (node (lf 11879587985) (lf 136353669906516) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 14430150867) (lf 3178785)) (node (lf 84626873552489231146975240) (lf 855785096552431766) (lf 1827027) (lf 3449251)) (node (lf 123705863954585) (lf 68723570860061) (lf 1071984270166999206) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 136351925076026) (lf 40134926016521) (lf 40134926016521)) (lf 89464347826474012186542088) (lf 1630279) (lf 136904768684216)) (node (node (lf 46730922074131) (lf 126459138850916) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 972894631594852500) (lf 3408183)) (node (lf 7969822190145161576584) (lf 35737953443865) (lf 15101321431) (lf 12080701492)) (node (lf 8265006124671490523280) (lf 106115557138605) (lf 66527500738601) (lf 11274838056))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 8560118009301034123400) (lf 119310502125765) (lf 70926889590849)) (node (lf 117108525703317) (lf 12550824099) (lf 48934106603545) (lf 3227973)) (node (lf 103914654638229) (lf 136902151184565) (lf 1013431976714698912) (lf 1106032)) (node (lf 29140078370853) (lf 35738356244527) (lf 1117020816129425608) (lf 109962706092076)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 1581121) (lf 16040902830)) (node (node (lf 1433759) (lf 1835087) (lf 1433759) (lf 1433759)) (lf 130303739076749) (lf 663631) (lf 3211535)) (node (lf 100615985504407) (lf 1396149973103861798) (lf 136903762026697) (lf 3457383)) (node (lf 18144022470681) (lf 855787295844221082) (lf 1044961022799544484) (lf 126454038577176))) (node (node (node (lf 319495) (lf 138550679928886) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 46734412161093) (lf 1024101)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 14430134419) (lf 3424553)) (node (lf 84628054252200188107194376) (lf 31339772813353) (lf 1810525) (lf 3219847)) (node (lf 106113677893777) (lf 35738221912093) (lf 62129454243941) (lf 15033663516))) (node (node (node (lf 92918464454789) (lf 109964048269376) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 117661167575174) (lf 16980476124)) (node (node (lf 46730922074117) (lf 17047519332) (lf 46730922074117) (lf 46730922074117)) (lf 106114751733905) (lf 1540282755513507910) (lf 3522871)) (node (lf 32437539397651) (lf 106115288719541) (lf 123710025162911) (lf 12886007872)) (node (lf 11476967587) (lf 139101174472861) (lf 62129453998121) (lf 117659019165736))) (node (node (node (lf 42334217805837) (lf 15435874371) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 128107668906183) (lf 3195139)) (node (lf 99516339626117) (lf 103916265447603) (lf 48933972287513) (lf 3424585)) (node (lf 8117414157133615939732) (lf 106115288604825) (lf 15369789603) (lf 16912539772)) (node (lf 55528894308389) (lf 34638576148527) (lf 68727060930667) (lf 15033794604)))) (node (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 96718788228421268019740704) (lf 111225344864161882050265136)) (node (node (lf 5435957257) (lf 16643981391) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 1712209) (lf 3457297)) (node (lf 118209782210711) (lf 105015777091751) (lf 123709622395033) (lf 3375473)) (node (lf 35736342732825) (lf 1548349) (lf 1612349146718330918) (lf 17046896664))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 97926681115943859833552900) (lf 827445)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 119311307530389) (lf 3391789)) (node (lf 119307280507029) (lf 66524816023607) (lf 16980353237) (lf 3342721)) (node (lf 123705863905425) (lf 106115557187765) (lf 62129454243913) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 15033958464) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402121) (lf 44535120453641) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 17047535718) (lf 86321931657363) (lf 86321931657363)) (lf 864788446778294416) (lf 122610110881943) (lf 3350935)) (node (lf 12550643867) (lf 106115288719529) (lf 123710025212121) (lf 14228185172)) (node (lf 12013854883) (lf 139100905906333) (lf 128108608659625) (lf 11275206696))) (node (node (node (lf 95118293049477) (lf 13422420040) (lf 95118293049477) (lf 95118293049477)) (lf 102266259734699) (lf 119310502109321) (lf 3350935)) (node (lf 6641530511650192507012) (lf 99517816152213) (lf 119311441764553) (lf 3195211)) (node (lf 2214846487) (lf 7084382990303170461848) (lf 13134568226422339960868) (lf 94568200896536)) (node (lf 125905424130211) (lf 106115691372719) (lf 68727060930605) (lf 136350985551916))))) (node (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 140200551866551) (lf 16913375460)) (node (node (lf 647215) (lf 126457259802696) (lf 647215) (lf 647215)) (lf 97318390292645) (lf 8560262142083443769480) (lf 3522821)) (node (lf 47830433718291) (lf 846777897163571364) (lf 123709622509721) (lf 3473751)) (node (lf 14966595743) (lf 1531963) (lf 125909316706469) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 12214460470) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 869299194305118368) (lf 1859763)) (node (node (lf 10805715081) (lf 125358553464916) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 15034097864) (lf 3490073)) (node (lf 1253401) (lf 855785096552530086) (lf 1827037) (lf 3252619)) (node (lf 106113677910173) (lf 33539064504365) (lf 131407277777095) (lf 102265050841116))) (node (node (node (lf 40134925950981) (lf 125356808634426) (lf 40134925950981) (lf 40134925950981)) (lf 1384489) (lf 116561655931012) (lf 16712007864)) (node (node (lf 1220629) (lf 16644833400) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 121510330671253) (lf 3473717)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 139103322218653) (lf 11275395112)) (node (lf 8265006124671624773784) (lf 103916399599773) (lf 66528037642341) (lf 100066832859176))) (node (node (node (lf 7379382255801213173892) (lf 17047224384) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 99135754527527676485877768) (lf 140203706269886)) (node (node (lf 117110136283283) (lf 17047683192) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 999917328870719638) (lf 3506497)) (node (lf 51129237020685) (lf 136901614297241) (lf 1013431976714764496) (lf 15301640199)) (node (lf 1351717) (lf 9298023808193998979228) (lf 136904835899561) (lf 100067101294636)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 140200551833759) (lf 62129856929839)) (node (node (lf 1433745) (lf 17047289928) (lf 1433745) (lf 1433745)) (lf 130304812884139) (lf 5436448837) (lf 3178765)) (node (lf 47832446984211) (lf 846777897163456660) (lf 123709622493385) (lf 3391845)) (node (lf 14966579351) (lf 105016045559979) (lf 130307497435301) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 565315) (lf 991333)) (node (node (lf 14027071633) (lf 138552693194836) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 1745107) (lf 3227943)) (node (lf 84628054252200188107210772) (lf 855784546461073558) (lf 1826971) (lf 3473785)) (node (lf 123708011454623) (lf 35738221977645) (lf 1044962122311188646) (lf 10469629980))) (node (node (node (lf 40134926082057) (lf 138550948364346) (lf 40134926082057) (lf 40134926082057)) (lf 89464347826477860678582280) (lf 56630687899719) (lf 2072701)) (node (node (lf 29139004497941) (lf 15301738596) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 990909030104334484) (lf 3424567)) (node (lf 7969822190145161560200) (lf 66524816023593) (lf 17114603743) (lf 12214919222)) (node (lf 1335331) (lf 106115557138589) (lf 57731139051561) (lf 109962437656616))) (node (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034107016) (lf 128106595147973) (lf 70926889525313)) (node (lf 99516071190661) (lf 12550824083) (lf 66526426882121) (lf 3342661)) (node (lf 121508719763613) (lf 101716973658265) (lf 1013431976446263456) (lf 16643981319)) (node (lf 24741763391493) (lf 35738356244511) (lf 1049465172316979368) (lf 11543371820)))) (node (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 96716463925156082222497824) (lf 17047609518)) (node (node (lf 95668115996806) (lf 15301640271) (lf 95668115996806) (lf 95668115996806)) (lf 6936768500368374268044) (lf 647239) (lf 3244303)) (node (lf 118209782161559) (lf 1396149973103861782) (lf 119311307448473) (lf 3506535)) (node (lf 35736342749213) (lf 855787295844155546) (lf 1062975421309026468) (lf 10201464856))) (node (node (node (lf 581639) (lf 17047142454) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 55531042054213) (lf 1024085)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 1728659) (lf 3457321)) (node (lf 88520954929301) (lf 31339772813337) (lf 15101305045) (lf 3391869)) (node (lf 123705863938193) (lf 68723839311917) (lf 57731273498697) (lf 125354795368476))) (node (node (node (lf 92919001325701) (lf 12885549120) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402149) (lf 126457260597382) (lf 16980476092)) (node (node (lf 46732801155093) (lf 15435956326) (lf 46732801155093) (lf 46732801155093)) (lf 864788446912544936) (lf 1540282755513507862) (lf 3359035)) (node (lf 87421711769747) (lf 101717107974313) (lf 140202833862815) (lf 13422878792)) (node (lf 12013838499) (lf 103915996946589) (lf 66527500509225) (lf 15033761832))) (node (node (node (lf 9887797112474236461060) (lf 917571) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102815948431523) (lf 128106595147913) (lf 3227907)) (node (lf 117108525670533) (lf 101716973740181) (lf 66526426865689) (lf 3457353)) (node (lf 8117414157133615939724) (lf 136902151184553) (lf 15504007331) (lf 2080903)) (node (lf 55528894341157) (lf 34638576148511) (lf 62129722712109) (lf 125355869110316)))) (node (node (node (node (lf 4630814725) (lf 17047126068) (lf 4630814725) (lf 4630814725)) (lf 8412526040113757855876) (lf 96718788228420168508112928) (lf 111225898279995991998988336)) (node (node (lf 82209907429036952849055752) (lf 16912449615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702695) (lf 62127843418185) (lf 3490065)) (node (lf 6715326495144419672198) (lf 105015777091735) (lf 136904298930329) (lf 3441009)) (node (lf 35736342732817) (lf 35738222026805) (lf 1612345848116068390) (lf 92369446043676))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 125908377215173) (lf 696373)) (node (node (lf 10403111059) (lf 17047404630) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 121510330785941) (lf 3440941)) (node (lf 88520954929289) (lf 31339772715033) (lf 14832803997) (lf 10200743943)) (node (lf 123708011454617) (lf 139101174472891) (lf 62129454243881) (lf 138548935098396))) (node (node (node (lf 110511187435657) (lf 125357211287616) (lf 110511187435657) (lf 110511187435657)) (lf 128104984289445) (lf 48933703852041) (lf 140203773386943)) (node (node (lf 99516071190675) (lf 16643981424) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 999917878962176198) (lf 3375425)) (node (lf 837756402579759250) (lf 106115288719513) (lf 123710025212065) (lf 14362001415)) (node (lf 15235080355) (lf 7084401006900703232156) (lf 136904835915977) (lf 136350717116456))) (node (node (node (lf 94567664820356) (lf 116561655005256) (lf 94567664820356) (lf 94567664820356)) (lf 102266259726498) (lf 8560262142083443769540) (lf 3391749)) (node (lf 7822122132367603810436) (lf 103916265447589) (lf 136903762043093) (lf 3244363)) (node (lf 86441664369572614550798358) (lf 9150449853405433594024) (lf 130307766132963) (lf 98966247473176)) (node (lf 99517413499043) (lf 106115691372703) (lf 62129722466349) (lf 138550008840236))))) (node (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 140200551866543) (lf 15906668716)) (node (node (lf 9961593105864873607174) (lf 13422690376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577771) (lf 647245) (lf 3547567)) (node (lf 30238650343447) (lf 846777897163571348) (lf 136903762043081) (lf 3490135)) (node (lf 10671579287) (lf 1414164371881812010) (lf 130307766132933) (lf 109961363914776))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 869299194305052832) (lf 1728691)) (node (node (lf 11879456905) (lf 126458065109076) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 14027391120) (lf 3522841)) (node (lf 18143619768341) (lf 855785096552530070) (lf 1810643) (lf 3375481)) (node (lf 123705863954589) (lf 68723570860085) (lf 131407277777063) (lf 105563585773596))) (node (node (node (lf 22541666230281) (lf 126456320278586) (lf 22541666230281) (lf 22541666230281)) (lf 57727112224777) (lf 125357748953220) (lf 16711876792)) (node (node (lf 15944596496403) (lf 16913268860) (lf 15944596496403) (lf 15944596496403)) (lf 97318524526761) (lf 990910679573217476) (lf 3522869)) (node (lf 7969822190145161576596) (lf 66524816023605) (lf 139103053717661) (lf 11543830572)) (node (lf 8265006124671624773776) (lf 139100906021037) (lf 62129454227529) (lf 102265856147496))) (node (node (node (lf 7379454313395251101828) (lf 13422362691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 99135754527527676485861384) (lf 140203706269886)) (node (node (lf 86321931657349) (lf 17047715964) (lf 86321931657349) (lf 86321931657349)) (lf 12282388643) (lf 1777753) (lf 3522881)) (node (lf 103914654638235) (lf 106115288703145) (lf 8302034753247350751392) (lf 15301927012)) (node (lf 24741763391523) (lf 1564735) (lf 128108474212521) (lf 102266124582956)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 7084410014100092207262) (lf 62129856897071)) (node (node (lf 1302663) (lf 14227767375) (lf 1302663) (lf 1302663)) (lf 130303739125901) (lf 7315529805) (lf 3244301)) (node (lf 47832447049751) (lf 1499191) (lf 136904298930389) (lf 3539301)) (node (lf 14966841503) (lf 105016045559963) (lf 1062977070778040516) (lf 15033630744))) (node (node (node (lf 73735) (lf 12214730806) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 581699) (lf 991317)) (node (node (lf 14027202705) (lf 17047388244) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 14295916691) (lf 3375401)) (node (lf 84628054252196339615170568) (lf 1515577) (lf 1728667) (lf 3539321)) (node (lf 88521223381137) (lf 35738221977629) (lf 1071983720075411622) (lf 116558702215196))) (node (node (node (lf 79791760533807327459983364) (lf 17047175226) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 89464347826477860678565896) (lf 98531217821735768159698950) (lf 14020102025498287898684)) (node (node (lf 46731190542357) (lf 136354743648356) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 990910679573102740) (lf 3473719)) (node (lf 1269787) (lf 66524816023577) (lf 15101321375) (lf 12482723847)) (node (lf 2617548835) (lf 139101174472885) (lf 66528037642313) (lf 11274936360))) (node (node (node (lf 42334217707533) (lf 1835075) (lf 42334217707533) (lf 42334217707533)) (lf 32438747504683) (lf 110514274869385) (lf 70926621089857)) (node (lf 117108257235077) (lf 1482805) (lf 48934106505241) (lf 3342663)) (node (lf 6936696433977169445004) (lf 136901614280873) (lf 1013430876934635680) (lf 16644104312)) (node (lf 55528357437477) (lf 35738356211759) (lf 1117020815994978472) (lf 116559775957036)))) (node (node (node (node (lf 1409392645) (lf 12080513076) (lf 1409392645) (lf 1409392645)) (lf 8412526040113757855906) (lf 96718788228421268288241712) (lf 70926084202577)) (node (node (lf 1187857) (lf 15435874383) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 778319) (lf 3260687)) (node (lf 100615985488019) (lf 1396146674501730326) (lf 136903762026649) (lf 3539303)) (node (lf 35736342749209) (lf 846779546229620890) (lf 1892455) (lf 136349643374616))) (node (node (node (lf 1122439) (lf 105565599039546) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 46734143692805) (lf 1024053)) (node (node (lf 10403094675) (lf 14362214486) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 1744981) (lf 3506473)) (node (lf 84122774184073) (lf 35737953558569) (lf 16980386013) (lf 3416479)) (node (lf 123708011454621) (lf 68723839311901) (lf 57731273498665) (lf 126454307012636))) (node (node (node (lf 110511187370117) (lf 116561118134336) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824393) (lf 126458200121478) (lf 16980345020)) (node (node (lf 46731190509573) (lf 136354877866086) (lf 46731190509573) (lf 46731190509573)) (lf 797232803100295312) (lf 1540279456911376406) (lf 3391803)) (node (lf 102814874558611) (lf 101717107974297) (lf 17114587351) (lf 647175)) (node (lf 15235063971) (lf 139100905971885) (lf 136904835916005) (lf 125355600674856))) (node (node (node (lf 95117487743109) (lf 16643981379) (lf 95117487743109) (lf 95117487743109)) (lf 102816082649251) (lf 128107132035269) (lf 3252619)) (node (lf 117110136348821) (lf 103915996995749) (lf 66526426767385) (lf 3490121)) (node (lf 8117414155484147122316) (lf 136902151184537) (lf 126459139874978) (lf 85772107743256)) (node (lf 95119098552483) (lf 11732417495893935505438) (lf 68727060930661) (lf 126455380754476)))) (node (node (node (node (lf 78582687194285503361908741) (lf 102266795671606) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368103) (lf 106115691421881) (lf 111225898279995991730552880)) (node (node (lf 10805715085) (lf 2080847) (lf 10805715085) (lf 10805715085)) (lf 12819243183) (lf 62127843385361) (lf 3375385)) (node (lf 7895918115861830975622) (lf 105015642841255) (lf 136903761928345) (lf 3457393)) (node (lf 35736342700049) (lf 35738222026797) (lf 13208364209916567142438) (lf 94568469331996))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 6715398561535624495238) (lf 117111478853765) (lf 2039929)) (node (node (lf 14161207443) (lf 15302656100) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 117112149942421) (lf 3457325)) (node (lf 88520954912905) (lf 66524279136297) (lf 16980353181) (lf 10201653272)) (node (lf 123708011454609) (lf 103916399665325) (lf 66527500755017) (lf 17046929436))) (node (node (node (lf 110512261177481) (lf 12885819456) (lf 110512261177481) (lf 110512261177481)) (lf 128105521160357) (lf 99135754527527676485877828) (lf 17114710238)) (node (node (lf 117108257235091) (lf 16912449648) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 999917878962176150) (lf 3408193)) (node (lf 1286173) (lf 136902151184567) (lf 123710025179345) (lf 14362402902)) (node (lf 12013887651) (lf 9298023808194401697948) (lf 136904835915945) (lf 138549740404776))) (node (node (node (lf 94568470126724) (lf 117661166649416) (lf 94568470126724) (lf 94568470126724)) (lf 1417261) (lf 7969930299079227113608) (lf 3416479)) (node (lf 7822230218758660702340) (lf 103916265447573) (lf 119311441764505) (lf 3342667)) (node (lf 10805829787) (lf 9150449853405433594008) (lf 128108474425509) (lf 100065759117336)) (node (lf 125905692565667) (lf 140200686117047) (lf 68726792429613) (lf 17047060524))))) (node (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 140200551866527) (lf 16913375404)) (node (node (lf 1187975) (lf 136352864600136) (lf 1187975) (lf 1187975)) (lf 103915460059301) (lf 876623) (lf 3383707)) (node (lf 47830836387863) (lf 828761849185206420) (lf 119311441666201) (lf 3539287)) (node (lf 12819095707) (lf 1414164371881811994) (lf 130307766132901) (lf 10201194520))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 869299194036617376) (lf 15168323762)) (node (node (lf 14026940553) (lf 14227996756) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 15034097808) (lf 3440927)) (node (lf 48929945346057) (lf 828762948696850582) (lf 1810587) (lf 3424633)) (node (lf 106113677910169) (lf 33539064438813) (lf 1071984270166999238) (lf 10469531676))) (node (node (node (lf 40133852274697) (lf 12483166266) (lf 40133852274697) (lf 40133852274697)) (lf 89464347826477860678582308) (lf 125358554259588) (lf 136904768684216)) (node (node (lf 29138736029715) (lf 2080992) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 990910679573217428) (lf 3359031)) (node (lf 7969822186296669536392) (lf 31339638497305) (lf 1826911) (lf 12080021511)) (node (lf 8265006124671624741008) (lf 139100906021021) (lf 62129454227497) (lf 105564391079976))) (node (node (node (lf 7379454317793297612932) (lf 647235) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118005452542083208) (lf 114912455614661) (lf 70926889590897)) (node (lf 99516339658901) (lf 12282388627) (lf 48934106603593) (lf 3547567)) (node (lf 103914386186389) (lf 106115288703129) (lf 1013431976714764448) (lf 15436144742)) (node (lf 29139809902627) (lf 35738356244535) (lf 136904835670185) (lf 105564659515436)))) (node (node (node (node (lf 89070240841860) (lf 15033860148) (lf 89070240841860) (lf 89070240841860)) (lf 125906229502117) (lf 9371810785588751483038) (lf 140203773452463)) (node (node (lf 1433735) (lf 14362001487) (lf 1433735) (lf 1433735)) (lf 130304812884133) (lf 5167947789) (lf 3162383)) (node (lf 100615582834835) (lf 34638307581975) (lf 123709622493337) (lf 3359079)) (node (lf 1318945) (lf 855787295844221098) (lf 1062977070778040484) (lf 125354526933016))) (node (node (node (lf 188423) (lf 136351656640566) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 1613893) (lf 991285)) (node (node (lf 7674638256168252833928) (lf 15034138710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189365801) (lf 1761491) (lf 3408169)) (node (lf 84628054252200188107210760) (lf 35737953558581) (lf 122060556353690) (lf 3187075)) (node (lf 123705863938201) (lf 68723839311925) (lf 1908841) (lf 117658213859356))) (node (node (node (lf 84122371432581) (lf 12885450816) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824421) (lf 127008023060679) (lf 139104127525053)) (node (node (lf 29138736029701) (lf 138553766936676) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 1761367) (lf 3506487)) (node (lf 32437673631771) (lf 66524279021593) (lf 140202833862871) (lf 12483354682)) (node (lf 11208532131) (lf 139101174472877) (lf 66528037642281) (lf 116559507521576))) (node (node (node (lf 24740957888517) (lf 15301640259) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 128107132035271) (lf 1729453183732744304)) (node (lf 117110136316053) (lf 11363464596172608667668) (lf 66526426882073) (lf 3375433)) (node (lf 8117288054694580748428) (lf 136901614280857) (lf 15504023779) (lf 16912449543)) (node (lf 29139809902597) (lf 35738356211743) (lf 1941613) (lf 117659287601196)))) (node (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 8412490009117514285188) (lf 96718788228421268288241696) (lf 111225898279995991999184944)) (node (node (lf 1140957193) (lf 917583) (lf 1140957193) (lf 1140957193)) (lf 8707709976289488437388) (lf 909391) (lf 3326223)) (node (lf 118209782145171) (lf 11437260579666835849238) (lf 136904298930377) (lf 3285391)) (node (lf 18143888220177) (lf 855786745484361882) (lf 1612349146718330950) (lf 138548666662936))) (node (node (node (lf 1237127) (lf 12482797626) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 55530236715013) (lf 827477)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 26941055115281) (lf 119311307530437) (lf 3522857)) (node (lf 101715094462613) (lf 35737953558553) (lf 15101304989) (lf 3383707)) (node (lf 106113677861009) (lf 33538661785629) (lf 66528037642343) (lf 10469900316))) (node (node (node (lf 110512261111941) (lf 117660629778496) (lf 110512261111941) (lf 110512261111941)) (lf 128104984289447) (lf 1646665) (lf 139104060407996)) (node (node (lf 46732801187861) (lf 138553901154406) (lf 46732801187861) (lf 46732801187861)) (lf 864788446912544912) (lf 12617996333166656798742) (lf 3277119)) (node (lf 10537361555) (lf 136901614297269) (lf 17114587295) (lf 14227767303)) (node (lf 11476983971) (lf 139100905971869) (lf 128108608659657) (lf 126455112319016))) (node (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 95669055742114) (lf 128107668906181) (lf 3326211)) (node (lf 117110136283269) (lf 103915996995733) (lf 123709622509781) (lf 3539273)) (node (lf 8117414157133615890572) (lf 136901614182553) (lf 1876069) (lf 92369177608216)) (node (lf 99517145063587) (lf 140200686117051) (lf 62129722662957) (lf 11543642156)))) (node (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 106115691421873) (lf 111225898279994892218925104)) (node (node (lf 11879456909) (lf 117661971955796) (lf 11879456909) (lf 11879456909)) (lf 16040468655) (lf 12396576851988690042896) (lf 3424537)) (node (lf 7896026205551489900678) (lf 100617327796375) (lf 8265118743802991411352) (lf 3482023)) (node (lf 10625473221738958618640) (lf 35738222026781) (lf 131407277777123) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 117660227125306) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 125907571875973) (lf 13872528070709319761976)) (node (node (lf 12013756563) (lf 15436873830) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 121510599237781) (lf 3391797)) (node (lf 101715631349909) (lf 66524279136281) (lf 139103322218709) (lf 10469212167)) (node (lf 7084274890716363292816) (lf 103916399665309) (lf 66527500754985) (lf 94569274638376))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 128104447385737) (lf 99135164195684672269221896) (lf 17114710206)) (node (node (lf 99516339626131) (lf 2080880) (lf 99516339626131) (lf 99516339626131)) (lf 12148170915) (lf 972895731106496662) (lf 3440961)) (node (lf 18143888236565) (lf 101717107875993) (lf 123710025179297) (lf 1835015)) (node (lf 15235113123) (lf 9298023808194401632412) (lf 128108608430249) (lf 17047027752))) (node (node (node (lf 647185) (lf 15034024008) (lf 647185) (lf 647185)) (lf 90673421238059478307651620) (lf 8560226109437932765320) (lf 3449251)) (node (lf 1237015) (lf 101716973625493) (lf 123709622509769) (lf 3342673)) (node (lf 10805829783) (lf 9150449853405433495704) (lf 130307497681093) (lf 102264782405656)) (node (lf 125906229436579) (lf 140200686117039) (lf 59930162339885) (lf 100067638165556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c3a883390ed9 0x23a615d841491cf 0x1fe446d839d07ce 0x10ec26248eb9092) (w 0x22bc275887e91db 0x8a4306859891df 0x23c606d800e8453 0x23ce0fb8207001d)) (q (w 0x6ce0d981a50125 0xc4a35fc7350d7d 0x19fc36048f58d8e 0x23de1e686528d83) (w 0x1bea47cc53f0ca1 0x424486730e46 0x224045840c91f7 0xff420183da91fb))) (q (q (w 0x1b9634286e491ff 0x19ca480c4af09c5 0x1a42339c0010cea 0x404286710e62) (w 0x240e39486de8ceb 0x241e20b89058e4e 0x85a484c1d50ae9 0x1b1a485c005001a)) (q (w 0x243e36d890d8e6e 0xad411384130622 0x1cdc3874911866a 0x24561b686429227) (w 0x190a48bc4b30c4d 0xd94210491986ae 0x247628a86449237 0x1cd4399491f86c6)))) (q (q (q (w 0x69c0db80928e67 0x21433c86969243 0xc2234bc6ed0cf3 0x110c2c846ed81ea) (w 0x131a492c5711247 0x136a493c0dd095a 0x1a1436249298952 0x24ae277887c8d8b)) (q (w 0x189a496c2270b31 0x1ca4365492f8956 0x24ce2a286569263 0x3a49ac4a909b9) (w 0x3dc007493785ce 0x84c007493981c6 0x66420d493b83fe 0x61405d811a927b))) (q (q (w 0xb8416f800e927f 0x250e48987249283 0x25162b785d90b51 0x1c9a4a3c4ad0c4d) (w 0xb6c19247278e52 0x252e084887c9293 0x3a368c6850da1 0x38c182494d81c6)) (q (w 0x15bc497494f85c2 0x254e25484de92a3 0x13224aac5150c8d 0x143443f49578b12) (w 0x190a4adc64512b3 0x14fc263495d8baa 0x12b44ac84c692bf 0x14fc43f496181c6))))) (q (q (q (q (w 0x18c4440496192c2 0x258e1ea820f1112 0x25960a680ff0181 0x19024b3c5450ca9) (w 0x38c43f850d12ae 0x14e432a4957895a 0x2204318888912d3 0x256c17d895712d7)) (q (w 0xc4c4b2838692af 0x259636986c707ce 0xe6448889511105 0x190427d887c92a3) (w 0x24b418a85af0212 0x18242b78883044e 0xf94445865f0c4e 0x12b4363870f12a2))) (q (q (w 0x106c33588848e1f 0xe6438786870db6 0x1c3e15a86311102 0x14344a8c541098d) (w 0x25b60cc87a910fe 0x1b6c20982bf1109 0x20e41f389650d0e 0x25b438787e9077a)) (q (w 0xc241cc89611112 0x1e143e5882112ae 0xdbc1b6835710a2 0x12b44ad832d06d2) (w 0x131a387c2e101c6 0x240c20949578a66 0x221418982bf0d96 0x1b2e254887d0212)))) (q (q (q (w 0x664365895710fd 0x1e143e589590f52 0xc1c1f3836f06da 0xf4c1de89631072) (w 0x12dc2c846cb8732 0x10bc26449618c42 0x17dc43e85790952 0x2204442810903da)) (q (w 0x1c2c2d785d50626 0x1a1c33e86410d8e 0x104c44186db0dba 0x106a33ec2b51222) (w 0x24b433587150dca 0x22042ea8883110a 0x190430486310b5e 0x222c1e0865f1112))) (q (q (w 0x19f41f283e71072 0x1e143e582b512b2 0xe64183836f06da 0xc4a33ec6cb0fd2) (w 0x1b1c27d87851296 0x1b6c3438645123a 0xf0441c83e70826 0x220415a86311112)) (q (w 0x23cc49d82fb0f96 0xe6438787530cfa 0x1e1233ec6cb0fd2 0x1ea40cc894b923a) (w 0x2204318888907ae 0x1c3c3a9893b05f6 0x1b6c335841492cb 0xc4c3638687110a)))))) (q (q (q (q (q (w 0x222441c810907ce 0x12a41eb83bf10fa 0x6644b682b50f52 0xdbc1b687850f96) (w 0x1fa433e8965060e 0x256a33ec3990d96 0x252a33ec67d05e2 0x19f633e832d066e)) (q (w 0xc8c19381890239 0x4740c586608d97 0x104c1f283251116 0x91c358867f0dbe) (w 0xd2415a86cb043a 0x13ec3c287cb0fd2 0x23cc4b189650b5e 0x190c322891d03c6))) (q (q (w 0x208416d8357060e 0xe6438787530cfa 0x19fe30385928cfb 0x188c16f800f0882) (w 0x18c4440893b060e 0xda41e683c91112 0x1c3c3a9867d10a2 0x1a4439886f88cfb)) (q (w 0x1a724a5c0850912 0x4ac4b1c6c70e6e 0x19f417e895a92cb 0x25b629c84ca8cfb) (w 0x11124b7c4fb0c89 0x15c431349718056 0x25d6318888112e7 0x12ac4ba86551111)))) (q (q (q (w 0x3dc00782f30cfa 0x25d64ad870f0ea6 0x220431885391111 0xbcc4ba84bb12e6) (w 0x1d4c07b800f12b6 0x15c42c8495b8e1e 0x25de48686ac92eb 0x1d4c184893b12d5)) (q (w 0x25e64ad867d0e1e 0x1324007844112d5 0x25644bc862505be 0x1d4c387867d12b6) (w 0x1c3e29a887e8cfb 0x21ec31988890caa 0x12bc43e49598cfa 0x1b1c18986270212))) (q (q (w 0x220c36d856f0d0e 0xad41f389110826 0x1e143e588210332 0xdbc1b6835705e2) (w 0xe6431b8881065a 0xf3442883d50fd2 0xf0441c83d70f52 0x21ec319888912b2)) (q (w 0xf9c48846c78cfa 0xa9c08e832492b7 0x3ec003823f0122 0x189c25780b90d96) (w 0x256c41082db060e 0x1ea43a987850332 0x21fa4b5c7cb1106 0x161c2bd896b0a36))))) (q (q (q (q (w 0x21441ea87e90732 0xf0441c83d7079a 0x2574319888912b2 0x220436386430bc6) (w 0x1b1e33e887b0c6e 0x1942478c0eb11e1 0x18cc44486c70e1e 0x1922363c67d10f6)) (q (w 0x25ae1b6870f8bc6 0x19124bcc5d50c81 0x6643c2897b86de 0xf5c3d4839912b6) (w 0x25ac3e583c11072 0xf543f483cd10a2 0x220c319888912b2 0x18dc44086c712f2))) (q (q (w 0x191233ec67d10f6 0x19f4410895986ae 0xf34406467d8d8e 0x99a363c65510ae) (w 0x25f62f2836b0412 0x19524bfc54b0cb9 0x17843244981879a 0x26163a7800e9307)) (q (w 0x3024c3c75311e5 0x3740074989895a 0x26363ac80929317 0x263e28e85131151) (w 0x20524c8c51d0c91 0x180432b49938b6e 0x1b724cbc3d5132b 0x194a4ccc2ef0d7e)))) (q (q (q (w 0xf3c32c499b8c02 0x36c18246598c02 0x26224cfc2e1133b 0x1cd435c49a181c6) (w 0x268e48284188d73 0x260a4d2c54f09b9 0x262c26449838a3a 0x194a4c5c6210ae2)) (q (w 0x111c24049a7879e 0x26a625584c6888f 0xc0a4d5c2df0605 0x1cd438549ad83ee) (w 0x26be16480928e17 0x26c621d898b0b21 0x1b0a35ec71f0d79 0xb9419349b38d02))) (q (q (w 0x60404949b5845a 0xca214ec29d136f 0x197a4dcc23107f2 0x10ec2c849bb87fa) (w 0x26fe2888648937b 0x21024e0c5170c91 0x241420d49c387ce 0x271e22784de938b)) (q (w 0x1caa4e4c66d1029 0x18ec45149cb8d02 0xf144b449cd8c72 0x27460c18660939f) (w 0x1e324e9c36d0c8d 0xf5418149d58a2e 0x276611a826693af 0x275a4edc40b0649))))))) (q (q (q (q (q (q (w 0x18042c749dd83f6 0x7ec18449df841e 0x19524f1c3d513c3 0x7e413349e5879e) (w 0x27a6151809293cf 0x202c4f5c6371021 0x18ec45449ed939a 0xba400749ef902e)) (q (w 0x152c2b349f185d6 0x27d61f2839093e7 0x27de1d583af0ff5 0x27e631d86351155) (w 0x24a4fdc2310125 0x108c4fec3ff0802 0x280633688c093ff 0x1952501c9690f75))) (q (q (w 0x281e2a28a0587a2 0x1eda4e9c5e713a5 0x18842634a098cda 0x28361eb86549417) (w 0x150c32a4a0f8a86 0x284e33587d89423 0x100c1924a158fba 0x28661e38654942f)) (q (w 0xe441ca818113d1 0x286e139839493d3 0x159a50ec66d0ed1 0x7d41314a1f8a9e) (w 0x24de17289369443 0x24a511c54f0cc1 0x231a512c405080e 0x6a40c181810cc2)))) (q (q (q (w 0x289e10483068307 0x106a514c39d1095 0xef41c84a2b9332 0x1be637c8488945b) (w 0x1632517c5e70c85 0x9cc1c7458d8876 0x6b40d080929463 0x70c04481c88343)) (q (w 0x7260c3815a8387 0x28ce22a85df08a1 0x28d6054829f0125 0x132251bc3fd0cc1) (w 0x12ac2624a3981da 0x28f608880929477 0x28fe2a484af09b5 0x290610584410b21))) (q (q (w 0x290e3d485cd0f6d 0x15bc522c4a90c4d 0x1ea42eb89b0948f 0x1ebc27784eb0eea) (w 0x18ac3d984e5148e 0x1d044a0862d0f5a 0x290a4a0c62f0f3e 0x1ecc2d785910876)) (q (w 0x26c631687ad0c56 0x15bc21d85d70b21 0x291e4c087a49487 0x1edc29c8a498cda) (w 0x18a43dd862f0f3e 0x1e92525c62d0f5a 0x18fa526c66d11ee 0x15bc4d889411496))))) (q (q (q (q (w 0x1e7a4a0c62b0f66 0x18a43dd862f149a 0x14fc3d849b18f6e 0x18fc27284c71497) (w 0x162c3d485d31362 0x1e6c31487bb0876 0x24ec07184ad0412 0x1e7c3a0862b0f66)) (q (w 0x25b431687ad0c5e 0x250449d84ad01c6 0x1eec317879f0e82 0x1ecc31687ad0c52) (w 0x12ac26549418c56 0x3dc4d8c53912db 0x1e7c4a08a4d8882 0x1ecc31487bb0c5e))) (q (q (w 0x250631687ad0c56 0x1394524ca490c7d 0x14e42db84ab098a 0x1eec317879f0f6e) (w 0x1ed431687ad0c52 0x3bc3ba4a4f9282 0x1e7c27284f5098e 0x294631687ad0c5e)) (q (w 0x1eb43148a4b0f75 0x29445244a4b8c5a 0x16f452587b70956 0x1e7c527843b0f52) (w 0x1ecc31487bb0c5e 0x1ed431687ad0c56 0x82c13349419282 0x1a5438b86d69493)))) (q (q (q (w 0xb441b884268d2b 0x1c10d46d7836e 0x1cdc3804215842a 0x16d411382468437) (w 0x1c5e2ec82648e03 0x18fa525c2270621 0x44c1934a4f89ea 0x1644011844294a3)) (q (w 0x294e520820b04ce 0x104c52ac9030d3d 0xc8c07f83e50256 0x10fc2c84a57864e) (w 0x296e29a865094b3 0x1052351c7090d45 0x7ac1264a5d873a 0x2986116832294bf))) (q (q (w 0x163a09dc13b04c5 0x146c3224a638bb2 0x4c2533c36314cb 0x1902534c4f10096) (w 0x14243224a6b8bc2 0x29be089832494db 0x1a82538c11309bd 0x4c4539c6b30e3e)) (q (w 0xafc1a4804b049a 0x29de336863e94eb 0x105a53cc66d11bd 0x1bec2444a7b8332) (w 0x29ee1cf8a7a8df7 0x1ac253ec117064d 0x25dc12549039206 0xf9c1138a4b14ff)))))) (q (q (q (q (q (w 0x2a0e10783089503 0x2a1610483650605 0x932358c7290d61 0x271431f4a879206) (w 0x2a2e11a83229513 0x2a2214cc29904f1 0x1a043594a8d8cda 0x272e4e586b28d03)) (q (w 0x292a547c5db0c81 0x23d2498c6df1262 0xc12343c6870212 0x3bc18248f581ea) (w 0x2a4e1bb891c9523 0x21254ac3751239 0xd0c43146918d22 0xaec1a68a8c952f))) (q (q (w 0x1a1634286a4951b 0xc0a34fc7290d3d 0xb1c04946a58792 0x112c2cd42c7859e) (w 0x2a6e08483129533 0x191254ec22d0d95 0x26cc3594a9f8a02 0x41408086748d67)) (q (w 0x26ce2278a3e8203 0xf9c209890f1535 0x18942644aa1866e 0x18941844aa3860e) (w 0x26da553c4c9154b 0x26de1938325054e 0x106a554c5390a5d 0x2522555c12f14aa)))) (q (q (q (w 0xef4184494986ae 0x243c20b4aad85ba 0x1bf42444aaf9536 0x1bf61d788628913) (w 0x1482558c3650615 0x151426584cd0952 0x2ad628084dc9567 0x28c00f813d00c5)) (q (w 0x2ade1b6830a827b 0x1bba4dcc3591371 0x117622e84d10436 0x1ba255cc5730c4d) (w 0x17413446e98e46 0x2af613981e09577 0x22d255fc74f0125 0x15c5244ac18a9e))) (q (q (w 0x2926291866080af 0x2b0e119860f0b51 0x17f62fe85f91195 0x522562c2d10125) (w 0x102c0494ac78226 0xb444d74ac98812 0xfec1fc8092935f 0x149429184da9597)) (q (w 0x2b3e0878140959b 0xc94191811113f5 0x2b4e07f831495a3 0x5b256ac3e50849) (w 0x149c1c8416d80ee 0xfd434a808495af 0x1a5610e831087eb 0x214347872f0d51))))) (q (q (q (q (w 0xff43b98aca8d53 0x2b6e08984e095b3 0x237a56ec2a90c21 0x27c41ca4adf8cce) (w 0x2b8e0aa839095c3 0x782572c1590721 0x2a414e4ae78ae2 0x1b4e39b86d2853b)) (q (w 0x17262e485cf1195 0xa4a39bc05104c5 0x19c4000427b84f6 0x2ba608484d28ce3) (w 0x24fa575c3fd084d 0xd409e493f806e 0x2bb61528276827b 0x902033c03500cd))) (q (q (w 0xe411e42418072 0x8fe01c823e847b 0x46a08fc037023d 0xdc090411b806e) (w 0x47601b811c8243 0x182031c03500c5 0xd40324061806a 0x277616f89dc80cb)) (q (w 0x113224fc491093d 0xb4026444d8066 0x1362158438805b 0x25f2115c0310455) (w 0xb7c4f1443980be 0x278e2558aa892fb 0x256a554c4e915d1 0xcd4540495b873a)))) (q (q (q (w 0x29d62e88a749503 0x2b42080c02f0201 0x19dc0004ad186be 0x19de33d801c8003) (w 0x21200ec6830039 0x1a3c042467b8d26 0x1a0e34d809a810b 0x5ea04dc6990135)) (q (w 0x1c7c379417b8d4e 0x1a4e38f87108d1f 0x26a34cc71f0e39 0x1c2437a409b8e3e) (w 0x1a9e38487048d37 0x1b52341c7090d05 0x1cd433b46d58e6a 0x1bc639486f08cef))) (q (q (w 0x7235bc6e70d6d 0x1cbc042401d8dce 0x19c63988670810b 0x1aaa373c7310df1) (w 0x1b6434446ab8e46 0x636c80008d13 0x1136249842d0899 0x3a36cc03b001d)) (q (w 0x1d1400746f38ea6 0x1be63a1800e8deb 0x3a382c773001d 0x1d0400747098eca) (w 0x1c763ae800e8e23 0x3a38fc759001d 0x1d4400747238e92 0x1cbe3a5800e8e53)))))))) (q (q (q (q (q (q (q (w 0x3a398c76d001d 0x1dc400747358e7a 0x1d663b0800e8e83 0x132a574c769001d) (w 0x149c5704aef8c4a 0x1f542fa87d895c3 0xb8c201839695e3 0x1e3427a887e872f)) (q (w 0x13ac27a878a95e7 0x2bd4495878495eb 0x1e6427a888a9257 0x22bc277878c95eb) (w 0x1cd4277871c95ef 0x12ac2a5852e95f3 0x22443af867495f7 0xda41824afd90da))) (q (q (w 0x88c1884aff879a 0x2c0e0f6824c9603 0x2c1644f85011141 0xe9c0cc82b51542) (w 0x2c2604482d4960f 0x1e4c585c5f70c3d 0x25e424c85af0f1e 0x1e443c6856d0c82)) (q (w 0x1b8448686991496 0x1e461f384150db6 0x2c363bc877f056a 0x404587c21f0621) (w 0x11443288791602 0x4ac098803f0096 0x1b6c36f890d0d3e 0x29540984b11882e)))) (q (q (q (w 0x20e415a804b0836 0x2c4658883e70fca 0xe12589c0cd0332 0x2c5e0808b1584da) (w 0x2c661cf83b10fc9 0x2c6e2ea856f1245 0x176c44a88710201 0x256c5808b0f0c82)) (q (w 0xfc09586db121a 0x1b7c34f8131008a 0x66406682b50836 0x2444547884490e3) (w 0x91a438c8710332 0x4040f286410b5e 0xfb418788371076 0xfc358887107ce))) (q (q (w 0x1a7c0958131008a 0x66415a841b0dbe 0x2a3c3fa4871819a 0x1e8a44ac90d1496) (w 0x244658c879d073a 0x2c3e19a83370eed 0x22142d78b0b1101 0x15b432089790932)) (q (w 0x2c2e443887f1106 0x178412681ed1191 0x49c32085af0bb6 0x153c47141278626) (w 0x22dc4618567163b 0xf9c4ad8b0b024e 0x1b6c48684e909e2 0x1b8434c86df0d62))))) (q (q (q (q (w 0x49e15a81990836 0x210c42281ed0e01 0x20e43208a6b0bb6 0x1b7c35881271092) (w 0xad40cc84f10836 0x1dfc3c887949617 0x1fa23c8c2b51616 0x29ec27886db112a)) (q (w 0x1fe43f2877907ce 0xaec30f47918f22 0x2c7e31b882a9617 0x12c590c82114d6) (w 0x1b7c34f80cd0262 0xd2415a81990836 0x2c8c2788b209647 0x124c34b844c9643))) (q (q (w 0x21441b48806889b 0xadc035809a8d2f 0x26e3478463089a 0x2c8e407836910b1) (w 0x26e5808a4b0135 0x92415b81e50201 0x26c1f8830f0496 0x10b4340802f020a)) (q (w 0x1a3c02584630926 0x26c0a7817a964b 0x26e34784630066 0xfc422682270629) (w 0x129404a809b07e6 0x119421a8b250066 0x159c24c854708c6 0x243434f85af0ada)))) (q (q (q (w 0x4c4350868f0d3a 0x922019c0cd0096 0x2c8a04dc21f03ca 0x191434b86410066) (w 0x213c4298b168067 0x20144048b16829f 0x720a7c14f06d2 0x53c037843503d6)) (q (w 0x118c37b86b70136 0x1b4c5808a4b089a 0xbc02580cd121a 0x88c157824a803b) (w 0x10b424984350202 0x1bbc04d846308ca 0x205204dc04b0d5a 0x1c6a0a7c85d06d2))) (q (q (w 0xae4125861f0d62 0xc3c32885ef029e 0x12c2d7809b003a 0xae430f401d8932) (w 0x19442f7814f0137 0x7409686a10d32 0x65c591856d0932 0x1a5c02580330322)) (q (w 0x33432086450b5e 0xce1b48862803b 0x151c32286611036 0x86c54d8aa907ca) (w 0x2604403414f921a 0x4b4025885102f7 0x74084814f0d3a 0x1a9c26a401d819a)))))) (q (q (q (q (q (w 0xda4322414f8d9e 0x744308819055f 0x212c4c08800861f 0x26043dd444d906a) (w 0x1134187879f0f4a 0x23844c08816861f 0x216a187c30f10be 0xda44f646978c6e)) (q (w 0x1bbe3228a6b0d2e 0x207a58bc21f0201 0x14043d84b239302 0x1b6c4868a9b0f5e) (w 0x2c4c3d183e7082a 0xad4488833b09ca 0x4ac08488ae964b 0x66420d86df0d3e))) (q (q (w 0x1ec415a833b019a 0x139459285170a0a 0x13fc4614b259222 0x2c4c55088b7164f) (w 0x2c9442487b90332 0xcec2728911056a 0x21644c0880e9653 0x5ee025817a9657)) (q (w 0x1b1e36385011655 0x2cb61f285470cc1 0x243410d8a9b1552 0x12c09688630d3a) (w 0x2cbe084833b10a2 0x2a6c5548b2d1035 0x1954486821b079a 0x5ec084812d0d3a)))) (q (q (q (w 0x13943638b2f0676 0x2b416a417b819a 0x109c46b85690c1e 0xf9411385470cc6) (w 0x86c54d83151552 0x4b4472869d121a 0x231428088b90212 0x218440c804b06d2)) (q (w 0xcec272817b1112 0x291c3cf417b819a 0x5ec28b8b2a85ab 0x145c46242d585aa) (w 0xb543dd817b0d8f 0xb561118b1682f7 0x1ac341849d0f25 0x7ac33b46838092))) (q (q (w 0x35403784350086 0x19ec0cd86828087 0x42c10f80430ce6 0x1e2c1898311021a) (w 0x1e0c3c2878d0a02 0x1b8c36e87870e76 0x105436d890d1602 0x27541f383a7056a)) (q (w 0x145c4144043961e 0x1a7c098804b1042 0xad40cc841b0dbe 0xe9c06684e50692) (w 0x2c4c28b87f081ab 0xcec3ce84e51222 0x1f4428087d28217 0x29ec36d890d1536))))) (q (q (q (q (w 0x4363bb8b0f07ce 0x22ac33bc3d50ca9 0x176c44446839016 0xde433b86e391ae) (w 0x29a420886450c82 0x1b7c486869f1496 0x3340cc8a7b0db6 0x1eea39dc3e7161e)) (q (w 0x1cee39d879f0cee 0x212c4eac6771001 0x19dc3bd473b8e76 0x1cec58bc797148f) (w 0x23544e388868e77 0x29a405c80b3116e 0x1a7c1828a9b1496 0x1b6c36f82e1121a))) (q (q (w 0xf544ee8a7b0e62 0xdfc1f380cd0332 0x1e5442487b9102e 0x1044341873b11c2) (w 0x1414406473b961e 0x19541ea89c7900e 0x243434f8a9b14d2 0x66453d86db0dbe)) (q (w 0x1e7a595c3e7019a 0x2cae4ea8b2b0cee 0x29a445c85051111 0x1b7c486869f1536) (w 0x6641f384170db6 0x1eec42580cd073e 0x1a0e58b86831656 0x29a445b8b27110d)))) (q (q (q (w 0x1b7c486869f1536 0x3340cc8a7b0db6 0x1e5442487b907ce 0x2c3c39d86831152) (w 0x1cee15a8a5c8d07 0x191252ec90d1495 0x14044074b1786f2 0x2cae5068800964f)) (q (w 0x22843d881271625 0x2b0446f4b139222 0x15b42b384990c3e 0x22fa560c5af0bde) (w 0x19045608b130bb6 0x2a6c3708699056a 0x1cec36d890d1496 0x1eb2589c65107ce))) (q (q (w 0x2c1e5898b25160e 0x1e4436d88951621 0x66453d810b019a 0x2444583879d0fda) (w 0x10c586410b87ce 0x42c3bc87890eea 0x2c42021c911161e 0x2ca4066879110e2)) (q (w 0x1f9441e877f0332 0x2c3c48880430f46 0x204c4ae89ec8087 0xc3432a83d706f2) (w 0x1b6c4868a4b0822 0x42e58783e70e76 0x2cac0858a0d0fc1 0xf5458b40438086))))))) (q (q (q (q (q (q (w 0x10c208830d0caa 0x2a6c53489c68217 0x1b6c36f890d0d3e 0x1e7c066819914f6) (w 0x42c32a83d51016 0x291c1f38043161e 0x42e02189d50086 0x1e4617080df0609)) (q (w 0x42c438c3d90ca9 0xb7c3a040438086 0xb7c0fd83028217 0x153c55488b8912b) (w 0x239446285670a8e 0x271e3cb86cf0d4e 0x23142b3854f11c9 0x2c3c4e38a9b1172))) (q (q (w 0x12924e3c3e70f2e 0x30c2b4817700ee 0x2aa4025812d0a8e 0x145c45c88890212) (w 0x1a8c35388c50a02 0xf4c3cb88ab0d9e 0x140446249d589ca 0x275454d88b9148f)) (q (w 0xf9c3cb8b0f138e 0x141432049c79156 0x2224583c5db13ab 0x292c53488b911ae) (w 0x1b7c486869f1536 0x6640668a7b0db6 0x22ac58789c70f76 0x233a4e3c3e70f2e)))) (q (q (q (w 0x22ac4bc8b0d8c6e 0x1b6c4868a4b11ae 0x22e452383e70e76 0x1cec36d890d1536) (w 0x271c3fd879707ce 0x2c3c021884b1032 0x271e31d87888087 0x2434525895d1149)) (q (w 0x29ec523c6db139a 0x271c438863b0f5a 0x10441768379161e 0x1cea438c3e7061a) (w 0x21c431d87ed148e 0xbb41bc8b0f07ce 0x20f2438c30d0822 0x10c4fc88710c76))) (q (q (w 0x3c406f87308087 0x5dc148865690e3 0x27741ea88710616 0xa6c15082928523) (w 0x185c30485ad047a 0x233422782bf0b8e 0x22dc46a888711b6 0x292c53485ef0c02)) (q (w 0x1a7c34c86571536 0x1b843118025121a 0x275c18586db0dbe 0x8340cc80cd14f6) (w 0x277414886830f72 0x1e544548b0f07aa 0xf9c186841106fe 0x10c47088171092))))) (q (q (q (q (w 0x230c58e84e08523 0x2c44095844f01fe 0x1ee40cc80cd024e 0x22dc46a8a0d1652) (w 0x243434f8a9b1496 0xe7439d86db0dbe 0x2c3c40b82910ff2 0xf9c3ca88a911c2)) (q (w 0x22a431d80431092 0x271c3bd40438086 0x200a093c7811302 0x1a0e33b829193ca) (w 0x1bbc42884f1061d 0x19541cc83d702f6 0xcec42a87e71006 0x13c400e430f8d06))) (q (q (w 0x1e7c0bd86ef100e 0x1f8432a839907a2 0xcec18789811016 0x18ec42a401d8d06) (w 0x281406587ac861f 0xe8c341c6bf05de 0x287a377c9e50fda 0x2b043204a058a02)) (q (w 0xadc0358280948f 0x9bc0808312856f 0xa0413f806b00de 0x32c17786c30d7a) (w 0x1be15c88a680d7 0x1bbc3648b0100d6 0x22343f687ad03d2 0xf442f7863b10d2)))) (q (q (q (w 0x19543288399079e 0x2162035c33b061e 0x1222187c8571446 0xa0413f807104e2) (w 0x1bc1f983f10cf2 0xbbc36186bd056e 0xf440f487ad0196 0x223442a89e50fda)) (q (w 0x17bc31d875710d2 0x1ac32a86510732 0x10c093833b003a 0x12c2e8824c803b) (w 0x10a416789fe80d7 0x19541e689ee80df 0x76021801d10be 0x7441e863b0899))) (q (q (w 0x754313401d8086 0xb7c296830300e3 0x5cc07880df0e82 0xb3c04f817b02ee) (w 0x1dc4214842313fa 0x20641b488e50c8a 0xf2c0bd412790c2 0xda432281270792)) (q (w 0x166a093c8611032 0x49a0bdc2270b6a 0x22ac3cb88e10c76 0x1e3200ec043003a) (w 0x1dec1ab86450a02 0x49e24c85688087 0xaac33042b78a8e 0x152c11f83f18cba)))))) (q (q (q (q (q (w 0x2e407d86cb000e 0x15ec2c38627060e 0x1e6432a865107ae 0x1cf431b878f12ba) (w 0xd5c16d878d0c86 0x10e3be877b0086 0x10a226c6090c2d 0xaa430940438c76)) (q (w 0xc0a244c5a70b56 0x3ea377c35705b6 0x2b0600689ff800e 0x17542c74b01847e) (w 0xa9c11f4b118ade 0x2c7610d869c9627 0x1f8c3d080d51641 0x19541cc83d507ae))) (q (q (w 0x6643d840d58ffe 0x1ec40668a689643 0x106c36f869f10fe 0x191428085051642) (w 0xd2415f835707ae 0x288c40d4b258732 0x1054594c3e5101e 0x203c2808a469657)) (q (w 0x2cac37086990ca2 0x133c32a8399164a 0x472523c349057e 0xc9c0c48b258166) (w 0x169456e4b2b8646 0x66419187bd0cbe 0x2b7620a841b07ca 0xc9c06180ff0259)))) (q (q (q (w 0x92c0f1821d060e 0x1eca596c2db049a 0x2b041834b2f8c6e 0x91c15381e3047e) (w 0x295c07f821d064a 0x178459780cd0256 0xd24590851f0bb6 0x16bc27282db06ae)) (q (w 0x15a42a5888a9583 0x187c24c8ac10a2e 0x2cb402586510bde 0x1b8434f86b10d32) (w 0x13942d78add0dbe 0xb6c1eb86450c86 0xe641a482bf06ae 0x1982523ca470caa))) (q (q (w 0x206c4078ac18a96 0xafc20a83e515bb 0x1942598c3990692 0x126430f8b338bde) (w 0x2cd6320856d0b5e 0x17bc30b860912fd 0x201c2e8881b0ca2 0x1a644078b350a2e)) (q (w 0x19545238b310dc2 0x35602182bf01aa 0xf5c20d81990f45 0xd2415f86550732) (w 0x2cc628b8840948f 0x2cb459ac04b1072 0x291c36f869f0d62 0x191432184e50b5e))))) (q (q (q (q (w 0x35440e880106ae 0x35602182bf0692 0x2162523cb230ffd 0x22c2524b238a02) (w 0x14a40038569047e 0x189c05c86cb01f6 0xb6c2c3857b060e 0x1a145964b3787ae)) (q (w 0xadc2314b398d6e 0x86c37882b789a2 0x2cee22587190e36 0x190c4ae8b370ca1) (w 0xd5c32285170ea2 0xf3442c8697079a 0x191432a83cd1646 0x2c8e06a8a4706ae))) (q (q (w 0x2cf630489bb1035 0x2cec59e8b330c2d 0x204c2ea89ec9667 0x145c403804b1666) (w 0x16bc593880d101e 0x191432182b909ca 0x200c148835d0fc2 0x10c06a8a471646)) (q (w 0x12c44240d5803a 0x1b7c34f86b1165a 0x16bc1ab83490836 0x1fdc3db82b50332) (w 0xf541eb88c10a2e 0x190c27286550732 0x10c41683570c8a 0x19541e6885c8087)))) (q (q (q (w 0x7406a88150086 0x35630086508087 0x1f8c148c35d0c85 0xfec1634a478fce) (w 0x2c8e1ae84290846 0x2282021c63b0085 0x12c593c87b0a2e 0x1b7c34f86b1165a)) (q (w 0x1eb41a481990836 0xf341eb82b910aa 0x190c2d786550732 0x1fb41ab864509ca) (w 0x19de45387890cee 0x134a06ac0d51399 0x1404330889f0a8e 0x4941f288a1115a))) (q (q (w 0x1b84177841b082a 0x1abc340821b0d7e 0x7a41cd83470d5a 0x1ac59349cd89ca) (w 0x3543f681e9139a 0x197a4e6c347057e 0x185c1f28b278c12 0x1b8438d85ef082a)) (q (w 0x22b434086b10ca2 0x29ac2d7887b00d6 0x7a41cd89cd0c82 0xd1c15f80d50fda) (w 0x1e24453880b13da 0x1a0c35740d5907a 0xd1c2f0887b00d6 0x27943f682b903d2))))))))) (q (q (q (q (q (q (q (q (w 0xe8c453880b13da 0x215414889e50fda 0x209433b880b01aa 0x74021883d0f12) (w 0xa0403480ae8087 0x185c30d82450932 0x1024564860905a6 0xf447186610cba)) (q (w 0x14a445b84e90262 0x1db42b78627095e 0x1a6436e86b90ff2 0x106c36f869f0dc2) (w 0x1a642f8349057e 0x182432e854b1185 0x23542dd861711c6 0x33432885ef00d2))) (q (q (w 0xd2420d86e10d32 0xafc32a83990332 0x18dc466406990be 0xf5c3dc806901ab) (w 0xb6c32a83cd07aa 0x236c3ca88a9105e 0x10e00e804313de 0x1a62f085050c91)) (q (w 0x2062122c51714d5 0x1926455861b8c76 0x252233bc3c90ff5 0x1d02341c0ff07ca) (w 0x1eec10681fb01be 0xe7c37783050ff6 0xb6c1ab8399073a 0xae433b842891ab)))) (q (q (q (w 0x3408e4677855a 0x3ec18349cd847e 0x8fc006800703fe 0xf2c31b88cf12ba) (w 0x109c19184230536 0x22ac16d88e507fa 0x112c15b49e586ae 0x235c46285011172)) (q (w 0x1c1c31b88cf12ba 0x22240258b390dee 0x21841a482bf0d8e 0x19142d784e513ca) (w 0x22ac32483570c86 0x238446e88310f2e 0x1f3a00ec01d0086 0x2cdc28f40438c76))) (q (q (w 0x19442bd8627095e 0x1f542f0895d0caa 0x1d0c32186450c6e 0x1f0416d83570f9e) (w 0x83418540438086 0x192631d87c0856f 0x1b1e3e787c71302 0x1f4a4f2c6490f9d)) (q (w 0x243454d87d1143e 0x1e6c0868a7b0db6 0x1f7c32a89e507ae 0x1f0c3638b0f07ce) (w 0x1ddc3ee87db0086 0x105200ec01d0f8a 0x105a021c2b107d2 0x18fa086c19507d6))))) (q (q (q (q (w 0xfa62e782bf1346 0xfae1ea83d70f39 0x1b1e24884970c39 0xc2418582db06fd) (w 0xb6c1a883049347 0xf341eb87a493cb 0x1fc410788bc9667 0x1a4430586fa966f)) (q (w 0x92a305c6710ce6 0x2612009c2470026 0x2cee06f86fb81e2 0x2cf616d83510605) (w 0x2cfe15c82bf0fcd 0x20525a0c3e50cbd 0x13fc50f4b438c76 0x2d1e3178814968b))) (q (q (w 0x227a5a4c62d0039 0x139427785670a9e 0x1eb40cc88a1151a 0xf541eb88550fda) (w 0x202a5a5c399079a 0x22b45a58b4d8c5e 0x2d2e3c48655114e 0x2d245a585cf114d)) (q (w 0xff41924b49803a 0xd441fe83229697 0xfcc1894b4f85b6 0x8ae115824a87e7) (w 0x2d4612681cd0495 0x19ea5a9c5710b25 0x18b44554b55833a 0x2d2600e8b4916af)))) (q (q (q (w 0xb5618882d50625 0x2d660f2821f048d 0x2a3201fc03f14bd 0x18b43e74a5f8332) (w 0x2d76257862696b7 0x725afc2bb0f7d 0x252a00ecb4916b6 0x1d8e449886f0ec6)) (q (w 0x21ea437c2e10e5d 0x67420d4b4989ea 0xe944014b61857a 0x83c35243a58742) (w 0xb8416f86fa8d4b 0x16a237dc3030616 0x252a5b1c5730472 0xfca3d3c73f0f4e))) (q (q (w 0x37c38f4105820a 0x13fc4d943f381e2 0x12cc170862696cb 0x201c2ed881296cf) (w 0xb8416f873096d3 0xcec1a4881e96d7 0x2dbe15f893c96db 0x2dc61ab82db060d)) (q (w 0x2dce3d080f10e5d 0x2dd63ce87910de9 0x1bbc5bbc57d0c4d 0x84c37a4b7985b6) (w 0x2df635386ce96f7 0x108a037c3c900dd 0x2dfe271811b0312 0xd24066819914d1)))))) (q (q (q (q (q (w 0x2e0e28086409703 0x169c11ec2a90479 0x7ec1f94b858b56 0xd5c1e983050dde) (w 0xb841824b8785b6 0x8340fd89851676 0x20043f287a30df6 0xe641d783b3076a)) (q (w 0x41c110860a8df7 0x10d4218849d0206 0x118c26a859b0b2e 0x1bdc383871508c2) (w 0x20fc22584f10096 0x10c61b4806e8443 0x16643048b410621 0x132221ac33b044e))) (q (q (w 0x153c494460b8c42 0x10ec30585909713 0x2e2e0778aac8c17 0x166c38a86d11495) (w 0x2e362e08227066a 0x7b43808a5d0d59 0x41c0818674971f 0xb6c1aa83269723)) (q (w 0xc9411d8a3c9727 0xd6c5658a3d8646 0x27ce29989f2972b 0x2e5e26380290889) (w 0x1a4c3664b99898a 0x2e760bf811a9737 0x2e7e2718b7f96fe 0x8fa5d0c3fd11c9)))) (q (q (q (w 0x252419381cf07f2 0x2a7a5d1c2db16e2 0x40418a4ba586d2 0x1a04114824b008a) (w 0x1a74350890d1226 0x20625d3c2bf044e 0x2cb44184ba5974a 0x4b40c786770212)) (q (w 0x19de02584f114d2 0xc8a534cba11291 0xb6c2cd821d1742 0xda42d7833b1062) (w 0x175446b88b90896 0x18dc46785e11112 0x237406685af0cee 0x18dc46785e11112))) (q (q (w 0x22e41b486b50e26 0x42453488308cef 0x1a7410d84d501fe 0x2e9445c844b0cee) (w 0x13c42ea88d7118a 0x18dc46785e11112 0xe6452b46779032 0x20c416d83570dde)) (q (w 0x92c0f1821d044e 0xd240cc82bf14ea 0x16bc40c867710c2 0x175446b88dd019a) (w 0x1784444804b09e2 0x18ec35a8637119e 0xc9c1fc8b008cef 0x20c416d8ba31292))))) (q (q (q (q (w 0x112c26a80ff0212 0x20645d283691172 0x1a9c5c088610c76 0x222427886770d46) (w 0x233c2ea85e111ae 0x12d40ae81230c6e 0x3ea33bc243118a 0xef41814a69804e)) (q (w 0x46a580c20105ba 0x288c1b08ba18312 0x136c27084b1153e 0x2c325d1c5010a9e) (w 0x19de33b87dd0bc6 0x9da5d2c35d0c89 0x2df455441d783ae 0xbac5714ba99536))) (q (q (w 0x28c61748a3095c7 0x197a0ebc2a103ad 0x2c02150c2a70552 0x13ec4944b0186da) (w 0x23541cd88189757 0x2eb634c86e091ab 0x200237dc3a10df5 0x3a5d7c3af0742)) (q (w 0x144c2644bb18882 0x132c2c586569767 0x2ede29f8654976b 0x21025dcc2091561) (w 0x212c1e68bb7976e 0x2eee31788010c52 0x12b4420853f1769 0x268c10981ff130a)))) (q (q (q (w 0x26c25dec63d0486 0xb7c4c28bbf8882 0x21025e0c30905c2 0x14e42634bc38a1e) (w 0x2ef42568bc3178b 0x84c0ff87c5130a 0x26a25decbc10412 0x2f0e420853f1786)) (q (w 0x66427a8a8d108d 0x174c5e18bc78efe 0x131a5e1c43b1072 0x143c1838bc98c4a) (w 0x17344234bcb86d6 0x2f2c5e34bcd9072 0x2f3442082090a7e 0x10ec41c8bc30f8a))) (q (q (w 0xe641ea87e51362 0x1e8c5dd8835177a 0x18ac42186291096 0x2ed25ddc62f1002) (w 0x84c0ff8985095a 0x2eec2a283d71782 0x18bc42588431002 0x106a5ddc6290c56)) (q (w 0x15bc2d54a87950e 0xb8416f8bb0977b 0x92a5d8c3071546 0x14344ab49039206) (w 0x2eec42488410956 0xd2415f806a92af 0x934539812e9777 0x2f062e5804b14e7))))))) (q (q (q (q (q (q (w 0x19525e1c53f1081 0x1b7c2094bc78a6a 0x2f3e1b78a649797 0xdb45e8c5e30c85) (w 0x151c330884c97a7 0x86c54d8aa907ca 0x424095869d121a 0x2e0c40e883f09d2)) (q (w 0x20d40cc80cd1232 0x2f1c1eb87a3079a 0x18cc425862d1092 0x20725eac63b1002) (w 0x7ac0f28b71174e 0x13c45c08a7503c6 0x178442288471072 0xd245ea85af0baa))) (q (q (w 0x20dc41d80cd0332 0xf543f283cd106a 0x1f145e383d70f46 0x210c319884b17a6) (w 0x212431d88010c6e 0x7964ab883d0c5a 0x21240f28bcf0efd 0x20f431d88010c5a)) (q (w 0x1a9c38941e592ae 0x292c487841883d7 0x255e2258b8c8e27 0x189a0f2c1e51081) (w 0x2c7426a4b8d816e 0x2f5e2868840974f 0x18ec41e8bd98c82 0x2f6e321836d1002)))) (q (q (q (w 0xdb45eecbd70c89 0x18e431b8801107a 0x2f6e5ed85e31086 0x2f7e16f83531539) (w 0x6640cb819107e9 0x1a4c0958a9b0452 0x1c1c38186850da2 0x2074084833f09aa)) (q (w 0x20ec41f844b17be 0x1e8c061874f0e9a 0x3dc4c2884701ea 0x176442285af01c6) (w 0x210c2f2883909ea 0x2004077877f0c56 0x18b441e81e50c5e 0xb7c5228bdb1092))) (q (q (w 0x38c07b89850ae2 0x20f4317880103ca 0x212431588430c5a 0xf34542419197b6) (w 0x2f3427a8a88832f 0x244421d82bb1072 0x6444ef85910fca 0x20d40cc834d0cda)) (q (w 0xb7c2b88847032e 0x3dc3d1877f130a 0x82407a80ef01c6 0x212c421883d1002) (w 0x18a4315862d0c5e 0x6460f28bdb1092 0x21244208b83107d 0x26f21fac4f509da))))) (q (q (q (q (w 0x1902542c57103fe 0x12ac4764bcd89ca 0x20f4542880097b7 0x18ac316862f1086) (w 0x2f845e6884897c3 0x11421fac3f51072 0x21142b985ab1662 0x1d3c18a821d044e)) (q (w 0x20fc08481910f8a 0x2cd40964b318c82 0x190459886cf0d46 0x1f140f280c30212) (w 0x2cc641f83f50322 0x18e425c89731085 0x190448c880101fa 0xb94003800d03ca))) (q (q (w 0x134c58e812a81fb 0x2cc407e881c8973 0xcb432140fd8246 0x3f45c18840903b) (w 0x244452f40fd903a 0x297c4c0883494bf 0x1f943d184c3108e 0x277c07a85d30b22)) (q (w 0x200441c857103fe 0x2f844258843107a 0x18a4315862d0c5e 0x7941fa80fd1092) (w 0x200207ec1910f8a 0x18b4317883d01de 0x264422143f583ca 0xdbc2b881ff0b22)))) (q (q (q (w 0x18ec31b88011086 0xfd44248007107a 0x1902261c0fd0efe 0xfd44248b318a2a) (w 0x3f607e877f0986 0xfd60f282fd17b9 0x10d648689130869 0x20d4261c36917b9)) (q (w 0xfd61fa8bb6966b 0x16142558bd70989 0x200431c88430c9e 0x14e43284bb781fa) (w 0xfd44b48bb7179b 0x3ec5e7884087eb 0x1c00681e507ae 0xfd441e863b1002))) (q (q (w 0xfd45e3884087eb 0x2eb65d6861687eb 0x20f431a84c31001 0x254c41f44c38c66) (w 0x4a427284ed01fe 0x2dbc36f869f0262 0x20d41da83490332 0x3d43d180c30986)) (q (w 0x2004077877f0096 0x18cc41e81e50c6a 0x1912261c1910f8a 0x19ac59a4bb78a1a) (w 0x114c42388390986 0x200442185d50bc2 0x18cc31a8631107a 0x3f43a783f51096)))))) (q (q (q (q (q (w 0x18b4255883c81fb 0xb7c31380fd1092 0x210c2b8862f1002 0x3f607e88490c56) (w 0xfd607180f71309 0x18b4317883d1002 0x792261c0fd03ca 0x26121fac0fd07ea)) (q (w 0x3f40f280eb01b6 0x3b406e8984966b 0x2cd4400863b107a 0x212259ac0fd03ca) (w 0x18ec41e84c317b2 0xe644b44bd79002 0x1ac35786bf05de 0x211c0f280c30572))) (q (q (w 0x1f1459a877f068e 0x20f431a884b0322 0x2f5c2f088390c76 0x212440086391086) (w 0x2f0c3284bd98986 0x212c5ec87e50c02 0x210c31d883d0c6a 0x26125e1c8010c72)) (q (w 0x164c01484bd171a 0x78c0f487e50c02 0x6443e281e51786 0x20f431a884b01fa) (w 0x200431c88430c76 0x12f42bd8bcc897b 0x212c41e884317ae 0x200431a863b0c72)))) (q (q (q (w 0x212c52d8840897b 0x12f41fa883d0c66 0x20745ea8840971b 0x2cd43bf8b8d0af6) (w 0x18dc42184c31092 0x207625e83f5107a 0x211454f86850441 0x16bc2ea82fd1702)) (q (w 0x9145ea8bc71072 0x20dc41d83491082 0x211c0c887c50e9a 0x130c4248b350efe) (w 0x79407e8b3b0f46 0x18cc42586371086 0x3f625e83f5107a 0x189c28f80b7173d))) (q (q (w 0x14942f08b7908a6 0x190c322895d0a46 0xf341b48981178e 0x2cd43a780fd106a) (w 0x210c0f284c31092 0x18cc425881d0c6e 0x3f625e83f5107a 0x1aa0c8c5170c81)) (q (w 0x1aa0f2c70d0d6e 0xad45c742218d66 0x1974155861087eb 0x152c261c661097b) (w 0x1d3628686408d67 0x1d3e18a89630259 0x10a240ec53d0ca9 0x197241bc1b105a2))))) (q (q (q (q (w 0xffc30848398c12 0x211e2048610908b 0x185a424c511151d 0x14745354b358bee) (w 0x600086ea9677 0x104a375c5dd0c85 0x10f451c4b7987ca 0x13240118146971b)) (q (w 0x12a42624b9f81da 0x21434580729787 0x11542828452810b 0x275e10089d68d17) (w 0x136c0c580b30235 0x25941894bd589be 0x7ae0f584d697af 0x2f6617282390655))) (q (q (w 0x26425eec3c91679 0x112c231499186de 0x12a44764be18b72 0x80c03c827a97c7) (w 0x7c013826684f7 0x2f9e2f389be97cb 0x1baa5f4ca231081 0xd845e84beb86c2)) (q (w 0x2fbe22584d497db 0x2f42219c43308b9 0x2a944a84bf186ee 0x19c2552c3d301ea) (w 0xc5a064c0c901a2 0x2542068c24b12ee 0x4245f74bf381ea 0x46c0c4866097eb)))) (q (q (q (w 0x153c26d84e10962 0x1c1c368831497ef 0x424276844b09aa 0x2fee0c5811a97f3) (w 0x19d6111821f0ce9 0x19025fec5e70c81 0xdb45d74bff8bc6 0x86c5fa4c018df6)) (q (w 0x17742f384529807 0x30162808ba30c82 0x301e25484fb098d 0x98a604c4fb0c8d) (w 0xb7c09e83ff0482 0xf241818ab70842 0x1bac16584310402 0x197209ec6430bce))) (q (q (w 0x9062918a49108a 0x24a422c5391301 0x51a0d1c1b10346 0x5220d8c14b02fe) (w 0x2762605c35f0222 0x44419449d986be 0xb245658093181b 0x1bb2565c37105a2)) (q (w 0xf241bf4c0f87a6 0x2fe2608c309060e 0x2d42974c13844e 0xdc4804c158966) (w 0x2406007871d0db2 0x267617083671339 0x28b24d5c1ff1355 0x1b642d54a2d85ba)))))))) (q (q (q (q (q (q (q (w 0x305e2b7820b03f2 0x1e2253ec2e714f9 0x99a06bc0d70196 0x1b6260cc265014a) (w 0xcc440f4c1b85ca 0xcbc3e143318682 0x1e02197c3310f8e 0x1dda60ec341068e)) (q (w 0x307660e87c70686 0x307e0a2801f0291 0x30861728239064d 0x4724afc4f712bd) (w 0x13a44574c23830a 0x309e3c688a1184b 0x1ca20e0c1c1084d 0x30ae0ec8c2985c2))) (q (q (w 0x30b642b83431019 0x215254bca971035 0xd0c4074c2f8686 0xccc4144c3190b2) (w 0xccc4054c33901e 0xcdc4194c35904a 0x25342634c3790c6 0x30e63188810929b)) (q (w 0xaec3f94c3b8c6a 0xf2c4f24c3d90b6 0x215415d87ec987f 0x310e57683969883) (w 0xe42622c207156d 0x3112623c2dd0782 0xb7c4d64c4581e2 0x7dc1038704935b)))) (q (q (q (w 0x216a625c94f1893 0x202a626c8110686 0x2ec6114c2f985e 0x308e11a83268177) (w 0x132a517c32d145d 0x313e52080f30c42 0x9aa530c2e514c1 0x14616680510406)) (q (w 0x9a254ec2e51539 0xc1a628c2650042 0x10241914c5383c6 0x306416b4c558462) (w 0x15d431342d784ca 0x316631888bc98af 0x316e42c83371051 0x317617080df060d))) (q (q (w 0xc9a1d4c3a90f49 0x132262fc0370072 0x14ec6274c61888a 0x18941834c4f8882) (w 0x1e3a631c4ad11e6 0x90432a4c658c62 0x18dc3c44c678dd6 0x31ae3c68c698a1a)) (q (w 0x1e341968c690c89 0x31a61968bd10f1e 0x1982636c5a30cb9 0x18444dd4c6f87ca) (w 0x62c1944c718dd6 0x31ce16882570126 0x22c04882c90381 0x31c61fe8c710383))))) (q (q (q (q (w 0x157c2a98ac515d5 0x472562c3fd0cc2 0x2444dc8c5505ce 0x2b163228a9f158a) (w 0xb9c33084d90239 0xff404889b918aa 0x68c639842698eb 0x19843218ac518e2)) (q (w 0x68e1fe864518ea 0x2b1601b80390651 0x197a0d1c3fd0346 0x7ac2cb4c718c22) (w 0x31c20f5c44b0212 0x22aa638c32d0dd6 0x7043dd850d0cee 0x20c419988190796))) (q (q (w 0x1084322864318d2 0x702639c32d0592 0x31cc1e886610abe 0x31c41648421084e) (w 0x70619681a30c8a 0x30cc28686371869 0x319c1968645079a 0xf2c41b4c33865a)) (q (w 0x22ac28688c4906f 0x206441b87bb0cee 0x1dc441889fd0666 0x31a40d181c11866) (w 0x70619686450c86 0x2524330818b1649 0x30ce05c8c56906f 0x15762af855d015d)))) (q (q (q (w 0x157461ac6110cb9 0x3c07b80250a3e 0x96412b8ac91866 0x2c941938039045a) (w 0x190c5e888370816 0xb6c62a86eb0c8a 0x47405e8c56804b 0x7dc19183270816)) (q (w 0xb6c012830704a6 0x96375864317a2 0x30ba12cc02304c5 0x1914618850d0c6e) (w 0x31a419684cf004a 0x211c32e455d945e 0x30c2423c661106f 0xcb43228c2d0a02))) (q (q (w 0x31542aa8c34985b 0x30b4012c2db004a 0x1bac6348a2f0aba 0xcdc42a455d865a) (w 0x143462d4c2d904a 0x191419b8637104a 0x18dc6164c2f865a 0x157461788590a1a)) (q (w 0xcb43228c690382 0x15762aa84c28383 0x216c19b80251055 0x1bac6348a2f189a) (w 0x961968bd10382 0x20ac1e683331021 0x233c01281a318ce 0x31a41968bd10382)))))) (q (q (q (q (q (w 0x68e31988a2804b 0xcb45e888bd0a1a 0x9419686450c62 0x706201865e804b) (w 0x232a517c6371141 0x6241914c2d8c62 0x16cc54c4c2f864e 0xf0c0aa81748b67)) (q (w 0x2a760068a9c9533 0x136a618c025186d 0x18c1334c338c4a 0xec22840639832) (w 0x12262b7848888a3 0x233a365cc5f0d95 0x17645de4c378bf2 0x15e2f28056989b))) (q (q (w 0x11c6271847109b9 0x1cc239bc2030e6d 0x8d46264c5b81e6 0x31a6173873098cf) (w 0x22da638c0570646 0x2dba639c8a90952 0x2e9c0954b6f8692 0x4aa63ac44b09da)) (q (w 0x10ec2644c7794aa 0x31ee053806098f3 0xc1a63ec1b10241 0x32060758c7f840e) (w 0x320e2dd82bf048d 0x1152229c03b08a5 0xec51944558076 0x1a2e01d868a9467)))) (q (q (q (w 0x2bea1f9c0f507e5 0xe8446a4afb8a66 0x30c60918c3091ab 0x304a39bc2cd0e6d) (w 0xd245b04c138676 0x274620589d096c3 0x2a725fac4e717e9 0x176460b4a9d8016)) (q (w 0x15e02b8a52982f 0x1e9a4dbcc5f136d 0xd2c1f447a78f56 0x1eae0068bde87d3) (w 0x249213dc00704f5 0xcd43894925800e 0xbe0178b908e27 0x2f5a018c0310ce9))) (q (q (w 0xd9409e43338666 0x7ae27681ea827b 0xb5233ac15d14bd 0x22c16c42d58676) (w 0x12a44af42d385a6 0xfa633683e885b3 0x19d23d5c00b0f55 0x22c308467584fa)) (q (w 0xdc402c814092bf 0x297e0ac852e94a7 0x62c63080050235 0x62e254892917aa) (w 0x2af2581c5cb1605 0x2af6174857303ea 0xc4a5c8c6b11795 0x2eec444496392c6))))) (q (q (q (q (w 0x1aa40cf4bd78d62 0x7bc0f38672833f 0x784151840e83cf 0x132a207cc2f0646) (w 0xb7c43746a981ea 0x2f7e137867290df 0xa4a642c1ff0611 0x7c0334c878546)) (q (w 0x32262208aee80cf 0xc2c18182df16e5 0x322e1fb838e96e7 0x173c52789cb00d5) (w 0x5644f88a1a9397 0xb741824a1b8786 0x5d404e807a991b 0xdb4375407b82e2))) (q (q (w 0x142428e8450991f 0x32c0cc8a2a9923 0x232c2e588849457 0x171c2e888809927) (w 0x16c43eb4c939926 0x234a64ac7d50fb2 0x232a64bc5b50b8e 0x325464b88c90b76)) (q (w 0x2c0038a1a992b 0x1f4c15f88c09437 0x205415f87c0992f 0x326e31a88029933) (w 0x233446d85f511c1 0x2af61178abc993b 0xcc440183350ffd 0x2f6409b83228663)))) (q (q (q (w 0x1adc12541378472 0x327e486831697b3 0x228a650c18f0831 0x32963198ca38c62) (w 0x194a653c36d1359 0x7d43024ca98c0a 0xd944d64cab83f2 0x32be1b48302995b)) (q (w 0x32c615a81e904fd 0xc0a659c1991541 0x3fc18b4cb586a6 0x29a44f24cb789c2) (w 0x30fa534c3cd167a 0x89c18b4cb981ea 0xac23b8444862f 0x162626584c70b12))) (q (q (w 0xc1265dc20f1559 0xd541824cbd8782 0x7a41774cbf85b6 0x330e08783269983) (w 0x331616d8355060d 0x922663c4b10235 0xc2a124c31512ee 0xb7447a4cc981d6)) (q (w 0x3336256800e9997 0x32fa667c1ff0426 0xed45b74cd181ce 0xc6018831499a7) (w 0xc5266ac2bf0829 0x112c26841cd839a 0x335e288860a89a3 0x2a6a66cc2071991))))))) (q (q (q (q (q (q (w 0x26430e4cdb867e 0x33761d588e88133 0x337e19c83e70829 0x337a668c3d719a1) (w 0x338633682bb073a 0x2552671c3610c8d 0x65a4aac5dd06ee 0x15144704ce585b6)) (q (w 0x1fba673c8a90f72 0x1332674c8b10c02 0x10fc0074ceb8876 0x33be31b88b099db) (w 0x1f52678c4f911d9 0x18a679c5dd0baa 0x33d62b78c1700ae 0x33de2628029098d))) (q (q (w 0x33d21e3c3c712cd 0x15bc3134cf58bb2 0x1c5e60b871699f3 0x292256bcad70ca9) (w 0x1ec267dc6550806 0x239267ec5350a7a 0x155433046fd8dfa 0x34061748ab899ff)) (q (w 0x33c2681c81d0f79 0x34162a08cf18952 0x19425fdcbfb09b5 0x259a683c4cd0b0a) (w 0x62c26f4d0987b2 0x7c45dd418b8952 0x342e1f28ac083e3 0x14fc686c4ab1731)))) (q (q (q (w 0x288c18d8ab49a1f 0x136a55ac4a90a9e 0x344e2548d118aaa 0x288c18dc31b09c1) (w 0xf644cd4d158a9e 0x22ac3f687ad1a2f 0x346e18c85aa9a33 0x207268ec66b1181)) (q (w 0x1eb43f68d1f87b2 0x22842a187ac9a43 0x349631b88bc9a47 0x2344693c6371159) (w 0x34ae150823e9a53 0x24a696c6370fe5 0x173c544495f92be 0x174c2e788849a5f))) (q (q (w 0x31a61728c689a63 0x34ba699c0ff025d 0x14fc5f14d2f857e 0x5a407c44ff89fe) (w 0x33dc32a85670166 0x13dc29f82d909ba 0x285a0b4c54f0952 0x17343ec42d985c6)) (q (w 0xff45604a178f96 0x306e1738c1a97c7 0xcaa69ac235189a 0x189a69bc40305c6) (w 0x17642b78a411a6a 0x16ac6288c1a9a73 0x22aa628c623046a 0x212a69dc855075e))))) (q (q (q (q (w 0x20d269ec8610736 0xbb469e83a5075e 0x20d60708c5a874b 0x16a262dc66b11b5) (w 0x2d222d4c5ad1466 0x31c467a4b4989e6 0x8d419182e714c2 0x17742f3845298e3)) (q (w 0xa7401382629a7b 0x34fe0298c1f028e 0x5026a0c5d900ad 0xc9c6288be5053a) (w 0x14c1af82350652 0x350e0d6814a853b 0x350a6a2c05b0125 0x2b2451e405b80b6))) (q (q (w 0x176c0c84a3d98be 0x279e11689e69a87 0x351e62f8ac915a1 0x1cc26a4c2390b55) (w 0x288639b82cd1442 0x34326a5c60f0b51 0x3643984d0d8a72 0x3660d6814101ca)) (q (w 0x2ef2072c5a512fd 0xf1432941ad8baa 0x153c25e8a2292ff 0xfb41598414897b) (w 0x82c0fc8730977b 0x353e2aa865c9a9b 0x119204fc09f02dd 0x8442c9416f8932)))) (q (q (q (w 0x8e419142118882 0x9a2232cc690e62 0x1cc26a8c2351596 0x143c4614d53804e) (w 0x155426e4d559152 0x356611a8aca9aaf 0x230a4edc11113b5 0x33fc4714d5b9582)) (q (w 0x28e62208a389abb 0xa746268c1b064d 0x237214ec35f046a 0x16426afc6690cda) (w 0x350469a4d618052 0x352269ac623046a 0x354c1814d418ae6 0x31826a4c9ad060a))) (q (q (w 0x1cc26a9c307040e 0x12226b1c1f7040e 0x36c38f44898baa 0x36c07587309acb) (w 0x50401080649acf 0x2062032c0890302 0x1f821d2cbaf074a 0x27de4fb88190766)) (q (w 0x2ebe1a2834b0f81 0x1d026b4c9050c7d 0xc1c46781ff0426 0xc1a6b5c6290c56) (w 0xad420d4d6d80ca 0x3ac3944d6f8696 0x84c3944d7181b6 0xad420a4d7383fe)))))) (q (q (q (q (q (w 0xeb43ce4d758756 0x1f841d8879e9aef 0x351601a8d449af3 0x1ea2658c3ab1961) (w 0x35f63da8d7b8896 0x27ba589cb131725 0xca26bfc4b50c5a 0x20624fdcac513f6)) (q (w 0x233a6c0c6290c5e 0x1c7a6c1c6290c56 0x1d626c2c1f7040e 0x98a6c3c1f7040e) (w 0xe6c3cf4d898462 0xb340494d8b873e 0x36360fa8263058a 0x29c63128c1b14e1))) (q (q (w 0x26da60dc5390f59 0x363e0a381450146 0xf041814d918226 0x36561d58cc09b27) (w 0x35d25a6c62d1699 0xd041d581e91332 0x35d61e287e09333 0x33b26cbc0ed0e61)) (q (w 0x23342f2848113ce 0xd40a349e78eda 0x10ec2f2848099db 0x305c4ec4d9980be) (w 0x51a4ecc2350bb2 0x7826cdc0db021e 0x29842b8840f0716 0x7dc007438b845a)))) (q (q (q (w 0x51c1838c81006e 0x18ac451440f81de 0x1caa6cec62d1903 0x31826cfc4610d1e) (w 0xc1c0fb8209199a 0x17c029803501de 0x36846cd840e9b43 0x13226d1c2db06be)) (q (w 0x22a26d2cc610056 0x35cc1844da781aa 0x36a61ea8a829ae7 0x36ae10981ff0df1) (w 0x2c6a6d6c60112fd 0x2e142d58007039e 0xb743134daf8ade 0x36ce2c386529b63))) (q (q (w 0x16ac2d381cf0479 0x169e16e8cbc847b 0x36d619a834b105d 0x36d440f833d10bd) (w 0x36be2ea8dae9b6b 0x23c616e88f11979 0x1cc2016c0130059 0x120265ec1ff0426)) (q (w 0x1cc26dbc4470056 0x1fe45568a1b041a 0x36e61d083b301fa 0x1f826ddc4511b5d) (w 0x245a6dec3d707b2 0x3ac15b42eb85d6 0x18d46c088e0856f 0xe843f24dbf85da))))) (q (w 0x1e445b94dc18ff6 0x1cba5b9c7a107ae 0xf5c3c881f7040e 0x3322397c7a116e6) (w 0x26b44cf871f1b0a 0x2e5c5e14b7386d6 0xce44838940972f 0x9078f72)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11990680904179520684036),(9,89464347826477860678582277),(14,544757697216952384430357348476),(18,1148554805519777849),(22,402938189067800922036604726386664038072329),(23,1764762774112797123438590556241924),(24,421963096293700297373998323740817594908676),(25,1144051206966386752),(31,732891937394506636878170759173),(33,792320313167218022068265541673),(38,11953940565911115702276),(40,8560118007651766509701),(43,70126147164348933305843845),(45,65289410679056260041703569),(48,756688309946753156),(49,574464631308560197744541761668),(50,4056954869442127651517530127909012),(51,900812294652600457),(52,1121522215726686392),(53,732894658104826098746225098777),(55,77076142272406910624071814),(56,115460667646115),(61,66497856829281777306730628),(66,1582216129874555527191914881269764),(76,911162558709727164254541455369),(77,911162558709718157057434427433),(79,66497450946868960168149137),(93,117658147291287),(100,118780098020886115820675078),(104,2109524120271635943892842774183944),(106,136354743648341),(107,954846687443263509),(108,5030493192607359946244923663122552),(114,1148546013588103335),(126,1523770),(128,1582191373794443236556237485244420),(130,11437247068867953680409),(133,9297974263098257735804),(134,792320313167218022068265410585),(141,819742003801809042),(142,963857191877664914),(143,963870386419859607),(144,963870386419851410),(147,1013431976714305617),(155,69822476669749443752566933),(157,455615133428830169469295992983),(158,631424682789077917966160699526),(167,1400667868462891030),(180,77078356066362034874646680),(182,56825896815999337094086801),(183,99139628415845147576139784),(189,13208332683067693391913),(193,10805829785),(197,564565947841451923709623713944),(200,136904768757961),(203,9335083931726721204393),(207,193132549993065123368197554182),(208,783714856385847430),(209,125358553669732),(214,1121523316177813670),(216,7969822189595405746312),(217,1013405584475791494),(224,140203705983159),(225,1008911880453062808),(228,860289793879400594),(230,11437233557518107828246),(235,11544125607),(242,883923342897642492283918254105),(243,119988322805682997972582406),(245,272378244514546306219145355289),(248,732894659137920337414279471129),(264,8707894651364685750405),(266,1026919682631073957),(269,3383639),(272,765081099126245985893602328601),(276,13208377720715449131055),(277,402943173672859391873706630938115130540040),(286,70126220951332925597876389),(287,1035923583082487970),(288,140203169390785),(290,136904567431369),(292,257508455162160218573373620232),(300,59546385810566066260443269),(317,465521676315952699018717667461),(328,136904768495799),(332,102266461061291),(334,574474002143932229797817794694),(336,17114194087),(343,136903694753973),(347,6936804533563640979589),(355,869292046472691846),(361,105564995944616),(362,6287740115727710018373574700695556),(363,574462213456943489783199744164),(364,1148520721666203798),(373,15168135315),(391,1148523470847131712),(395,93695551328666912121233430),(397,67103352950434546077606071),(407,864791195288018997),(408,864791196093325353),(409,217896187293811511616619069460),(453,42207634013396418817011850599015415971),(459,1148520721598988442),(466,9298023806544730660925),(468,7084252354570109820987),(483,139102516633757),(500,36574175403855696391118880),(501,1139514621720625180),(504,17114579119),(505,815240603533221972),(506,255046175868089589565036535849),(519,4381527892462762608930990872215688),(536,77078208348275562740187270),(537,2109620691080713150666704438239302),(538,124830999183119043946422297),(540,8449514108801221181593),(547,574473094970082794893887996036),(550,111229993524735999197642800),(552,14362935495),(553,15436677319),(554,15436792007),(558,257519941175138855090450382916),(562,614088081962222872140983599224),(568,8597182655677521797270),(580,1144051210053787846),(591,1513254010118275088),(604,232759326963668701521337565204),(606,140203169423575),(609,17114644702),(616,12618036868861905264713),(639,9335083949321189236937),(686,17114644695),(708,8597173647378755133588),(710,8707908163813708046537),(723,1139513522411446420),(724,8781690634858845773990),(729,13208332683068834390054),(740,125352446599209),(766,125352715067437),(773,70126147119328882098208916),(781,138550545711189),(804,98967321485352),(812,1139536614571647149),(824,14499438098204019703812),(825,14647012050793696116740),(826,3772827801924709484113824456089625),(827,76171514163677233965932569),(828,15089787958356128956422),(829,14610172612439680614406),(830,136902620913736),(831,9298190461722250543268),(832,3481897),(833,1121496924676415511),(834,3547417),(835,15237402452140289875993),(836,3350793),(837,136904634474695),(839,3481929),(840,14462598659850004201478),(841,3481959),(842,1396207697866981431),(843,125357211164736),(844,3481969),(845,3514697),(847,3449113),(849,3514649),(850,8449478081654275063981),(851,3514711),(852,8117526774614708363421),(853,3252519),(856,3449129),(857,17114644705),(859,3547433),(860,3416365),(862,3481901),(863,3416373),(864,3449141),(866,3547445),(867,13577380161131920351280),(869,64684320575458385446764690),(872,3547447),(873,3383611),(874,3416379),(875,869299193029795985),(876,109412279795844),(881,9298280537558256238664),(882,3547457),(883,1769972932907991106),(884,3252549),(885,136904701313193),(886,7859159751647963676829),(887,1121499673590669476),(888,3449161),(889,900808995714924616),(890,774708206148550700),(892,756693807639068712),(893,837770694149808189),(894,1144052856702607413),(896,732891636823294734149783724068),(898,139648849559684),(900,1026909785281298532),(901,3416421),(903,1121522215793655977),(904,729668911339962396),(905,316943782295268410074354491424),(907,69823915520289693616095378),(910,963859390498111574),(911,954852191243370580),(913,810737003167514676),(915,3449209),(916,864780198695960640),(919,76471347312199069740744732),(920,1116981777828708472),(921,3416445),(922,729666712316706840),(923,6789181034780523896965),(925,792320313167227029267520266281),(928,1134996176338190460),(934,136904768757973),(935,217894373905014531829954412552),(940,123156175143044),(945,68912682878179236649353232),(968,846777897163399315),(979,47152018017013026699575312),(981,7896030721796641939608),(1038,16980082845),(1050,9150544416351546679416),(1051,1148544363716403383),(1052,17114579055),(1058,139102516682933),(1059,140203169398967),(1060,136904701550793),(1079,819754649997312054),(1080,9150400301163470823544),(1098,846777897163530403),(1130,9298280510066505785403),(1139,1116998272919068729),(1140,792320314938127972792055300141),(1141,6490985147649416952847810450358327),(1142,8449599696438547857609),(1143,1008923977697927257),(1144,76471458001670710783844486),(1145,815244452360765574),(1146,7859159753297432559773),(1147,139104060186805),(1148,139104060448981),(1149,262466865186185459019685085188),(1150,864796144299327633),(1151,77076068507949713904205980),(1152,999888187517075542),(1153,97020134199069293020495880),(1154,3088705),(1155,5030423857685895887438568615051292),(1156,126459139874981),(1157,1026915284316102803),(1158,3383607),(1159,2629943),(1160,837764099160416317),(1161,3383655),(1162,136904768397481),(1163,15168061587),(1164,136904768413877),(1165,7121298999747328475305),(1166,136903493353625),(1167,136903493345433),(1168,869290396399902854),(1169,70126147164364328548991108),(1170,8560320691077555454115),(1171,990910679572750483),(1172,999917878962200774),(1173,963880281621602393),(1174,13208364209916567019561),(1175,15168348338),(1176,11843273600171770306601),(1177,1139540462392541341),(1178,999917878962200726),(1179,100617327526020),(1180,959366237305086086),(1181,1031423831544316038),(1182,792320313167218020418461081625),(1183,100065961246871),(1184,1693439229918904348),(1185,3088743),(1186,1071983720276500646),(1187,124259109585043),(1188,1121500773102297238),(1189,262466865186185465617560240134),(1190,544758907139085341769740632196),(1191,959370087072440467),(1192,8302007727800892760212),(1193,972895731307823254),(1194,1121523315103834265),(1195,31133049917344037797814313),(1196,136903694672053),(1197,31132238197548901095252000),(1198,136904701681848),(1199,1076486766456979590),(1200,8560320693827207323812),(1201,1265545583910117398),(1202,93997229354213564211183636),(1203,139102516641949),(1204,16980287676),(1205,1121522215793631401),(1206,120960574849172),(1207,136903627808952),(1208,125357748953253),(1209,125908175700131),(1210,1044961020786016419),(1211,2548009),(1212,136904701681880),(1213,136903694655641),(1214,1139510223138218132),(1215,139104060137645),(1216,139102986444981),(1217,1121522214787023001),(1218,837758600931737658),(1219,7379512873936181411912),(1220,7859114700806403817619),(1221,567045152502920110435027959940),(1222,954858789118541908),(1223,977391630326628436),(1224,1121523864054440089),(1225,810714460427444276),(1226,1139536614571606189),(1227,1139536614571548845),(1228,38688024583650032807649300),(1229,139103590383789),(1230,869298094323474579),(1231,846777897163366547),(1232,7859128224799693914259),(1233,614076294861681134167680811156),(1234,9408852906269715611798),(1235,139104060186797),(1236,120960776315028),(1237,1031427681110368419),(1238,846777897163497635),(1239,869292046204256390),(1240,139102516707476),(1241,1040455223477985481),(1242,828762948092846230),(1243,6789226075724264423568),(1244,869295345141883030),(1245,140203706032311),(1246,8560320698775009566884),(1247,1121523864859910328),(1248,1121523865665216696),(1249,1008908575474966583),(1250,113945981157928634247675936),(1251,116558433525784),(1252,810718859547385908),(1253,2596448044911768757267779696230425),(1254,569517102022847943322591494295),(1255,139102516633773),(1256,140200014782623),(1257,1121515067961417897),(1258,136904768676041),(1259,9334881263146218397865),(1260,69823915515782244624121992),(1261,9408668240540568117401),(1262,1139511872942612643),(1263,9335097462319832539309),(1264,6936791021115491508372),(1265,139103120826522),(1266,869298094457921684),(1267,337596001218711758691118750957729431355492),(1268,56826413405900393277423750),(1269,125356405858356),(1270,15302557876),(1271,136353670398072),(1272,102816350781572),(1273,1148541614534860960),(1274,846779546229489727),(1275,1135006073687121981),(1276,16913170485),(1277,57430765657765662059315344),(1278,1148524020670529670),(1279,7822153659764220010642),(1280,123153960345665),(1281,959370085192925212),(1282,9408960997608910413984),(1283,139102516682909),(1284,702632468490493980),(1285,1022438076189417620),(1286,139102986346653),(1287,139103321890973),(1288,139103321948317),(1289,756675664287375400),(1290,1134999473731674152),(1291,900812292571865128),(1292,139102986395805),(1293,102815948365981),(1294,74225692909633),(1295,9408852908468806017184),(1296,5030493195932348730587519055364216),(1297,140202833797310),(1298,1148522920890466438),(1299,8449437547608159887508),(1300,9297996750854388424749),(1301,2596309379608474481973849086992409),(1302,855786745685713050),(1303,15034122341),(1304,855787295844180131),(1305,128107467563177),(1306,1076457628526428294),(1307,140202632290487),(1308,8449581680390569140357),(1309,120960776315076),(1310,77077544224957612397109392),(1311,123709555400902),(1312,8560320698775009304709),(1313,1040457422299799716),(1314,124259244089522),(1315,9187523478383202058284),(1316,17114570942),(1317,11437445230550160171049),(1318,1139536614101786757),(1319,113643749955250746483474457),(1320,7932928714643804045465),(1321,58336906516562834594365585),(1322,2629913),(1323,2051917674536093460082219793353554568872665108),(1324,8560320698774203957381),(1325,16980476129),(1326,15237474509734327803945),(1327,999920077649698973),(1328,855785096552456355),(1329,8707903660214080315556),(1330,136904298659993),(1331,136904298651801),(1332,626461740068109465145184551058),(1333,136904567357641),(1334,136903627571353),(1335,7932955736791659724953),(1336,7969961814379738636420),(1337,17281748935912820717339926705188552712),(1338,2292130184724847454198364400459796),(1339,113643491664804918537494584),(1340,139646634762305),(1341,792320313167227029267520135193),(1342,968375087236694163),(1343,93997819650032720083730440),(1344,257522660409556646080314417160),(1345,8449455562006669402260),(1346,8560320691627378516131),(1347,21269757464107774800830190233114116104),(1348,2596448042192239105996070062522400),(1349,8523251547150365376681),(1350,2454451367926048846944040179204121),(1351,136904701575369),(1352,7859159753297432559769),(1353,136903493230745),(1354,136903493427353),(1355,1144019870548434969),(1356,66497819940297229112336524),(1357,11437373172956122243097),(1358,7896035226495780937880),(1359,136904298913976),(1360,215421214094099937019488895001),(1361,65289853454972069885542548),(1362,68010047306128971646927005),(1363,65289853454974268908798100),(1364,12617996332616766644249),(1365,21269432945554116374103402128552935432),(1366,842272647731773588),(1367,2596363850481581705682712344657945),(1368,7121289988698977632404),(1369,5132063715691063278097326744469652),(1370,77078208492409445198274743),(1371,9187325324954447413396),(1372,127007687327907),(1373,70125113957525223174881425),(1374,1040434329870999715),(1375,837765198806908986),(1376,17114603710),(1377,9408884439714182324393),(1378,104465954168967),(1379,65289927187904618030112904),(1380,1148522920622030982),(1381,58337423101966889293914246),(1382,121510532145350),(1383,55617339931263982684496008),(1384,57430728741759516167766150),(1385,1396198901371297830),(1386,869298093987987519),(1387,1139515171947372722),(1388,106115691372688),(1389,8191327264457341984921),(1390,12752158772),(1391,139646634795129),(1392,8154307660125314269316),(1393,855787295844049043),(1394,855787295844221085),(1395,8449410519962276364451),(1396,89070240825456),(1397,9408708773487305949344),(1398,131403183644834),(1399,990909029164671124),(1400,1026913082406707240),(1401,1008916277895307353),(1402,1144024266716422233),(1403,1008923974476701785),(1404,64683508779089959310008409),(1405,140202833780890),(1406,67701543152012896275398660),(1407,9335174003719268614292),(1408,1121499123700572329),(1409,732891031327367254858969456648),(1410,1121515618454650964),(1411,136904701567177),(1412,797232803100295327),(1413,911162558709718157057434591277),(1414,138553766936661),(1415,756688304644497463),(1416,1121526065091354788),(1417,569510151031485099876788936854),(1418,11584834534455804026925),(1419,75263602129241704745992344),(1420,837764093053476893),(1421,75264155698213596261810308),(1422,2810137),(1423,125356540076086),(1424,1008892082800304153),(1425,75262753561000464883122310),(1426,963857191877664917),(1427,17114316911),(1428,118209580097588),(1429,64684320575458385446764693),(1430,3300891436209439708202628155884250631785095176),(1431,125354795245596),(1432,136904768659609),(1433,1139514621720789020),(1434,911162558709727164258098479149),(1435,1008905833407086636),(1436,589399635463097594981436792041371045404680),(1437,136904567234713),(1438,869298094457921700),(1439,864785694038827049),(1440,17114710079),(1441,12080513109),(1442,9408852908468738793632),(1443,12080586864),(1444,954873080286224409),(1445,9408708773487305965718),(1446,14228553849),(1447,1148524020133961894),(1448,89464347826477860678557704),(1449,1062975419295498403),(1450,980472087565787576298069237766),(1451,138552693194873),(1452,732891937394538163725098360867),(1453,116559507824680),(1454,15168364722),(1455,6346436628220253446184),(1456,96718788228420167501291537),(1457,1071984270166646947),(1458,127008694264009),(1459,15168086163),(1460,9187527986383426224180),(1461,1116992225403764856),(1462,864791187838803993),(1463,792320314938127971691268382745),(1464,1121496924677243028),(1465,7822266263499940503636),(1466,465521072037501319192173183004),(1467,1049464621353025701),(1468,96721112518173455911616544),(1469,69217681669002059599462444),(1470,2810167),(1471,302206469087976374529576341771907696353426),(1472,84627943648315082530856985),(1473,136904768757975),(1474,70126220951332925597876386),(1475,75263454514756168197578836),(1476,9408852906269715636422),(1477,7859155248048000762009),(1478,7969952822025367265413),(1479,255046175757382102974789427241),(1480,89765140462371964467937312),(1481,824258248752439446),(1482,69822587350213885338714246),(1483,68916889258322026468884680),(1484,8412706208291128754376),(1485,2941239),(1486,819743653069250706),(1487,65289853518022462789566597),(1488,860287594587676818),(1489,77078208492409444191510680),(1490,136903694753975),(1491,1265559879641776150),(1492,28412966877252668013076505),(1493,1121518367436087494),(1494,97021019899524099196387376),(1495,810740300024127545),(1496,567041827846105093127747567750),(1497,7859258841836089974932),(1498,626466878999102131233380147348),(1499,136904298897592),(1500,8449478083853298245780),(1501,89464679944441726964629529),(1502,792320314938127971692275228719),(1503,1139536614101516421),(1504,16783288479585856710620094892066676758),(1505,990910679707459780),(1506,1139529467276443796),(1507,16980385980),(1508,990910679572963476),(1509,126939609415521811590152224),(1510,16980476117),(1511,136904298635417),(1512,136904567095465),(1513,136904567070889),(1514,65289927305006456155340949),(1515,8539518425368019362344575426658329),(1516,130870057148278909912268808),(1517,1031445275444158665),(1518,869295345544568996),(1519,982944340645534065972954054660),(1520,812122821726039217393512292360),(1521,140202833617079),(1522,8560118005452541960325),(1523,1121513418694000809),(1524,1148536115231670330),(1525,136904701305001),(1526,136904567087273),(1527,12618036865563303157782),(1528,136904566972569),(1529,8302007727800892956829),(1530,103366957998189880329822233),(1531,77077323008161509486805144),(1532,31133049917339089525587993),(1533,534855084482612888824553070738),(1534,136903694819497),(1535,136904567357609),(1536,9187316311155169304637),(1537,124825391300854247319855129),(1538,77078208492409442245214342),(1539,1121517267924459668),(1540,1121523864994226360),(1541,65288746528717261757423752),(1542,7010591510957521100953),(1543,7859128224800969097373),(1544,5030488246590375301226297874907284),(1545,3800421132487614603289),(1546,122060555853971),(1547,8523427179288354660498),(1548,8560118005452542083217),(1549,1139532212229275676),(1550,864783497632882741),(1551,7969822190145161576581),(1552,1040432681274597526),(1553,8523224525002509721750),(1554,1008923970248548377),(1555,1008923978503487577),(1556,7084364974254185283648),(1557,7084364974254520827968),(1558,15301845104),(1559,828762948696850591),(1560,9187343339902711832601),(1561,999917878962077875),(1562,140203169398958),(1563,9298185895994377142317),(1564,125356406186036),(1565,15302295677),(1566,8412580083305594781745),(1567,869295345544437908),(1568,7822284272946888998961),(1569,77077839386373590229467290),(1570,9187325324954447356037),(1571,1139515171880214682),(1572,1144013822497169554),(1573,76774648705282250026328229),(1574,1040457421292904614),(1575,8560320691625230835845),(1576,70126220762173494709846185),(1577,828761849185075237),(1578,9408668240540568248489),(1579,1035953272715100322),(1580,15302656125),(1581,1116963634477465665),(1582,828761848245624979),(1583,101167352135815),(1584,68916741670855888258367620),(1585,64383085249239957564981382),(1586,125354527137816),(1587,1040457421293019305),(1588,1116993324915392632),(1589,1121515614428241944),(1590,1148546013588078791),(1591,17114579007),(1592,5030609579221777875274399688622200),(1593,1117008714118381652),(1594,255041944922841808748360679444),(1595,97019543903250137147949076),(1596,8449581680390569533588),(1597,941344691298836612),(1598,4381530368342877960579801465110664),(1599,6789217068525546537093),(1600,125358553636948),(1601,732894659211671279963491057700),(1602,8449455562006669320340),(1603,57733144655100011179442316),(1604,8449599694786998206597),(1605,9408708775686597656746),(1606,846779546632364180),(1607,136904701288617),(1608,136903761911961),(1609,125357748199465),(1610,126459139391593),(1611,123156577132593),(1612,810740296265924657),(1613,105565196886080),(1614,1135043460841013357),(1615,15237289858851003482134),(1616,96720005997258559044649008),(1617,125358553669716),(1618,15302557821),(1619,1121499673456353443),(1620,139103523274924),(1621,130303470641315),(1622,869298094323605667),(1623,9187347846801680384164),(1624,90673421260580225223573545),(1625,215421214094099937019488870425),(1626,6936800029964349284516),(1627,6288096687799387791154188489515046),(1628,959372835784401053),(1629,1031427131153162388),(1630,9150616484391481917560),(1631,846777347407552660),(1632,93089501971846010809688084),(1633,6789226075724599992467),(1634,824258248618221716),(1635,7933050311282644942999),(1637,7859159754946901352605),(1638,959382729979379844),(1639,8449568168490229342342),(1640,1139511323186667673),(1641,792320315381066004991190474777),(1642,792320314938127972792055300137),(1643,75264192591702293503836308),(1644,6936804533563372544133),(1645,11437526309087750840345),(1646,792320314938127972791786840109),(1647,792320315233275876871829381168),(1648,96718530190178667668627501),(1649,1121523865061089449),(1650,9335083931726855446697),(1651,9150580424255361155100),(1652,9335119972063175688236),(1653,8449599696438547783828),(1654,7969822186296669536391),(1655,125358687567957),(1656,1031445275377049801),(1657,1121524415822856232),(1658,571997516532545009258778001554),(1659,990910679573217413),(1660,127008962658482),(1661,1148557005818388663),(1662,16980353052),(1663,17114521790),(1664,127007687401635),(1665,139654956810268),(1666,8449622213886928822429),(1667,76473155304808919395377300),(1668,139102516519069),(1669,17114603583),(1670,1139536064547561672),(1671,9335079445721628975304),(1672,1148536666665402566),(1673,1148536666665427142),(1674,77077323008161509486829751),(1675,139103590260893),(1676,8449563617055335612444),(1677,70126220951332926201995447),(1678,123153960378433),(1679,16979959965),(1680,1139527259594784796),(1681,1139532215987372060),(1682,15302656085),(1683,17047388261),(1684,17047519444),(1685,1148544360092328098),(1686,125355868987436),(1687,2596448044912322200128985705553952),(1688,109959283810345),(1689,84630378686081858195890184),(1690,8523427187535832834217),(1691,1148520721598955670),(1692,8523427203480563409065),(1693,9298113881829370470453),(1694,136904835653801),(1695,4381473423100591276289134458617989),(1696,1044962120432017571),(1697,136904701649097),(1698,905319193217540233),(1699,77075810226508334688837776),(1700,614075085788287572446723326072),(1701,77077544414125838975705254),(1702,9150616477794412150904),(1703,17114710231),(1704,4706091014682797406519399298433158),(1705,37887379407770423859198230295972487316),(1706,1117012014868136020),(1707,1148536666665402518),(1708,69822587350213336656715910),(1709,140204377096312),(1710,136353871806584),(1711,138547123134529),(1712,8560320698771720806533),(1713,9150400305012298367096),(1714,64079746890597291390959700),(1715,9150400301163202388088),(1716,11843386222601269084216),(1717,76169115852790162143723641),(1718,33234574290473839209801235964479324308),(1719,792320315233275876870889742368),(1720,7084364964907732607040),(1721,567034573368836689217998438464),(1722,9334903784443023360044),(1723,6346382558636177530924),(1724,6641602571437615849524),(1725,7379400247656378327068),(1726,8486403079599613861916),(1727,16644472917),(1728,16912908409),(1729,16913301625),(1730,7822234731705210650708),(1731,1008905833676054674),(1732,55617340003333672759754888),(1733,810733699196231739),(1734,455614226734465457947457683590),(1735,65288783485265699161686164),(1736,65289927187904619238072468),(1737,9334894775594569318564),(1738,93089686439286747905204244),(1739,74961259858749671374733432),(1740,69218973125754597615673497),(1741,65288783485267348429103240),(1742,15302557817),(1743,113945095817803035383988232),(1744,534854479060395826285521346697),(1745,7969952807180618244249),(1746,68916741670855888258506900),(1747,136354744402040),(1748,9335083925129450070164),(1749,8449424029661579591720),(1750,139103590375597),(1751,616563963479765780579032154280),(1752,124258908332213),(1753,1139538814198841509),(1754,1116998272918429737),(1755,574473094970082794893888233608),(1756,5030485763455634886512718062821437),(1757,616563963479774794375490879656),(1758,1139514620110077996),(1759,16913465397),(1760,9297996777242667491372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332618382091aa5 0x103e1b58da1081d 0x1bee1cc8c8d0df5 0x19525e2c4ab1789) (w 0x267c3ac4d53878a 0xb8406d83069b43 0x37166c3830a9b87 0x320a6e3c623060d)) (q (w 0x3b44c54dc9844e 0x333e66784c89b97 0x290a553c43b154e 0xc2a667c43b199e) (w 0x373e0758dcd8426 0x27ba6e8c9ab0e0a 0x179c67149ef969a 0x1a2634486fe9ba7))) (q (q (w 0x1bfe16d83570609 0x275e16d835313ad 0x375616d83530609 0x81c10082e10de9) (w 0x329c1b68ab7060a 0x275c0138b749baf 0x375c1b68ca70dde 0x37c07886f89bb3)) (q (w 0x1e6c3df8a1b1bb7 0x1cbe6ec872e9bbb 0x1e6c4ee8ddb0dfd 0x1cbe39787bf0f86) (w 0x2ba26eccc310f85 0x10626edc20703ee 0x2c740964c7798ee 0x3c43a04b1d89aa)))) (q (q (q (w 0x21c650d88709bbf 0x3786258811709b9 0x1e4401381fb0e81 0x378e1e98303060a) (w 0x21c63fc88710f71 0x37961a4834b0f29 0x23826c9c2dd1b25 0x1f726f3c797069a)) (q (w 0x1eea6f4c83106a6 0xc2c4d68ddf9bbe 0x1a4262ec7bb18ba 0x7ec37c4deb833a) (w 0x1bd26f6c7bf041a 0x37b410081f7040e 0x36ae1048daa9bdb 0x37be3cd82070e21))) (q (q (w 0x37c63e283bf0f35 0x205a6f9cd630fb5 0x1f6a6fac3410696 0x3ea6facdf5175e) (w 0x13426fbc0270166 0x359c18244d189ce 0x37e60fb874089cf 0x14b66d8852d0729)) (q (w 0x1f6a59ac2bb1669 0xcc43e04dfb9b6a 0xce43e14331865e 0x36d62088db51bf6) (w 0x3a5f2cbe500c5 0x54c0604dfb81e2 0x7c13140c1822a 0x6740238aaa822b))))) (q (q (q (q (w 0x1de03b89e882a7 0x5c26fec04b0495 0x5ca6ffc1550a6e 0x377455641738366) (w 0x1ac45964ddd8f7e 0x37c6ef4b2d8d3e 0x2d441154ddf8f76 0x2d560ca8b548457)) (q (w 0x1912700c20d1559 0x150c50c4e0386c6 0x36ec28089789c0b 0x38261cc8bc69c0f) (w 0x374a6f5c1951bd5 0xdb43bd4dd38a2e 0x179c4e04e0b86ee 0x38366ba8bc69383))) (q (q (w 0x18c5f28dc700ad 0x15e2f1836d0412 0x2fd252dc60114b5 0x245a5beca9b16fa) (w 0x2f963a4872313e2 0x383e1df82dd15c9 0x38460cc80cd0255 0x185c30e848d093d)) (q (w 0x38562e7824a9c27 0x98a6bac3c11ae9 0xb6c4374e1780b2 0x32b61e68cac90df) (w 0x294a1d2c4110749 0xb9409b4a53836e 0x366e1aa8d9a826f 0x37625c6c5131719)))) (q (q (q (w 0xb9c0604dd996da 0x32ce1cf8cb28183 0x36326a3c35f1a8d 0x16d44964d8d8016) (w 0x35ae6b58d808b6b 0x37fa6e4c3351b91 0xd3c4e543c38786 0x28ae1d68a2a9397)) (q (w 0x34fa14ec5d90539 0x19b46974d3f8006 0x1960c480649a5f 0x3542397c3eb0e5d) (w 0xb742964d5186b2 0x35b60c48d6c8a5b 0x28aa1c5c2e50715 0xd2c6974a2b8686))) (q (q (w 0x14b61e0852c9a5f 0x205a1c5c1f90715 0x248a6ffc7b919a2 0x37aa491c3091ac2) (w 0x1e446a440c98192 0x258c7084d6187ae 0x8045564963866e 0x38663fc88711bd7)) (q (w 0x2a2a611c3531845 0x23a41f54e1b86a6 0xd0c3e048e98732 0x2d7c20d4e1d8692) (w 0xcaa5afc19916de 0x81c6fc4e1f846a 0x3ac10983069bf3 0x388e28689589c43)))))) (q (q (q (q (q (w 0x389607b80e30e69 0xf5c26386250609 0xe1a713c0f50a8a 0x12642b14e298daa) (w 0x38ae326861f0a62 0x3a716cd410e61 0x33e42294e2f8056 0x26f46e5860a99f3)) (q (w 0x365a6e5c43b0bca 0x286c1f94d9781ba 0xc0c16f83f29c63 0x8041e98e338616) (w 0x38de27688ae9c6b 0x2ba271cc4fb0315 0x37b271dc0f701c6 0x33dc4a64e3d895a))) (q (q (w 0x38fe0798176929b 0x2aaa720c6db082d 0xcdc6ec4e4381fe 0xafc1254e458822) (w 0x16ec3e54e478096 0x17444414e498b72 0x22fa441ce490fae 0x21fc45788291826)) (q (w 0xba617486269c93 0x1d6271bce3710fd 0x1d62725c0f701c6 0xefc3764e4d85be) (w 0x35264a78d489c9f 0x13dc2548cf9147d 0x3dc0718730947f 0x393e16e8e4e99f3)))) (q (q (q (w 0x138c728c93f0a5d 0xaec0f98a2a9ca7 0xad45c88b0283e7 0x1e8460987b49457) (w 0xf5c47a4b038f5e 0x28ae1ce8a2a9723 0x1c7a72ac3c1178d 0xf5c6228791194e)) (q (w 0xdb45db4e5786da 0x396e25f86549cb3 0x190272ec3c10b4e 0x1a1c4144e5f8bba) (w 0x5c40aa8d629cc3 0x3522731c0f51c9e 0x28aa6a4c2db06a6 0xef43ce4a2b8096))) (q (q (w 0x6644ad4e65877e 0x39a615d87d89ccf 0x2441538b251291 0xa9e1ab82db1656) (w 0x39ae31085731299 0x184010801f0c15 0x10ec240847b014e 0x39b628885e100c3)) (q (w 0x1cc2737c5711271 0x39bc3054e71845a 0x10ec2f282090b22 0x39ce100837e8c17) (w 0x1fe273ac3c10cad 0xafc15d87db13ae 0x5342a389e29cef 0x14fc2858bda9cf3))))) (q (q (q (q (w 0x2400187349cf7 0x39fe1d688189cfb 0x28a66e083b31451 0x5ca6e0c3b51cfd) (w 0x2b941ca80790546 0x1d24310862517ca 0xf0a0acc1591436 0x2406f8a9900ee)) (q (w 0x37b46ee407785ba 0x37e732879b15c6 0xb746eb8ae50f71 0x31143ce41739cca) (w 0x2c041b68ca716ea 0x37c732817310e2 0x5ce1df8ae481bf 0xd3419b8e45105d))) (q (q (w 0x1ef401287b88787 0x2a661c183bf1be2 0x2a641c781d70645 0x19820ebc2dd065a) (w 0x1d6c4a54a998a56 0x84c184475b90d6 0x2b96294862690d7 0x2dd61f38ac11051)) (q (w 0x252433084d912b1 0xa842d2861089b3 0xd5c191865f1232 0x8242ba4be585b6) (w 0x2c945b84c458c4e 0x246433082530aa6 0x375e1ab8a9e84a7 0x1d6a5fbc50117ed)))) (q (q (q (w 0x914408475b911e 0x37762e885c7100e 0x3872685cd0b101d 0x206a6f8c123004a) (w 0x395445c4e1d8c76 0x391631983e51446 0x391445783e519fd 0x39145f4883e9c8b)) (q (w 0x288c407483f87ca 0x20fe1f2883f101a 0x20a226cc4d91185 0x7b41234be99446) (w 0x13645f44e458b8e 0xf941f3862d1446 0x20fc1f28a23101e 0x2f9431688b697d3))) (q (q (w 0xf945f4880d104e 0x231241fc83f07ce 0x22e441888e11bae 0x13644074be99032) (w 0x1eea26cca231052 0x1c1c3428e1102e6 0xf9433085471552 0x212c16e810909d2)) (q (w 0x18cc418863307ce 0x169412989cc82e7 0x197c48c82a10aa6 0xc8c4a488c50cc2) (w 0x23841f282db06ae 0x133c0b981230c66 0x5ce3198819107e 0x1eac1048ddf060d))))))) (q (q (q (q (q (q (w 0xb6c18687dd1bd2 0x5ce316817284a7 0x2b9241fc53d1419 0x2aa611f89cd83b6) (w 0x311a4cdc3d51335 0x2dd407e4c478a56 0x2dd61f28661188e 0x2dd41f28be51ab5)) (q (w 0x311e152861096eb 0x2b5a4e1c9c31051 0x292432a4ad78782 0x342c3168b749bd3) (w 0x179c28f417382e6 0x190c685c64516eb 0x18b44704e6586c2 0x39cc1824e7f8c66))) (q (q (w 0x2f1c4614e738612 0x38243d84e818732 0x1f72742c39f1d07 0xc1a6f3cde7004a) (w 0x47459280bd188a 0x136446186610aa6 0x48c3ed8e1b045a 0x2f9416d83250646)) (q (w 0xd3419b832d07ca 0x13660b983490786 0x1364622cdf1102d 0x15b20b9c173069a) (w 0x275226cc5170942 0xf946ad49d58bce 0x5ce31d81729ab7 0x3872743c63711a1)))) (q (q (q (w 0x213431988e51caa 0x3a260b9883307ce 0x231a56bc2dd15ad 0x238a744c1731d12) (w 0x22ec6eb8e8b8c5a 0x340a744ce8902e6 0x231a681c399073e 0x3a2a744c1731d12)) (q (w 0x3a2470e4e8d82e6 0x20fc70e4e8982e6 0x5cc3de863311ca 0x1bbc6fb86fe9d1f) (w 0x21341f388331292 0x12d409188c71caa 0x18cc0b988e507ca 0x37de747815d1d1a))) (q (q (w 0x2fb43ef8e4711bd 0x1a8431b868111a2 0x16bc10e8e111116 0x246419180ff0a2e) (w 0xb6c1ab894912b2 0x213446383e71066 0x23941f28df70782 0x3a24274863302e6)) (q (w 0x5cc70e8e8f1d1a 0x18dc5e988d08d43 0xd2454b87df1bef 0x5cc2088e8d0d42) (w 0x1a8650888c682e7 0x236a62dc66918b5 0xd4c3a14e478bf2 0x35a420a4e8998be))))) (q (q (q (q (w 0x3a226b4c2bf0b9e 0x80465a4e8985b6 0x168c4af4cb585b6 0x101c202865d0076) (w 0x288c5c1854f17ee 0x37e13e80de880f 0xc8a4afc6371195 0x2f445974e8d8806)) (q (w 0x381c2294e8f86da 0x2e6c0bd4e91848a 0x19ac66a417b9496 0xa9e153823e9737) (w 0x1bbc37f81d11bf5 0x100c1df838f15c6 0x33561ab82db18be 0x22e44448b7d11ad))) (q (q (w 0xdb460289c10dd6 0x2c324e0c7710246 0x222460988d71c0e 0x2df641887dd096a) (w 0x1de0aa853700ed 0x2df46fdc2451619 0x270409184071172 0x353a203c1731062)) (q (w 0x233c0bd88d70b46 0x2e0c5fb84491d22 0x1f7441884b50246 0x4b411180c882f7) (w 0x12c2e880d116a2 0x2222064c2bf02e6 0x1a0435180c91bf6 0x2a8454d86cd0d9e)))) (q (q (q (w 0x5ec45c84e90212 0x237415f84071096 0x1dbc0b989c10fba 0x88e41888771136) (w 0x104a481c9030825 0x5cc52549c18db6 0x39fc11188c496fb 0x94c58642238c66)) (q (w 0x88c73f81231bae 0x94e31988c50c66 0x18565f086150b2d 0x353e27488d70896) (w 0x1cec6a785d51619 0x237436f86f70e2a 0x22240258b2d1672 0x246427485170b5e))) (q (q (w 0xbb40b98be912b2 0xad41ab830d0c7a 0x212c3fd8253118a 0xb6c1ab8cd51bc6) (w 0x39fc31987bb0446 0x204c5fa880c8447 0x1b6c10d863b100e 0x2c3631d880e84a7)) (q (w 0x190432285e706f1 0x30141bc4be98a2e 0x397c1bc4bf5953e 0x3452602ca9f0a02) (w 0x198268aca9f0a02 0x18cc30d45578aae 0x2f1a111c2231a9f 0x5cc3db866d11d2)))))) (q (q (q (q (q (w 0x283c4a0872d0dca 0x2fdc58148e98446 0x9147488e070f52 0x2f1a6f1c79b0246) (w 0x378c5974dfb87d6 0x378e50784b51d1e 0x10543da8d7d0c29 0x1bdc38a86df12ba)) (q (w 0x18dc59c8b2d0f66 0x1ea4747879b0096 0x1ebc27285170b5e 0xd5c6eb89591232) (w 0x1edc6fd8de30576 0x5cc50788e90f72 0x20fc11146158446 0x23a60c0840c8f6b))) (q (q (w 0x185630a87b50f61 0x1ed62b488fd0949 0x151c0c78d7d8cc2 0x2fa44068ba91542) (w 0x5cc208812317ea 0x2fd640087ff0e92 0x2fd46f1c62d102d 0x28446de88150576)) (q (w 0x88c3cf8e050a86 0x2fb44f54bf58c2a 0x6cc09386189bf7 0x2b0432e84090c12) (w 0x1f046ee85430a96 0x1d2437086991bf6 0xaec2a186510bde 0x49e5088dbd102a)))) (q (q (q (w 0x25742ea856f1a35 0x20442a5865d0c22 0x2b2426c84510c6e 0x63c5028ac10812) (w 0x1d240b981270826 0x36f440a82bb0a86 0x12d45fa89ef1422 0x49e30a879f0446)) (q (w 0x88e25785551ca5 0x49e30a8127101d 0x288c2a78b450f69 0x150e155840c89b3) (w 0x13640c086158cba 0x49a26cca230a9e 0x2c48041278c76 0x158a3dac0090006))) (q (q (w 0x1f4a480cac90156 0xb6c6b04a11804a 0x2d1640b87db0f72 0x946f8883f0f35) (w 0x48c3198de7168a 0xd341a18349065a 0x2e02093c1270786 0x236a52ac41314aa)) (q (w 0xe3432a4bf58c5a 0x346e29a84af0a5e 0x258a6b0c53509b1 0x346c6b049638212) (w 0x39fc511854f0822 0x22dc27489629447 0x288c3168173105e 0x11c42294a23824e))))) (q (q (q (q (w 0x152c423447189c6 0x34dc16d83da89c7 0x308a423c2351c3e 0x211e42388ff05b6) (w 0x27ba271c4e31445 0x38b268dc4b51cee 0x16442b1843f08d2 0x12cc2eb84a1197a)) (q (w 0x15bc5c08627110e 0xf5442386050fb6 0x384440b80ff05b6 0x104c36f869f0c76) (w 0x152c3308ac91a36 0x1db420886550ca2 0x288c5fa8e7f09c6 0x5cc093815d0332))) (q (q (w 0x22da21fce7f0a6a 0x13c427488871366 0x18b4271843f09ca 0x181221fc62d1186) (w 0x275c5b28a7d19ea 0x1f6c11a85350ca2 0xc1c104860488d3 0x14d432884691656)) (q (w 0x8d43198de713ae 0x1f6c196812309c6 0xd0c40b82db0692 0x230c21f83c3069a) (w 0x19da21fc43f069a 0x1f72271c9150c66 0x295444448478c66 0x19dc46e8191057e)))) (q (q (q (w 0x5cc27188470c66 0x353c21f81270332 0x138e0b989628323 0x2c7a4b1c63b13d5) (w 0x2f4c4d9ccef09c6 0x27ae21f84bd024e 0x89c15f804b1205 0x21f445987d11106)) (q (w 0x130a441c827116a 0x66408484b90a8e 0xafc52a44b9819a 0x20843e1882d1207) (w 0x5cc4f588830972 0x208625e81270332 0x104c36d890d16f9 0x22d445987d1057e))) (q (q (w 0x2c7a413c173104e 0x9144e988270972 0x66425e88210a2e 0x2e0a25cc43f024e) (w 0x20862a78bf718da 0x323c6a18e071366 0x49c25a81230972 0x18ec40644b9887e)) (q (w 0x296c15d87e09107 0x18ec4b18413102a 0x94e0cc817304a6 0x94c459c63b0ffd) (w 0x644093845317ee 0x104421f84b917d2 0x87464f41918246 0x258c7088c4d0d3a)))))))) (q (q (q (q (q (q (q (w 0x94e45981730212 0x220c1298e0712c5 0x2fa40c88c0508a2 0x12d420881230972) (w 0x2dc20c8c43f024e 0x3400381cf01f6 0x25241938409047e 0x33ba129c35705b6)) (q (w 0xafc52b44b997a6 0x12e412987d10642 0x12d409188b517ca 0x49c066819902ba) (w 0x6446eb835705b6 0x244c2cd44b9887e 0x112c36d821d1107 0x30f4464841314ae))) (q (q (w 0x3340cc81730822 0x275c4af867d0c6e 0x19f61ab82db17a6 0x4745b880bd16ed) (w 0x17ac12988b3964a 0x19dc5f2840b0cfa 0x12d409184b90c66 0x145c6eb812702ba)) (q (w 0xb6c48c85af12b2 0x240a25cc191087e 0x1f5233ec19902e6 0x17544af867d0c6e) (w 0x64425c8c8f1232 0x295a481c127087e 0x240c3e582bf01ca 0x12e464785d512be)))) (q (q (q (w 0x246416d83570a2e 0x49c066819912b2 0x22d2072c191087e 0x345443e87d10cfa) (w 0x12e621f812708a6 0x12e625c824513d9 0x12d4481cbed13d9 0x6460728191087e)) (q (w 0x201a4afc67d1685 0x914324895f0c76 0x644072843f024e 0x39607284b513da) (w 0x179c69e8bf710f9 0x64425e88268323 0x13c409381990246 0x394272864109d2))) (q (q (w 0xd8425c4191887e 0x13a425a819112b2 0x10fc07284e50c8a 0x25e431b88808323) (w 0x139427881911a86 0x2302072c43f01ca 0x64643f87d30cfa 0x309441484e3115d)) (q (w 0x49c072855d0973 0x2c1c64781908c93 0x1924072843f024e 0x49a324c0e5161a) (w 0x192607286490972 0x15745f58b070321 0x1924072843f024e 0x295c55484c2904f))))) (q (q (q (q (w 0x10240c88c970bb6 0x48c5f28e650c86 0x3944138c25096a 0xb6c0938199019a) (w 0x2c3421f864906ae 0x375c3e940cd81ca 0x48c01283c30692 0x39621f80cd1be2)) (q (w 0x17ac5f2840b1165 0xb6c4ac89190a2e 0xf0c0128df104a6 0x1f4c09184b502ba) (w 0x941a4812701ca 0x39621f8123019a 0x39448c863719e5 0x3341a483c31be2))) (q (q (w 0x243418940cd887e 0x89401740e58db6 0x3112093cb510496 0x18420c8c34d0686) (w 0x19f4445443f8b2a 0x234450782450f7a 0x1f7c319863711ca 0x237c4718a9f06da)) (q (w 0x18460668e1d019a 0x334324cdf711c5 0x20cc28b8958904f 0x1ef433e84e31116) (w 0x1f7c31988e5141e 0x13a446f88e3104e 0x387406686111176 0x18b406688c7019a)))) (q (q (q (w 0x1846317881a89c7 0x1f7a33ec63311c9 0xd241a68a970c92 0x33620880cd09c6) (w 0x1bec571840306fd 0x10443dc88711b72 0x3f41d983b50732 0x18242da44e38742)) (q (w 0xed470c84e28c93 0x138e1d080fd0766 0x3172203c4071189 0x231237dc20106da) (w 0x4ba0bdc17302f6 0x16d2064c04b0192 0x350c46788d71072 0x32444488c5048a))) (q (q (w 0x151c34086930d46 0x2a6c5d486cd0d9e 0x5ec45c84e90212 0x3f41cf86fb0fba) (w 0x5cc41884071452 0x21dc44d80cd0732 0x18cc47088dd0ede 0x2cc66a80fa8193)) (q (w 0x1bfc07e82d9004e 0x32446a83570dde 0x12d4091863311c2 0x355a064c0cd0732) (w 0x56452f4173895e 0xe64407854b0a6e 0x37043cf89f7074a 0x186c06480cd075e)))))) (q (q (q (q (q (w 0x3a0406640c98192 0x42419941598192 0x3341cc881c82f7 0x2d721d2c0c90667) (w 0x323c5e982dd0aea 0x382440743af994e 0x3341cc83af080f 0x362c647855c875f)) (q (w 0xebe06683af01fa 0x194c6bc8bd30c09 0x383440744af8732 0x334257827d1602) (w 0x24547048d0a895f 0x12bc07e8d8b06da 0x12d409183a5075e 0xebe0648159019a))) (q (q (w 0xeb470483330f61 0xcce06480cd075e 0x2ba1d7c8210979 0xa142518aad00ce) (w 0x289413b828d0512 0x2d741ca87b503be 0xebc0e185230a4e 0xb743298655099e)) (q (w 0x322033c403080a 0x17aa0e1c0cd1c12 0x19746d8857b0b3e 0x147c29185250c82) (w 0x104409180670386 0x194c32a8333096a 0x3240ac8de9074a 0x130a033c0cd0732)))) (q (q (q (w 0x77e58381c38a46 0x77c5e384b90f61 0x19546f4840300ce 0x324066839902b2) (w 0x3240668407074a 0x33474280fc80cf 0x3a0a0acc3a50192 0xe940ac8067075a)) (q (w 0x19e31680cd0192 0x10141c782a50cc9 0x37e41d98dec8193 0x2740b841598486) (w 0xa94149417582ea 0x9ea0efc07904f6 0x2d7213bc079190e 0x77c32f427b8ae2))) (q (q (w 0xeac3cf41df84ee 0x35dc3f042778762 0x37c0eb427784ee 0x1cbc5a240df8806) (w 0x3f41d0839d1bce 0x379a06fc32d01be 0xe7c1da80fd19f6 0xd341e1819101be)) (q (w 0x19c19b83490686 0x19e06683990246 0x1c1410680f11559 0xe644638a1b00ee) (w 0x19c06683b30ffa 0x1dc50788e480ef 0x1de03388c700ce 0x1ef41da8e0911c9))))) (q (q (q (q (w 0x231c03380cd00ee 0x340c472407780ce 0x33403b884d0742 0xe64350407780ce) (w 0xeb43de84110dfa 0x19c06680771036 0x28940aa817480cf 0x3d47278e0f1ac6)) (q (w 0x230c2a0876d077e 0x3366df881680ef 0x1de03388a900ee 0x22dc63984f71349) (w 0x37e45480ff0212 0x1f6a078c0e5082d 0x23d4453407780ee 0x6461df82dd06da))) (q (q (w 0x64440a863511b9 0x64603b87d900ce 0x1e4471988f51b09 0x75e1df82dd06da) (w 0xa1603389f91015 0x185a146cc391031 0xa4e15d8b35186e 0xf9431c8a9b1161)) (q (w 0xa3414986090cbe 0x1b6c370890d0d32 0x7aa152c2bb0836 0x31bc32f85470c12) (w 0x42407881eb87ca 0xa943f487f50fde 0x17742f18d3d0316 0x1d342868be90b5e)))) (q (q (q (w 0xa964fb84110246 0x2314199c635101d 0xa9614282a5072b 0x178c1d2c6391055) (w 0x101e41487ff0e9a 0x19c0eb82a5104a 0x12be31887d48947 0x2fcc72784ad1b56)) (q (w 0x1f4c5db850d06f2 0x64425187cf0fba 0x19c208812300ee 0xf9c06f80f080ef) (w 0x646033882f1186 0x128e4538bb71181 0x310454f8aa1113d 0x19c20888251142))) (q (q (w 0x22f410e80568973 0x1b6c318890d0622 0x270c4628829082e 0x128c25c8be7176e) (w 0x3f4033812306da 0x1a1c3e844bd9452 0x150420b8c070db6 0x1f0c3e980f507ce)) (q (w 0x64403384bd0f9e 0x12f603b80fd1452 0x2034274c6391161 0x105c36d890d1536) (w 0x18c4415452587ce 0x34f40c585251062 0x14345f4874d0bc6 0x28a414284110246))))))) (q (q (q (q (q (q (w 0xde45db418b872a 0x12f40c587cf0fa6 0x1dc07e8a290322 0x1de03384110246) (w 0x62e03b8c5b11c1 0x646455866b114d 0x18e4467439580ce 0x30ec292c819097b)) (q (w 0xe561ca874d0bc6 0xe54293cd1d1189 0x1dc50a806703ae 0x2edc25c455d8316) (w 0x12e6033836d0946 0x167e3a685e30979 0x285429384b90729 0x62c2ae80fd1452))) (q (q (w 0xefc731407780ee 0x356c0728cdc8317 0x15040c5881711b6 0x19c06f818f1152) (w 0x2e22072c8c30ff2 0x39403b418b89ee 0x23aa072c82f0fb6 0xf9c189890d0db6)) (q (w 0x230c06f80e501fa 0x238462d8067105e 0xe562f18c3a81cb 0x149e14284b98e9a) (w 0x19c453455d8666 0x19c0eb855c8c37 0x1a8631a87e08abb 0x22ac462859f1031)))) (q (q (q (w 0x75e03381d70aba 0xdb42f18bb71949 0x1492293c527122a 0x2edc3a6836d0bc6) (w 0x19c29388ab0a4b 0x15c48686948a4f 0x18c420a88bd0db6 0x2f9c460866b0576)) (q (w 0x1fc419983e706da 0x48c29388c51142 0xdb41ca405780ce 0x20a4199cbb70e9a) (w 0x28a402b88251062 0x15e03381d701fa 0x1f64578866b1615 0x1c0c3eb869912f2))) (q (q (w 0x13b422e84d30896 0x133421784750f96 0x12642d780f50212 0x19041bc87d10a8e) (w 0x2edc50285670ada 0x1f4c3df85410a1a 0x15c3e787c30fba 0x48c03b818f01ca)) (q (w 0x203202bc0670822 0x152c4f140778d0e 0x1b2436a8387029a 0x3f445b83e71536) (w 0x259c1e384d90732 0x192c673882f0822 0x230c03388a902ba 0x395c3e740e580ae))))) (q (q (q (q (w 0x35f20ebca0d0a8a 0x3104550818f0a96 0x136407e88a7113e 0x348c4508a1917d2) (w 0x19c0ae84110246 0x19c02b80e503ae 0xe1c73c84d2872b 0x1b2436786d50d4e)) (q (w 0x13ec45781091536 0xf9c320874d09ca 0x1f4c28684c488bb 0x194422e85e30b0a) (w 0x112c0a7445d8956 0x42454d84ed029f 0x397c403880d1026 0x48c2868be902d2))) (q (q (w 0x12a44ea8b9888eb 0x11d4407452789f6 0xf9c20887c108eb 0x2fba2aec06703ae) (w 0x397c44088c909da 0x18e445e850d17d2 0x42454d86cf0d4e 0x149c208812309d2)) (q (w 0x1f52293c3e70a8a 0x1574293859f8c72 0x15141e380fd08ba 0x15c07281d7072a) (w 0x259c405439580ce 0x20a222ec3990756 0x19c41285e30e9a 0xe543e187ff074a)))) (q (q (q (w 0x15c07281d708ba 0x1d343f8439580ce 0xe9603387ed0bc6 0xe9422ec6390fe5) (w 0x75c1ca87bf0fc2 0x15e033805701ca 0x824072c6311199 0xb6c1a980f5060e)) (q (w 0x24a21cac0671152 0x153c6828d3908a6 0x3321d2c4a909ee 0x15c3ed88e1072a) (w 0x2b046338836872b 0xe9473d84510a96 0x149e1eb8d48874b 0x19c45483a51185))) (q (q (w 0x157631c88cc874b 0x22a42938817074a 0x15c3ed839500ce 0xe545f68ca4872b) (w 0xe9603388ab00ae 0xd845db8c591189 0x15c1ca83a517da 0x149e31a87c0874b)) (q (w 0x1f3c343c50d12b2 0x1f4a34ac7d300ce 0x1f72353c357176e 0xe5402b83a50d2a) (w 0x1a565db87f0874b 0x1b3e45e8639101d 0x1fb237dc9ed176e 0x2fb437d46958d2a)))))) (q (q (q (q (q (w 0x161426246fb86c2 0x1f4c37ec50d0e9a 0x194403387cf0956 0x1f042a2859f0e5f) (w 0xe940eb86fb0f9e 0x15e0338057072a 0xa020ebc50b0c15 0x58c3488671039a)) (q (w 0x4ac0a98041018a 0x1ae436d890d1556 0x106c36f869f0dba 0x22da0a9c1990762) (w 0x221c0a984ed147e 0xf9c07e82dd03ae 0x37c18983ed07de 0x2434399864d1186))) (q (q (w 0xaec20d86db0dba 0x1db43b588db0cd6 0x19c45488751132 0x1fe41d88199105e) (w 0x1fe43dc88e11c8e 0x23840728057019a 0x228427d88ae82c7 0x245431a8814839b)) (q (w 0x32c63a41d78bc6 0xdb445a88150212 0x229c4428e3911a6 0x179c69e85dd0946) (w 0x23021cac82d0246 0xe5445383a58e9a 0x19c3db819903ae 0x75e0b1805711ba)))) (q (q (q (w 0x1e7c251c6390f65 0x2edc3a6836d0bc6 0x3292338c7ad0f62 0xa16142836d17a2) (w 0x54a37dc5e318b1 0x42418983ed07de 0x1bec60488af1c6e 0x21fc43688910ebe)) (q (w 0x1b6c4868be7176e 0x106c36e87330c9a 0x19ac1da81990576 0xa941b682850bf2) (w 0xdb434a81990cd6 0x19ac0cc8067054a 0x20ac0f987fe82a7 0x1d345db85e306da))) (q (q (w 0x54c41287e31052 0x23120a9c0670cd6 0x19c40a988ab0a4a 0x15c0b181d700ce) (w 0x136465988b682a7 0x14fc417841101fa 0x2b020b1c0671152 0x14fc32a8afb071a)) (q (w 0xaec03388a902c6 0x1fe43dc88db1186 0x38e20b1c15300ae 0x13ec32085e31a7a) (w 0x151c10d84d283af 0x5ec0958c6f0d3a 0x32c08484e503e7 0xa962f183a4850b))))) (q (q (q (q (w 0x19c15283950749 0x15c3db861b0332 0x27540eb42a582c6 0x3f44888aa083af) (w 0xdb472e8644871b 0x15c0338670872b 0x2a7c45043a582c6 0x2e0c69e8ba289b3)) (q (w 0x19c09181d71142 0x191472a8b748a4b 0x7ca30dc36d122a 0x2fa443d41f38212) (w 0x32c0f984ed184e 0x227c1c6861b1016 0x104409188251882 0x186e292819900ce))) (q (q (w 0x19c15d838d0399 0xe5432288290fe2 0x1d321cac36d1cb2 0x203445784e90bc6) (w 0x7ac03b89c089d3 0x220203bc8071026 0x32c0f984ed0c72 0x397c2d785e300ee)) (q (w 0x1de15d81990c82 0x143440780cb03e5 0x1da0f5c19909ca 0x13a40f586410bce) (w 0x19042f387e880ef 0x32c0f984e509da 0x66403b87ef0fc2 0xe5413b84070a4a)))) (q (q (q (w 0xa941d281990c36 0x1de02b815302c6 0x1f440848b410625 0x185c71586090a9e) (w 0x1f4c3a6850d0b5e 0x1b8448687330d32 0x17e45af86db0dba 0x1f3c3ec82bb0cd6)) (q (w 0xec43ed87c300ce 0x15c03b879b0f7e 0x48c1d787d282a7 0x9de1e0896882c7) (w 0xde43e082850c89 0x1f6415d838d04ee 0x54c3ee81630fa2 0x1f0c3cd87bf0332))) (q (q (w 0x48c03b87cf0fb6 0x1de02b80670822 0x4640a9c0ab037d 0x153c2b184dd0ace) (w 0x193429888c309ee 0x17e420d86dd0e66 0x48c46d82bb0cd6 0x6643fc83b10822)) (q (w 0x19c45484a90f72 0x11a461a411991c2 0x1f6c1a98c550a9e 0x46409188c305b6) (w 0x230a0b1c05700ee 0x22a4091816302d2 0x15c03b811900ce 0x197c05d8c428233))))))))) (q (q (q (q (q (q (q (q (w 0x1eac1ef840305b2 0x48c0668d4906a6 0x22a43ed80770822 0x58e08c805700ce) (w 0x132c142c50b0889 0x81c461853f129a 0x24e463183070412 0x48c16d83530f56)) (q (w 0xa9603388a90eda 0x14fc32a88ff1581 0x19c45482a51186 0x15c3ed811902c6) (w 0x2fb4651411980ee 0x1f3c1b084d882c7 0xa96033811900ee 0x197407f854709ad))) (q (q (w 0x165c10e8609064e 0x1b6c10d89130b66 0xb6c5f283e50826 0xaec43d89ed0896) (w 0x229c6e984e50b5e 0x228c73286450c86 0xec41b0812317da 0x22943d681990fda)) (q (w 0x1f3c5f582a5113e 0x19c02b811900ee 0xd841ab852680af 0x46403b805712de) (w 0x1f740b487d2854b 0x25bc1b08357054a 0x46402b80770246 0x318c484862682d3)))) (q (q (q (w 0xb6c744893916e2 0x2a74367836117da 0xd845f58bed176e 0x46402b80770246) (w 0x1a1c3e9416982d2 0x5a408c805700ee 0x167c29c872e854b 0xa943ee86a70f82)) (q (w 0x46402b807702d2 0x303c0ef8b6a80af 0x9f43dc8e1907a6 0x98462740778402) (w 0xf4c6078e3316d6 0x80445487b900ee 0x153c63780f080ef 0x664461806701be))) (q (q (w 0x48c03384e300ee 0x23844178c5b01ca 0x46631a881681bf 0x23843ed805701be) (w 0x238403b80e481bf 0x2ab4518893880ef 0xf941f380fd077a 0x1db403b819901e2)) (q (w 0x316c41788b70212 0x22a447084e30402 0x238203bc12300ce 0x1dc06640f18c6a) (w 0x1de3ed805701be 0x18e44618a5b1199 0x1dc4b483d5102e 0x1de03388a900ae))))) (q (q (q (q (w 0x1a7c36f8c5b082d 0xf946c6803d0252 0x26d45308c2f01fe 0x38c0cc8731045a) (w 0xc1c3dc80c301ee 0xd4c10084e307a6 0x22a40918d4905b6 0x13dc50f40cd80ce)) (q (w 0x2384066811881bf 0x1de02b87db00ee 0x2d426382851361 0x2b044f181c9000a) (w 0x23e430084ab0a96 0x25a41e28d090a7e 0x22a402b80771186 0x15544f1407780ce))) (q (q (w 0x18c45e888a2819b 0x17d4451411980ce 0x202c1b6811882d3 0x1f3c455863500ce) (w 0x2dc208cc07700ce 0xdb471a41df8402 0x270c7308e4084c3 0x30043228067039a)) (q (w 0xdb41308d1d1642 0x2312130c333101e 0xa1640c836d176e 0x15c58084b9101d) (w 0x19c142826100ee 0x98603b811900ae 0x77a142c36112dd 0xa1454e880f1c96)))) (q (q (q (w 0x48c1308361176e 0x77e03b811900ae 0x2ffc130c6350979 0x7cc2f38e36854b) (w 0x2c8441488af0c82 0x732199c7b10196 0xbb403387b103d6 0x143415241eb8a1a)) (q (w 0xa960ef80770232 0x77c15286351189 0x24bc7378cba83bf 0x46402b852705ba) (w 0x12bc0ef87dd0e86 0x114a152c1df0fba 0x13ec0c5824512f2 0x46403b81df0fa6))) (q (q (w 0xe360ef87dd095e 0x14345528e3d12a1 0x29ea1cac0f504fa 0x2a6c48686db1426) (w 0x1f0c1f3838d0fa2 0x77c3ee82a501fa 0xde41ca879a854b 0x48c3e98bb7054a)) (q (w 0x46403b80570822 0x1a9c03b42a583be 0x149c15281df0232 0x27b208cc1df0fba) (w 0x1914320836d0bc6 0x323c0e1865483bf 0x240c41241c387aa 0x664280889f03e6)))))) (q (q (q (q (q (w 0x48c3d680d709ca 0x70c45080671016 0x35e0338d1f03be 0xf543228e5b156d) (w 0x11d20e1c36d0402 0x70c20887ff07ce 0xd845db880e83bf 0x70c4e780fd03be)) (q (w 0x180468741df81ae 0x7ce28688f917d2 0x7cc41481eb0665 0x3424208812303ae) (w 0x4640ef80d70386 0x22f20e1c05700ee 0x2fb45db81eb8c72 0x35c0ef81c306c2))) (q (q (w 0x35e03b811900ae 0xf9c272817b0fa1 0x1f0c1bc864512de 0x19c3e784110246) (w 0x24044f9417b8f82 0x14fc286854b1582 0x32c0bd87d30e86 0xf541e287c101fa)) (q (w 0x34243cd819912d2 0x1dc08c80d70f9e 0x22aa03bc06700ae 0x1dc03380d78c52) (w 0x158c0bf815282f7 0x153c25484dd01be 0x12a45f9853309ee 0xf9c66d40df89ee)))) (q (q (q (w 0x70e314807682a7 0xefc7278ae31bf1 0x77e1f283e71096 0x16dc4448a4311ad) (w 0x77c54d41f38b9a 0x66439287bb121a 0x23740f98a8d0c7e 0x22e42778d830412)) (q (w 0x5d44f441df80ee 0x393c0ac815502e2 0xb743dd80f50a82 0x77c1cc8a290762) (w 0x5ec208812301be 0x70c41887fb0ee2 0x1dc6af80771b02 0x37c0e188c481bf))) (q (q (w 0xb6c1a8832281bf 0x5d64ae8d2a82b3 0x5ee0e781d30645 0xc1c5b883550a41) (w 0x160c31341c385b6 0x15c3c641df888a 0x90c31e802510b2 0xa9611a8c5683e7)) (q (w 0x2a4051847704d2 0x7cc08b81c70a42 0x132c00789890182 0x318c10381f7098e) (w 0x5940b581a10366 0x3154744830707a6 0xb6c12183531baa 0x230a051c0f51972))))) (q (q (q (q (w 0xd2c3bb40a995ee 0xd3c3c0416b869a 0x4720b5c16b0f8e 0x84c36c41a182fe) (w 0x31fa0d9ca4303fe 0x317a0e3c2db06a6 0xb6c398800f06ae 0x5c40ab875883e7)) (q (w 0xcce15a8e6882e3 0x14bc08b854b0385 0x3c0ef81571312 0x132c263843b0882) (w 0x14ec16d80f50956 0x45c3148770822f 0x9e40f041c39b06 0xd862b8892e83bf))) (q (q (w 0x70e16d8d830386 0x23821c6c53b1419 0xe9646683958c62 0xebe1c681c306ae) (w 0x70c3b68361022d 0xb6c1d7838d06ae 0x45c4b88306822f 0x4720e1c0f505b6)) (q (w 0xc9c25484b700b6 0x73c038840b1592 0x3d4183800d02f6 0x16e16d811718be) (w 0xc9c13480bb013d 0x13e42898479054a 0x30426385890126 0x38bc62a80a318c6)))) (q (q (q (w 0x14ec0e1805b042e 0xac18283d318be 0x3d416d8117060e 0x160c4a38e2e8057) (w 0x3d4183802b03fe 0x25b416d811718be 0x292a015c0f50a76 0xce442c405b87ce)) (q (w 0x8cc6a540719052 0x28e2f685aa813f 0x216c3f381ed0f8d 0x45e22087588183) (w 0x51a0e1c03719d9 0x18a43b6423398fa 0xd863148796854b 0x39121d7c22d1b19))) (q (q (w 0x18c443044078572 0xc0432a840b90b6 0x9c071872903fe 0x11a429c840a88d3) (w 0x9c071872903fe 0x195429f88588817 0x11d631c885a88d3 0x102c64d44779006)) (q (w 0x1142234c46910c2 0x143442c447989f6 0x102c31c8802895f 0x7540e9892e8973) (w 0x1ac0fe8b3e897b 0x3a407087810e52 0x217a26cc02703c6 0x144453544e38c5e))))))) (q (q (q (q (q (q (w 0x1496317880289d3 0x12fc32045278816 0x19442c08626897f 0x178c25f80b70172) (w 0x102c01387290432 0x191229dc52710be 0x194212ec25d095e 0x14ec147825d097e)) (q (w 0x976293885f08d2 0x814257c63110b5 0x102c12e886107c6 0x9c39480e108d2) (w 0x12ec32840e1897a 0x74c2c383e30c4e 0x1ca4320857103fa 0x9c06e80e90a2a))) (q (q (w 0x12e442d84690816 0x23e41cb83dc83fb 0x2d442c8bb706f2 0x2cfc07c8287051e) (w 0x1b0c340806b09b2 0x307427482ef10a2 0x217443181fd0f02 0x30c0f184b910b6)) (q (w 0xe642058803004e 0x138c07087c708d2 0x24b205ac40b1006 0x19c3cc40e1964e) (w 0xa9c59541fd915a 0x289a12ec35705b6 0x75a143c2db06a6 0x143470341d7850a)))) (q (q (q (w 0xa162ea89790522 0x23b452081f91999 0x2532147c56f1486 0xa9e254862705be) (w 0x21621eecc13113d 0x8c11943e3979e 0x30c45b687c68817 0x12e616f89e088d3)) (q (w 0xc225dc5c11bf9 0x12dc3134031820a 0x3072082c56f12f2 0x7a412344b7804a) (w 0x12fe3f38b3f097b 0x25a42c2864f1475 0x216429f865109b3 0xb0412545278c82))) (q (q (w 0x8942ce40498092 0x75c3ef453b8c1a 0x1dc45688bb11c6 0x15e20ebc0670246) (w 0x123e2ff8281091e 0x160646886391035 0x305407c81a902b5 0x16042a589f313c6)) (q (w 0x18141ea83c51a12 0x23b467b88f90caa 0x6a629f850b0956 0x85610a81cf0b51) (w 0xf16317862b1021 0x6a628581a91789 0x366452081f90db1 0x2e722c0cdcb0bca))))) (q (q (q (q (w 0x3322099c1330166 0x102a2c1c2e101c6 0x102e63084c9000a 0x11041098dc70b25) (w 0x165e2b78a628b13 0x167e02f85df04cd 0x16ce16f81f70dd9 0x1da2ffc5e119ad)) (q (w 0xdcc5e8460d804a 0x1e603c8e3e8c37 0xb941168e171a8d 0x25bc365467186be) (w 0x2c4c1924687839e 0xd5416d800d021e 0x1a9e22284ca8d2b 0x1b3e46c86b3117d))) (q (q (w 0x34aa36cc0db159d 0xfec4d746fb801a 0xc2a397c4290846 0xb74645476b81ee) (w 0x26e2fc809a8edf 0x2f123dac2e11341 0xdbc48e47d781de 0x204e10e8ae68feb)) (q (w 0x208625484fd098d 0x2b1a413c3bb0ca9 0x26e449045078a0e 0x141e02f81130a0e) (w 0xe4c1c881dd15d9 0x77632f86610a56 0x18d41c8cd81102d 0x2afc69b87728727)))) (q (q (q (w 0x2340438039006e 0x1da2295c74b011e 0x18d43a447738cce 0x1d2c01b8b93106f) (w 0x1d6241cc7710072 0x39f4033898d176e 0x21c047808d1072 0x20e600580030012)) (q (w 0x1d2c41c8357106d 0xa963b882a50ee2 0xc437835118bd 0x1d4441b88398e96) (w 0x1d92152c771054a 0x2f8c38248378c6e 0x1d2c00580030012 0x212c50e87289097))) (q (q (w 0x1d6400580030012 0x212e00580030012 0x18e43b284ab0df9 0x388c29f87490ca2) (w 0x1d2c425876d0ec2 0xff419446fd854a 0x39f4033875106ba 0xe4005803714ce)) (q (w 0x212c316876c9097 0x1c1437e871f0e96 0x1d6400580030012 0x1bf600580030012) (w 0x1d844258bb71319 0x1d2c047808d010e 0x25e4359484b8eda 0x1c1428686390eca)))))) (q (q (q (q (q (w 0x263400580030012 0x21c047808d00ce 0x212c1b18e7d0eb2 0x1d2c3b681f30e92) (w 0xc00487050e52 0x18bc3a4484b8016 0x22963a58e8910e3 0xcac38883e514f5)) (q (w 0x39f41c0886f071a 0x14ac3a58039006e 0x1cb437282430c7a 0x1ca445285d30c7e) (w 0x6a43a984eb065a 0x1d840c5875d054a 0x2c00180090e0a 0x62e37e884b0076))) (q (q (w 0xdc0c58b9310e1 0x62e425874b0072 0x240c5862d0e3d 0x62e425800b0006) (w 0x62c19382db10e1 0x1d2c01c80371096 0xd74317876c8317 0x1d2438283fd158a)) (q (w 0xc004818b1072 0x2ee20c5c74b0016 0x1cf41e6874301de 0xc3419f88e7067a) (w 0x18bc3a4863d0316 0x18a43b8862b0eca 0x23c046862d131a 0x14e43b841a9810e)))) (q (q (q (w 0x234316898d0c52 0x1dc432a8087011e 0x33843b442a58c52 0xf041ea89850e8a) (w 0x1b944228729054a 0x2c00180090e5a 0x1dc431787490316 0x234316898d0c52)) (q (w 0x1d4a152c087011e 0x2084675875d09d6 0x1d94317874901de 0x234316898d0c56) (w 0xe062728087011e 0x2be427a84ff0ea5 0x1d9400180090eb2 0x263431487710c56))) (q (q (w 0x21c047808d0c5a 0x1da227fc00b1cfa 0x129a295c7530b9a 0x10ec23f84810a16) (w 0xec01a85af0a56 0x18b44c6862b0eca 0x11fe043808f011a 0x151429f83670389)) (q (w 0x3bc1c081c30286 0x11fc31f84e509fe 0x1dc44c681a9054a 0x18bc314862d0e92) (w 0x2340438035006e 0xf0432a4037811e 0x6a63b987708287 0x19b43a8898110e1))))) (q (q (q (q (w 0x1d620e1c0370ed2 0xc00481c30a6a 0xde01b81a90016 0xdc3b68bd3106d) (w 0x304c6d787668353 0x62c186803b0486 0x62e22b80370eda 0x1db401d80390359)) (q (w 0x25743674039806e 0x70e2ca8452835b 0x11520e2c5950bd1 0x15bc36742a58b2a) (w 0x114e2ca85748703 0x1b3a22ac5951211 0x16ac367447f8b42 0x13fe2d686ce894f))) (q (q (w 0x1b3a11fc595047d 0x176c367452b8bae 0x15d62ef86ce8adf 0x1b3a2d0c5dd0d9d) (w 0x175436745ab8bb2 0x168e2d186ce8b5b 0x1b3a2eac5950bd5 0x15cc3674235846a)) (q (w 0x175e30786ce8ae7 0x1b3a2d2c5a50d9d 0x8e4367444f889e 0x8be11786ce8473) (w 0x1b3a11dc23b0d9d 0x290c36745d992f2 0x177655c86ce8bb7 0x1b3a2efcac30d9d)))) (q (q (q (w 0x2c4436745e996c6 0x183e5ca86ce8bd7 0x1b3a37ecb850d9d 0x212436746eb8dd6) (w 0x1a2e2ca868a8e7b 0x130a120c5950481 0x2c6c36744c38b2a 0x1d1660b86ce8e87)) (q (w 0x1b3a3a4cc4d0d9d 0x2af4367474b991e 0x1d4e2ca8c948ea3 0x1b3a3aeccf50d9d) (w 0x1c5c36747619a02 0x1d9e4aa86ce8e2f 0x1b3a09bc1370d9d 0xa7436745a98b52))) (q (q (w 0x1da66a886ce853b 0x1b3a3b8cd410d9d 0x119436747739a72 0x20de62886ce88cb) (w 0x1b3a41ccc710d9d 0x251436748499a6a 0x21be51e86ce9097 0x1b3a438cd590d9d)) (q (w 0x36bc36748a59842 0x122624486ce9167 0x1b3a45fcdbb0d9d 0x2764367423d847a) (w 0x234e66786ce9193 0x1b3a46acc670d9d 0x386c36748d79516 0x239e61186ce91b3)))))))) (q (q (q (q (q (q (q (w 0x1b3a475ca8f0d9d 0x165458148f59cd6 0x23fe2ca8e4891f3 0x11c2129c59504a5) (w 0x6cc36744718b2a 0x167e2cf86ce8367 0x972051c0a30d9d 0x414367425d8b2a)) (q (w 0x165e2cb86ce820b 0x1b3a142c2850d9d 0x27c3674215842a 0xa3e14786ce813f) (w 0x1a52480c595188d 0x165437d46958b2a 0x16562ca86b28df7 0xe63b280390d9d))) (q (q (w 0x263201bc0370ed9 0x152c2b185330c6e 0x1294382808f011a 0x240018457010e) (w 0x165438246b38016 0x1b3e00580030012 0x111a01cc6b30072 0x29ac367856f0e7a)) (q (w 0xec01a80390de6 0xc0058009006e 0x6a431d8722806b 0x23c046850d131a) (w 0x240018035010e 0x1c2201cc0370016 0xe437c818b0c6e 0x1c744c686f30e6a)))) (q (q (q (w 0x140428685170a36 0x2c0018009006a 0xdc047808d010e 0xde1f38712806b) (w 0xc00580350eb1 0x2600780038012 0x2592005cbfb09bd 0x229a007c1530212)) (q (w 0xedc660403582d2 0xe042d685908073 0xfdc56088c08077 0xc049408790ba) (w 0x23e001898a811b 0x2b42049c0031469 0xc4fe41698006 0x6a60018a248317))) (q (q (w 0x2b821dbc0031591 0xc4f844478006 0xb1e00182c689bf 0x183a359c0031761) (w 0xc218460f8006 0x1be001806e8863 0x24da367c0031645 0xc09e47358006)) (q (w 0x1d9600188f2827b 0x26ba3b6c0031595 0xc49c48f38006 0xa76001829c9207) (w 0x24823b4c0030ed1 0xc43849098006 0x23c600188f090e3 0x2a9a48ac00318c5))))) (q (q (q (q (w 0xc46949218006 0x24de001894c91a7 0x182a47ac00311e9 0xc2c0460b8006) (w 0x24e60018e2e8b03 0x24ea153c003054d 0xc147493b8006 0x141e0018506851f)) (q (w 0x32ba001c0030e5d 0x2e9c097472f85ba 0x25364a480ff128b 0x237a4a8c0ef1041) (w 0xddc42e879300ee 0x90c31e832d06e6 0x3e601380f892ab 0x7aa4aec1030259))) (q (q (w 0x203c28a895f94d6 0x18045e6496386de 0x7aa4b8c5d512cb 0x2a4c4b889798bb2) (w 0x24744b185150c82 0x292c4bb8c8292c7 0x7a44bc8971844e 0x1ab4489892c92ef)) (q (w 0x16b41138c8312f3 0x197c3048639117a 0x19042d7897707ca 0x258c3f888c103d2) (w 0x216419787d31052 0x2a5428a8a93123e 0x14444af432f918e 0x1a045dd887f12bf)))) (q (q (q (w 0x32c0f480390d86 0x230402b89638686 0x1e3431e8859096e 0x1fc41e387b1065e) (w 0x7724bbc8c7139e 0x273c4bb83f70776 0x88443f43bb918e 0x13a40f482b90072)) (q (w 0x32c460861b0fa6 0x7ac3c68a070f62 0x1e341a38a1083d7 0x21fa0f5c1eb12ef) (w 0x1ac21f89858e7a 0x9b433c87390cde 0x151432885ef1962 0x104c0ce8b21032a))) (q (q (w 0x1b0434086bd0dbe 0x22444cc82ef0d86 0x7a415a83a30ebe 0x3f40f5885900ae) (w 0x25dc31e878d0776 0x197415587f1065e 0x2314463866107ca 0x19e621f873c8cdf)) (q (w 0xe041bc8319094d 0x22f421f81ad0b5a 0x301c33c84510c72 0x30c06587b10a8a) (w 0x197433082ab0cde 0x216402b824305da 0x18f43c687f103d6 0x231c462832f12ee)))))) (q (q (q (q (q (w 0x23ec036802e8cdf 0x9b4137827109a6 0xa0465888af1c6e 0x33c06385ef180e) (w 0x151417786510186 0x1ec410d86b90d7e 0x1ac4b186ad0d5e 0x21b4448887f1182)) (q (w 0x7a415a83a30ebe 0x15c337854712be 0x18f43f881eb10b2 0x25dc1dd80fd0f1a) (w 0x15e46388c5065e 0x15c31c89651179 0xdcc3754057918a 0x7ae120865480db))) (q (q (w 0xddc11e89250df9 0x16b4648851d06c6 0x9061c085d9035a 0x2282197c51d11d5) (w 0x23202bc0570c76 0x8d42cf43a38222 0xd7c46b43bb86be 0x12f615c84bc8b3f)) (q (w 0x15e02b862f1185 0x26ea337cad9084d 0x5fc2124679887e 0x189a08dc11b0312) (w 0x1602212c57305ca 0x2b640b445818a26 0x1dcc25687168d7b 0x24e412c46c1846a)))) (q (q (q (w 0x1b0e0ed832284b3 0x253c3ac8d870ed5 0x1ce631688a08e2f 0xf341b28cad0e2e) (w 0x1c5e02b880f118a 0x15c40780eb1b41 0x132c21d85208ebf 0x15c44818539126e)) (q (w 0x231402b880f0c42 0x2c841d88a8890db 0xaec5e280f50f62 0x21fc29087f10b9a) (w 0x15c40789bd13be 0x2a4336834d118a 0x1e3403388a110da 0x19d43d848918c7a))) (q (q (w 0x39d41ea83d70fe2 0x231402b880f0cae 0x24962c28a3a8caf 0x228446285390cae) (w 0x179429085af00ce 0x1e3431e80a91122 0x82438b88591182 0x1062290c057101e)) (q (w 0x2a32159c2b307da 0x1ec459086578762 0x16cc17081169123 0x3d41eb86ed1566) (w 0x17344cb87f11122 0x14e4678887f15e6 0x203c46282090a42 0x19c450863d00ae))))) (q (q (q (q (w 0x230438b88590f1a 0x148631588bc822f 0x1d7c6e24117822e 0x203c1b589ad133e) (w 0x13945cf45b380ae 0xc4c2e680ff0c7e 0x2e34486872710fe 0x338439c86db0dbe)) (q (w 0x270c3ac88c10cda 0xb6c16f882900e2 0x210438b88590c4a 0x16cc1ea87f10782) (w 0x45c1b588c51b86 0x1ce2038c057101e 0xdac038830701de 0x1c602b880f022e))) (q (q (w 0x203c03882090a41 0xe34590407180ae 0x19c66588a0822f 0x16ce208878d06fe) (w 0xac3c680671141 0x15c40788c519a2 0xd5416d8e208e2f 0x169c4d5875e92bf)) (q (w 0x15c40788c50782 0x21ae075886a8b4f 0x2bf2410c5391041 0x1a045ac8013162a) (w 0x66c36486cd0daa 0x89c4ad8a4b0326 0x16fc34a88291386 0xe743e982b50696)))) (q (q (q (w 0x189a009c0b11082 0x12b400980b18702 0x18ac45e807105c2 0x4e39c8057101e) (w 0xd5447789c31ad1 0xd2c49d83070bb6 0x203c07780710fa6 0x23bc6b4419380ae)) (q (w 0xb6c17a89c30bb6 0xd2c02b880f0326 0x39320c9c0710fa6 0x13f42548a451472) (w 0xe044608a010326 0x23120c9c057101e 0x15c40780ef1042 0x11043278aee8337))) (q (q (w 0xb7c17887590b12 0xbd602b880f118a 0x230227ecbbf1189 0x292c48686db19c2) (w 0xc1c1aa88291386 0x64c17a875903fe 0x23141eb87b10026 0xe7403887d30696)) (q (w 0x203c07784fd1082 0x18ac45e873900ae 0x64e0cd88ee8027 0x19b46b484e51242) (w 0x4c65f88c11386 0xd2c02b880f01de 0x18ac45e80710fa6 0x4e420839d0e72))))))) (q (q (q (w 0x268c0cdc5391769 0x224217ac4ad01c6 0x16fc67888c115e6 0x189c1c0886d0a72) (w 0x12b4170878d0fa6 0x22f439c82f507ae 0x18f403884110c56 0x4c4628057101e)) (q (w 0x45e08b895a85eb 0x2bdc0d984a90015 0x28046b484e515e6 0x20a44e181171182) (w 0xd2c02b880f118a 0x18ac45e80710fa6 0x1e34420839d0e72 0x2242005c2f50026))) (q (w 0x291446080a90b9e 0x1c43e9863d0702 0x1e3439c862b117a 0x15c40782db0026) (w 0x54c00b0e2e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11990680904179520684036),(1,7121289990349184639136),(4,10872832132),(5,67706708906937963759804461),(7,20106358503713187981860327216967262228),(9,67706708776333574566060077),(14,544757697216952384430357348476),(18,1148554805519777849),(21,1148535015250239645),(22,402938189067800922036604726386664038072329),(23,1764762774112797123438590556241924),(24,3456721684838053685796716947877343950805270532),(25,1144051206966386752),(26,1026937271662518356),(27,316943782295254899275472379936),(28,93089354384378223936118804),(29,1121522214451314790),(31,732891937394506636878170759173),(33,792320313167218022068265541673),(36,732894659248600796907929124881),(38,11953940565911115702276),(40,8560118007651766509701),(43,15033401397),(45,93695551342179360338010153),(48,574473397201542202150809305240),(49,574464631308560197744541761668),(50,495233748711197223085636001940),(51,5704785945),(52,1121522215726686392),(53,732894658104826098746225098777),(54,136902151053414),(55,9408708773487171707040),(56,123156644724857),(59,9408379945285042110489),(60,66498779238551853317988485),(61,66497856829281777306730628),(66,1582216129874555527191914881269764),(67,140200282816576),(70,11678236816),(71,69219378967641615043338372),(73,131403519107230),(76,911162558709727164254541455369),(77,911162559152462532824600518697),(79,9408857408767146664038),(81,614087176596095800318042095718),(84,631417126744189667733383159853),(88,125908175700070),(90,959372284820365376),(93,117658147291287),(96,8412580083309285474341),(100,9408839380075791401135),(102,1148557007630540954),(104,2109524120271635943892842774183944),(106,136354743648341),(107,138552693170260),(108,5030493192607359946244923663122552),(111,5172638425723447023336156683370521),(112,108208269550728013725229097),(114,136354743689336),(120,138555109081141),(124,6641571046246063448210),(126,1523770),(128,1582191373794443236556237485244420),(130,9187509990133234810982),(133,9297974263098257735804),(134,792320313167218022068265410585),(138,55617081717386495296446597),(140,77078318699913452672319513),(141,58337607591929471877439634),(142,963857191877664914),(143,963870386419859607),(144,963870386419851410),(147,221502997050022458877900482694169319042982900651851780),(153,100066363891861),(155,7010586996361904955494),(157,455615133428830169469295992983),(158,77078208348276113032978601),(161,139102986395829),(167,11474338732993310957590),(169,93696215524048504420229145),(172,869299193969549478),(177,9187433412445015613524),(180,7010587004609315938448),(181,864783497633407033),(182,56825896815999337094086801),(183,99139628415845147576139784),(184,554663635456634610585309446276),(185,140202229817494),(186,77078208510406798257479842),(189,855785096552423587),(193,10805829785),(197,140200686117008),(200,1135023662987640897),(201,67707705112198680488648793),(203,9335083931726721204393),(205,76473007658793236243456148),(207,193132549993065123368197554182),(208,963858841145106578),(209,125358553669732),(212,140200551866512),(214,136904567095398),(216,7969822189595405746312),(217,69218862391245859177250918),(224,140203705983159),(225,13423403111),(226,1117020815994978407),(227,824258248953725061),(228,860289793879400594),(230,1121519467080892500),(235,4427605922996132577305),(238,1148522371202113708),(239,559605119375428575655932231843),(242,883923342897642492283918254105),(243,119988322805682997972582406),(245,1148557006153941095),(248,732894659137920337414279471129),(249,6752323571580490776696),(254,139652205051969),(264,8707894651364685750405),(266,4827778054639216519737397866684518),(269,3383639),(272,765081099126245985893602328601),(273,9408830387720681865368),(276,13208377720715449131055),(277,49187399129987718734583328971937882120),(279,92919941062758),(281,534854781291855219797137703048),(282,100616656707686),(284,100616522457190),(285,100617059360870),(286,70126036357782601903415398),(287,783718705347706983),(288,1121522215524966502),(290,136904567431369),(292,257508455162160218573373620232),(297,42374193210577394406471063946342350951),(300,487803992560157214805417148549),(302,5050849884961114803738298037739623),(304,16913301557),(315,139102516633781),(317,125908511244451),(322,75264081893216305374625894),(323,1031424932129874068),(326,138553767395380),(327,574473397349129672136638931046),(328,136904768495799),(329,7464550724837109141155108247576621),(332,102266461061291),(334,8449433037409784873062),(336,17114194087),(338,14362927207),(339,8338919231996424790197),(343,136903694753973),(345,792320314938127969493184798752),(347,6936804533563640979589),(355,106114751766686),(361,105564995944616),(362,6287740115727710018373574700695556),(363,574462213456943489783199744164),(364,1148520721666203798),(372,124258908332195),(373,15168135315),(391,1148523470847131712),(395,93695551328666912121233430),(397,67103352950434546077606071),(407,136902687793254),(408,864791196094234681),(409,92363339210797),(432,138548666638360),(448,15369789542),(453,628942758044547122970399940771),(454,139102516584605),(456,138555109572660),(457,138555109572733),(458,138555109081189),(459,1148520721598988442),(465,824254399589310608),(466,138555109965944),(468,7084252354570109820987),(471,55617339989819574940057736),(475,140200551833744),(477,7416415369282788204646),(481,100059920670745),(482,15302295673),(483,139102516633757),(494,529902413682989954691817087001),(497,1121501872479477824),(500,36574175403855696391118880),(501,1139514621720625180),(504,17114579119),(505,815240603533221972),(506,255046175868089589565036535849),(515,89464680070537568997154854),(517,37887379410247211001140642535416471700),(519,65289853387414776134705298),(530,115461003173990),(536,9408960980014106779808),(537,2109620691080713150666704438239302),(538,124830999183119043946422297),(540,8449514108801221181593),(543,16040444007),(547,995398884292640900),(550,111229993524735999197642800),(551,118210990497894),(552,14362935495),(553,125359560605799),(554,125359560630375),(558,125355868725292),(562,614075690251206369365896134758),(564,9187343339895665401881),(568,8597182655677521379431),(570,125357210992693),(571,125357211942976),(572,1121515618522693831),(575,128108339716198),(580,1144051209919316070),(583,7221280614359363798183568682098724),(591,1513254010118275088),(593,125354794983452),(595,1044959371652808806),(599,125357211492416),(603,9408960979462403858485),(604,846776247359135892),(605,732891635790277062173288349721),(606,732894659248524234065264844838),(607,49185330492571317923948215439724978214),(609,17114579047),(616,12618036868861838139465),(620,9335119982517194260693),(623,12550824068),(625,136352327270453),(627,614075085788287572446253621368),(628,136904567333065),(639,1071980969417031782),(643,64987179264699844814774425),(656,15302656121),(658,105565196853312),(659,76473745600617078876274752),(661,128108474212454),(662,1139534963089514666),(669,108203030288100960288235561),(673,8818408463377465000094),(683,17114316959),(686,136354743648309),(695,136904835670118),(697,15235047526),(698,128106594902118),(704,69219342060636069860417682),(705,534854480019712089810678390931),(708,71335072925416768129892485),(710,8707908163813708046537),(714,17114603623),(715,1062975417483559014),(719,7010587004609315938406),(720,136904835407974),(721,131407277514854),(722,131407277252710),(723,8449617694892192112764),(724,8781668110260619231334),(725,128108473950310),(726,136904835899494),(729,41210611594605588802993037061311889473),(730,13208364209366676987945),(740,125352446599209),(746,1049464070926041191),(747,140203772993638),(748,136904567357542),(749,1031441426146426982),(750,115460667629670),(751,9408884436961980653670),(756,1071984266945257574),(757,1121526064956604518),(766,125352715067437),(767,9187509990133503131796),(773,8449581680389965389993),(774,631424681903499060896927645721),(775,7121267469050499432550),(776,17047126137),(778,77077212219597481227763870),(781,136904567169193),(804,13208945173718607781929),(811,2454451367926048846935792969555993),(812,1139536614571647149),(823,7121271975400449507472),(824,77075773301490041740353689),(825,14647012050793696116740),(826,3772827801924709484113824456089625),(827,76171514163677233965932569),(828,1148524020133904487),(829,14610172612439680614406),(830,17047715925),(831,9298190461722250543268),(833,1121496924676415511),(834,3547417),(835,5050847409383341519895346650742930),(836,2760969),(837,136903761911911),(839,3481929),(840,14462598659850004201478),(841,3481959),(842,6752323574879495544935),(843,125357211164736),(844,3481969),(845,3514697),(847,3449113),(848,98967590248492),(849,3514649),(850,8449478081654275063981),(851,68916889244808477934780548),(852,8117526774614708363421),(853,3252519),(856,3449129),(857,69218973125745250625945748),(859,3547433),(860,3416365),(862,7121267469051573248144),(863,3416373),(864,69218862314675869083574374),(865,8375677594560688963747),(866,3547445),(867,13577380161131920351280),(869,64684320575458385446764690),(871,9187347846801814560928),(872,3547447),(873,3383611),(875,869299193029795985),(876,55617340025843423485517960),(881,9298280537558256238664),(882,3547457),(883,1769972932907991106),(884,3252549),(885,136901547073638),(886,7859159751647963676829),(887,1121499673590669476),(888,3449161),(889,900808995714924616),(890,774708206148550700),(892,756693807639068712),(893,1148510275164594279),(894,70126036357782601903390822),(895,1121499673590669460),(896,732891636823294734149783724068),(898,139648849559684),(900,1026909785281298532),(901,3416421),(903,1121522215793655977),(904,729668911339962396),(905,316943782295268410074354491424),(907,9408848384524253364289),(910,963859390498111574),(911,954852191243370580),(913,810737003167514676),(915,3449209),(916,864780198695960640),(919,9187347846802083061924),(920,1116981777828708472),(921,3416445),(922,12282388612),(923,6789181034780523896965),(924,15034122361),(925,792320313167227029267520266281),(926,136903493492838),(928,1134996176338190460),(929,75264081834669508272357478),(930,8449369985366539518054),(932,1031433177661751398),(933,136901345747046),(934,136904768757973),(935,217894373905014531829954412552),(936,842268249416818790),(937,125355600715879),(940,123156175143044),(941,64681442446477639754694672),(942,567036991072847916094341660774),(943,67706782702942350721851516),(944,115461271609446),(945,68912682878179236649353232),(946,99517145063570),(947,1121513416546263142),(948,70124818805112594830000230),(949,7859159753297432445061),(950,7121267468501817540761),(951,9408708775686597681322),(952,1044943977483362406),(953,8449568167940607778918),(968,846777897163399315),(979,47152018017013026699575312),(981,7896030721796641939608),(986,959366236768223379),(1003,1139529467276206233),(1018,136903493329049),(1033,8449410519962142138407),(1038,16980082845),(1043,139102986444987),(1050,9150544416351546679416),(1051,70124486763724767159984230),(1052,5030604615674372627070483774242918),(1055,16980025501),(1058,139102516682933),(1059,138549740085288),(1060,8449437548707738624102),(1061,1071982616738316390),(1077,8449455562006669238405),(1079,77075810226508333615022182),(1080,7121267468501817434214),(1089,1860043827621445670),(1096,4543646025084406689535887828951065),(1098,846777897163530403),(1106,828762947690086502),(1113,616563358389612630462206115942),(1119,616563358463453651052084396134),(1124,69217755442460957411967078),(1129,69218973125754596474650726),(1130,1031433178601300070),(1131,7010591510958326489190),(1132,7010587006259187490918),(1139,6752323580378127450214),(1140,7084410014100092207265),(1141,136903694819430),(1142,8449599696438547857609),(1144,9334894775594569187481),(1145,106114751733918),(1146,8375812720143709413478),(1147,139104060186805),(1148,529893348694783285178199670809),(1149,262466865186185459019685085188),(1150,864796144299327633),(1151,67707742005702769416413209),(1152,16040419431),(1153,117110136389781),(1154,3088705),(1155,5030423857685895887438568615051292),(1156,106114550341785),(1157,1026915284316102803),(1158,3383607),(1159,2629943),(1160,837764099160416317),(1161,3383655),(1162,7859263336088862007444),(1163,15168061587),(1164,136904768413877),(1165,7121298999747328475305),(1166,136903493353625),(1167,136903493345433),(1168,69218973125754596944683156),(1169,4706086072897311371058759033307300),(1170,8744806155560351891669),(1171,990910679572750483),(1172,999917878962200774),(1173,963880281621602393),(1174,13208364209916567019561),(1175,15168348338),(1176,11843273600171770306601),(1177,1139540462392541341),(1178,999917878962200726),(1179,8117540287063797440674),(1180,108312969625746),(1181,125906229436562),(1182,792320313167218020418461081625),(1183,100065961246871),(1184,1693439229918904348),(1185,3088743),(1186,217903743633599936059129643016),(1187,124259109585043),(1188,1121500773102297238),(1189,262466865186185465617560240134),(1190,338952810330283719723557649935012959821832),(1191,959370087072440467),(1192,990910129817165977),(1193,972895731307823254),(1194,136901614182512),(1195,31133049917344037797814313),(1196,136903694672053),(1197,31132238197548901095252000),(1198,693273021577830159935185510408),(1199,1031424932129742981),(1200,8560320693827207323812),(1203,139102516641949),(1204,16980287676),(1205,1121522215793631401),(1206,120960574849172),(1207,136903627808952),(1208,279805581116707002377606340644),(1209,125908175700131),(1210,1044961020786016419),(1212,10957861432924001722409),(1213,136903694655641),(1214,1139510223138218132),(1215,139104060137645),(1216,139102986444981),(1217,1121522214787023001),(1218,1121519466812588104),(1219,7379512873936181411912),(1223,977391630326628436),(1224,1121523864054440089),(1225,810714460427444276),(1226,1139536614571606189),(1227,1139536614571548845),(1229,139103590326445),(1230,869298094323474579),(1231,846777897163366547),(1233,614076294861681134167680811156),(1235,139104060186797),(1236,120960776315028),(1237,1031427681110368419),(1238,846777897163497635),(1240,139102516707476),(1242,828762948092846230),(1243,6789226075724264423568),(1244,869295345141883030),(1247,1121523864859910328),(1249,1008908583326720063),(1250,113945981157928634247675936),(1251,116558433525784),(1252,810718859547385908),(1253,316949224232393642728898199577),(1254,122607493243043),(1255,139102516633773),(1256,140200014782623),(1259,1139511323186798761),(1261,9408668240540568117401),(1262,1139511872942612643),(1265,139103120826522),(1266,869298094457921684),(1267,337596001218711758691118750957729431355492),(1270,15302557876),(1271,16644735156),(1274,846779546229489727),(1276,16913170485),(1277,57430765657765662059315344),(1279,7822153659764220010642),(1280,123153960345665),(1281,959370085192925212),(1284,702632468490493980),(1285,1022438076189417620),(1286,139102986346653),(1291,900812292571865128),(1292,139102986395805),(1296,5030493195932348730587519055364216),(1301,16782984223636575101623001793100513305),(1302,855786745685713050),(1303,15034122341),(1305,128107467563177),(1307,140202632290487),(1308,8449581680390569140357),(1312,8560320698775009304709),(1315,9187523478383202058284),(1316,17114570942),(1317,11437445230550160171049),(1318,1139536614101786757),(1319,113643749955250746483474457),(1320,7932928714643804045465),(1321,7121204404911619604625),(1324,8560320698774203957381),(1326,15237474509734327803945),(1328,855785096552456355),(1330,136904298659993),(1332,626461740068109465145184551058),(1333,136904567357641),(1334,136903627571353),(1335,7932955736791659724953),(1336,7969961814379738636420),(1337,17281748935912820717339926705188552712),(1338,2292130184724847454198364400459796),(1339,113643491664804918537494584),(1340,139646634762305),(1341,792320313167227029267520135193),(1342,968375087236694163),(1343,93997819650032720083730440),(1344,257522660409556646080314417160),(1345,8449455562006669402260),(1346,8560320691627378516131),(1347,21269757464107774800830190233114116104),(1350,2454451367926048846944040179204121),(1352,7859159753297432559769),(1353,136903493230745),(1354,136903493427353),(1356,17114316955),(1357,11437373172956122243097),(1358,7896035226495780937880),(1360,215421214094099937019488895001),(1361,65289853454972069885542548),(1366,842272647731773588),(1367,2596363850481581705682712344657945),(1368,7121289988698977632404),(1370,77078208492409445198274743),(1373,70125113957525223174881425),(1382,121510532145350),(1385,1396198901371297830),(1386,869298093987987519),(1387,139100973129909),(1388,106115691372688),(1389,8191327264457341984921),(1390,12752158772),(1391,139646634795129),(1394,15168430258),(1395,8449410519962276364451),(1396,89070240825456),(1397,9408708773487305949344),(1398,131403183644834),(1399,990909029164671124),(1401,1008916277895307353),(1402,1144024266716422233),(1403,1008923974476701785),(1407,9335174003719268614292),(1408,1121499123700572329),(1410,1121515618454650964),(1412,797232803100295327),(1415,756688304644497463),(1419,75263602129241704745992344),(1420,837764093053476893),(1422,217903743633599932210637602824),(1424,1008892082800304153),(1426,963857191877664917),(1427,17114316911),(1428,118209580097588),(1429,64684320575458385446764693),(1430,573066081850892548735194810884646171254792),(1431,125354795245596),(1432,136904768659609),(1433,1139514621720789020),(1435,1008905833407086636),(1436,589399635463097594981436792041371045404680),(1437,136904567234713),(1438,869298094457921700),(1439,864785694038827049),(1441,12080513109),(1443,12080586864),(1444,954873080286224409),(1445,9408708773487305965718),(1446,14228553849),(1447,1148524020133961894),(1448,89464347826477860678557704),(1449,1062975419295498403),(1450,119686534126683053747281926),(1451,138552693194873),(1453,116559507824680),(1454,15168364722),(1456,96718788228420167501291537),(1459,15168086163),(1460,9187527986383426224180),(1461,1116992225403764856),(1463,792320314938127971691268382745),(1464,1121496924677243028),(1465,7822266263499940503636),(1468,96721112518173455911616544),(1469,69217681669002059599462444),(1471,302206469087976374529576341771907696353426),(1475,75263454514756168197578836),(1477,7859155248048000762009),(1478,959382182840967301),(1479,255046175757382102974789427241),(1480,9335011869184880951453),(1481,824258248752439446),(1483,68916889258322026468884680),(1484,8412706208291128754376),(1485,792319408243763261820174270505),(1488,860287594587676818),(1490,136903694753975),(1493,1121518367436087494),(1494,97021019899524099196387376),(1495,810740300024127545),(1497,7859258841836089974932),(1499,136904298897592),(1501,89464679944441726964629529),(1502,792320314938127971692275228719),(1504,16783288479585856710620094892066676758),(1505,990910679707459780),(1506,139102718173332),(1508,990910679572963476),(1509,126939609415521811590152224),(1510,16980476117),(1513,136904567070889),(1514,65289927305006456155340949),(1515,8539518425368019362344575426658329),(1516,130870057148278909912268808),(1517,1031445275444158665),(1518,869295345544568996),(1519,982944340645534065972954054660),(1520,812122821726039217393512292360),(1523,1121513418694000809),(1526,136904567087273),(1528,136904566972569),(1530,16643915861),(1532,31133049917339089525587993),(1534,136903694819497),(1537,124825391300854247319855129),(1541,65288746528717261757423752),(1542,7010591510957521100953),(1544,5030488246590375301226297874907284),(1545,3800421132487614603289),(1546,122060555853971),(1548,8560118005452542083217),(1549,1139532212229275676),(1550,864783497632882741),(1551,7969822190145161576581),(1556,7084364974254185283648),(1557,7084364974254520827968),(1558,15301845104),(1559,828762948696850591),(1561,999917878962077875),(1565,15302295677),(1567,869295345544437908),(1568,7822284272946888998961),(1572,1144013822497169554),(1573,76774648705282250026328229),(1577,828761849185075237),(1578,9408668240540568248489),(1580,15302656125),(1586,125354527137816),(1588,1116993324915392632),(1589,1121515614428241944),(1591,17114579007),(1595,21269432945554720837013209443140288532),(1596,8449581680390569533588),(1597,941344691298836612),(1600,125358553636948),(1602,8449455562006669320340),(1604,8449599694786998206597),(1605,9408708775686597656746),(1606,846779546632364180),(1609,125357748199465),(1611,123156577132593),(1612,810740296265924657),(1613,105565196886080),(1614,1135043460841013357),(1616,96720005997258559044649008),(1618,15302557821),(1620,139103523274924),(1621,130303470641315),(1622,1139516820744904867),(1623,9187347846801680384164),(1624,90673421260580225223573545),(1625,26296534919090384597655577),(1626,846777347407716521),(1627,6288096687799387791154188489515046),(1629,1031427131153162388),(1630,9150616484391481917560),(1631,846777347407552660),(1633,6789226075724599992467),(1634,824258248618221716),(1635,7933050311282644942999),(1641,792320315381066004991190474777),(1642,9408960976715706179741),(1644,6936804533563372544133),(1645,11437526309087750840345),(1647,792320315233275876871829381168),(1648,96718530190178667668627501),(1649,1121523865061089449),(1650,9335083931726855446697),(1651,9150580424255361155100),(1652,9335119972063175688236),(1653,8449599696438547783828),(1656,1031445275377049801),(1659,990910679573217413),(1660,9150544426797242687608),(1662,16980353052),(1663,17114521790),(1667,76473155304808919395377300),(1668,139102516519069),(1670,1139536064547561672),(1672,1148536666665402566),(1673,1148536666665427142),(1675,139103590260893),(1676,8449563617055335612444),(1678,123153960378433),(1680,1139527259594784796),(1681,1139532215987372060),(1682,15302656085),(1683,17047388261),(1684,17047519444),(1686,125355868987436),(1687,36574175403855696256901152),(1688,109959283810345),(1689,84630378686081858195890184),(1691,1148520721598955670),(1693,9298113881829370470453),(1695,534847829968333896031388483717),(1698,905319193217540233),(1699,9408663734191557648528),(1700,74961259975859756508455032),(1702,9150616477794412150904),(1705,139102986395821),(1706,1117012014868136020),(1710,136353871806584),(1711,138547123134529),(1714,64079746890597291390959700),(1715,9150400301163202388088),(1716,2596448044912322200130085485740073),(1717,9297987773347518365817),(1718,4056954869442607325415189937070228),(1719,792320315233275876870889742368),(1720,7084364964907732607040),(1721,567034573368836689217998438464),(1722,1139514622123343916),(1725,7379400247656378327068),(1727,16644472917),(1728,16912908409),(1729,16913301625),(1732,55617340003333672759754888),(1734,55616971036922052972101768),(1735,65288783485265699161686164),(1736,65289927187904619238072468),(1737,1139513522411446436),(1738,93089686439286747905204244),(1739,9150544416351278243960),(1741,7969817698090406273160),(1742,15302557817),(1743,113945095817803035383988232),(1745,7969952807180618244249),(1746,68916741670855888258506900),(1747,136354744402040),(1748,9335083925129450070164),(1749,1031423831544315944),(1750,139103590375597),(1753,1139538814198841509),(1754,1116992774420832313),(1755,574473094970082794893888233608),(1761,828761848245592211),(1764,89464680079549716725309476),(1766,8449455563656137965701),(1767,8449455563656138006661),(1768,76775239001092608731848850),(1770,846777347407683732),(1772,9187343339895195615257),(1773,815244452360765552),(1775,9297974253752610160668),(1776,999917878961954963),(1777,136351522136116),(1778,1116976274834137129),(1781,842272647731814548),(1782,815242252061605928),(1783,54709981492775205646696476),(1785,9150400302811999830056),(1786,1116991674909204537),(1791,76473708499928707739582492),(1792,842272647731642501),(1793,136903694672025),(1797,1121498023382646808),(1801,7464758668540010178839251081625616),(1802,732897077432204853901338656776),(1810,7859128216003466666008),(1811,9335025395926883016861),(1812,1878035133500973082),(1816,6899897530218219479124),(1817,6936804533563037032532),(1819,1008923977697665049),(1821,959366237305086064),(1825,25091774786766648687530806431996649480),(1829,1008923426667380885),(1832,8191345276105998401687),(1838,9335029899526711738549),(1843,255035295314320597772304359449),(1846,75264081839173659937538200),(1848,74960153085638142573183096),(1849,5030513007506928803144281770623124),(1859,17047519317),(1861,17047683157),(1862,9408681751889541742758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bcc57b853919e1 0x16fc4608891022f 0x1e3400587170152 0x22f403887d30026) (w 0x2e39c88c50c56 0x45c448802b0b65 0x18ac45e863d0246 0x2c1e088c10b9e)) (q (w 0x1ce44628057101e 0x66a009c0710fa6 0xc240ff8759095a 0x4c3c680ef10d6) (w 0x1ce400582dd0782 0x22f44628057101e 0x174c527400b8c56 0x2e00588c68027))) (q (q (w 0x2314054c539132d 0x22842908057101e 0x2c3f8878d00ce 0x144c4908520822f) (w 0x2c3f883d501de 0x45c02b880f118a 0x22543af41178e72 0x23141ea8355197e)) (q (w 0x337a0cdc057101e 0xf544b442f5873e 0x15c40788c50fe2 0x148629c88c489fb) (w 0x1fc42a2807902e1 0x63c07384b90e72 0xf9c17a84190f62 0x325c50087d30696)))) (q (q (q (w 0x1fc40cd882907aa 0x231402b880f0016 0x18ac59b407980e2 0x1e442087391716) (w 0x15c407800b0fe2 0x18fc0c988a080f3 0x1e436f87270c5a 0x21fc2e9834b1402)) (q (w 0x1c603887d3022e 0x1e3403384fd1141 0x2162005c00b00e2 0x203c462800b108a) (w 0x2604462400b80ae 0x3732038c057101e 0x26744d587590ebe 0x15c40783cd06ce))) (q (q (w 0x14f44624079918a 0x2e0058738822f 0x203c46281171419 0x1484038411780ae) (w 0x161c106860482e3 0xb7c17086530eb2 0x23141e68aff0616 0x203c00588c306d2)) (q (w 0x148c238419380ae 0x34941b48643035a 0x9c07d80b30172 0x64c08b88a100e2) (w 0x203c1b4851f0c86 0x5c400588c300ae 0x1a2c5bf8470822f 0x148c31b88bd035a))))) (q (q (q (q (w 0x32bc377862505c2 0x228403883cd022e 0xda40b8851f0c86 0x230c4628057101e) (w 0x349445040718016 0x190a0b8c171022f 0x1c40b881938bc2 0x203c00588c306d2)) (q (w 0x230c1b4864500ae 0x1c602b880f0016 0x1e445e8a95145d 0x1c600588c300e2) (w 0x23c418580650819 0x66c19789dd0ebe 0x19c3a5878d06de 0x2284261865d0556))) (q (q (w 0x195429c85231492 0x231c02b880f07aa 0x230c0388859118a 0x90c30640658016) (w 0x45c4b488c480f3 0x256c515898482e3 0x1f4c1a488291386 0xe3459088c700f2)) (q (w 0x203c3fa878d118a 0x3f4038885900ae 0x2f020cdc00b1186 0x144443f8a2b0d06) (w 0x3f40cd895909ca 0xe3459081710782 0x1e43e981ed0692 0xaec08b87f50f1a)))) (q (q (q (w 0x203c46080650fe2 0x216446388c500ae 0x22f400588c300e2 0x2dc409c8b92822f) (w 0x1a543ac81ff139a 0x25ec5f882db12be 0x231c48e82410986 0x45c02b880f06de)) (q (w 0x255a0b8c00b1186 0x21fc0b888291386 0x90445787d30a3a 0x29b45f8891d12f6) (w 0x15c407836f0b4e 0x2c461807110b2 0x1b7c5bc4171822e 0x6b4596844b129a))) (q (q (w 0x3f4550882906ae 0xd2427281cd04ee 0x17440258c971642 0x1e43e984e910fe) (w 0x1943f883b11182 0xe343d888c7022e 0x5c43c680671142 0x15c407800b1186)) (q (w 0x66e0388859118a 0xb741e089f501a1 0x254c07e80ff127e 0x70c47f895b044e) (w 0x66c4ac85d91052 0x21fc3f8804b0ba2 0x2c844608065192e 0x1f4c1c684e90692)))))) (q (q (q (q (q (w 0x1e3403380791142 0x2164463811702e2 0x203c00588c300e2 0x2eaa005c8c500ae) (w 0x25d472540578aaa 0x178421d84c905fe 0x15a032c4a900d2 0x106a032c0650386)) (q (w 0x1ec459086df076a 0x12c1ab802b165a 0x39b443f8e3711fe 0x23042dd8065054a) (w 0xd2464b800b1a3a 0x18f409180790fa6 0x234a032c2af10b2 0x1762034c1b301c6))) (q (q (w 0x109a032c8c700ca 0x340d0811d1612 0x25240ac8175046e 0xb6c35288c707fa) (w 0xd245968bca80e3 0xed44a683e5192e 0x231c01587b11642 0x170403888590692)) (q (w 0x2c3e988ff0096 0x112c27d84e50246 0x1940e6851110fe 0x1f4a038cbd3096a) (w 0x1c41ab836d11fe 0x1c6032851109f6 0x1bf44b082df0c4d 0xd5c1b680d1847a)))) (q (q (q (w 0x144422883810b5a 0x19403881ad09f6 0x2a032c00b18b2 0x19603288a10c66) (w 0x197c0e8828315d9 0x1cbc1fb876f0842 0x18cc450407186d2 0x2c032878d0fea)) (q (w 0x1c5435b8dc880cb 0x47619a8b9a822f 0x189416f89390991 0x3bc28a83050616) (w 0x2a0b8c36f133e 0xb8c74641758c6a 0x294c56c83248337 0x2a0d9c2db06aa))) (q (q (w 0x203c03288c30c52 0x179452c400b82ea 0x5d611c81e080cb 0x73616d8351060d) (w 0x8de16d8353060d 0x37e325802b01bd 0x351a141c2e71985 0x43c16c42e380b2)) (q (w 0x246a206c35f05b3 0x26e220cc2cb0792 0x4ee48482310276 0x232238c0590cdd) (w 0xada27ec2cd058a 0xe8466f42b786ce 0x14862768be08a3f 0x2f5229ec0f71c01))))) (q (q (q (q (w 0x144c04745a78952 0x18c4472408f8876 0x1cf423c86408b67 0x170662088a688f3) (w 0x22722e9c0671119 0x16d22cac00b0b2a 0x29940054117822e 0x2a1b1c3630bcb)) (q (w 0x1dc44e451b8a36 0x18f4196837310a6 0x190c1bb87870486 0x224a306c5950b42) (w 0x2234120888f0866 0x124427285150a12 0xcbc43c84950926 0x142631c88928867))) (q (q (w 0x1744219866f8bb2 0x16541978879112e 0xc8a197c60d0f9a 0x2edc00544338b4a) (w 0x224c31b888d0d03 0x2a341c595035a 0x91428445178a2e 0x402642458016)) (q (w 0x31c067821f0b96 0xc5422f846301a6 0x1a14368868f025a 0x42426b87070e06) (w 0x1254249849109da 0xd1c43384850eaa 0x91443c804b1046 0xcbc3c3860d0f9a)))) (q (q (q (w 0x165427d866e8003 0x1a0c1ae8001111e 0x224c142800a8003 0x914000888d0c6e) (w 0x224a000c60d0b2a 0x1d342d6889703e2 0x18343e686b70016 0x19c446873d10f2)) (q (w 0xcbc3c3800110a6 0x1d3400540cf8b2a 0x223410fc5ad03e3 0x2ad4005424580ce) (w 0x172c23184ed111e 0x33c37b82451126 0xbb41bc84930922 0x21e4025889d0d06))) (q (q (w 0x214c033888d0e7a 0x18343e685950002 0x2262000c32f0f0e 0x129a067c0010c5e) (w 0x14d40054245889e 0xcbe285800a850b 0x2a0dac1b50015 0x1404005444f8a1a)) (q (w 0x118e29f800a88bf 0x2a248c50f0015 0x6bc00545018ab2 0x14262a0800a835f) (w 0x2a285c54f0015 0x1534005450d8a96 0x14d62a9800a8a1f 0x2a29fc5510015))))))) (q (q (q (q (q (q (w 0x128400545418ab6 0x146628c800a8943 0x2a281c5030015 0x157c00544f789ee) (w 0x6ee0dd800a8a97 0x2a2a6c5610015 0x14dc00545338a66 0x15262a4800a8a6f)) (q (w 0x2a0d5c1ab0015 0x6f400541a5834a 0x6e60dc800a837b 0x2a2a7c56d0015) (w 0x159c00545518ac6 0x15662b4800a8aa7 0x2a2adc5650015 0x192c1c9400b8ad6))) (q (q (w 0x157e2318d228727 0x141a001c3590005 0x48c03c435b86b6 0x141e1ae8aea80f3) (w 0x14ea024c5d10091 0x16ac147453b8b76 0x4ee1b8813a851f 0x25c21b8c33507e9)) (q (w 0xd2451543f5866a 0x158e2768c028ac3 0xc206fc24301bd 0xa144c040318676) (w 0x159e06788090acb 0x174a2b4c2850ca9 0x264432087870a22 0x2264000856f1012)))) (q (q (q (w 0x182000c56710a6 0x18ac3b1828f00d2 0x20c040807f08c6 0x41978487090a) (w 0x2030c32f0fae 0x186030888d0c5a 0x184295862b1125 0x33c40440018002)) (q (w 0xf9c2b040018002 0x17644ac88931046 0x226403c87cd089e 0x20ec1ea87eb113a) (w 0xf5c3d381990782 0x1fc0418081090a 0x214c033888d090e 0x33c4048569079a))) (q (q (w 0x2a32030c00110f2 0x18427a88970b9a 0xf543f583990332 0xf5c3d383cd10a6) (w 0x21e406788090ad2 0x20c04084850002 0x135a030c48700fe 0x294407f888f09d6)) (q (w 0x1254249823511ce 0x33c404835505b6 0x13ac537875a851f 0xd2c39d863f07ca) (w 0xb6c1aa828f0f9a 0x1b943938cdf1046 0x1c64390871b0436 0x1fc2e6866d0d8e))))) (q (q (q (q (w 0x121c24280830102 0x1fe15d80cf1012 0x2264040c51b12f5 0xf543f5839900fe) (w 0xf0441d83cd10a6 0x21e406788090ad2 0x225c03087870002 0x117c32240018b2a)) (q (w 0xaac21f406186d2 0x154c055855080ff 0x14ac1c0858c8107 0x84c0778c7a8157) (w 0x234c240847b0412 0xcbc034843b0bb6 0x1f343a5889880d3 0x1a443c85d10b9a))) (q (q (w 0xa3e2d780cf1012 0x22643e6844f12d5 0x202414785b70b76 0x1cf443c428f819e) (w 0x170c2e285b11132 0x226a147c28f1126 0x214a23dc0010c62 0x12163358481855e)) (q (w 0x226a23dc47b1125 0x1202242c001090a 0x1c6424286c7057e 0x1f34113859d1226) (w 0x25644b585d91046 0x202424b8493089e 0x1a2067c28f019e 0x18a444c40698a56)))) (q (q (q (w 0x226c44b847b019e 0x12a45cb40cf8002 0x23413a8c8a851f 0xbf40be815b037e) (w 0x3416f80ef01ea 0x24dc26380830a5e 0x5f625585330aa6 0x9d629185290989)) (q (w 0x2232009c34f0025 0x444d80cf0c66 0x33e28b86448003 0x23223dc2091b85) (w 0x19c3f344818356 0x18a43ca44858ef2 0x124e3198796890f 0xe223ec4a108f9))) (q (q (w 0xd1c15c81e90442 0x88611082ee8073 0x2cf224ac0911611 0x43c2324497879a) (w 0x131611a884a88cb 0x235411a8a7d08a1 0x159e0e7823e89af 0x19ea080c0010201)) (q (w 0x4348456b8002 0x163600086e68adb 0xb522cac0011295 0x401742d58002) (w 0x2160008084805f 0x2d520cfc001033d 0x447d45b18002 0x49e00081268b8b)))))) (q (q (q (q (q (w 0x2e4a000c0010061 0x145c5354031821e 0x174e31d88028b97 0x2154306c44f0a4d) (w 0x1dc3fe466f8ba6 0x7c233dc2bf0576 0x1dc45687df0bc6 0x882341c63d00ce)) (q (w 0x113c683888b0186 0x7a40f884e908c6 0x19c45687fd0756 0x886341863d0cf6) (w 0x1972345c5cb10f5 0x1a46304868f8a1a 0x88431e867b0c32 0x1ac3454619865a))) (q (q (w 0x19ec03387ed03d2 0x341c320468b8c7a 0xbbc231844f0186 0x1fba363c3ab03d2) (w 0x1fa4025852100ae 0x1a2c27481c30d8e 0x1c6c36286b70de2 0x1a0c11086190e42)) (q (w 0x1542110c32d0cde 0x9d2290c4630a1a 0x154432886410b0a 0x9d624c8463089e) (w 0x28643468bdf01f9 0x31c2af87ad00e6 0xa0417780150196 0x1abc35c86bf1962)))) (q (q (q (w 0x21ec24d849d00d6 0x1dc1d581e90b96 0x22b43ab88690fda 0x19ec033822104ea) (w 0x5631e832d0cde 0x5600a85ef1799 0x22a2039c0811151 0x19b420d42218bca)) (q (w 0x23d41534275857e 0x186607784b8854f 0x26c233dc3cd1561 0xb6c31346838876) (w 0xe606580388d17 0x1a36255853311d9 0x1b1607783670289 0x24e2363c62b11a1))) (q (q (w 0x157c32a46d583a2 0x145c22f84508dcf 0xeac1d68d208def 0x22aa1d6c8551a76) (w 0xa8c046471792fe 0xf761ee887a8e5f 0x1ce619482e5047d 0xf7628b845f07b9)) (q (w 0x2cb23a6c99b0321 0xd5c4ac85af09ca 0x2c142ec47559232 0x1d5441280371542) (w 0x22ac1d0841b0dbe 0x6743a683491336 0x1e43e782bd008a 0x28b201bc8ad1152))))) (q (q (q (q (w 0xdc41e81a91532 0x23201bc8ad012a 0x5b2022c1ab037a 0x1434456416d87e6) (w 0x17d42e38bac857b 0x17d633582bf1736 0x1b940aa8ca102d9 0x185c1da87210f5a)) (q (w 0xef401a866b0bea 0x228c45385c7057e 0x19541448446806b 0x1c7c01a88ab0e2e) (w 0x1824106820f03f6 0xcd40d483e50cba 0xaf43308403104a 0x1c442a8b010f9e))) (q (q (w 0x22aa01ac8a9077a 0x5b61de81558ad2 0x18240b683b50be9 0x209419a83e50cba) (w 0x1f3c15e86610806 0x1eb403888551602 0xb7401a83091c62 0x5b645388a9077a)) (q (w 0x4244918505113d 0x139421f8c770702 0x66406183350c82 0x1e241848e310f5a) (w 0xb741de830306de 0x2c043e788a7057e 0x7ec52585ac83f7 0xed420b86db121a)))) (q (q (q (w 0x228c4cd874d1156 0x38c43d6819902da 0xc24181836f0f12 0x100c4128335006a) (w 0x324330885507ca 0x2c0403887cf0cba 0xaf416e83bd1152 0x1c63148154806b)) (q (w 0xd645683bd006a 0x1972064c64b0c05 0x267438f4155887e 0x19120b6c3c9056e) (w 0x7ee1b481ad07ba 0x87444f82450e85 0x2a6c00883810b5a 0x243416a8a4b0622))) (q (q (w 0xdc1f38b9b0db6 0xcec0fd88550742 0x20f431e820f10d2 0xdbc1104037806a) (w 0xde31e80370f12 0x198432e8409087d 0x15ec57288ad03f7 0x91616d89190b5a)) (q (w 0x209401b8bd30f9d 0x32606488a7048a 0xb8416f80650e3d 0x18a445442458c46) (w 0xb8438f40c98192 0xf542b44289841a 0x32606488ab056f 0x32415ec3d50ca5)))))))) (q (q (q (q (q (q (q (w 0x2740c0872e877b 0x35a04ec297052a 0x12c7214295877a 0x21ec3c482530332) (w 0x32942f085ad0442 0x24643e782bf1156 0xe7c4ac84e506ae 0xa544548b870f5a)) (q (w 0x22ac0b18035107a 0x32414a88a9057a 0xdc6524035914e 0x58e14a88a9006f) (w 0xdb414bc2210f11 0x229c0b187cf0232 0xaf44558035104a 0xd606482951152))) (q (q (w 0x4661e48cb50279 0xff44e882c70841 0x4f401b8824827b 0x10c445381190f9e) (w 0xd442a83c906d2 0x22a406482bd1156 0xa241824035852a 0x22b201bc8950616)) (q (w 0x11fc3454035806a 0x252419383f90ace 0x83438f80b90166 0x209416d891917ba) (w 0x1e2401b82430676 0xcb41e4889502da 0x10a201bc2951152 0x80420c82cb013a)))) (q (q (q (w 0x3241e480370f9e 0x8840124037865a 0x96456832d1152 0x943e78349052d) (w 0xd4196803710aa 0xaf40c84025852a 0x1082012c0250192 0x6ac0de82c70316)) (q (w 0xda44568431006b 0x22a401288550792 0x24c45cd4025852a 0xde1d083e7066a) (w 0x242a04ec2710b29 0x6d40d58a6911e6 0xd4459e84210846 0x108c0d588f28193))) (q (q (w 0x171208cc3650842 0x6f4001413d82a2 0x6f4214415195b2 0x58e200818b11e6) (w 0x5b61e086311155 0x1e220c8c3c10ad1 0x22b4454807916e6 0x1ac401f82d48443)) (q (w 0x25436d86df121a 0x100c0d48413104a 0xec40cc81dd07ca 0x171c3f682bb10d2) (w 0x25c16a42718692 0x1ac4140803f049a 0x1b7436f890d0d72 0x171c0f685f70db6))))) (q (q (q (q (w 0xa2637388aa812f 0xaec4348097023a 0xf940ee40978692 0x20943f68097023b) (w 0x229c13887ad19aa 0xecc1444097804a 0x1cc3c48271012e 0x943f682210f9e)) (q (w 0x5b445688a9114e 0x1ce6408072812f 0x23ac41283e7171d 0x943f6851712b2) (w 0xd5c2ea843282db 0x197c41282db1232 0xd240b683e507ce 0x1cc3c480790f9e))) (q (q (w 0xaec04b883d115a 0x1fb44538c811152 0x2120eec8a3004a 0x15840ce8199032a) (w 0x15e4136843703ba 0x1c2c13f8281091e 0x21ec5dd86af0d72 0xaec2fb875702da)) (q (w 0x7b404b883d073a 0x229c2e380250fda 0x1e43e783491146 0x1e2464088ad1152) (w 0x94654407380e6 0x215465288ab079a 0x18444f407380e6 0x25e16d89da810b)))) (q (q (q (w 0x2e4c20489cd02a9 0x7fc5b881391292 0xb6c4af86950e3e 0x24642d6895917da) (w 0x8742cd413980e6 0x117c44f8b2b0896 0x2ce438a82db16e2 0xd5c3c483490096)) (q (w 0x55627287cf0572 0x1eb412981991a65 0x5b63e787890692 0x434021849b0139) (w 0x19ac04d827f16c2 0xe641eb88ab0bf2 0x5b466a8791107a 0x93438f86b50d46))) (q (q (w 0x5540f181ff0426 0x1d5436f871b0d76 0x4e43c483490096 0xd5c3ab8869115a) (w 0x256427285ad0b5e 0x229c5f687cf0572 0x178443d80250fda 0x27645480731232)) (q (w 0xf2c61f89ab07e5 0x141c2a58662821b 0x4e61fe829b0552 0x8fc0e686fb13fd) (w 0xff40ac81390ace 0x2fb42d68959115a 0x1cc1ab810d1232 0x256404e88550a36)))))) (q (q (q (q (q (w 0x146c454409d9152 0x1ca086c8a9055e 0x1ca09cc8a917a6 0x55645483690326) (w 0x55443d8c130109 0x1cc4548369035a 0x27441281390f9e 0x267c6e7871e810b)) (q (w 0x21408687888273 0x16c487873a810b 0x1e22086c33507ce 0x6b4322851b07ba) (w 0x1cc4548bd30f9e 0x32da0aac09d104a 0x1ab4285890d18de 0x70c5fc84bb113e))) (q (q (w 0x89c1ee8a6b10f6 0xcd445680250b82 0x20940398bd30f9e 0x1e240428855013a) (w 0x216454815506de 0x176437b85171165 0x2745e9808502ab 0x4e2042c0731152)) (q (w 0x4e61e6809d9356 0x1e220b6c6290109 0xd2c1a788550272 0xa142a74139865a) (w 0xd5443784a10372 0x2d7444f84ef0f12 0x1cc1c0808505b6 0x60c2a1419389ca)))) (q (q (q (w 0x154c330865d0782 0xa1428685691302 0x20c0c081be839b 0x14340e6801d0cc2) (w 0x15a41e683c1050a 0x22b427288ab0326 0x229c2e782430c7e 0x2140b688ab0272)) (q (w 0x1a3c456401d80e6 0x1cac34c86170c12 0x943f682b9003a 0x7604288a70b9e) (w 0x22ac0c9c2850ca1 0x742f781bf8bf2 0x7645380250fda 0x22ac0eec56510a9))) (q (q (w 0x21445386670cda 0x241178ae68443 0x15a41e084b304f2 0x181c10483810c4e) (w 0x19412280250bbe 0x8242cb83810a56 0x1cc110801d0f9e 0x8e46b2401d915a)) (q (w 0xb6c4af8a511b22 0x5b40e688aa8443 0x8820e6c503115a 0x1cc28181cd06aa) (w 0x4e446a87ce839b 0x1b9417a8415104a 0x18241f286170e42 0x17bc286865d0cc2))))) (q (q (q (q (w 0x170433682850ca2 0x15a41d383cd10aa 0x943f68191107a 0x21ec2e687ad00e6) (w 0x22b404288a7003a 0x740e6845101ae 0x19d40ee4139810a 0x13d40b688ab0322)) (q (w 0x21ec2e681390f12 0x943f687ad003a 0x283200ec085114e 0x35c09cc15d0abe) (w 0x22aa00ec085003a 0x2120b6c16d0aca 0x113432e407180e2 0x227c370850b0d32))) (q (q (w 0x19d40cc84ef0836 0x21433685b70fda 0x2154453801d115a 0x736012816d0b82) (w 0xd543e7810d1049 0x20f40e6878906d6 0x1fb41eb83c10f5a 0x2154336801d004a)) (q (w 0xcb404288a702da 0x21406b80710732 0x229c0df87ec80e3 0x1c601280710bde) (w 0x1c7c2b88ae503f5 0x22b416d869512be 0x1fb43e7810d104a 0x2154336801d004a)))) (q (q (q (w 0x20f404288a702da 0x1cc038809d0782 0xa8c09a89fa837f 0x9e4131808b0122) (w 0x1c7c1168ae70532 0xf0416d828712be 0x7761048dc3013a 0x13ac44f850b09c1)) (q (w 0x139421c887b0386 0xc4c31f821d01fe 0x22b448687270622 0xbd41f386db0dbe) (w 0x6fc0ee88250672 0xf5c1e087ad107a 0x742db8073013a 0x215433680250b82))) (q (q (w 0x1c404288a702da 0x7342f78192837f 0x20f41ce81390f5a 0x943f682091b26) (w 0x1e241a6807300e2 0x2140b68855037e 0xe1c137813c80e3 0x33fc01f83e5070a)) (q (w 0x1b7c44f86d30d62 0x17cc2fd84ef0db6 0x1eb40e6867516de 0x20f41ce88ad0272) (w 0x16dc3f6875710d2 0x19b401285c1003a 0x6fc3c4834d114e 0x1f3c042816d10aa))))))) (q (q (q (q (q (q (w 0x21406b819100e2 0xa7408788c8803b 0xfe00e8b4c804b 0x142c038c45f09b5) (w 0x35e566822280e7 0x4e617282e70e09 0x11ea09ec463051d 0x6417741bf86d6)) (q (w 0x146c38740198036 0x4e609c86bc8037 0x6ce06d810f0365 0x7361b5801b1d15) (w 0x22b407784910d65 0x7361b58209039a 0x102c0a585411865 0x7760e18491098e))) (q (q (w 0x1d9c0fdc62b11c5 0x8dc0e688d103ba 0xb7c3828b8d00a6 0xdac48a8dc3060e) (w 0x12446d241dd81de 0x144c29989268443 0x245411081dd1892 0x7340ee80ef06d6)) (q (w 0x7761b585e4839b 0x238c0e6862d1159 0x2b7c47241cd83ba 0x218c30d8e8a83bb) (w 0x23440e6879900ce 0xdb434042218c6e 0x2392111c221115a 0x29e453d423f9cba)))) (q (q (q (w 0x18a4472838d0f7a 0xf9c0a9890d0db6 0x22ec11188e3067e 0x20cc11088ad09ee) (w 0x8fa122c1cd0f32 0x22b4122884d0c52 0x8fe11188e30442 0x364a122c62911c5)) (q (w 0x2392129c3c11896 0x8844568253048a 0x2bd467886c684a7 0xf42d7826684db) (w 0x87413681310c7e 0x1c9c0a983111176 0x1b6c36f890d0d3e 0x6641f3833f14f6))) (q (q (w 0x30c1808a790f32 0x238c41981cd098e 0x389c3de8253109a 0x239411088ad0caa) (w 0x218c11f8223048a 0x30c277800e84db 0x22b425489151176 0x7343cc833f0442)) (q (w 0x14e4136400f9066 0x389c3de8199001e 0x94c426824511ca 0x22b40e68799047e) (w 0x218c11188e30442 0x88429988ac801f 0x22ec27b8bc4847f 0x29ec36d890d02a6))))) (q (q (q (q (w 0xbf453c83e7067e 0x23941c686550f7a 0x1e6447188ad0c52 0x9b631488e484a7) (w 0x8fc129884d0286 0x20cc0e68863001e 0x3e11188e30442 0x26b4624876b0e09)) (q (w 0x88c1224143929e 0x88c1e688e48447 0x22b400783650286 0xf340a1400f8442) (w 0xf9c557422186ca 0x275c0a880c8847f 0x73411083cd19ca 0x2392064c863001e))) (q (q (w 0x1eaa064c0c90446 0x113c2c1415192de 0x5440fd422197ce 0x22b407b80e30012) (w 0x7343cc80c900ce 0x8820a8c00f06a6 0x8dc6248353122a 0x19c456800f02a2)) (q (w 0x7ec0e687990192 0x132c197844482a3 0x1400680e3126e 0x886227895883f7) (w 0x3dc071838b0011 0x50c0a888d1050e 0x3242088067115a 0x7343cc800f06a6)))) (q (q (q (w 0x13f43a282d6801f 0x212461784ad053e 0x1dcc26285ab0d82 0x113c68640c9846a) (w 0x239422b85770287 0x1c44106876a82a3 0x25020e6c895129e 0xf5c40a4223938a)) (q (w 0xe042c7424591ba 0x196105806484a7 0x2422105c51311d9 0x118c493426f8592) (w 0xfc404642718922 0x14342a980830306 0xa060c0808c84ff 0xa26256843d0011))) (q (q (w 0x185414ac66111bd 0x154a14bc8df0822 0x12942a8429b8a1a 0x153a105c4910416) (w 0x1284005429d8942 0x1434041429f8372 0x6a415588e88547 0xaa632e8661076e)) (q (w 0x2215ec1b90119 0x60c04642c7895a 0xcbc34642d58372 0xc4627b8d1285df) (w 0x13721a7c27d0c09 0x4ec23843518a92 0x109a1c2c35f04c6 0xe2e438835f0376)))))) (q (q (q (q (q (w 0xff4309439f95b2 0x22c11a85a90716 0x221c5c623073e 0xe2c0898141004e) (w 0x6dc1af82e705ca 0x18a4467438b873e 0x27ba1dec8cd074f 0x52c24887690b42)) (q (w 0x2401381b706be 0xe2c193810f073e 0x8520dbc23506be 0x6dc0fa85730c26) (w 0xe2c2cf8a5107fa 0x22c012823506be 0x6cc3b24025873e 0x20dc3074025804a))) (q (q (w 0xd7c012805904be 0x8d4438838510e2 0xd7c09d8426804b 0x1db2045c05915b2) (w 0x4e2045c08b04aa 0x16444f6413985a2 0x188c09c80ed0052 0x5043b6825705b6)) (q (w 0x69c045835f0222 0x155c479413991e6 0x4e647983fb0272 0x109a0d3cd971151) (w 0x4e4131813b063a 0x23ca09cc35f0116 0xff436b41b79816 0x109a09cc1391a8e)))) (q (q (q (w 0x4ea0dbc35f036e 0x1b5c046413b84de 0x30320fac1110642 0xd7c1c288f3083e) (w 0x7d2001c13b0006 0x522001c0030462 0x3a2a0fac05f0a32 0x4e400181490a36)) (q (w 0x22b4045835f0276 0x4e400181490922 0xe045835f0276 0x94402c8ad90651) (w 0x238a045c00306be 0x9c28d8c691696 0x24241af808b0282 0x22c0a480031372))) (q (q (w 0x22e1af89b91212 0x4e639881f90389 0x4e4549870f1a51 0x43c22b802506be) (w 0x9a400180270116 0x23cc0db83fd0642 0xd7c0a5808b0222 0x338c63481688273)) (q (w 0x8402c825f15b2 0x6ec09c40218006 0x4e628d80218042 0x353446686371aa9) (w 0x22c08780210272 0x14640db40218006 0x17c47183fd0376 0x238a045c021110e))))) (q (q (q (q (w 0xa946db413987fa 0x179c5f389830a3a 0x941af805f06b6 0x6cc4c340258006) (w 0x22c01280210006 0xc31c88068007 0xe04580250042 0x840018bed1101)) (q (w 0x52a001c08b004a 0x502010c1bb0922 0x7dc13340258372 0xaf40a5405f845a) (w 0xb946a3408b8362 0x5a61628d888277 0x2b9a0d8c0eb038d 0x6de0e281b38532))) (q (q (w 0x1c7210ac491028d 0x4ee02980590276 0x20343178bf1116d 0x1c7412ac1b104a3) (w 0xd7c201840d14c2 0x124451c42579176 0x1c740df825084bf 0x363413c41bf84aa)) (q (w 0x4ec62a8c2f15ce 0x34172822d03f2 0x95c45d835f037e 0x6fe0dc81488277) (w 0x22c43158363116d 0x8c415e413b8276 0x27ea128cd3f0302 0x137460f853f0372)))) (q (q (q (w 0x29bc312850314e2 0x95609d811306be 0x44c1af8251183d 0x94609d850304aa) (w 0x2b6a0dfc059037d 0x2340fa818d0386 0x8c411a81bf136e 0x140c1288a7114a2)) (q (w 0x95409d811306be 0x63616d88e68277 0x16439b83af0e45 0x9e4088810f06be) (w 0x31546a38e8d15ce 0x1c8c17289b503f2 0x7d61af881b0506 0x6fc0fcc49113dd))) (q (q (w 0x1c8c173810f1a8e 0x206c00d81f5045a 0x146c0fc41f586be 0x1244076814683f3) (w 0xd7c00d8de2828f 0x12442558a388037 0x6e0fa801b1016 0x247c40b41f5878a)) (q (w 0x95625081c484a3 0x6c4f681f504a1 0x1d412a80ae8037 0xd7c322405180a2) (w 0x24166805080eb 0x43c04483af00ea 0x22028c35f037e 0xebc02882350e6e))))))))) (q (q (q (q (q (q (q (q (w 0xd7c0df810f0112 0x18bc6cb89ee80a3 0x144102826b0bc6 0xebc166801b0296) (w 0x1460fc835f0112 0x188c194809f0745 0x133c1af8d47076e 0x6a03ac2350276)) (q (w 0xd8c39840898c5e 0x2341d781690406 0x27e1af810f0222 0x238c1db855713f5) (w 0x22404f81490a36 0x1c12028c35f00a2 0x27c4fd83b70506 0x5a41018231075e))) (q (q (w 0x60c317835f011a 0x14600d80510372 0x6046b685190289 0x18b445680ef064a) (w 0xd5404b811105b6 0x22404088e28113 0x363a044c355012e 0x256204bc35505b6)) (q (w 0x19b46b4409f8a36 0x27c74541118696 0xc1c0ff86c6828b 0x6061aa82db01de) (w 0x9c423189390999 0x18a447281f58922 0x22b407783070302 0xb6c04f88e3028a)))) (q (q (q (w 0xb646b5414586aa 0x2a44015841107be 0x9f416d835501de 0xd54077830703ea) (w 0x114427f418185b6 0x52c053854e83f3 0xf7c0dc849108c6 0x73c0bd8e8d076e)) (q (w 0xac208827d0302 0xd5407783071522 0xf543f940a785b6 0x1eea0c0c62b1b06) (w 0x7fc37a420587d6 0x2a42128c95f041e 0x29c1aa82db0302 0x1a5425680b084ab))) (q (q (w 0xc1c053825504a2 0x29e1aa82db01de 0x1562128c62d0fd9 0x1a2a12ac50d050a) (w 0x2434a83810966 0xc1c104895f03fe 0x351a12bc2db06aa 0x34172822d1442)) (q (w 0x9ae029805084d3 0x1cc41358d67038d 0xb94171826884d7 0x142134c8e306be) (w 0x351c02c814101b6 0xd7c13582e7021e 0x351a028c26911c6 0x14447182e70372))))) (q (q (q (q (w 0x5a416a41418fb6 0x50439880530406 0x1f6c1af826900a2 0xb6c5c689ee80a3) (w 0xa40a541418c4a 0x5046a381b908fa 0xd7c1dd82a50a32 0x14c471813b099e)) (q (w 0x3ac07689ee8053 0x12440d889ee81db 0x14c1af80ed0296 0x35fa076c1b90fb6) (w 0x5064718d4705b6 0x7120b4c50d0cc9 0x14c1af826704be 0x6c418f81468363))) (q (q (w 0x1d431281411152 0x14c01480ed1a8e 0xa63ed88e306be 0x1cc40d3810f0429) (w 0x351c02c835f045a 0x1d645488e318d2 0x98a076c57303bd 0x16413380ed036e)) (q (w 0xd7c62a819b1a8e 0x18e400d414191c6 0x5044c789e71b46 0x99c1418a330e62) (w 0x4ec26788a900ea 0x31a46a3805906be 0x39c4746407591c6 0x31a4471835f05b2)))) (q (q (q (w 0xd7c6e187308283 0x1d42bb80d4828f 0x8b40d9867081ab 0x23340a08c6911c6) (w 0x15a447040d581aa 0x3641ed81b18c66 0x3543988147021e 0x31a46a3805906be)) (q (w 0xc0a0807511c6 0xa602887db0052 0x1d66a6855d0035 0x1f6c01480d59be6) (w 0x8646b380248283 0x3408780050aee 0x12440d888a8800b 0x233410483db037e))) (q (q (w 0x3408780d9000a 0xd7c6a380590282 0x1f6c001802911c6 0xb9c03a400380a2) (w 0xa43ed800305b6 0xc16c80d48007 0x1f6c471835f0052 0xd0c03b88e28007)) (q (w 0x31a409c8322800b 0x961ac82350e6e 0xb9c2138d5d0341 0x9456c88d70652) (w 0x961ac82350596 0x3062014c6371151 0x16ac26b8ad91a9a 0x1461ac82351072)))))) (q (q (q (q (q (w 0x132c31a853911c1 0xb9c6348939004e 0x235c53088170c4a 0xd6411a813902b2) (w 0x115c02888cd0052 0x3c202cc7db0006 0x109203ac817179a 0x2cac00480d58952)) (q (w 0xb6c11b80f701c6 0x2334014805900ea 0xd6411a845700a2 0x2aea014c7db0006) (w 0xd641fd8ad911e6 0x18e441c88cc80b3 0x15d402c8159102e 0x45202cc359046a))) (q (q (w 0x9e6348aef004e 0x221c02886050051 0x1f6c001802500b2 0xa627b82a6804b) (w 0x275c06486051799 0x217c03388a906a6 0x35439840518f2a 0x1cdc11b80e31656)) (q (w 0xac02883df0402 0xedc11a83531d1a 0x352447182db11b2 0x1e5442f80671152) (w 0x9442f8005102e 0x9600187950fb6 0x37cc23180bd03f5 0x315422b81c505ae)))) (q (q (q (w 0x35241ef8327004a 0x3a3403388a90056 0x205c16d87db06a6 0x238c0018795000a) (w 0x12a44b9405190be 0x1441438b2b1206 0xd4c16d8c2f09fa 0x22a400288170fb6)) (q (w 0xc3ca885f00ce 0x93c67c823680a3 0x205c0288059845a 0x217c03380051152) (w 0x14600187950fb6 0x1d6164867911c5 0x14206ac66111c5 0x14601287db00ea))) (q (q (w 0x23cc1fd853501a9 0x33203ac7db11c6 0xac0718b2b02b6 0x33616d8e8d185e) (w 0x29f4152832f0905 0x334183825b1be6 0x2341ef80a5015a 0x31546178e8d09fa)) (q (w 0xd4c02c802b1a92 0x238c454881705b6 0x1d442f8067000a 0x1e543ed8051110e) (w 0x189a028c0250006 0x37cc256805988aa 0x23402e82630412 0x22a40288025185e))))) (q (q (q (q (w 0x238c16d8c5500ce 0x217c002881706a6 0x1763ed80030f2a 0x16625682db00b1) (w 0x205c01282091be6 0x217c03388a9000a 0x1d63ed80030f2a 0x22a41168cf9060e)) (q (w 0x205c1a982db00ce 0xc3ca885f000a 0x71413240a58fb6 0x8dc5958cf904f6) (w 0xd4c052805d00ea 0x14454881705b6 0x1e543ed885f00ce 0xe02880250006))) (q (q (w 0x160018b4f11c5 0x109c21081b507c1 0xd6447183fd0336 0x109a012c27d0c96) (w 0x8c01384c90a9a 0x31a41018263003e 0x1fe41ac83230c4a 0xc0288139004a)) (q (w 0x109a00fc0050fb6 0xd641914023837a 0x9642318026804b 0x9417382e518d2) (w 0x14400f88e10272 0x27bc3ed800306b2 0x12042134005800a 0x238c1fe801f8046)))) (q (q (q (w 0xc002823106b2 0x23aa001c7db00a2 0x1e43fe40058a2e 0xddc3f387790047) (w 0x963fc86eb00da 0x1792011c0230ff1 0x118c5cc402786ee 0x17659887f880a3)) (q (w 0x1fe428a897b0d41 0x249422e40758ef2 0x1fe428a8463179a 0x1fec4bd87e100ba) (w 0x1de43fc851500ea 0x1d631987ec80bb 0x1fea052c6390fc1 0x18ec3f040cd8c62))) (q (q (w 0x1743f6897b01ab 0x1763bc87f90a36 0x304c3f183570d41 0x17640e180570fde) (w 0x1efc3f984e90fd2 0x1ff422786450046 0x17409184850fda 0x1fea06cc7f90fce)) (q (w 0xd5c3f080d9002a 0x15c3f78c130fc6 0x13a42ec87e90386 0x8c3df87f30fee) (w 0x113c32085af0c8a 0x17409184850fda 0x563fc87e70ffa 0x11743f082fd1351))))))) (q (q (q (q (q (q (w 0x113c322846312d2 0x17409184850fda 0x33400a85770ff2 0x113c45f4015802a) (w 0x133c22b8c130bb2 0x2943f940238486 0x138428587fc80af 0x34c278874f01fe)) (q (w 0xda435040cd8fda 0x1d206cc7f9002a 0x1fe432287f9089e 0xda4052407581b2) (w 0x2f32052c7f9002a 0x1fbc06680d989b2 0x1fa40e18bf90096 0x89c05287f30bc2))) (q (q (w 0xdcc1b487bf0fc2 0x1743208645065a 0x1d43fd8ba50fc6 0x352052c0150ff2) (w 0x18dc3df87f317a6 0x117c3f7805d1826 0x113c3f685170fd2 0x35202ec7f9014a)) (q (w 0x113c3f68587092e 0x1d43fd8411148e 0x29402e87e3002a 0x113c3f68d2d0ff2) (w 0x35202ec7f9014a 0x1fb402e8653079a 0x1fec00a80a5089e 0x15a02ec7f900ea)))) (q (q (q (w 0x5402e85d9055e 0x34b43f640578ff2 0x1d63fc8057089e 0x1d40d6835d1165) (w 0x1402b86f7089e 0x1fe400a805d004a 0xf346d98496802b 0x253c07b86f4804b)) (q (w 0x248417d89be80af 0x1762f085110bfe 0x133425686d5071d 0x18bc3f04075898e) (w 0x109449b8015014b 0x18b400a40cd88c6 0x3c633687f681ab 0x29e00a80a70ff9))) (q (q (w 0x4563fd86290029 0x1f842898da3014d 0x50669787f68273 0xd4c4d680571ba9) (w 0x51e29984c680af 0x182c0c04159922a 0x15e02b8015065e 0x38c18386831215)) (q (w 0x66e0ff8b7a8303 0x66400a83990281 0x6c631587f28343 0x15c16d81810336) (w 0x278a0d9c0150fda 0x189c36181c90a92 0x5427787ef0952 0xe6407b80090282))))) (q (q (q (q (w 0x6cc18183071b26 0x2e443ce81990302 0x1efc00a877905b6 0x1bb20a0c7ed00ae) (w 0x25a20c0c79d07d6 0x6043df87790342 0x1f9c09c805705b6 0x4543f080d50fda)) (q (w 0x68617e86548303 0x118c3f784a9098e 0x540c084e509de 0x4e408a81410ef2) (w 0x1f9c3f080d50fda 0x1fbc25489368303 0x5427284ef08c6 0xfa408e8b188367))) (q (q (w 0x1e740cc87f71a5e 0x6cc3df80150056 0x24dc14484cc8057 0x1ff208ec463065e) (w 0xbec02b87790056 0x4e408a81410302 0x1f843f380d50fda 0x15e16d892e8057)) (q (w 0x1fb40c0802b03aa 0x332015c7e101aa 0x13dc68840cd89ee 0x1a9a066c0cd0386) (w 0x15c40ed86cb05fa 0x4e616d800d000e 0x240c229857f0995 0x118c4b48bcd0272)))) (q (q (q (w 0x48c09cc2db0c4e 0x1646f640cd819a 0x29c12b83070486 0x3343bc835501de) (w 0x2c40d8405985b6 0x1ff416d801500b2 0x1f8406a87ed0056 0x2a74481402b8fce)) (q (w 0xd4c3b2830701de 0x16625484ad05b6 0x3543f684ab0055 0x29e31487fa8057) (w 0x1982015c0150056 0x13dc5e140cd8a1a 0x54317802a81ab 0x5062868a368057))) (q (q (w 0xb944b9402b8056 0xae01587fc8303 0x154a0d9c5bf1259 0x3bc05241b78a66) (w 0x17343fb41bf802a 0x1524041820a838b 0x1de4299828f0952 0x139427584f50fde)) (q (w 0x131a0e4c457002a 0x6fe0df84ab0922 0x336a0eac93b0611 0xac3f1801518de) (w 0x77e16f80a483b7 0x80600a85710c4e 0x189c0ed814f0701 0x72410086f5017e)))))) (q (q (q (q (q (w 0x424255850d0a5e 0x1de44d484f70fde 0x76e01587e3037e 0x65c3fb866d0fcd) (w 0x18a431787fb0fc2 0xac3f1833f149e 0x76a0cbc0150b7a 0x24dc05241db8882)) (q (w 0x80625580150ae2 0x189c05b81df0de9 0x540ed84c10402 0x293a0edc4ab0882) (w 0x1f8c00a833f038a 0x76c3fe41c58056 0x77e1c0867e83b7 0xba2100c5630e49))) (q (q (w 0x8040cb42038ae2 0x1bd43b08c130f7e 0x1de416e80e301ee 0x65e01587e3037e) (w 0x292100c62f0029 0x132c06a87ef032e 0x65e0ed84ab002a 0xb7c5fc82791025)) (q (w 0x56c37a81df0122 0x305429780f70336 0x1fbc255850d0996 0x1de419f819701aa) (w 0x5401587e3037e 0x3d44b641df83b6 0x1aa20efc1db03be 0x29ec3f7879d0952)))) (q (q (q (w 0x1cb448686e51536 0x19b41f381c50e4a 0x77c4c087f70fce 0x540df8779067e) (w 0x1f8c0cb87e503b6 0x1ff400a80a50056 0x6fe27b828e832f 0x65e00a81970361)) (q (w 0x10602080470201 0x2442023c6690a3d 0x337c080c399103a 0x1f8c02387fb0706) (w 0x5407880150056 0x12445e4840e808f 0x29ec3bc80ef04e2 0x1f8c1f3833907d6))) (q (q (w 0x1efc00a866d0056 0x25a40528047057e 0x5412887f7002a 0x11e00a80a7050a) (w 0x13940e4860b0fd1 0x1fb43fb85b70c7e 0x18bc31687f30fc2 0x1efc36f87270c56)) (q (w 0x11c36d890d1496 0x1f8c1f380150672 0x29600a80f10056 0x65c0cd85db0fd1) (w 0x1fb40a687b50a72 0x18bc31683870fc2 0xc4c07f86d3002a 0xf9c19c86db121a))))) (q (q (q (q (w 0x18ac3f986290ff6 0xac3f18015008e 0x1fec1c18101014a 0x25a2015c0150c52) (w 0x18bc01587e51aea 0x3852015c7ed002a 0x244c114402d805a 0x54316802a808f)) (q (w 0x6a2015c015014e 0x13dc26340a5853e 0x21143f340a78952 0x8043f081150056) (w 0xd4200ac01504a2 0x22015c4a909ee 0x162c0ab86ed05be 0x3d452689b100f6))) (q (q (w 0x27ba03dc9330a8a 0x744f640f1803a 0xbb433784748203 0x2d42c584ca822b) (w 0xdf41788626816b 0x2fe43e3821d00c6 0x215c3c0833f1826 0xc3431e84f70922)) (q (w 0x55e4d484ab10a2 0x14943138c2b094d 0x15fc0ab84f708a2 0x132c4d484410b0a) (w 0x25cc39441578956 0x55c07180f705ee 0x149432784ab016a 0x64a05acbcd05de)))) (q (q (q (w 0x1dac38841578c02 0x1eca0cbc94f1bde 0x18a43dd419b8c56 0x1a0431b87ac8353) (w 0x7161e780148363 0x65a0e4c1b10f65 0x1eea0cbc243135a 0x6ec21141db8c62)) (q (w 0x19020efc3cd06ce 0xf3c0f5420196d2 0x101c21a86ac8417 0x206c1058015042b) (w 0x1dec19686311032 0x2e943ff822706ea 0x1f0440a82010b76 0x2042100c64506e6))) (q (q (w 0x806403820114d6 0x29628680a50cc1 0x179c03c8e0b0c8d 0x11c36d420b8c7a) (w 0x2941bc4047977a 0x200c40d820b0c8a 0x16d2052c8070402 0x16c36686930d22)) (q (w 0x29ac40880a51002 0x82c3e087ff0662 0x201c10088031036 0x82e347881a814b) (w 0x33dc39a8b250655 0x14a42918555178a 0x24415082ab0cc2 0x202c40d820b087e)))))))) (q (q (q (q (q (q (w 0x294701877b00ce 0x29ac14682011006 0x29640388eb100e 0x1542100cd750ad1) (w 0x23f4252850d050a 0x80605284570402 0x82e142834f0ca1 0x206c32283750402)) (q (w 0x380c56e8c3b1032 0x20c1db86608403 0x46a10cc50d0a66 0x12c433084e1083a) (w 0x304c40680730a16 0x29422b877b0386 0x49a08dc35d0ffe 0x19cc083856b0562))) (q (q (w 0x86440541278206 0x19c091864506f2 0x8a631e880300f2 0x2f8400b849d024d) (w 0x1ac4378813116a2 0x2a1c20d86df0d3e 0x13b402585d1128a 0x113c11440178896)) (q (w 0x49e40180671016 0x2d2a114c3e50625 0x8c3e0422d8e72 0x49c4f6830d0c36) (w 0x203428b8807089e 0x5043ff423188be 0x49a118c1270462 0x27b211bc231174a)))) (q (q (q (w 0x49c60987c10c36 0x1ffc25a8231014a 0x17644f64237846e 0x8de11884b5046e) (w 0x1a7448682290199 0x38a4364424f8212 0xf941fb82291002 0x4bc0af8161019a)) (q (w 0x13b43cf824f025a 0xa6a097c04b0212 0x1f040978509036a 0x19143ff832d06e6) (w 0x49c11b880b174a 0x35a097c231014a 0xdcc3e0811b0b46 0x197409186410c8a))) (q (q (w 0x6f400580ad07fa 0x142c330818b0462 0x2b6093812f101a 0x2b43bd83750bc9) (w 0x201c28e80a48237 0x2b428d877a814b 0x148415184a4824f 0x18242ce412f88c6)) (q (w 0xf94381865f0d26 0x2034225895709a2 0x202c26185470a16 0x2942dc8457025e) (w 0x89c08d8803102a 0x380c3ff8bf10f82 0x49c056877b0402 0x187452e871882bf))))) (q (q (q (q (w 0x182416a800b0932 0x198432e8c6f0556 0x126c2f8858c8017 0x15b4304861d0c2e) (w 0xf941f783ed0cbe 0x12433585b912ae 0x112c44186ad0e32 0x19ac005850b101a)) (q (w 0xcc4113815f1032 0x380c3e08c990ffe 0x16e4093820117e2 0x200c40a88050e8e) (w 0x2b43bd80a50236 0x146c2ec82008017 0x2e056877b0016 0x8d43ae40499036))) (q (q (w 0x1241c840a589ae 0x24a42338550815b 0x46e2318bc30a16 0x202c40380ad1036) (w 0x13bc27984f5101a 0x49e024881709ca 0x1dda0afc3e30f01 0x15cc004416180ee)) (q (w 0x806033878e8317 0x31e2114c6f70bb1 0x174443d42318956 0x84c5b54235914e) (w 0x93e31688a6846f 0x1ffa128c27d0c0d 0x205c19c8baf0036 0x205c1a6877b0092)))) (q (q (q (w 0x272431f401b8092 0x1c8c05b80b084b3 0x176c4d88cab0956 0x201c03280ab0876) (w 0xe042e785cd0f82 0x12440b83c5102a 0x205c314881913de 0x12440b89930092)) (q (w 0x6c024881704b2 0x2a6c084814e80cb 0x84c2958a588157 0x83e1078014829f) (w 0x1ab448980e10f31 0x96611385bb097a 0x9642ec86390f1d 0xcb420e83730eee))) (q (q (w 0x1dec5d2877d0f26 0x19141e78015079a 0x113c4e342598ad2 0x15a41e6877b04b2) (w 0x96e31b878e84b3 0x97e0d6835702a9 0xc1c48b89ff04b9 0xb6c1ab85870af6)) (q (w 0x24644ac845f0326 0x98e12f856907ae 0x1cc2708189198d 0x1e2c22f850b19fe) (w 0x98c3be83e712ae 0x1ddc3bf825f0386 0x96c2b48bd30782 0x1e6422b863b0ef6)))))) (q (q (q (q (w 0x1ce25a82590f02 0x1e1428b8a6b04b5 0xd3c5e6407380e6 0x1364039878904b3) (w 0x1e242278bcd0c82 0x55c00a407380e6 0x1e3a039c07304b7 0x52039c07318d6)) (q (w 0xaac1404263856e 0x198432e85530106 0x1e6403982850a1a 0x154c04182a880e7) (w 0x1cc317879484cf 0x9ae15b82698ef6 0x1e5208cc1630231 0x14ba0b1c0730c5a))) (q (q (w 0xe1c0a6850d0956 0x1b4c0b1878908c6 0xe643cc84150db6 0x1e5433683c10efe) (w 0xf343c082bb00e6 0x9ac00a82690ad2 0x604712414d8f26 0x1e243c78059050e)) (q (w 0xce43be862d0c56 0xf940a6816b0f02 0x15a41e680730f2a 0x1ce3cc80cd04d2) (w 0x32120a6c3d50029 0x1cc1b0416385be 0x9ae039879684d3 0x6ce39289130365)))) (w 0x1c5436881090629 0x4df 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51508923621792879963710693824400588804),(1,136351723749416),(2,16711753830),(4,10872832132),(5,140204444123188),(7,17047134377),(9,13872528070707239002137),(10,1409068),(11,95791294308038511267816342616939539270181085925023750),(12,11363505130768479723525),(13,98960409042996),(14,14228562004),(15,869299194036617390),(16,7859182271293690118280),(17,616563357282299010553739550745),(18,9335101965917245333685),(19,16711491737),(20,990910129817165926),(21,14430150806),(22,3300869647668866342010059746729085360536748048),(23,215421515808933400127878594564),(24,824258248752439443),(25,1144051206966386752),(26,9408708775686396289185),(27,37783101291024319775170601),(28,34154847867463557793947673),(29,1121522214451314790),(31,14228070484),(32,180759195041038193900940091401),(33,792320313167218022068265541673),(34,12953436321),(35,2596428235152163942233882963140655),(36,16711581748),(38,11953940565911115702276),(40,9335079440773625299144),(43,124259109626037),(44,959382731389051049),(45,93695551342179360338010153),(46,9187509990133503271060),(47,70124486763725866201800840),(48,136903627645109),(49,574464631308560197744541761668),(50,1693452421843918900),(51,5704785945),(52,1031441426146566246),(53,732894658104826098746225098777),(54,136902151053414),(55,9408708773487171707040),(56,1121518367436062918),(57,16979787800),(58,4462664967282649281553711116886164),(59,9408379945285042110489),(60,9408960966815872720921),(61,76473007658781141145845917),(63,16040583271),(64,16711590041),(65,122060556402833),(66,116560380231764),(67,140200282816576),(68,824258248886706329),(69,7969822197841742954632),(70,11678236816),(71,8449631219985866236036),(73,131403519107230),(75,7969817698090406297748),(76,911162558709727164254541455369),(77,911162559152462532824600518697),(78,69218825439202670265180244),(79,136901480063129),(81,614087176596095800318042095718),(82,69218382699329952165331046),(83,120960709206164),(84,1139536614101786797),(85,255042247670882124157942161433),(86,16912908340),(88,125908175700070),(90,626466878740753127059902431287),(93,117658147291287),(96,8412580083309285474341),(100,69218862350705216328114278),(102,2089150),(103,16711753912),(104,38552257109176286388648254750001004646),(106,120960709206212),(107,9408812373322172383384),(108,1139538814199070933),(111,42373462967076055521866870158120124441),(112,108208269550728013725229097),(114,136354743689336),(118,460567498233375961318052618342),(120,16644735060),(124,6641571046246063448210),(126,1523770),(128,15302557780),(130,9187509990133234810982),(133,9297974263098257735804),(134,38689426549713732821688361),(136,36574175403855696391274537),(138,1139547607807819829),(139,279807698139019522913857773604),(140,9408708775686396354729),(141,9408979007059282010313),(142,9335011878530729656468),(143,963870386419859607),(144,963870386419851410),(147,98962019614745),(151,1148557007697649864),(153,100066363891861),(155,7010586996361904955494),(156,5131979532443735187826815901302887),(157,100616656592982),(158,9335079440773759541448),(160,17114341559),(161,1139547610224959688),(162,139650259132569),(163,118761551708308),(166,139100905971756),(167,8449626709787826757734),(168,9372067502857978159177),(169,93696215524048504420229145),(170,9187509989582472282214),(171,16980418733),(172,7969952807730374058132),(175,1121501872478748696),(176,77075219791054494717378600),(177,1031427680908894356),(180,17114710206),(181,864783497633407033),(182,116561186037844),(183,99139628415845147576139784),(184,1121513417821560985),(185,140202229817494),(186,68311061118291729234288742),(189,855785096552423587),(190,9408839395470699077813),(192,125908175741091),(193,10805829785),(197,124804368728166),(198,824258248953741414),(200,16980074677),(201,2072812),(203,64382236699012566925672476),(205,125354795540508),(207,13903864545800483934175238),(208,1139531664420413589),(209,125358553669732),(210,10805829789),(211,9150314727822211350612),(212,138548935073820),(213,12953329823),(214,136904567095398),(215,10805813401),(216,1121497472754819100),(217,13909390027611965939753),(218,12953329821),(219,122060287942816),(220,10805780625),(221,12953329817),(222,12953329809),(223,1026941675749679304),(224,140203705983159),(225,13423403111),(226,139101174472748),(227,824258248953725061),(228,1121521663890128924),(230,64382236699012567194107932),(234,8449455562006669197458),(235,4427605922996132577305),(237,138548934909980),(238,139654889218169),(239,1139516821348982937),(242,883923342897642492283918254105),(243,119988322805682997972582406),(245,1148557006153941095),(248,16712007893),(249,6752323571580490776696),(250,9335011858738245214356),(252,8781668110262699606118),(253,8412706206641659748499),(254,139652205051969),(256,1026904284635766849),(257,125908175773859),(258,6973684497164993396764),(261,16980410413),(263,125906229436460),(264,8707894651364685750405),(266,347106791714423339624656606610636788776985),(268,140202229801143),(269,3383639),(271,136904567332966),(272,136903493345461),(273,3164372847392122033805027342286876),(276,136904567218278),(277,49187399129987718734583328971937882120),(278,5172492351217105772661071649357927),(279,92919941062758),(280,1031443076219478164),(281,534854781291855219797137703048),(282,954873079212441641),(283,9150616484392421597304),(284,100616522457190),(285,100617059360870),(286,70126036357782601903415398),(287,2596363850481507914202817879080985),(288,1121522215524966502),(290,851266649558220852),(292,257508455162160218573373620232),(295,14228070512),(296,16913375277),(297,1062977070777532518),(298,140204712788128),(299,1031424932129742996),(300,139103523479597),(301,16980418604),(302,5050849884961114803738298037739623),(303,9187509989582405173350),(304,16913301557),(305,16980025388),(307,1148539965535879360),(308,10201538584),(309,10201563160),(310,17047715961),(311,13245154088881056170009),(312,139102516355219),(314,792318199317943646091219378208),(315,139102516633781),(319,140202498261145),(322,2072797),(323,1031424932129874068),(328,136904768495799),(329,7464550724837109141155108247576621),(330,14899724400),(331,8191192138323894075457),(333,140202498261152),(334,990910678767501457),(336,17114194087),(343,136903694753973),(345,792320314938127969493184798752),(347,16980025517),(355,117112149655684),(361,105564995944616),(362,11678261401),(373,15168135315),(375,15369674953),(378,792320315233275876321805074461),(391,1148523470847131712),(392,140202162692294),(395,93695551328666912121233430),(397,67103352950434546077606071),(407,14564368585),(408,864791196094234681),(409,92363339210797),(423,15906668589),(432,138548666638360),(433,16711606425),(440,31133566390147654909009961),(448,15369789542),(454,139102516584605),(457,16644472957),(458,138555109081189),(459,1148520721598988442),(466,138555109965944),(467,138553766912100),(468,7084252354570109820987),(470,954868679756455989),(475,140200551833744),(478,138555109965924),(481,100059920670745),(482,15302295673),(483,139102516633757),(494,616559731611716874730140409881),(497,1121501872479477824),(506,34155954726160522683949092),(515,89464680070537568997154854),(530,115461003173990),(536,9408960980014106779808),(543,16040444007),(551,16711885013),(552,14362935495),(559,16711885015),(561,16980353237),(562,5030508054537882609381064693448806),(564,9187343339895665401881),(571,125357211942976),(572,1121523864859893862),(579,136349643415576),(580,1144051209919316070),(584,14564368537),(585,138548666343448),(586,97318323159199),(587,1139516820879220900),(591,1513254010118275088),(592,14027399313),(593,125354794983452),(595,1044959371652808806),(599,125357211492416),(603,9408960979462403858485),(604,846776247359135892),(605,732891635790277062173288349721),(606,732894659248524234065264844838),(607,49185330492571317923948215439724978214),(623,12550824068),(625,136352327270453),(627,614075085788287572446253621368),(628,136904567333065),(635,14564384981),(639,1071980969417031782),(640,14967087321),(641,14564384921),(644,14832803997),(645,17114587351),(646,2089183),(647,1826975),(651,16711885001),(652,14564270233),(653,16711884953),(659,76473745600617078876274752),(661,128108474212454),(662,1139534963089514666),(665,1810645),(667,1810589),(669,13208377720163478659113),(670,959369537115234437),(676,1827031),(681,122060556402848),(683,17114316959),(684,122060556337312),(685,999920078052524192),(687,139103052660764),(688,2048704128861886609078791503609881),(690,16980123829),(692,2072764),(693,1783450743219552262),(695,136904835670118),(697,15235047526),(704,69219342060636069860417682),(708,71335072925416768129892485),(722,131407277252710),(723,65289927318517255037452437),(725,128108473950310),(726,136904835899494),(728,14610114065644726198278),(729,17047715941),(740,125352446599209),(741,16711983305),(745,105565196558400),(746,1049464070926041191),(747,140203772993638),(748,136904567357542),(749,1031441426146426982),(750,115460667629670),(754,16711614617),(756,1071984266945257574),(757,1121526064956604518),(766,125352715067437),(774,9335174023512625512512),(776,17047126137),(780,7859159751647628124313),(781,136904567169193),(804,13208945173718607781929),(811,2454451367926048846935792969555993),(812,1139536614571647149),(826,3772827801924709484113824456089625),(827,76171514163677233965932569),(829,9334921795542260678804),(830,17047715925),(832,16711852216),(834,3547417),(835,5050847409383341519895346650742930),(836,2760969),(837,124258908299445),(841,3481959),(842,6752323574879495544935),(843,125357211164736),(844,3481969),(845,3514697),(847,3449113),(849,3514649),(850,8449478081654275063981),(851,68916889244808477934780548),(853,3252519),(856,3449129),(857,69218973125745250625945748),(859,3547433),(863,3416373),(866,65289853441459620326613142),(867,17047519353),(871,9187347846801814560928),(872,3547447),(876,55617340025843423485517960),(881,9298280537558256238664),(882,3547457),(883,139100838068252),(884,3252549),(887,1121499673590669476),(889,900808995714924616),(892,756693807639068712),(894,70126036357782601903390822),(895,1121499673590669460),(896,732891636823294734149783724068),(898,139648849559684),(900,1026909785281298532),(901,3416421),(904,729668911339962396),(905,316943782295268410074354491424),(915,3449209),(920,1116981777828708472),(921,3416445),(925,792320313167227029267520266281),(926,136903493492838),(928,1134996176338190460),(932,1031433177661751398),(933,136901345747046),(935,217894373905014531829954412552),(936,842268249416818790),(937,125355600715879),(952,1044943977483362406),(1003,1139529467276206233),(1038,16980082845),(1043,139102986444987),(1050,9150544416351546679416),(1055,16980025501),(1058,139102516682933),(1059,138549740085288),(1079,77075810226508333615022182),(1098,846777897163530403),(1106,828762947690086502),(1130,1031433178601300070),(1147,139104060186805),(1148,529893348694783285178199670809),(1150,864796144299327633),(1152,16040419431),(1153,117110136389781),(1154,3088705),(1155,5030423857685895887438568615051292),(1157,1026915284316102803),(1158,3383607),(1161,3383655),(1162,7859263336088862007444),(1164,136904768413877),(1168,69218973125754596944683156),(1172,999917878962200774),(1173,963880281621602393),(1174,13208364209916567019561),(1175,15168348338),(1178,999917878962200726),(1180,108312969625746),(1181,125906229436562),(1182,792320313167218020418461081625),(1184,1693439229918904348),(1185,3088743),(1186,217903743633599936059129643016),(1187,124259109585043),(1191,959370087072440467),(1192,990910129817165977),(1194,136901614182512),(1196,136903694672053),(1197,31132238197548901095252000),(1198,693273021577830159935185510408),(1199,1031424932129742981),(1203,139102516641949),(1204,16980287676),(1209,125908175700131),(1210,1044961020786016419),(1212,10957861432924001722409),(1214,1139510223138218132),(1226,1139536614571606189),(1229,139103590326445),(1230,869298094323474579),(1231,846777897163366547),(1233,614076294861681134167680811156),(1235,139104060186797),(1236,120960776315028),(1237,1031427681110368419),(1238,846777897163497635),(1240,139102516707476),(1247,1121523864859910328),(1253,316949224232393642728898199577),(1255,139102516633773),(1265,139103120826522),(1266,869298094457921684),(1270,15302557876),(1271,16644735156),(1276,16913170485),(1281,959370085192925212),(1284,702632468490493980),(1285,1022438076189417620),(1286,139102986346653),(1291,900812292571865128),(1308,8449581680390569140357),(1312,8560320698775009304709),(1317,11437445230550160171049),(1333,136904567357641),(1337,17281748935912820717339926705188552712),(1338,2292130184724847454198364400459796),(1339,113643491664804918537494584),(1341,792320313167227029267520135193),(1343,93997819650032720083730440),(1344,257522660409556646080314417160),(1345,8449455562006669402260),(1346,8560320691627378516131),(1357,11437373172956122243097),(1360,215421214094099937019488895001),(1361,65289853454972069885542548),(1366,842272647731773588),(1382,121510532145350),(1385,1396198901371297830),(1386,869298093987987519),(1387,139100973129909),(1395,8449410519962276364451),(1396,89070240825456),(1399,990909029164671124),(1402,1144024266716422233),(1415,756688304644497463),(1419,75263602129241704745992344),(1422,217903743633599932210637602824),(1427,17114316911),(1428,118209580097588),(1429,64684320575458385446764693),(1431,125354795245596),(1433,1139514621720789020),(1437,136904567234713),(1439,864785694038827049),(1441,12080513109),(1443,12080586864),(1444,954873080286224409),(1446,14228553849),(1448,89464347826477860678557704),(1449,1062975419295498403),(1451,138552693194873),(1453,116559507824680),(1459,15168086163),(1461,1116992225403764856),(1463,792320314938127971691268382745),(1464,1121496924677243028),(1478,959382182840967301),(1479,255046175757382102974789427241),(1485,792319408243763261820174270505),(1488,860287594587676818),(1497,7859258841836089974932),(1501,89464679944441726964629529),(1504,16783288479585856710620094892066676758),(1508,990910679572963476),(1510,16980476117),(1513,136904567070889),(1514,65289927305006456155340949),(1515,8539518425368019362344575426658329),(1516,130870057148278909912268808),(1517,1031445275444158665),(1520,812122821726039217393512292360),(1528,136904566972569),(1530,16643915861),(1534,136903694819497),(1544,5030488246590375301226297874907284),(1545,3800421132487614603289),(1546,122060555853971),(1549,1139532212229275676),(1550,864783497632882741),(1556,7084364974254185283648),(1558,15301845104),(1577,828761849185075237),(1586,125354527137816),(1604,8449599694786998206597),(1606,846779546632364180),(1609,125357748199465),(1612,810740296265924657),(1613,105565196886080),(1614,1135043460841013357),(1618,15302557821),(1622,1139516820744904867),(1625,26296534919090384597655577),(1629,1031427131153162388),(1630,9150616484391481917560),(1631,846777347407552660),(1634,824258248618221716),(1641,792320315381066004991190474777),(1644,6936804533563372544133),(1647,792320315233275876871829381168),(1648,96718530190178667668627501),(1651,9150580424255361155100),(1652,9335119972063175688236),(1653,8449599696438547783828),(1656,1031445275377049801),(1659,990910679573217413),(1660,9150544426797242687608),(1662,16980353052),(1663,17114521790),(1668,139102516519069),(1670,1139536064547561672),(1675,139103590260893),(1676,8449563617055335612444),(1683,17047388261),(1688,109959283810345),(1691,1148520721598955670),(1698,905319193217540233),(1705,139102986395821),(1711,138547123134529),(1715,9150400301163202388088),(1716,2596448044912322200130085485740073),(1719,792320315233275876870889742368),(1720,7084364964907732607040),(1721,567034573368836689217998438464),(1725,7379400247656378327068),(1728,16912908409),(1729,16913301625),(1736,65289927187904619238072468),(1737,1139513522411446436),(1738,93089686439286747905204244),(1741,7969817698090406273160),(1742,15302557817),(1743,113945095817803035383988232),(1745,7969952807180618244249),(1747,136354744402040),(1748,9335083925129450070164),(1749,1031423831544315944),(1750,139103590375597),(1754,1116992774420832313),(1761,828761848245592211),(1764,89464680079549716725309476),(1768,76775239001092608731848850),(1772,9187343339895195615257),(1773,815244452360765552),(1775,9297974253752610160668),(1776,999917878961954963),(1778,1116976274834137129),(1781,842272647731814548),(1786,1116991674909204537),(1791,76473708499928707739582492),(1801,7464758668540010178839251081625616),(1817,6936804533563037032532),(1821,959366237305086064),(1832,8191345276105998401687),(1843,255035295314320597772304359449),(1849,5030513007506928803144281770623124),(1859,17047519317),(1862,9408681751889541742758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc13dc11b11a1 0x9bc23188b109ee 0x360c315892d1146 0x89c2df833d0c5a) (w 0x33c444241bf84d2 0xa0646e8463116a 0xa0e27a84f3114e 0x2392144c5bf12f1)) (q (w 0x70c146c8b90622 0x6fc127828108ae 0x13dc5ea80a6851f 0xa3c23188b50952) (w 0x93c14084570386 0x2652140c1bf061a 0xafc00a8659016a 0x89c19e84bb0572))) (q (q (w 0x21f4188888a851f 0x118c14782ef0386 0xa66316803e851f 0x9a414481bf051e) (w 0x13743688ad2851f 0x12a427b850b0e2a 0x18fc14c81dd125a 0xcf414788b90366)) (q (w 0x6ce14082270b7e 0x77644482ef1155 0x6cc27984f5037e 0xc4457a428184d2) (w 0xa3e2318cf10386 0xa3e14782ef1255 0x13cc0df8281007e 0xfe31482690366)))) (q (q (q (w 0x16fc19e826f0b31 0xfe134803f044e 0x22e44448cf11155 0x1b34349892c8367) (w 0xcf452541bf8b7e 0x24ec5514269837e 0x202a137c36701de 0x12443eb4281803a)) (q (w 0x18bc40a862d114e 0x23a14cc8dd007e 0xa62047c621171a 0xb0404c42998c52) (w 0x127c344802c8133 0x24b44a1863e853f 0xa8e2df833d09d6 0x22e442b8ce9134d))) (q (q (w 0x2b5413442a5802a 0xa9e01f81bb055a 0xa9c1e783c91b01 0xa6415c8015054f) (w 0x2d41ea89ee8553 0x216c30086530c7a 0xae400a82a910c2 0x18ac3148299057e)) (q (w 0x123422d829e8553 0x1c6404c86170c3a 0xcf431f892d1226 0xfc09182270b7e) (w 0x1a24709429f8512 0x26430e8459005a 0x1cac48986990b3a 0xcf4154829f0e4a))))) (q (q (q (q (w 0xfc09182270b7e 0x2482016c2890532 0xf5430c8d710922 0x2154428886110b6) (w 0x18bc31682a71006 0xae415280150546 0xa24016824b057e 0x89c2df833d0c56)) (q (w 0xb63148299007e 0x26631c815710b5 0xf3c4b4862d0501 0x55c15b880282af) (w 0x1ba0abc0150c5e 0x23940dd8d8106ce 0x540ab806f90c2 0x19b4314803f0572))) (q (q (w 0x1ba0abc299005a 0xa64016866d0c52 0xa2425e406f807e 0xa7e11385bf067a) (w 0x2442008495003d 0x2462488b56803f 0x52401e82890495 0x20641b381bb02ae)) (q (w 0x21840378015053e 0x24414c802d0cda 0x16fc113803f0c52 0x29fc18a42a3867a) (w 0x48406d814b007a 0x7c04882a301fe 0x5414f881906ce 0x218447281bb00de)))) (q (q (q (w 0x16fc19e8243061a 0x19b4314803f044e 0x7e0ab8299005a 0x370c0f18289048d) (w 0xfc11385bf067a 0x2cc0a5406f82ae 0x12445a640918292 0x26425f40b3807e)) (q (w 0x2cc04881bb1006 0x1bc144824b007a 0x55c336803f044e 0xa6400f85bf067a) (w 0x18b40b6406f805a 0x24601f84910166 0x109c21183cf0929 0x2440a481210312))) (q (q (w 0x7c01f8243061a 0xa24125803d00de 0x55c2df8227067a 0x4840c485568123) (w 0x48631688548133 0x218c04c81490922 0xa24125803d0122 0x89c2df833d061a)) (q (w 0xa640ab866d007e 0x11da048c06f005a 0x25a411980b501de 0xf431688550922) (w 0x2440dd82890496 0x16fc19e830d00de 0x55c336803f044e 0x1be0168299003e)))))) (q (q (q (q (q (w 0x30409080b512d1 0xc3431e837b056e 0xa6400f866d0486 0xa24123806f005a) (w 0x89c2df8157067a 0xa7c2038810805b 0x2461448227067a 0x1bc01683671699)) (q (w 0x2f6c0974099807e 0x5414f80911036 0x2642318969079e 0xfc01683670166) (w 0x7e0378299003e 0x1a4c2ce84491599 0x2ca4134402d8d9a 0x522037c62f003e))) (q (q (w 0xab4125803d15a6 0x9a414483e5084e 0x140c11385bf067a 0x1bc1b381bb003e) (w 0x218a048c1bf007e 0x244134809987ce 0x18a456b88e48123 0x2134037826907ca)) (q (w 0x3fc0b9406f8122 0x16fc19e802d062e 0xb542a983e5044e 0x142c67f865d0556) (w 0xfc00f850300de 0x292c1f28b27003f 0xb619e8725121a 0x26447281df1035)))) (q (q (q (w 0x243452583e5005a 0x18bc314833d0e4a 0x264084830e805b 0x206a01fc3e50f02) (w 0x5a4472862f0aca 0x1824314802d007e 0x89c18a805b003e 0x1c944868a4b07ca)) (q (w 0x1104004401f867a 0x2744ce89ab04de 0x143440d402d86ce 0x36044f784630aa6) (w 0x92201fc62f0c7a 0x1acc07f803d03c6 0x22ac07786c50042 0xcf401f8367079a))) (q (q (w 0x18a431682270b7e 0xf346c140218376 0x228a010c021078a 0x18ac3168d8312d2) (w 0x1bc016803e80df 0x139431681bb0042 0xb6093877a8043 0x4c0ee828f0501)) (q (w 0x18a4316862f0c7e 0x18a4135833d0b7e 0x360c42288a2807f 0x18fc010802d007e) (w 0x7c315862d0c5e 0x22c2010c33d0b7e 0x360c451888104f6 0x7201fc62b0c5a))))) (q (q (q (q (w 0x6644a0406f851e 0xf9c15f85090e26 0x1bc43088ab0366 0x4c277803f0506) (w 0x8427286290c5a 0x7c31f862f005a 0x18a413585bf067a 0x345c17a8940805b)) (q (w 0x243400a8c990db6 0x200c1e2805b021a 0xcf400f862f0486 0x7d4184403f8042) (w 0x1be07783d512fa 0x43442d80b51ae5 0x3bc5e4806f002a 0x18ac2318271007e))) (q (q (w 0xcf400f863f09ca 0xa0401680210b7e 0x8c201fc62d0c5e 0x13ac146406f81de) (w 0x166c224806f1112 0x22ac02d86cd0d26 0xfc4308d811b06 0x18a42728021005a)) (q (w 0xcf400f863f0c5a 0x19ea00fc2270b7e 0xf344a78e3b1bb6 0x25543404021995a) (w 0x253c6ed402d914e 0x16e31d802c807f 0x232a016c6370059 0x16c40a802d17a6)))) (q (q (q (w 0x26b44cf8ae8805b 0x1be40a824500b7 0x236a01fc03f1c65 0x1bc048c02d0c52) (w 0x18bc0d7814b00a6 0x236a029c02d11b6 0x93a037c02d0c5e 0xb446d80530922)) (q (w 0xb407489ee80a7 0x2d1a029c05301ce 0xb446d805306d6 0xf4c06f88de80a7) (w 0x1e4c03388a7048a 0x236c317881500a6 0x259c46e409d805a 0x19c453809d0122))) (q (q (w 0xcb442e80530f26 0xd940378814813b 0xfc453409d813a 0x18a446e403f813a) (w 0x244122803e8167 0x236c25a862f102a 0xf2c08c403f805a 0x229c033885d013a)) (q (w 0x2d0c0298793007e 0xfe46f803f114e 0x16414381811c75 0x205423186510c0a) (w 0xf7c01688db0c5e 0x13dc26e4053807e 0xa540c382968123 0x14c46f850d13c6))))))) (q (q (q (q (q (q (w 0xfe42e803f07be 0x205401f83d50165 0xfe01688db0c5e 0x14e453802d17e9) (w 0x336402d403f807e 0x229c033879306d6 0x236c317881512d2 0x236c059805b805a)) (q (w 0xfe42e803f005a 0x20541b280210165 0xfc01688db00de 0x237c043802180a6) (w 0x20541e0805a807f 0xb446d803f0c5e 0xb446d80b30042 0x3bc24881588043))) (q (q (w 0x8ec022402d86d6 0x1164cd8014807f 0x52029c3c90029 0xb3c00a405b87a6) (w 0x21e106801480df 0x9e204ec6010029 0x9f410b40b384fa 0x436165801481bf)) (q (w 0x5208cc3d90029 0xa2c00a412184e6 0x1f613e807c825f 0x520abc97d0029) (w 0x9f459f4159955a 0x5b6352801482d3 0x520b9c4310029 0x9f416941818d9e)))) (q (q (q (w 0x6ce54180148313 0x520ddccbb0029 0x36a400a41bf9a12 0x77e6d6801483bb) (w 0x3020face730029 0x12e400a40c184fa 0x85e13e890a841b 0x52118cd530029)) (q (w 0x225400a42338ea2 0x92629e8014848b 0x52125c9cf0029 0x2a400a424f9822) (w 0x84610880148153 0x520e6c1cd0029 0xd400a42699bd6 0xd613e807a802b))) (q (q (w 0x370a03dc27d01d9 0xe841d440ed842e 0x9ce6ec877c84df 0x25a213cc46902bd) (w 0x18c4472827b829a 0x7f42278a6b11a2 0x56213ec03306de 0x83c45d80fd0b4e)) (q (w 0x70c2ea8c131502 0x12c2d7883303fa 0x5663cc87df1116 0x1764468863102a1) (w 0x222c46f82bf02b2 0x1f7c227864104fa 0xdb41b7803303fa 0x146c0fe403386ae))))) (q (q (q (q (w 0x1c120acc6810c8a 0xc1418582e1010e 0x8c743427d848a 0xfc59542839066) (w 0xa0c16d818104ba 0x22ec122879904fa 0x18402988ad0a36 0x1f7c44586810c8a)) (q (w 0xcc0ac800f10c6 0x377a019c033019e 0x5ca01fc7970cee 0xcc1b48053002a) (w 0x33e100885a802b 0x190c01f86330039 0x146c340801d048a 0xfe131830b0c8a))) (q (q (w 0xfc1078637019d 0x1a04322801d0a36 0xdbc249403f802a 0x18cc4304159807e) (w 0x540ac806702e7 0x21e04382c682b3 0x1b6c4868a9b18c9 0x14340be41819736)) (q (w 0x18c4084878e82fb 0x3724356890d062e 0x113c0be4201985a 0xcc0ac801d02fb) (w 0x124a01fc263007e 0xfc0a6801d00ce 0x5340b941598102 0x540ac801d007e)))) (q (q (q (w 0x540be8680802b 0x23e43ba40158066 0x2c3c13940338f52 0x21c184403f8822) (w 0x2bbc2658087841a 0x33e06788a282b3 0xde41280371155 0x8b2010c0210fb1)) (q (w 0x49426a417d87fa 0x1afc36f8d950826 0x1ab435786b10436 0xe6c0f482b5049a) (w 0x1e5c03388aa824b 0x1f7c609888a845b 0x38c0d942739066 0x10bc0b7427d85c2))) (q (q (w 0x316062895c82df 0x1ef403c8bf10ee9 0x72431e861b0f4a 0x1e9403c87bc8393) (w 0x7241bb83730eea 0x148c26341c98c7a 0x13ec254892917aa 0xa1e31a87ba8507)) (q (w 0xa26274863b0f59 0x1e6c144850b0065 0x18e43d986610392 0x7241768379083a) (w 0x7ac3dd42898f7a 0xbb41bc82890c6a 0x8520f5c7bd0392 0x35a10ac2270b76)))))) (q (q (q (q (q (w 0x13a401981c309f6 0x1e6c3db82150f66 0x543d087750392 0xda43d280670f5a) (w 0x1dd419681eb0016 0x764082400b8f7a 0x1bf411e84a70076 0x5542d6838108f2)) (q (w 0x2cbc01dc00b0392 0xec251804881af 0x157c17e84cc820b 0x10bc22781db12d2) (w 0x1ac357870b0af2 0x5415c85f703da 0x1eb439e87a9020a 0x2c3ba832d01ae))) (q (q (w 0x1edc01d87b30b8e 0x1c52005c1c90f36 0xee29d822517b2 0x118424580190099) (w 0x1ad435f869b17c2 0x31c58e40198d5e 0x2d440f781e7005e 0x15ac37480191776)) (q (w 0x13b4033819d032a 0x6615f804b0076 0x1eb43de844f0431 0x2c1ae87a500ce) (w 0x193c13f400b8eea 0x15a400587bd0a36 0xdbc02482870326 0x244c070402f8016)))) (q (q (q (w 0x12f41fa86ad07ca 0x5f2026c22703d2 0xff407f83290542 0x23e40698d7b163a) (w 0x1a0422f87ad0f5e 0x12c2728347005e 0x31e0e4879b0f52 0x1eb2069c02f0361)) (q (w 0x35e01786810c66 0xbc0d680d30f65 0x94063804881a7 0x1dd401980670f4a) (w 0x146c22f87ad0baa 0x190c32286810a2e 0x1eec01781c90f36 0xbe3de80d301ae))) (q (q (w 0xce017862d0f71 0x1b62063cb330ad1 0x18bc3cf40d386aa 0xb0c0bc819e81af) (w 0xf9c66f8313120e 0x1b94392890d0e7e 0x19b419c89410e5a 0x24ea070c02f0f72)) (q (w 0x125c4f2868b0172 0x18a43dc40b98702 0x5e63dd8105805e 0x8242d5825104a5) (w 0x337c482894082fb 0x1e8c06487a10672 0x1eec1028d930576 0x65c1cc8209020a))))) (q (q (q (q (w 0x1ee433680330f5a 0x1ee40cd87a5005e 0x6a2064c7b7005e 0x64e01787b90782) (w 0x744314852d0f75 0xc0c07b80090316 0xb740c9894f191a 0xbc3dc80330f5a)) (q (w 0x91c4818c528327 0xb6c191821d0472 0x338439d87a107ca 0xcc3d6866d0b9e) (w 0x250439686b70dca 0xad401787b90696 0x1e943db81930f46 0x812064c0c90f36))) (q (q (w 0x1ee406481cd0c52 0x32601987ad005e 0x12c3d480690335 0x1dd42d886ab0456) (w 0x337c02187a106aa 0xcc3d6873f04ea 0x250439686b70dca 0x1ee42e7866d065a)) (q (w 0x1eb2021c2bf005e 0xe640c9c0331406 0x3243d1804304de 0x4840ba41958f4a) (w 0x38c481837f0316 0x92416e82ff01de 0x4840dd819a8243 0xcc3d68243032a)))) (q (q (q (w 0xbc3dc87b70192 0x9a411989028243 0x6562af80a682eb 0x38c07b818b0c4d) (w 0x1ebc254819505e6 0x1e8c31481530f76 0xd4c3ba87a102ea 0x1eb4090879b06d6)) (q (w 0x2504392890d0066 0xbc3dc80c9065a 0xd4c3cd41218f4a 0xe7467080430f42) (w 0xcb44a0872d0dca 0x322021c02f0f72 0xcc3dd8c1b0342 0xc240e8852c82eb))) (q (q (w 0xf042b982df02ea 0x10c3d181050f76 0x1e9406487b70242 0x1ee4109819a82eb) (w 0xb1c0584195805e 0xcc3d6819501be 0x37c104819a81bf 0x5d416e89030612)) (q (w 0x1e8c08287bb0782 0x1e943db81210086 0x1ee406480330f5a 0x12ac2ee4043805e) (w 0x1ee402180d68193 0x18bc3dc4043805e 0x4863cf802f01bf 0x187c24c82550f79)))))))) (q (q (q (q (q (q (q (w 0xbc3dc85b70bde 0x5d45e687ac82eb 0x63c01986290f76 0x19b415d83ab0446) (w 0xd144a0872b0d32 0x10c01787b90f4a 0x28243dc41758f6e 0x3bc12b418f805e)) (q (w 0x4e60e183110272 0xf9c02380ab01c1 0x13ac09c87a10672 0x1ea40e183110f5e) (w 0xe6425582ef0f46 0x63c3d686e704ee 0xcc3db85b70f4a 0x1ef401787b90086))) (q (q (w 0x10e0bc81750f3e 0x9f438886230421 0x8140ab81dd013a 0xbc3dc86290f76) (w 0x48402180330f5a 0x11e16f89728087 0x1eb448180ab8956 0x1ee402180d70066)) (q (w 0xbc3dc819b005e 0x10e2898da28067 0x64a06bc4f71bc1 0x37c3cf40e1820a) (w 0xcc20880e11666 0xbe01781050f76 0xd2019c5c30041 0x399c419403587ae)))) (q (q (q (w 0x222c00580fd0ade 0x9dc1c6864112b2 0x1f7c32581510d02 0x113c0918015001e) (w 0x238c09181fd0b66 0xda43408d268017 0x2e471800b10c6 0x9cc45680250cf9)) (q (w 0x6b434088bb0a2e 0xda403086450c86 0x1222012c00f10c6 0xa0c45d845104e6) (w 0x87c4ac81c30246 0x25d2030c44f001e 0x10ec4df890305fe 0x7f403085e100ba))) (q (q (w 0x48c00588d1004a 0x2043cc400b91c6 0x1b1c005c8e30016 0x1760da802e804b) (w 0x240a030c83f005d 0x37e0fa837f048a 0x66432b82ef15e9 0x19c4568035005e)) (q (w 0x94022856510c6 0x1f7c3cc88df0b9e 0x3742022c00b001e 0x941e68367133a) (w 0x18b400540e1808a 0x213404c8d68820b 0x222c1e0866d09d6 0x33ac0ea88df1176))))) (q (q (q (q (w 0x12442318bc912a2 0x1f7c005834b04e2 0x3bc00781451066 0xd401783b1008a) (w 0x9408288ad0152 0x2c13680e110c6 0xba007c6110017 0xf1c01740258a12)) (q (w 0x3742568bb2806b 0x15a2022c43b0b02 0x3643204099838a 0x3c47180a9889e) (w 0x18e4468863b115a 0x2c40d863511ca 0x3e074802e8017 0xba06cc1af005d))) (q (q (w 0x229437c40dd903a 0xc1a06dc0db026a 0x1dc42f680e19b56 0x364408784510df2) (w 0xcb402780db012e 0x37d4208816b05b6 0x2a027c63d1b6a 0x5ac196804f10de)) (q (w 0x36d46fa82db0822 0x110c5a9404f8c7a 0x26ac573807b025e 0xaac74680a31b56) (w 0x8e422884ff0016 0x62c37c8113026e 0x34c0a480ef01d6 0x37d416d832d0296)))) (q (q (q (w 0x6e4437407b9b6a 0x13c03d800b0147 0x10440b582db065a 0x13e31e8db51bea) (w 0x13c02a80a30295 0xb6c208816b01d6 0xcb431e8df51b6a 0x18ac3ea40558016)) (q (w 0x5ac6cd807b81c2 0x37d46da82db0822 0x2d6a051c32d0c7a 0x5ac05180d381de) (w 0x28e31e8df50822 0xaac2f4847309fd 0xc4191818b0df2 0x1540518d450476))) (q (q (w 0x22416d832d009e 0x36d46fa841102d6 0x1a5403d404f8c7a 0x36d416d841102d6) (w 0x13c196863d1bea 0x37d4208816b01a6 0x12443e7404f8c7a 0x13c208816b0c5a)) (q (w 0x15631487dc809f 0x28e03380810eed 0x34e3ed83cd0f8e 0x211a051c0a30fb5) (w 0x152069c62d01a6 0x2a06dc02f07ae 0x1ddc27a87cb0236 0x18a43ee846312a2)))))) (q (q (q (q (q (w 0x38606987cf09ca 0x1f4427787d70eed 0x139406987cf01c2 0x29da070c6290fba) (w 0x1c9c67587cb0b9a 0x338431586df0faa 0x3a6231804f0042 0x17343e88cf10f95)) (q (w 0x18ac33a8aa10faa 0x1ddc0cc80210666 0x36c1cc80e901de 0x118c0a680e10706) (w 0x3a606987cf00aa 0x1f443bb83331965 0x36c07484f70922 0x34c3e78055029a))) (q (q (w 0x9c41aa807a81d3 0x173433a877701de 0x5ea03dc02105b6 0x331408e841507ca) (w 0x1cb407783550dca 0xe6433a863f0eee 0x843368333009e 0x3a43e1807b0f96)) (q (w 0xe0c0708055029a 0x3ae06987cf01b6 0xcc2db80690fa9 0x8403d87cb01d6) (w 0xe0c06d80d30f9e 0x1f0c02a814d01c2 0xf0402a402181d2 0x1772010c0210f8a)))) (q (q (q (w 0xf3402a403385be 0x1f3a010c0210f8e 0x1f6c1b480d30d02 0xdbc0b040558042) (w 0x1f1c00587db065a 0x1f6c340802100aa 0x8606987cf0042 0x240a02ac44f055d)) (q (w 0x1bfc16d86ef0d0e 0x584196803f129e 0x18f400580550f8e 0x2a010c02102e2) (w 0xcb41b487c702c2 0x18cc3e7403f8c7a 0x15943ee407b8042 0x28c3e3407b80f6))) (q (q (w 0x843e7863d00f6 0x1ee07a802e8043 0x2172051c1a3119d 0x2a069c2b502d2) (w 0x143400540db819a 0x3a6330800a81c3 0x56a075c049102d 0x25a450683c103f6)) (q (w 0x4cc053811e81eb 0x1434133410582fe 0x8b443041138a66 0x476188800a8237) (w 0x33dc379854901ad 0x24ac5a484a909ca 0x70c21240d78246 0x12a406b800b0622))))) (q (q (q (q (w 0x35e091892b1692 0x12a42858e510121 0x48c06b892b1692 0x2465a485330016) (w 0xba06bc3b5005d 0x174446d411f8a6e 0xbe407c4121910e 0x2de0e98835016e)) (q (w 0x2dac65e8ae70e61 0x4be4d584e681f3 0xba099c6331151 0x98c470413582ee) (w 0x12440a341378c66 0x51607781398956 0x21a09bc1371152 0x369a043c4c71792))) (q (q (w 0xec406e41479b3a 0x204206ecd830732 0x5266c1862f0322 0x54c3c780ef1351) (w 0xa4458414b89ca 0x24340a384630296 0x337c1f386db0222 0x20440a48843003e)) (q (w 0x374465866d0c5e 0x7e31e82b51b06 0x90401b804d04b5 0x8d420880850662) (w 0x229c5f887cf1676 0x2c0808363104a 0xa0201bc63d0502 0x1340ef40dd93f2)))) (q (q (q (w 0x8d401b80fd01ba 0x9043e788250662 0x10445f883631676 0x214453800b0202) (w 0x2c5a01bc63d0502 0x18f4042830d07ba 0xa8469b404d8f12 0x24041cb843f0176)) (q (w 0x21620181c119fe 0x15ac06581e714e9 0x19ac09280951a32 0x40c08383e5076e) (w 0x3f44a280db002e 0x1e40268825010a 0xafc025803b09da 0x172c43d844b0032))) (q (q (w 0xeb408085770eae 0x12dc03b88a70b76 0x1e2400584110502 0x21a444f863d006e) (w 0x191418d8660802f 0x5c0e1845f0a16 0x1dc03c804d104a 0x1e242088281096e)) (q (w 0x2c31e85cb006e 0xc6406640178202 0x129c0d6807902aa 0x5c11485ad0702) (w 0x1e2431e800b0202 0x660788017806e 0x2da01bc3bf005d 0xee0e984b5034e))))))) (q (q (q (q (q (q (w 0x2a026c2ef0241 0x113c47040798282 0x1a0410c8378810b 0x104446680b7889e) (w 0xbb431c809d0016 0xd0c00580770486 0xba065cbcd00e6 0x18bc06540cd837e)) (q (w 0x19c00c81230197 0x3c633688ca81bb 0x40603385330031 0x1044005844f0225) (w 0x18bc47080670032 0x41e16386268207 0x372081c6350205 0x19c00c8bcd069e))) (q (q (w 0x13940b741118206 0x1a6c2a982550996 0xbc35a816502ce 0x221c025803900d6) (w 0x118c0f488db009a 0x278c17784ab12d2 0xad408880b70a1a 0x1dc121810301ba)) (q (w 0xd0c00c862f0016 0xbb4208812300ce 0x2a431d801680ef 0x1dc31a8796802f) (w 0x14cc14d40a9802e 0x2a4005851b13f2 0x4fc09c40b7802e 0x2a42f289f9016e)))) (q (q (q (w 0x133c2284017802e 0x112054c13b11aa 0x1a40fc4045811e 0x35c326408f8702) (w 0x217a05bc5310a12 0x35e40f8469067e 0x129206ec01910a9 0xd2c02740a18142)) (q (w 0x24627a8090809f 0x35a081c015026d 0x3dc0e340d78786 0xfe1b6803e8223) (w 0x17a089c0f70b11 0xe040a7405f86a6 0x4963358cd28243 0x97a09bc4ad03f5))) (q (q (w 0xf3405c413b8e96 0x5060cc86568173 0x2920a4c337047d 0xc3401140a58152) (w 0x1d65e480748047 0x37a054c015049d 0xcd40c040df802a 0x53e19a82008297)) (q (w 0x2a0a8c4f91269 0xfdc00541538cb6 0x5862eb800a82af 0x2a0b2c4090015) (w 0x1004005416787fe 0x5ae202800a82d3 0x2a0b7c65f0015 0x39c017400b8cba))))) (q (q (q (q (w 0x5c61e5802e81cf 0xba0bac3d1005d 0x1514017417787ae 0x3ce079802e82f3) (w 0xba0bfc1a5005d 0x16c01741198232 0x16e0ae815a805f 0x3ea03ec15d00f9)) (q (w 0x5fc04640fb82ba 0x3ea041c5530106 0x1e12e800d000e 0x256426d80bd1741) (w 0x152422f84e101d2 0x15f45b381f2801b 0x2dc448c821303fe 0x3442b8023103e))) (q (q (w 0x2f60af83e30c7a 0x207a038c54900e1 0x2f442b8023000e 0x12d40b980c7001a) (w 0x70c428815f07c6 0x3a2003c2430d2e 0x1f1a006c00b00fe 0x1e34b800717a6)) (q (w 0x1c28b8a6b0d2d 0x1c25a813a800f 0x372003c5d30d2e 0x2ff2011c00705de) (w 0x149c686407f8a22 0x113c00380dd00fe 0x34203fc00701ba 0x114460985ad0702)))) (q (q (q (w 0x13a427d885110ae 0x1f1c00380dd0a4e 0x3ac0af830d00fe 0x37205ec63d022a) (w 0x1332063c007089e 0x13b409680c308c6 0x215a068c04b0212 0x10bc06380d1027a)) (q (w 0x1ad438586a30af2 0x37422b806b0d5e 0xc3413c815f000e 0x1f1c2e380c101a6) (w 0x2f442d85f700fe 0x18f408a80eb002a 0x244c32440d190ba 0x1c041f286ad02de))) (q (q (w 0x344428873d171e 0x34c05e885b0182 0x454075801504f2 0x1c06e863d061a) (w 0x11da03fc07f0f8e 0x3742888a6b12b2 0x50c03f881f000e 0x374306800701ba)) (q (w 0x1764257407f800e 0x2f603f8861018e 0x304c42b84a900e1 0x21440af800701ba) (w 0x256440f40078386 0x2f401180c7000e 0x1e03f8861095e 0x1c1f1803f0c89)))))) (q (q (q (q (q (w 0x14cc4d44007818e 0x36070800c8047 0x1fc43080071935 0x131a038c4e3000f) (w 0x3e248800f004a 0x216c003862b10bd 0x2f60c6882a80ff 0x216a060c3810d15)) (q (w 0x232063c78f069a 0x216a068c16902ce 0x10200fc82b003e 0x240c098812b0396) (w 0x7dc18440418186 0x94408640d385be 0x94c08d836504ca 0x1f746c080690412))) (q (q (w 0x16bc2e688890b9e 0x3ee2db85c3119e 0x173c3ee804516ad 0x173444485c3119e) (w 0xb84128816c808b 0x94c08d874106ca 0x16bc03482090242 0x173444485c3119e)) (q (w 0x1f7402280fb045e 0x1166c085b70b9e 0x1a1436880c50001 0x31603b80ac8003) (w 0x37406284630462 0x24f207dc41100ce 0x1cb4372801b0762 0x43603b812700ca)))) (q (q (q (w 0x2d1c33682bb006a 0x104403380dd01f6 0xd6062807701d6 0x3cc5e68c89069d) (w 0x118c17382e50012 0x338415d87ff021a 0x104403380dd0cda 0x19439686e501d6)) (q (w 0x1dc40080c5024e 0x1dc0758b47006a 0x19c23180dc81e7 0x36a07dc411018a) (w 0x195408c8a7b07ca 0x19439686e50036 0x19b401a8801024e 0x2d1c06280f301f6))) (q (q (w 0x53200dc07701d6 0x32243288655069e 0x104403380dd1206 0x6c16f82e10012) (w 0x233c3158084806b 0x216208806701ba 0x24312844f19ed 0x104403380dd05c2)) (q (w 0x392062c01b05be 0x322404280c50c52 0x24481862519ee 0x19c06e82df05c2) (w 0x6e01a801b0822 0x6a01ac6291199 0xb84085401b8202 0x39c03d80ce810b))))) (q (q (q (q (w 0x51c13d88ce818b 0x544668629002a 0x39e012813681cb 0x81c1858177074d) (w 0xdac16f82e10e12 0x1044062801b0f1e 0x3cc01388cc81e7 0x2332013c01b0f1e)) (q (w 0x1f5400f80f38102 0x6c16d878f004e 0x32fa013c0e50822 0x7c31488cf02ee) (w 0x233420880c501ca 0xc1207dc7d50102 0x1c22080c8cf02ee 0x402085c20703ee))) (q (q (w 0x9c07d836b194a 0x3a080c411018a 0x3ec1b58101122a 0x33a007c411018a) (w 0x39e007841101ce 0x42a07dc1790ca9 0x5dc1de40e781ce 0x39c1838309007e)) (q (w 0x10440078027018a 0xf9c0a540e78486 0x29c4ac88b11056 0x33c0628025089e) (w 0x39c3ea8411001e 0x3941d988cd1196 0x54c2b781f88203 0x5ac0e78083029e)))) (q (q (q (w 0x1904458893907ca 0x29c2668a0b00ea 0x10440678025089e 0x78c41588cd0faa) (w 0xdc37f8309042e 0x9c062810101fa 0x394073800f0822 0x5dc07d4027919a)) (q (w 0x33c0138037919e 0x33a013c411001e 0x18a4208800f006e 0x10c353400f804e) (w 0x20ac077811100b2 0x104419c804f018e 0xf404540278a66 0x105436f86b1049a))) (q (q (w 0x5ec2e483e502ca 0x78c24884cd1272 0x7c1aa8cc501da 0x3bc01687d5056a) (w 0x39400783b10822 0x7e013853301e2 0x9c27785c90c7d 0xec46b786df0e4e)) (q (w 0x3c4007819901ca 0xb600f878f0faa 0x278c0a8818501e9 0x22c42548d830a92) (w 0x1c9c0098881005a 0xec43ea8d6f0dbe 0x66429980f101ca 0xb6007801f0f1e))))))))) (q (q (q (q (q (q (q (w 0x119c02f81050ab5 0x354481846b08da 0x29c015811d0a92 0x139404884ef1162) (w 0xb400f878f0a66 0x106c15d88ca806f 0x3fc095869f0dbe 0x66407883b109ba)) (q (w 0x39406184f70952 0x3c00f878f004e 0x152429980a7006e 0x3fc08480bc807b) (w 0x106c36d821b09a6 0x3941d882bb0b6e 0x1e3c0cc802701e2 0xdc016800f003e))) (q (q (w 0x3940a0803d1162 0xdc00f878f001e 0x360a013c5471196 0x2ec4f1404384ee) (w 0x210c0a4882b031a 0x5042db8d830086 0xf445880271196 0x1e3c0cc802d006e)) (q (w 0x39400783b1003e 0x7e31e814701e2 0x9e00f809f1199 0x10440138681019d) (w 0x9e00f88cd06ae 0x2a6a016c01f01e5 0xa4c304816f07ca 0x243422786410b5e)))) (q (q (q (w 0x106c37086990db6 0xec40cc88cb0576 0xf0c20880cf04ee 0x9c4158cb301fa) (w 0x232c15d802d0f1e 0x7c00780e5119a 0x12640828558806f 0x26c01580b70a92)) (q (w 0x11bc2ac403d8bfa 0x15242318051020a 0x10e254802b023a 0x19042d7803d119e) (w 0xdc45881d709f6 0x1b7437087330d32 0x33c0cc83c30836 0x1044013802d0f1e))) (q (q (w 0x232c15d800f0762 0x9e072801f119a 0x10c4158cb31161 0x7c422783571086) (w 0x1e3c067868104ee 0x9c3358081119e 0x7c46688cb0576 0x3e20880e5001e)) (q (w 0x28c007856510b5 0x3c42d83690d02 0x5840b7401f806a 0x7c2b288ce804f) (w 0x154a007c00f10b6 0x25a44f6401f81c2 0xb6105800f038a 0x4e4070813f0aa5))))) (q (q (q (q (w 0x233428d85e508c6 0xb442d80770f1e 0x6201ac00f1022 0x3c40880350c76) (w 0x3c1e2802d10b6 0x154c0c1805a8033 0x204400c8260805b 0x146c00f400f801e)) (q (w 0x7e318800e8033 0x217a01ac62b001d 0x18e40754037800e 0x1460bb8654807b) (w 0x3ac040806111c1 0x171c00288da80b3 0x17e00787531926 0x164030c639001d))) (q (q (w 0x1d6007862b003e 0x20625a86310235 0xafc2bc81e5110d 0xcbc0f1842f0b8e) (w 0x5643ca88db193a 0xbc00a80871346 0x374012803700f6 0x1e5a040c00f0102)) (q (w 0x20407580770c62 0x3aa040c037001e 0x33f4039805100ee 0x1d401b80810107) (w 0x21e31680dc8103 0x206007862b0101 0x22e46d82211059 0x1adc0358dc90dc5)))) (q (q (q (w 0x20c421785790e1a 0x17dc03d8357099a 0x1dc02f88dd01d6 0x9422786810c82) (w 0x7c11688e104d6 0x1d401b82b50106 0x18ac007808103da 0x18ac3ed405f801e)) (q (w 0x1dc3e0802100d7 0x1d402f87c70eee 0x164135405f801e 0xdc1a08349003e) (w 0x1f6a01bc03500be 0x36408f804f0032 0x1f6c01080eb183a 0x17c01b87c7009e))) (q (q (w 0xde14285528033 0x13e06e8637001d 0xb5404682850539 0x3a02cc51902c2) (w 0x13c0a2803d807a 0x1d6007862b00bf 0x1b941cc866d16dd 0x1943968969102a)) (q (w 0x1dc09380eb1032 0x8a032c63104d6 0x1a046f24081865e 0x5344704083865a) (w 0x1b7a04dc01501be 0xdc4209800517ae 0x2f0204fc2b503da 0x45c39e40a389da)))))) (q (q (q (q (q (w 0x22e408480a31112 0x5bc07486090a92 0x9dc418809f07ca 0x21f2051c2b503da) (w 0x32cc2b0809f0086 0x664041800f07ce 0x19041d882b504d6 0x964418409f889e)) (q (w 0x202002c005013e 0x1754418896905fa 0x28c07e800512b6 0x20c22786410c8a) (w 0x6c04d83b10332 0x3c032801f04d6 0x1fc00c804f00ea 0x256c01488b6800b))) (q (q (w 0x118c13b80fd1966 0xad40cc88e1105e 0x3f465988b48053 0x22c46e82770086) (w 0xa42278641000a 0x9ac00d809b056a 0x640078065003e 0x1603f804f00ea)) (q (w 0xa600a827b11c1 0xa4110825911c1 0x13c0078065000a 0x6403f8075003e) (w 0x122002c00f0c56 0x1ac002802100c2 0xb2002c00f000a 0x66231849104e2)))) (q (q (q (w 0x2c02c8183006d 0x156200fc51901c2 0x8609a80a101c2 0x90c1d2803f0d01) (w 0x3c02f863901d6 0x278a002c005009e 0x3ac06580e10032 0x192c06680290496)) (q (w 0x13c002807f04b2 0x1e52002c00f0c56 0x7200cc0150206 0x55c06d401d8c6e) (w 0x3c00e89ec8053 0xf402a8394803b 0x76002800f003a 0x152401581050aa5))) (q (q (w 0xb201bc4f7005b 0x22da016c4f70a66 0xae07f81090056 0x7201fc0e1036d) (w 0x24a00ec00f0c56 0x10e21184210356 0x14ba027c22f19f1 0x12ac0118c1500b6)) (q (w 0x10742b440238a66 0x15606d8005003a 0x236c0758039110d 0xd401e40398fb6) (w 0x10e021816e806b 0x23dc214834f00dd 0x10c0688035037a 0xd602a801d000a))))) (q (q (q (q (w 0x7401a83cd0079 0x16007862b000a 0x3e0468d45015d 0x760698c290611) (w 0xd63258ce70ca9 0x1201ec2ef0009 0x13c031404382fa 0xd945b585db060e)) (q (w 0x1f6c2d58a410412 0x48c1c0862901d6 0x14cc644404f800a 0x48411b810680ab) (w 0x16600283810bb6 0x164012805d0041 0x140b8807b02c6 0x6cc02a87308043))) (q (q (w 0x96002816304fa 0x9467c84ab0065 0x11041288592804b 0xe041848b6b0067) (w 0x251a02cc005004a 0x16402eccbd046e 0x2ca02cc0050702 0x23c0f0805f82c2)) (q (w 0x1d3c0ff82df043a 0x9402c80c319f2 0xb402588b709da 0xac0348029110e) (w 0x20bc19d81230702 0x2540004025800a 0x143c269808d0e0e 0x3a401380110a8e)))) (q (q (q (w 0xc1c20e8627058e 0xee407e833b0702 0x221c276804b0056 0x44a000c00500d2) (w 0x145b582f104a2 0x4406480008023 0x20bc1c0805d00a6 0x14091802d116e)) (q (w 0x23c02f80f88003 0x3dc071874f043a 0x22dc27680010186 0x1a4443802d0096) (w 0x9402983b90056 0x3ac417833b0042 0x14091804f0c52 0x1ec01789a28003))) (q (q (w 0xc22008c005041e 0x2904104801d0036 0x4400283810b56 0x4603d8123005e) (w 0x12ac5b380470011 0x141c085ab1482 0x2a40558cf8803b 0x86002820f003a)) (q (w 0x1ec18389471979 0x49446d4025800a 0x30c094869f0dbe 0x221c0258199060e) (w 0x1f6c1c0802500d2 0x1442f801b0086 0x13b401688b6804f 0x12c01381e314e6))))))) (q (q (q (q (q (q (w 0x664034802b110e 0xdfc02682b5004a 0x6c01080430fb6 0x18a4075885f105e) (w 0x48c1c0800101ae 0x1543a04001800a 0x1413e820d0366 0x12ac04286268043)) (q (w 0x14c01080f7004b 0x8600288190702 0x9e0028381125d 0xe0401380330109) (w 0x84c0124029800a 0x20641c080210052 0x740544021800a 0x1b9434282b30082))) (q (q (w 0x244444863f0e5a 0x23742ed8199008a 0x48c10780111abe 0x6c4708831067e) (w 0x314a008c00510c2 0x22240a089cb00f6 0x237402280690122 0xdfc3ee82b51abe)) (q (w 0x218400d80110086 0x440c88e10042 0x121a000c0050246 0x461c98001028a) (w 0x4440c81450f2d 0x10ec00240018002 0x762c380048023 0x12010ca410009)))) (q (q (q (w 0x164400240259472 0xae49d80048053 0x12016c5ad0009 0x176c002402f8bd6) (w 0x10629580048067 0x12022c7490009 0x16ac00240478702 0x13e4af8004809b)) (q (w 0x12029c0b50009 0x80c00240558162 0x176090800480b3 0x1202fc13b0009) (w 0x294002406182aa 0x19604e800480c7 0x12034c0b90009 0x5c002406b950a))) (q (q (w 0x1be0978004802f 0x17416380c10009 0x15a002c04100d6 0xd4c0314041808e) (w 0x402080ac80bb 0x54128802e8003 0xbc23c823c805f 0xb402380150086)) (q (w 0x4024802d1232 0x566988a168003 0xbe3ca807710bd 0x2020c0bf00b5) (w 0x5c02440438c6a 0x192c0214007800e 0x5c3148874802f 0x10e029881e802f))))) (q (q (q (q (w 0x2052024c62f0001 0x2fc4f14053908a 0x8bc070892f0012 0x11c0268021008a) (w 0x217400d892e808b 0x5d2029c04700a6 0x61c05f880300b6 0x3a44f1801b0712)) (q (w 0x16e4b480e1125e 0x211402881410085 0x11400a805300b6 0x2444b48463008e) (w 0x1165e68065007a 0x3a44f181870081 0x5d4070892f0083 0x11403b8043104e))) (q (q (w 0xf44b4803708a2 0x11c024846300e6 0x12642288e08087 0x12442f801b004d) (w 0x5c021879501d6 0x26c401d80548037 0x4600880330956 0x102013c1750069)) (q (w 0x12ac02a80e109be 0x9c01c804d0042 0xbb401780990022 0x10c47087950036) (w 0x4600b84b5008e 0xdc228862f0089 0x21dc3c18463007a 0x4600b801110ea)))) (q (q (q (w 0x403b807100f2 0x1e4017401786c2 0x600080170022 0x1f240258d9f0025) (w 0x219402e8091002a 0x10b443980050cce 0x213a002c8770856 0x14402807700f2)) (q (w 0x443a87830022 0x11c02b805a8003 0x16008800100e6 0x1403b807900e1) (w 0x6008800100e6 0x6000802d03e1 0xbac02c80250011 0x8c06c40058956))) (q (q (w 0xfc07080050306 0x600080470922 0x18a45ab400593de 0x159404340098002) (w 0x260008009000a 0x2447080010265 0x1562009c01f0023 0x23f40b084a505aa)) (q (w 0xa1407080e90016 0x217c03387950026 0x4400285650322 0x4e00080091152) (w 0x5611c80b303c1 0x5e0148b670055 0x331404b810f0055 0xc0c4cf802a8037)))))) (q (q (q (w 0x1694280800a803f 0x74018801b0ca2 0xd5400f802b0602 0x1194192400b85b6) (w 0x1e54027835505b6 0x44034885f00ce 0x1400480011152 0x1284007401b8026)) (q (w 0x359a007c2d5011a 0x5c0058cc5002a 0x62403e800f0886 0x2241e0801b02ca) (w 0xd540278dff00de 0x217c03387950032 0xbb416d801100d2 0x22a40018243000a))) (q (w 0x402380130012 0x1c03680608007 0x402f80030002 0xa4400340018006) (w 0x24640008003005a 0x34001802d0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h48 h58 h63 h109 h120 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,Z1589,Z2797⟩,⟨⟨(R u7 Z315 7),Z4108,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1102,Z1868,Z3335⟩,⟨Z496,Z1331,Z2255,Z3716⟩,⟨(R u71 Z739 71),Z1446,Z2574,Z3945⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R Z1654 u128 128),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z364 71),(R Z4133 u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1167 71),Z2055,Z3436⟩,⟨Z545,Z1384,Z2274,Z3832⟩,⟨Z785,Z1504,Z2624,Z3963⟩⟩,⟨⟨⟨Z156,(R Z4058 u48 48),Z156,Z156⟩,Z969,Z1758,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z436,(R (R Z4149 u48 48) u120 120),Z436,Z436⟩,Z1201,Z2158,Z3566⟩,⟨Z593,Z1405,Z2368,Z3898⟩,⟨Z806,Z1533,Z2657,Z3981⟩⟩,⟨⟨⟨Z188,Z4077,Z188,Z188⟩,Z1014,Z1842,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z473,Z4165,Z473,Z473⟩,(R u121 Z1271 121),(R Z2221 u123 123),Z3617⟩,⟨Z664,Z1429,Z2474,(R Z3926 u48 48)⟩,⟨Z859,Z1551,Z2687,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z905,Z1597,Z2806⟩,⟨⟨(R u71 Z320 71),Z4112,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1109,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3359⟩,⟨Z503,(R Z1339 u122 122),Z2259,Z3763⟩,⟨(R u71 Z748 71),Z1474,Z2583,Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4043 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R Z1658 u128 128),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z368 71),Z4137,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z3469⟩,⟨Z567,(R Z1392 u123 123),(R u109 (R u101 Z2313 101) 109),Z3861⟩,⟨Z791,Z1510,(R Z2642 u123 123),Z3968⟩⟩,⟨⟨⟨Z160,Z4062,Z160,Z160⟩,Z994,Z1765,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z444,Z4153,Z444,Z444⟩,Z1213,(R Z2167 u122 122),Z3574⟩,⟨Z597,Z1411,(R u109 Z2409 109),Z3904⟩,⟨Z810,Z1537,Z2662,Z3985⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,Z1021,Z1846,Z3277⟩,⟨Z479,(R u121 Z1279 121),Z2227,Z3635⟩,⟨Z690,Z1433,(R Z2485 u128 128),(R Z3932 u120 120)⟩,⟨Z875,Z1555,(R Z2694 u120 120),Z4005⟩⟩⟩,⟨⟨⟨⟨Z35,Z4028,Z35,Z35⟩,Z909,Z1606,(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨⟨(R u71 Z330 71),(R Z4118 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1121,(R u37 (R u7 Z1962 7) 37),Z3384⟩,⟨Z525,(R (R Z1363 u25 25) u59 59),Z2263,Z3789⟩,⟨Z759,(R Z1496 u125 125),(R Z2591 u122 122),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,Z1723,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z387,Z4141,Z387,Z387⟩,Z1187,(R u121 Z2106 121),Z3510⟩,⟨Z572,Z1396,Z2329,Z3868⟩,⟨Z798,Z1514,Z2648,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,Z999,(R (R Z1813 u97 97) u103 103),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z455,(R Z4157 u63 63),Z455,Z455⟩,Z1225,(R (R Z2191 u41 41) u59 59),Z3579⟩,⟨Z605,Z1421,Z2415,Z3910⟩,⟨(R u65 Z843 65),Z1542,Z2666,Z3991⟩⟩,⟨⟨⟨Z267,Z4093,Z267,Z267⟩,Z1032,Z1852,Z3319⟩,⟨Z483,Z1315,Z2238,Z3654⟩,⟨Z701,Z1437,(R u121 Z2523 121),Z3936⟩,⟨Z879,Z1564,Z2755,(R Z4010 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,Z1631,Z2882⟩,⟨⟨(R u7 Z341 7),Z4126,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2011,Z3395⟩,⟨Z538,Z1372,Z2267,Z3826⟩,⟨Z770,Z1500,(R (R Z2616 u49 49) u59 59),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,Z1737,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u65 Z422 65),Z4145,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1195,Z2147,Z3528⟩,⟨Z576,Z1401,(R u109 Z2361 109),Z3892⟩,⟨Z802,Z1527,Z2653,Z3977⟩⟩,⟨⟨⟨Z184,(R Z4072 u48 48),Z184,Z184⟩,Z1006,Z1825,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z467,(R Z4161 u63 63),Z467,Z467⟩,(R Z1234 u120 120),Z2203,Z3613⟩,⟨(R u109 Z635 109),Z1425,Z2462,Z3922⟩,⟨(R u65 Z851 65),Z1546,Z2677,(R Z3995 u120 120)⟩⟩,⟨⟨⟨Z290,Z4103,Z290,Z290⟩,(R (R Z1073 u69 69) u117 117),Z1859,Z3328⟩,⟨Z487,Z1322,Z2251,Z3663⟩,⟨(R u7 Z710 7),Z1441,(R Z2564 u49 49),Z3941⟩,⟨Z894,Z1584,Z2768,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,Z1592,(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨⟨(R u7 Z316 7),Z4109,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1103,Z1869,Z3338⟩,⟨Z497,(R Z1336 u122 122),Z2256,Z3721⟩,⟨(R u71 Z740 71),Z1447,Z2577,Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R Z1655 u128 128),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z365 71),Z4134,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R (R (R Z2058 u102 102) u103 103) u120 120),Z3437⟩,⟨Z546,(R Z1389 u123 123),(R u109 (R u101 Z2304 101) 109),Z3854⟩,⟨Z787,Z1505,Z2626,Z3964⟩⟩,⟨⟨⟨Z157,Z4059,Z157,Z157⟩,Z970,(R (R Z1760 u97 97) u102 102),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z440,(R Z4150 u48 48),Z440,Z440⟩,Z1202,Z2161,Z3568⟩,⟨Z594,Z1406,Z2371,Z3900⟩,⟨Z807,Z1534,Z2658,Z3982⟩⟩,⟨⟨⟨Z189,(R Z4078 u63 63),Z189,Z189⟩,Z1017,Z1843,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z476,(R Z4166 u63 63),Z476,Z476⟩,(R u121 Z1274 121),(R Z2222 u123 123),Z3618⟩,⟨Z670,Z1430,(R Z2482 u128 128),Z3927⟩,⟨Z864,Z1552,Z2688,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,Z1598,Z2810⟩,⟨⟨(R u71 Z321 71),(R Z4113 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1111,(R u37 Z1906 37),Z3372⟩,⟨Z509,(R Z1340 u122 122),Z2260,Z3776⟩,⟨(R u71 Z749 71),Z1475,Z2586,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u37 (R u1 Z1666 1) 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z369 71),Z4138,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),(R u121 (R u109 Z2096 109) 121),Z3501⟩,⟨Z569,(R Z1393 u123 123),(R u109 (R u101 Z2317 101) 109),Z3862⟩,⟨Z794,Z1511,(R Z2644 u123 123),Z3969⟩⟩,⟨⟨⟨Z161,Z4063,Z161,Z161⟩,Z995,Z1773,Z3158⟩,⟨⟨Z452,(R Z4154 u120 120),Z452,Z452⟩,Z1219,(R Z2168 u122 122),Z3575⟩,⟨Z598,Z1412,(R u109 Z2411 109),Z3906⟩,⟨Z811,Z1538,Z2663,Z3987⟩⟩,⟨⟨⟨Z261,Z4087,Z261,Z261⟩,Z1022,Z1847,Z3279⟩,⟨Z480,(R u121 Z1280 121),Z2231,Z3641⟩,⟨Z694,Z1434,(R Z2486 u128 128),Z3933⟩,⟨Z876,Z1556,(R Z2696 u120 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4029,(R u1 Z38 1),(R u1 Z38 1)⟩,Z910,Z1627,(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4120,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z1123,(R u37 (R u7 Z1971 7) 37),Z3385⟩,⟨Z529,(R (R Z1364 u25 25) u59 59),Z2264,Z3791⟩,⟨Z761,(R Z1497 u125 125),(R Z2592 u122 122),(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4049 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,Z1726,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u65 Z415 65),Z4142,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1191,(R u121 (R u109 Z2109 109) 121),Z3512⟩,⟨Z573,Z1397,(R u109 Z2356 109),Z3874⟩,⟨Z799,Z1515,Z2650,Z3974⟩⟩,⟨⟨⟨Z181,Z4068,Z181,Z181⟩,Z1000,(R (R Z1814 u97 97) u103 103),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z456,(R Z4158 u120 120),Z456,Z456⟩,(R Z1230 u120 120),(R (R Z2193 u41 41) u59 59),Z3589⟩,⟨Z626,Z1422,Z2418,Z3916⟩,⟨(R u65 Z845 65),Z1543,Z2667,(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4095 u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1054,Z1854,Z3321⟩,⟨Z484,Z1317,Z2239,Z3656⟩,⟨Z702,Z1438,(R u121 Z2529 121),(R Z3938 u63 63)⟩,⟨Z882,Z1565,Z2757,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4033 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z916,Z1632,Z2883⟩,⟨⟨Z360,Z4128,Z360,Z360⟩,(R u71 Z1161 71),Z2023,Z3397⟩,⟨Z540,Z1373,Z2268,Z3828⟩,⟨Z772,Z1501,(R (R Z2618 u49 49) u59 59),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,Z1752,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z424 65),(R Z4146 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,Z2150,Z3530⟩,⟨Z577,Z1402,(R u109 Z2362 109),Z3895⟩,⟨Z803,Z1530,Z2654,Z3978⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,Z1009,Z1836,Z3257⟩,⟨⟨Z469,(R Z4162 u120 120),Z469,Z469⟩,(R u121 Z1265 121),(R Z2217 u123 123),Z3614⟩,⟨(R Z646 u69 69),Z1426,Z2465,Z3923⟩,⟨(R u65 Z853 65),Z1547,Z2681,Z3996⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4105,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R (R Z1075 u69 69) u117 117),Z1865,Z3330⟩,⟨Z488,Z1325,Z2252,Z3665⟩,⟨Z728,Z1442,Z2568,Z3942⟩,⟨Z895,Z1585,Z2769,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1594,(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4110 u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1106,(R u37 Z1873 37),Z3339⟩,⟨Z499,(R Z1337 u122 122),Z2257,Z3722⟩,⟨(R u71 Z742 71),(R (R Z1469 u25 25) u61 61),Z2579,Z3948⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R Z1656 u128 128),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z366 71),Z4135,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R (R (R Z2060 u102 102) u103 103) u120 120),Z3439⟩,⟨Z547,(R Z1390 u123 123),(R u109 (R u101 Z2307 101) 109),Z3858⟩,⟨Z788,Z1507,Z2627,Z3965⟩⟩,⟨⟨⟨Z158,Z4060,Z158,Z158⟩,Z986,(R (R Z1761 u97 97) u102 102),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z441,(R Z4151 u48 48),Z441,Z441⟩,Z1209,(R Z2164 u122 122),Z3570⟩,⟨Z595,Z1407,Z2374,Z3902⟩,⟨Z808,Z1535,Z2659,Z3983⟩⟩,⟨⟨⟨Z190,Z4079,Z190,Z190⟩,Z1018,Z1844,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z477,(R Z4167 u63 63),Z477,Z477⟩,(R u121 Z1276 121),Z2223,Z3619⟩,⟨Z681,Z1431,Z2483,Z3928⟩,⟨Z865,Z1553,Z2689,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,Z907,Z1600,Z2813⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1112,(R u37 Z1908 37),Z3375⟩,⟨Z512,Z1341,Z2261,Z3783⟩,⟨(R u71 Z751 71),Z1476,(R Z2588 u122 122),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4046 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z370 71),(R Z4139 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,(R u121 Z2100 121),Z3508⟩,⟨Z570,Z1394,(R u109 (R u101 Z2320 101) 109),Z3864⟩,⟨Z795,Z1512,(R Z2646 u123 123),Z3971⟩⟩,⟨⟨⟨Z163,(R Z4064 u63 63),Z163,Z163⟩,Z996,Z1791,(R Z3182 u61 61)⟩,⟨⟨Z453,Z4155,Z453,Z453⟩,Z1220,(R Z2169 u122 122),Z3577⟩,⟨Z599,Z1413,(R u109 Z2412 109),Z3907⟩,⟨(R u1 Z814 1),Z1539,Z2664,Z3988⟩⟩,⟨⟨⟨Z263,(R Z4089 u48 48),Z263,Z263⟩,Z1025,Z1848,Z3282⟩,⟨Z481,Z1288,Z2232,Z3651⟩,⟨Z699,Z1435,(R Z2487 u128 128),Z3934⟩,⟨Z877,Z1558,(R Z2699 u120 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4030 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,Z912,Z1628,Z2867⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,Z1124,(R u37 (R u7 Z1973 7) 37),Z3386⟩,⟨Z531,(R (R Z1365 u25 25) u59 59),Z2265,Z3792⟩,⟨Z764,(R Z1498 u125 125),Z2594,Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4050,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,Z1727,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u65 Z418 65),(R Z4143 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1193,Z2117,Z3514⟩,⟨Z574,Z1399,(R u109 Z2358 109),Z3875⟩,⟨Z800,Z1516,Z2651,Z3975⟩⟩,⟨⟨⟨Z182,Z4070,Z182,Z182⟩,Z1002,(R (R Z1817 u97 97) u103 103),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z458,Z4159,Z458,Z458⟩,(R Z1231 u120 120),(R (R Z2194 u41 41) u59 59),Z3591⟩,⟨Z631,Z1423,(R u109 Z2420 109),Z3917⟩,⟨(R u65 Z847 65),Z1544,Z2675,Z3993⟩⟩,⟨⟨⟨Z285,Z4097,Z285,Z285⟩,Z1060,Z1856,Z3322⟩,⟨Z485,Z1319,Z2243,Z3658⟩,⟨Z703,Z1439,(R (R Z2537 u97 97) u117 117),Z3939⟩,⟨Z891,(R Z1577 u63 63),Z2764,Z4012⟩⟩⟩,⟨⟨⟨⟨Z61,Z4034,Z61,Z61⟩,Z917,Z1633,Z2884⟩,⟨⟨(R u71 Z362 71),(R Z4130 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1163 71),Z2030,Z3432⟩,⟨Z541,Z1378,Z2269,Z3829⟩,⟨Z775,Z1502,(R Z2619 u59 59),Z3961⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,Z964,Z1753,Z3052⟩,⟨⟨(R u65 Z428 65),(R Z4147 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1199,Z2152,Z3531⟩,⟨Z583,Z1403,(R u109 Z2365 109),Z3896⟩,⟨Z804,Z1531,Z2655,(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z186,(R Z4075 u120 120),Z186,Z186⟩,Z1011,Z1839,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z470,(R Z4163 u120 120),Z470,Z470⟩,(R u121 Z1268 121),(R Z2219 u123 123),Z3615⟩,⟨Z652,Z1427,Z2466,Z3924⟩,⟨(R u65 Z854 65),Z1549,Z2682,Z3997⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4106,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1076,Z1866,Z3331⟩,⟨Z490,Z1326,Z2253,Z3670⟩,⟨(R u71 Z733 71),Z1443,Z2571,Z3943⟩,⟨Z897,Z1586,Z2771,(R Z4016 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1595,(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨⟨(R u71 Z319 71),Z4111,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1107,(R u37 Z1880 37),Z3341⟩,⟨Z500,(R Z1338 u122 122),Z2258,Z3724⟩,⟨(R u71 Z745 71),(R (R Z1470 u25 25) u61 61),Z2580,Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R Z1657 u128 128),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z367 71),(R Z4136 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),(R (R (R Z2061 u102 102) u103 103) u120 120),Z3463⟩,⟨Z555,(R Z1391 u123 123),(R u109 (R u101 Z2311 101) 109),Z3860⟩,⟨Z790,Z1508,(R Z2641 u123 123),Z3966⟩⟩,⟨⟨⟨Z159,(R Z4061 u120 120),Z159,Z159⟩,Z992,(R (R Z1763 u97 97) u102 102),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z443,(R (R Z4152 u48 48) u63 63),Z443,Z443⟩,Z1210,(R Z2166 u122 122),Z3572⟩,⟨Z596,Z1408,Z2382,Z3903⟩,⟨Z809,Z1536,Z2660,Z3984⟩⟩,⟨⟨⟨Z191,Z4081,Z191,Z191⟩,Z1020,Z1845,Z3275⟩,⟨Z478,(R u121 Z1277 121),Z2225,Z3620⟩,⟨Z684,Z1432,(R Z2484 u128 128),Z3930⟩,⟨Z866,Z1554,Z2693,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4027 u48 48),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z908,Z1603,Z2850⟩,⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1120,(R u37 Z1912 37),Z3382⟩,⟨Z522,Z1358,Z2262,Z3784⟩,⟨Z758,(R Z1495 u125 125),(R Z2589 u122 122),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,Z1712,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z386,(R Z4140 u48 48),Z386,Z386⟩,Z1183,(R u121 (R u109 Z2102 109) 121),Z3509⟩,⟨Z571,Z1395,(R (R u109 Z2325 109) u125 125),Z3866⟩,⟨Z797,Z1513,Z2647,Z3972⟩⟩,⟨⟨⟨Z178,Z4065,Z178,Z178⟩,Z997,Z1799,Z3204⟩,⟨⟨Z454,Z4156,Z454,Z454⟩,Z1222,Z2170,Z3578⟩,⟨Z602,Z1414,Z2414,Z3908⟩,⟨(R u65 Z840 65),Z1541,Z2665,Z3990⟩⟩,⟨⟨⟨Z264,Z4091,Z264,Z264⟩,Z1028,Z1850,(R (R Z3285 u48 48) u63 63)⟩,⟨Z482,(R Z1309 u25 25),Z2233,Z3652⟩,⟨Z700,Z1436,(R u121 Z2516 121),Z3935⟩,⟨Z878,Z1559,Z2753,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4031,(R u1 Z43 1),(R u1 Z43 1)⟩,Z913,Z1629,Z2881⟩,⟨⟨(R u7 Z335 7),(R Z4124 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1128,(R u37 (R u7 Z1974 7) 37),Z3390⟩,⟨Z535,(R Z1366 u59 59),Z2266,Z3823⟩,⟨Z769,(R Z1499 u125 125),(R (R Z2615 u49 49) u59 59),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4051,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,Z1728,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u65 Z421 65),Z4144,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1194,Z2145,Z3515⟩,⟨Z575,Z1400,(R u109 Z2359 109),Z3881⟩,⟨Z801,Z1517,Z2652,(R Z3976 u120 120)⟩⟩,⟨⟨⟨Z183,Z4071,Z183,Z183⟩,Z1003,Z1818,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,(R Z1232 u120 120),(R Z2195 u59 59),Z3610⟩,⟨(R u109 Z632 109),Z1424,(R u109 Z2424 109),Z3921⟩,⟨(R u65 Z849 65),Z1545,Z2676,Z3994⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,(R (R Z1072 u69 69) u117 117),Z1858,Z3327⟩,⟨Z486,Z1320,Z2250,Z3660⟩,⟨Z704,Z1440,Z2541,Z3940⟩,⟨Z892,Z1583,Z2766,(R Z4013 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4035,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,Z1634,Z2885⟩,⟨⟨(R u71 Z363 71),Z4132,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1165 71),(R Z2033 u48 48),Z3434⟩,⟨Z544,Z1381,Z2271,Z3830⟩,⟨(R Z780 u48 48),Z1503,Z2621,Z3962⟩⟩,⟨⟨⟨Z155,Z4057,Z155,Z155⟩,Z966,Z1754,(R Z3077 u59 59)⟩,⟨⟨(R u65 Z430 65),(R Z4148 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1200,Z2156,Z3564⟩,⟨Z584,Z1404,Z2367,Z3897⟩,⟨Z805,Z1532,Z2656,Z3980⟩⟩,⟨⟨⟨Z187,Z4076,Z187,Z187⟩,Z1012,Z1840,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z472,(R (R Z4164 u63 63) u120 120),Z472,Z472⟩,(R u121 Z1270 121),(R Z2220 u123 123),Z3616⟩,⟨Z653,Z1428,Z2468,(R Z3925 u48 48)⟩,⟨(R u65 Z856 65),Z1550,Z2683,(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4107 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1098,Z1867,Z3333⟩,⟨Z493,Z1328,Z2254,Z3696⟩,⟨(R u71 Z736 71),Z1445,Z2573,Z3944⟩,⟨Z899,Z1588,Z2772,Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
