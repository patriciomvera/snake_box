import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s1569687 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1396149973103820838) (lf 1612349146718289990) (lf 3408241)) (node (lf 117108257235091) (lf 70922862469153) (lf 909419) (lf 117108257235091)) (node (lf 53330676293663) (lf 62128917192777) (lf 1720445434587758654) (lf 53330676293663)) (node (lf 10994736874783114616866) (lf 68725987057749) (lf 3408183) (lf 10994736874783114616866))) (node (node (lf 40133852209157) (lf 94905178124558541550665754) (lf 132506789388489) (lf 3539325)) (node (lf 84628054144109948558278664) (lf 46734143692805) (lf 111225898279995991730552880) (lf 84628054144109948558278664)) (node (lf 123708011454621) (lf 745555) (lf 141304224686305) (lf 123708011454621)) (node (lf 7449485359) (lf 139103322218653) (lf 3506497) (lf 7449485359))) (node (node (lf 95118293049477) (lf 11658900734477227884572) (lf 1941613) (lf 138548666662936)) (node (lf 102814874558611) (lf 1646665) (lf 811091) (lf 102814874558611)) (node (lf 10773096719422698307588) (lf 6375923735) (lf 3482023) (lf 10773096719422698307588)) (node (lf 35737416605737) (lf 106390194929471084095537232) (lf 3342673) (lf 35737416605737))) (node (node (lf 11879456905) (lf 532543) (lf 139104396091621) (lf 1736788)) (node (lf 8117414157133615890572) (lf 5436448837) (lf 1007707) (lf 8117414157133615890572)) (node (lf 22542605918217) (lf 123709622493385) (lf 3195163) (lf 22542605918217)) (node (lf 106114751766673) (lf 876643) (lf 3490145) (lf 106114751766673)))) (node (node (node (lf 10872832132) (lf 1396149972701069334) (lf 1908841) (lf 3506547)) (node (lf 117108257235077) (lf 96718788228421268019740704) (lf 16108085422) (lf 117108257235077)) (node (lf 53330676293661) (lf 12396716465226405969936) (lf 8658067569) (lf 53330676293661)) (node (lf 129205167022243) (lf 68725718556701) (lf 3522871) (lf 129205167022243))) (node (node (lf 9740205152083120300036) (lf 855787295844155546) (lf 128108474212521) (lf 3441023)) (node (lf 84628054252200188107194376) (lf 11953940561512800755716) (lf 141303419117745) (lf 84628054252200188107194376)) (node (lf 7084274890716363292816) (lf 64327672045589) (lf 17248821441) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 139103053652125) (lf 3375433) (lf 12819243183))) (node (node (lf 1302673) (lf 103916399599773) (lf 68727060930661) (lf 123155772080156)) (node (lf 51131384569877) (lf 99135754527523827993837576) (lf 8389566565) (lf 51131384569877)) (node (lf 125905692598437) (lf 1540282755513368598) (lf 3326217) (lf 125905692598437)) (node (lf 62126769446953) (lf 123710025212065) (lf 3473749) (lf 62126769446953))) (node (node (lf 14027202705) (lf 516155) (lf 139104396091565) (lf 2064508)) (node (lf 4228112407) (lf 7315628109) (lf 114852675792889672658419804) (lf 4228112407)) (node (lf 89464347826477860678565896) (lf 119311307448473) (lf 3309861) (lf 89464347826477860678565896)) (node (lf 132504104607913) (lf 107598678076773038304280644) (lf 3391845) (lf 132504104607913)))) (node (node (node (lf 10000343173) (lf 3825541145) (lf 7584161865) (lf 3187075)) (node (lf 2080579607) (lf 9445602264933595545760) (lf 62129856946225) (lf 2080579607)) (node (lf 87045020344130017658339344) (lf 132505178546321) (lf 8657969217) (lf 87045020344130017658339344)) (node (lf 103915728511141) (lf 139103053766869) (lf 3195197) (lf 103915728511141))) (node (node (lf 110511187435657) (lf 35738222026781) (lf 15638012073) (lf 92369177608216)) (node (lf 7969822190145161576596) (lf 117111478853765) (lf 9445818463007429755056) (lf 7969822190145161576596)) (node (lf 6644097059) (lf 102762974708232082422267924) (lf 3195139) (lf 6644097059)) (node (lf 12819226791) (lf 794719) (lf 3539273) (lf 12819226791))) (node (node (lf 2214731785) (lf 139101174472877) (lf 68726792429645) (lf 123156577386536)) (node (lf 86322065875085) (lf 128107132035209) (lf 2105529) (lf 86322065875085)) (node (lf 3154452519) (lf 5973385241) (lf 3244303) (lf 3154452519)) (node (lf 91882494582086001678942224) (lf 141302345375905) (lf 3424599) (lf 91882494582086001678942224))) (node (node (lf 10403111059) (lf 516127) (lf 130307497500845) (lf 131954818023496)) (node (lf 14966595743) (lf 14832738501) (lf 140754468831420) (lf 14966595743)) (node (lf 8560118009301034123428) (lf 15101272217) (lf 3457321) (lf 8560118009301034123428)) (node (lf 483379) (lf 107598678076773038304034852) (lf 3408231) (lf 483379)))) (node (node (node (lf 13221666949) (lf 12416524441) (lf 62129454227497) (lf 3416479)) (node (lf 1253401) (lf 1613893) (lf 62129454063665) (lf 1253401)) (node (lf 123708011454623) (lf 1080987069898653840) (lf 70926084087873) (lf 123708011454623)) (node (lf 8707709976289488486540) (lf 139103322218709) (lf 3375425) (lf 8707709976289488486540))) (node (node (lf 900803498022609028) (lf 68723570860061) (lf 109412288176133265261609002) (lf 116558433779736)) (node (lf 32437673631771) (lf 954875284611965060) (lf 958515) (lf 32437673631771)) (node (lf 55528088969251) (lf 120960776315028) (lf 3293443) (lf 55528088969251)) (node (lf 1450033) (lf 778271) (lf 3260747) (lf 1450033))) (node (node (lf 5436088337) (lf 1564735) (lf 132507057873069) (lf 102266124582956)) (node (lf 6936696433977169445004) (lf 876635) (lf 1024123) (lf 6936696433977169445004)) (node (lf 385063) (lf 53332287332425) (lf 3408153) (lf 385063)) (node (lf 106114751783081) (lf 9445746396616225063072) (lf 3318163) (lf 106114751783081))) (node (node (lf 15944596496389) (lf 105015844126878) (lf 7584211051) (lf 138553498501216)) (node (lf 14966841503) (lf 14832738445) (lf 8657952831) (lf 14966841503)) (node (lf 8560118009301034107016) (lf 1810525) (lf 3309867) (lf 8560118009301034107016)) (node (lf 3959840787) (lf 129757943210148) (lf 3539303) (lf 3959840787))))) (node (node (node (node (lf 1204357) (lf 1396149973103820822) (lf 1612349146718289958) (lf 3457393)) (node (lf 117108525670547) (lf 96716463925156082222497824) (lf 7449960495) (lf 117108525670547)) (node (lf 35736342732825) (lf 62127843385361) (lf 1720445433782452286) (lf 35736342732825)) (node (lf 102815948431523) (lf 53332555767837) (lf 3424567) (lf 102815948431523))) (node (node (lf 22541666230281) (lf 94905178124557991190806554) (lf 132506789388457) (lf 3359103)) (node (lf 84628054252200188107210772) (lf 55530236715013) (lf 111225898279994892218925104) (lf 84628054252200188107210772)) (node (lf 106113677861009) (lf 679955) (lf 141304224555201) (lf 106113677861009)) (node (lf 7449468971) (lf 139103053717709) (lf 3522881) (lf 7449468971))) (node (node (lf 112711552966797) (lf 106115557187757) (lf 62129722712165) (lf 94568469331996)) (node (lf 120409073885339) (lf 44535120453701) (lf 811059) (lf 120409073885339)) (node (lf 95119098552483) (lf 1540282755513466950) (lf 3514795) (lf 95119098552483)) (node (lf 62125695672361) (lf 106390194929471084095537184) (lf 3375445) (lf 62125695672361))) (node (node (lf 14026940553) (lf 4362592303) (lf 132507057823949) (lf 1835104)) (node (lf 1302559) (lf 6241787981) (lf 1007675) (lf 1302559)) (node (lf 89464347826477860678582308) (lf 15101272277) (lf 3391773) (lf 89464347826477860678582308)) (node (lf 132504104607917) (lf 811043) (lf 3514795) (lf 132504104607917)))) (node (node (node (lf 2483101701) (lf 1515577) (lf 7584161893) (lf 3539315)) (node (lf 954846693886673028) (lf 96718788228420168508112928) (lf 16040935598) (lf 954846693886673028)) (node (lf 35736342700049) (lf 132506252353741) (lf 8658067553) (lf 35736342700049)) (node (lf 33538393350181) (lf 123709890978005) (lf 3391803) (lf 33538393350181))) (node (node (lf 92919001325701) (lf 103366643761306) (lf 16175145161) (lf 3473791)) (node (lf 101715631349909) (lf 117111747322053) (lf 9445818464107210014928) (lf 101715631349909)) (node (lf 8265006124671624741008) (lf 102762974726248130400632900) (lf 141303419248833) (lf 8265006124671624741008)) (node (lf 16040468655) (lf 1826911) (lf 3408201) (lf 16040468655))) (node (node (lf 1433745) (lf 139100906021037) (lf 62129722662957) (lf 94569274638376)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877768) (lf 8389566549) (lf 85837127663781805736280084)) (node (lf 125905424130181) (lf 1777753) (lf 3195149) (lf 125905424130181)) (node (lf 62125695639569) (lf 141302345490641) (lf 3490133) (lf 62125695639569))) (node (node (lf 7674638256168252833928) (lf 4228341807) (lf 132507057627309) (lf 116561118134336)) (node (lf 10805829787) (lf 14027432133) (lf 114852675792889672658419772) (lf 10805829787)) (node (lf 101716168335497) (lf 14564368537) (lf 3375401) (lf 101716168335497)) (node (lf 132503030800529) (lf 107598678076773038304280612) (lf 3457381) (lf 132503030800529)))) (node (node (node (lf 11074084997) (lf 35737953443865) (lf 7584161833) (lf 3219847)) (node (lf 204823) (lf 9445602264933595480224) (lf 62129856913457) (lf 204823)) (node (lf 87046200935750735069642768) (lf 132506252353681) (lf 8657838145) (lf 87046200935750735069642768)) (node (lf 130303739076749) (lf 121510733455517) (lf 3277117) (lf 130303739076749))) (node (node (lf 110512261177481) (lf 68723839311931) (lf 1925227) (lf 1245208)) (node (lf 7969822186296669536392) (lf 125907571875973) (lf 1007733) (lf 7969822186296669536392)) (node (lf 11208532131) (lf 102762974726248130400518164) (lf 3227907) (lf 11208532131)) (node (lf 16040452263) (lf 6510338079) (lf 3162443) (lf 16040452263))) (node (node (lf 3288473609) (lf 139101174472861) (lf 68726792429613) (lf 125355600674856)) (node (lf 121506572230805) (lf 1044953874766045380) (lf 1908953) (lf 121506572230805)) (node (lf 3154452519) (lf 6510288969) (lf 3293455) (lf 3154452519)) (node (lf 97318524526761) (lf 9445746397716005191888) (lf 3473751) (lf 97318524526761))) (node (node (lf 1220629) (lf 106115691405487) (lf 139104127393965) (lf 138551887888456)) (node (lf 10671579287) (lf 15906480325) (lf 140754468700348) (lf 10671579287)) (node (lf 8560081976655523119240) (lf 14564270233) (lf 3522857) (lf 8560081976655523119240)) (node (lf 417827) (lf 130307766132933) (lf 3424615) (lf 417827)))) (node (node (node (lf 13221798021) (lf 105565532782744) (lf 57731139051561) (lf 3441021)) (node (lf 31337759301653) (lf 46734412161093) (lf 111225898279995991999184976) (lf 31337759301653)) (node (lf 88521223381137) (lf 696403) (lf 17249050865) (lf 88521223381137)) (node (lf 8707709974640019669132) (lf 123709890928797) (lf 3408193) (lf 8707709974640019669132))) (node (node (lf 900812294115631236) (lf 35738221912093) (lf 16040960235) (lf 123155503644696)) (node (lf 32437539397651) (lf 1026932878649892996) (lf 1007715) (lf 32437539397651)) (node (lf 55528357404707) (lf 118761551593620) (lf 3326211) (lf 55528357404707)) (node (lf 35737416622121) (lf 14967062686) (lf 3342667) (lf 35737416622121))) (node (node (lf 5436219409) (lf 4362592315) (lf 139104127639781) (lf 1523770)) (node (lf 8117414157133615939732) (lf 181426532859980) (lf 8389615723) (lf 8117414157133615939732)) (node (lf 11678318759) (lf 53332287332377) (lf 3424537) (lf 11678318759)) (node (lf 106114751766697) (lf 827491) (lf 3375457) (lf 106114751766697))) (node (node (lf 46731190542357) (lf 1581121) (lf 7584211051) (lf 131956697071716)) (node (lf 1318945) (lf 15906480269) (lf 8255299679) (lf 1318945)) (node (lf 32438747504683) (lf 53332555817045) (lf 3178801) (lf 32438747504683)) (node (lf 4228325415) (lf 127558718357668) (lf 3391851) (lf 4228325415))))) (node (node (node (node (lf 1335429) (lf 1396146674166186006) (lf 1612345847780524070) (lf 3482023)) (node (lf 86321931657349) (lf 96718788228421268288241712) (lf 909359) (lf 86321931657349)) (node (lf 53328528777241) (lf 62128917192721) (lf 1720442135247568958) (lf 53328528777241)) (node (lf 129204227498147) (lf 68725987057693) (lf 3473719) (lf 129204227498147))) (node (node (lf 40133852274697) (lf 104466222637226) (lf 15638241481) (lf 3383707)) (node (lf 84628054252196339615170568) (lf 55531042086981) (lf 132507192107217) (lf 84628054252196339615170568)) (node (lf 123708011454617) (lf 1744981) (lf 17248952545) (lf 123708011454617)) (node (lf 7449600047) (lf 121510330736797) (lf 3547567) (lf 7449600047))) (node (node (lf 918820095555379332) (lf 106115557187741) (lf 68727060930667) (lf 1277980)) (node (lf 1286173) (lf 44535120437257) (lf 679987) (lf 1286173)) (node (lf 125905424130211) (lf 1540282755513466902) (lf 3547567) (lf 125905424130211)) (node (lf 62126769446957) (lf 106390194929471083827036192) (lf 3391829) (lf 62126769446957))) (node (node (lf 11879587985) (lf 4362592287) (lf 132507057823917) (lf 1867876)) (node (lf 6375612447) (lf 6241755205) (lf 2072701) (lf 6375612447)) (node (lf 89464347826474012186542088) (lf 123709622493337) (lf 3522845) (lf 89464347826474012186542088)) (node (lf 132503030833297) (lf 1876069) (lf 3539297) (lf 132503030833297)))) (node (node (node (lf 4630585349) (lf 4362543145) (lf 7047258185) (lf 3252619)) (node (lf 1237015) (lf 7121298999747529801888) (lf 1974385) (lf 1237015)) (node (lf 53328528744465) (lf 132506252353737) (lf 8658067521) (lf 53328528744465)) (node (lf 97318390292645) (lf 139103322218715) (lf 3506491) (lf 97318390292645))) (node (node (lf 110511187370117) (lf 1548349) (lf 16175145129) (lf 3506559)) (node (lf 101715094446217) (lf 125907840344261) (lf 9445818464107210014896) (lf 101715094446217)) (node (lf 1335331) (lf 102762089264516544363790356) (lf 1157563658807279808) (lf 1335331)) (node (lf 12819226795) (lf 6510338139) (lf 3457353) (lf 12819226795))) (node (node (lf 1433759) (lf 139100906021021) (lf 68727060930637) (lf 1376296)) (node (lf 85837127663781805736230924) (lf 119310502109321) (lf 7852564565) (lf 85837127663781805736230924)) (node (lf 1368103) (lf 6510288981) (lf 3162383) (lf 1368103)) (node (lf 62126769446929) (lf 141302345474257) (lf 3359063) (lf 62126769446929))) (node (node (lf 1204243) (lf 4228341791) (lf 139104127590605) (lf 125357211287616)) (node (lf 10805829783) (lf 14832771277) (lf 114852675792889672658288700) (lf 10805829783)) (node (lf 101716168319113) (lf 15101272265) (lf 3408169) (lf 101716168319113)) (node (lf 7084346957107568115856) (lf 107598382910851810972958756) (lf 3506533) (lf 7084346957107568115856)))) (node (node (node (lf 13221568645) (lf 12953526441) (lf 7047028777) (lf 3375485)) (node (lf 188435) (lf 9445602264933327044768) (lf 62129856716849) (lf 188435)) (node (lf 106113677910173) (lf 1008921229187940496) (lf 70926889525345) (lf 106113677910173)) (node (lf 6936768500368374268044) (lf 139103053766813) (lf 3326269) (lf 6936768500368374268044))) (node (node (lf 110512261243017) (lf 33539064438813) (lf 7449976939) (lf 105563317338136)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 958563) (lf 7969822190145161576584)) (node (lf 93469629776035) (lf 121510330671253) (lf 3252619) (lf 93469629776035)) (node (lf 16040583343) (lf 778331) (lf 3195211) (lf 16040583343))) (node (node (lf 5435957257) (lf 139100905906333) (lf 132507057873125) (lf 131952670539816)) (node (lf 121506572230797) (lf 1044953874296242312) (lf 1777849) (lf 121506572230797)) (node (lf 335911) (lf 6510288921) (lf 3326223) (lf 335911)) (node (lf 106114751783085) (lf 9445746397716005191840) (lf 3490135) (lf 106114751783085))) (node (node (lf 46730922074131) (lf 106115691405471) (lf 9298226494919463764140) (lf 123159530176596)) (node (lf 12819095707) (lf 13758931085) (lf 1153060608667254972) (lf 12819095707)) (node (lf 8560118005452542083208) (lf 14967087323) (lf 3195179) (lf 8560118005452542083208)) (node (lf 417811) (lf 130307497435301) (lf 3457383) (lf 417811)))) (node (node (node (lf 1122313) (lf 1531963) (lf 62129453998121) (lf 3473789)) (node (lf 31338296188951) (lf 55530505183301) (lf 111225898279995991999184944) (lf 31338296188951)) (node (lf 123705863938201) (lf 6107603027) (lf 17249050849) (lf 123705863938201)) (node (lf 8707709976289488437388) (lf 139103322218701) (lf 3440961) (lf 8707709976289488437388))) (node (node (lf 9887797121270329483268) (lf 68723839311917) (lf 15906726059) (lf 125354526933016)) (node (lf 10404368998033204142098) (lf 1026937276964839556) (lf 1007699) (lf 10404368998033204142098)) (node (lf 55528357437477) (lf 120960574849172) (lf 3350935) (lf 55528357437477)) (node (lf 62125695688745) (lf 1843297) (lf 3178833) (lf 62125695688745))) (node (node (lf 9731940489) (lf 35738356244527) (lf 130307900350637) (lf 1572928)) (node (lf 8117414157133615939724) (lf 1925325) (lf 8389615675) (lf 8117414157133615939724)) (node (lf 11678310562) (lf 48933972287513) (lf 3490073) (lf 11678310562)) (node (lf 97318390276241) (lf 7181475939) (lf 3408225) (lf 97318390276241))) (node (node (lf 46730922074117) (lf 35738356228145) (lf 925807) (lf 138554572243056)) (node (lf 35736342749213) (lf 1712209) (lf 1720445434587889758) (lf 35736342749213)) (node (lf 32438613270563) (lf 68725718605909) (lf 3309873) (lf 32438613270563)) (node (lf 3825524759) (lf 129757741613220) (lf 3285391) (lf 3825524759))))) (node (node (node (node (lf 1335443) (lf 1396149973103722518) (lf 1612349146718060582) (lf 3391859)) (node (lf 117108525703317) (lf 96718788228421268288241696) (lf 16108085482) (lf 117108525703317)) (node (lf 35736342732817) (lf 12396644407632368042000) (lf 2105473) (lf 35736342732817)) (node (lf 129205167038635) (lf 68725718556749) (lf 3506487) (lf 129205167038635))) (node (node (lf 40134926082057) (lf 104466222637210) (lf 15638241449) (lf 3408255)) (node (lf 84628054252200188107210760) (lf 55531042021381) (lf 132507057856689) (lf 84628054252200188107210760)) (node (lf 123708011454609) (lf 51132995624981) (lf 17248952513) (lf 123708011454609)) (node (lf 11879702699) (lf 139103053717661) (lf 3227973) (lf 11879702699))) (node (node (lf 148437157003280) (lf 139101174472891) (lf 68726792478821) (lf 102265050841116)) (node (lf 33537319477269) (lf 99135754527527676485877828) (lf 13651140117477859147826) (lf 33537319477269)) (node (lf 125905692565667) (lf 1540279456575832086) (lf 3178761) (lf 125905692565667)) (node (lf 35737416572945) (lf 106390194929469984315408416) (lf 3424597) (lf 35737416572945))) (node (node (lf 14027071633) (lf 4228341791) (lf 139104396091597) (lf 1966192)) (node (lf 4228112411) (lf 5167947789) (lf 68726792364093) (lf 4228112411)) (node (lf 89464347826477860678582280) (lf 14564368585) (lf 3178785) (lf 89464347826477860678582280)) (node (lf 106114751733905) (lf 57731139018789) (lf 3375461) (lf 106114751733905)))) (node (node (node (lf 4630618117) (lf 4362543129) (lf 7047258153) (lf 3449251)) (node (lf 2080579607) (lf 9445602264933595545776) (lf 62129856946257) (lf 2080579607)) (node (lf 53330676293657) (lf 123709085524113) (lf 8657969249) (lf 53330676293657)) (node (lf 130303739125901) (lf 123709890977949) (lf 3522875) (lf 130303739125901))) (node (node (lf 110512261111941) (lf 35738222026797) (lf 132506789159081) (lf 3539327)) (node (lf 101715631349897) (lf 125908377215173) (lf 9445818464106941382832) (lf 101715631349897)) (node (lf 2885984291) (lf 102762974726248130400632852) (lf 3187075) (lf 2885984291)) (node (lf 16040452267) (lf 6510338139) (lf 3490121) (lf 16040452267))) (node (node (lf 11678236816) (lf 106115557073053) (lf 68727060930605) (lf 109962437656616)) (node (lf 88521223397525) (lf 119311039013001) (lf 2105561) (lf 88521223397525)) (node (lf 2751782947) (lf 5973385289) (lf 3211535) (lf 2751782947)) (node (lf 91880723694654925561987088) (lf 123709622460577) (lf 3408215) (lf 91880723694654925561987088))) (node (node (lf 10134659219) (lf 516143) (lf 139104127590573) (lf 123158724870216)) (node (lf 12819112095) (lf 15906513101) (lf 140754468831452) (lf 12819112095)) (node (lf 101716705222793) (lf 123709622395033) (lf 3424553) (lf 101716705222793)) (node (lf 8855301943827497320592) (lf 107598678058756990325784612) (lf 3359079) (lf 8855301943827497320592)))) (node (node (node (lf 13221601413) (lf 12953526425) (lf 62129454227529) (lf 3391869)) (node (lf 10604437650) (lf 9445602263833815416992) (lf 62129722499121) (lf 10604437650)) (node (lf 106113677910169) (lf 1080978823225868432) (lf 70926889525313) (lf 106113677910169)) (node (lf 8707709976289488486564) (lf 123709890928845) (lf 3350935) (lf 8707709976289488486564))) (node (node (lf 756688309946753156) (lf 68723570860077) (lf 7315742763) (lf 109961363914776)) (node (lf 7969822190145161560200) (lf 125908377182341) (lf 958547) (lf 7969822190145161560200)) (node (lf 1351717) (lf 120960776315076) (lf 3285391) (lf 1351717)) (node (lf 8781505959783715651750) (lf 6376087583) (lf 3244363) (lf 8781505959783715651750))) (node (node (lf 3288604689) (lf 864795044787617948) (lf 139104396091627) (lf 1409068)) (node (lf 103914654638229) (lf 1044953874766045320) (lf 140753059381432) (lf 103914654638229)) (node (lf 319523) (lf 5973286937) (lf 3375385) (lf 319523)) (node (lf 132503030849709) (lf 9445746397715736690848) (lf 3539287) (lf 132503030849709))) (node (node (lf 46731190509587) (lf 105565935485086) (lf 1957999) (lf 131956428636256)) (node (lf 12819095703) (lf 15906611405) (lf 139104060407996) (lf 12819095703)) (node (lf 8560118009301034123400) (lf 122060556427418) (lf 3260715) (lf 8560118009301034123400)) (node (lf 3959840803) (lf 129757943210180) (lf 3506535) (lf 3959840803)))) (node (node (node (lf 22541666164741) (lf 94905178124558541550665770) (lf 16175145189) (lf 3506557)) (node (lf 31338296188949) (lf 55531042054213) (lf 111225898279995991998988336) (lf 31338296188949)) (node (lf 106113677893777) (lf 5704933395) (lf 17249050817) (lf 106113677893777)) (node (lf 1433647) (lf 123709890863261) (lf 3473729) (lf 1433647))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 130857723322538) (lf 131951596797976)) (node (lf 102815008792731) (lf 598087) (lf 1007667) (lf 102815008792731)) (node (lf 55528088969221) (lf 990910679573102740) (lf 3449251) (lf 55528088969221)) (node (lf 62126769446959) (lf 53332690051153) (lf 3211601) (lf 62126769446959))) (node (node (lf 10805715081) (lf 4362592315) (lf 139104127639725) (lf 1638472)) (node (lf 8117414155484147122316) (lf 15705260236) (lf 1007723) (lf 8117414155484147122316)) (node (lf 1384489) (lf 53332287234073) (lf 3522841) (lf 1384489)) (node (lf 132503030833321) (lf 6778806307) (lf 3440993) (lf 132503030833321))) (node (node (lf 86321931657363) (lf 35738222010417) (lf 7584210991) (lf 86321931657363)) (node (lf 35736342749209) (lf 62128917192781) (lf 1720445434587889726) (lf 35736342749209)) (node (lf 10994520702001000833058) (lf 53332555767885) (lf 3359031) (lf 10994520702001000833058)) (node (lf 4228276247) (lf 1062977070777794724) (lf 3375473) (lf 4228276247))))))
set_option maxRecDepth 524288 in
private def p1569687 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfaa324c10f02061922300c60109391dbe1ad807b07060cba3b6c4e30de51dae27186188ed3043c331465989fa1aa41a1464786f60dfc16d463189c6097c14286230c3311f427f461382aa0f6c2024611804604340544165803e0592305c4e30c161cc22d8c5730b61182e2c186290de505460a8847f04021aac27f46098392199a303c1f10e61181617f86c88af300042bc81808c0715fc38a45b9838216e229ac6b709fd05ee0bd85348bc70834107863083bb0774321822f0c8d17661fd83f905e60ae20eec23104761962079c13d02d101c60798071012d074e0ee81d283ab090c0ea81e10b6b09d402780bf0451165e0cc845905bd14ee2cb853a8b2b165c2ca45498b2e1522023c5d9008d00062ec80008b4b184c2da45318c2614c22c8c6130b21152e309854a8a9b18442a645738b4a15ca2a8c6190aa110e630c84388b1718642c545d58bc617522d7c5e30b5d17ee30286028beb18142fa45ad8c0a16b2263c609098d154e30584c68aa3181c26344398bf610e2023c553008d15362a680468a73154402340018a72000229dc53b00011cee14d873a85870d4c161471383c21c4a39fc4cd0e7d1b5e1a886d68e43133439044a38a32128a385c50f0e151c462858710805b0da401646fb83e21bea17dc21705f51cd629287348ecf11f43b2c3db08051b5e18d8093068914c62988000830b06140cb458f815a01aa0f2c5a50b1d019603286d683af07940eb804e8ec7060c11242f985ee0be40cc46fd8dfa13b23b0c3b9076a1b222b3c567008d0b0e1e082c30685044602381110acf153430885668ebf05241ff40498096012413c475d82aa11f4203475b89b213b23acc44109d11c4e02481270e26090c14b475789b214023aac31b065d1d4e23b84ae8ea312bc25882f708760b7a176c2f105da0b4a3a7c29905a51d3618d83468e1b00bc386474b82960fe23a4c143030606521d6c321075a0d0a306c4d90a1614022d3c60d0b4d1d1e16383430b9a16a23a2c093020a0d142e8c3c30a7f14fc2e847438bde18522ddc42d0a36135a16dc5bb05b51d061ed840f0e1e1c941f543a7874e0ce239fc31b069e0a7c19885eb07d11cf61b98431006a0b5239dc41105421ce4202840102ae11e4347473987c20f8c347473789960e04197473588560db426b4733897a0cba391c29f0e451bf637e832e8e63024c101472f857e10122bdc1e103aa013a0e7c1cf0af6011a307c465083e0fe22afc4c9089213aa2adc60f0ab515162a2855e8a9f153c0234571857e0f6c20045418a8215c2396c0470b7a18442a646938d2605a22b7c60f0add1cae36083c68d271a4c2b7472986020f1a393c2310e4d16de2db82da8e4f040c14347258bd215b2391c3db07d11c8614f841707e11c7e14f86d48e3b05241fc471b86ba009c05445b9845e0a1229bc2db0a6e16e238cc043033915762f1855c8e2f1a4c2ad42b7856e052c0ba83f907f60bcc00a82b88e2b055410047138096078413c82948e23132c26c83b10702140437484ec8db7132436d470f881e05540b1462584c21444142433f87320d8c19f45cd8c4a1732386c14b02e90ade0a582b707f516ce04083388a5714ac09283d885630984142402d805a0ac416a452f8a5e16cc16d470b88fa0ec428144a3839a0c14251470989b213aa343c26108fa104c343405380a60144144470786360d12382c2c900aa0b1a02ec05d00711c0e271821e8e0312fc28046ff836606ac0bb46fd8c36171e30785c68df709a410145218a42177a37cc2af07ed1bde23e849a8b6b16d416d46f5830608aa13ac27304e91bce1d8850083a7074c02746f1849a13ca377c21908621b92376c3a70dd7094c279436f861a0dbc1ec46e98d6e1852373c177026605e2372c37309ad1b8e33084cd0cc91b8623783f88ac718642b1412988c20fe2078c3d307b203c409446df85e60bc427746dd86e21b4236dc4d908a613aa36cc2af07f50bee0928371016901160ca819705f6011213ac275009d17ae2f586050b911b5e0d480ef009d15962a285648c0318042f4c6190bd1177e23484f08a7f14fc2ef46d586360cc22b0c6130ac115d630985748da70c3416b46d18a3a135a367c51f09ad17f618683d88aef17f42bb46cd8cba147c33446cb8d6e176a364c04705b6153c30985b48d8f0e6c19c46c386c61b0a362c3a709e51b0e1cc83388d8316842f0c5e30bc1185e30b86190bb91afe34a86008d431adc2ff46238d42188a2f9c60f0be516262a285888d7b109c1fc46bb870604241e146b98bce1ade31286228d6b084c14446ad897212cc35646b38be6183c31446b187620f0a357c10305151ab610782610126140410186ab8c52160e30785828d5318a4353c60f0ba11a9625a86a382aa100a350c6250b311a7e1c484ec8d3b011c014854d0c22151a2aac4030986081229ec0470a7a155234dc03f009d172e1c283c28a87150c2e54699850e1a5e2cd86958c32185a2f7c6250bdd15fe312857e8d27183c2ce45358002011c29886130a9d14ce00085350a651a4630285ea8b4715142d145c58c321712347c00105b614cc30685b68d1b0e64277468b82ee1a260bc813302b907ae18981eb095d15ee2a686110af51a1e0aa820d08060cce2618200865b0cb425b83328d0b0d1426282028d070abc19b4681838a0a1233fc20f0c65) (q (ReplayFast.packedGroup 6 0x9a40f885450b120824050814d100114fe31981b90cd20b3404984310416135c1b3866106360db4331834b07620d1429f85158862082c26b834b04a613cc14782970f960de407d83c30a1e199c13a804887d7132422482cf87b6102c1f54049851e0a5c02480ef009e06c40da8177059e12ba24ac7d1078509ce123828f04ea09cc019868a8923145426c83b10c761e9c24a84910c2d18ee313862d0d2a17842748497078118e622484d90c7105e60bc86328c7318ec27442cd8cfe19720bcc67f086206e4105817902e20b3432e86390c83149c33346398416135c16786670c6b12c425781b307f710ec24542cd8cba18d421881b9041605e40b8814d0c820b341b683fb0cc6143c31c86648c8310c410584d710361b3c283864107f61b6414c86630cd619a233ac3830e8919ae26c866b0b861984265831b07020caa335c6b708fa1e9a320c20b09ae141c33286390cc518ee23e86150bde19aa31cc093076211f433585f70be6175431487cd068918d610581b9086205c40a6834b0cfe18e436c86350696197440d863a8c7b07c413482088c770d54331463589ae141c31a863d1036149c367863b0c7e190423e84d90f4e1acc335c3db0816100a31cc431069618e440d866b06a218d231cc63906a20d5433a46398c720d3431d482f9036149c18c482d8a261bca415c03b016900460588011016909f626c847d0e121afc30a827d0a6920a600a82bc904f0e243aa46798cf2142433b47cf82e201840ba4659857e0d4c1d887cf0976130432c46318a2218c23ccc4bd0f320dda2fec1ad036204d21b0c3610bf9136e26d844709d5209618083c08f3b0f743ce40ed816e03b405944678752119c27b4115823e0454027405180aa01441e2479f8f3e0d0a411c71502aa130c20142b18a1a0ac2410c40b04f1207e0098038903b188c073481b842a14a426b48198532007416a47b381260d5c15f8819068e131426082050f66101240cc5d70ba616242fa820509861012408c7ab0a9d0dd60aa88110c31017e1b68525061a0b4c16b8015006e017c03087a307ae0dd43a84817898a0d1a40ac5010d960f0a409c44702721a3a408c6ab040d203e04982bf0e99203605286a180ea01f429842798c3211f435040f781ee09e2405c13702e12026292841f09ad1ff623e87fc900f0e6c1ea480580e602da23fc47f08f61b22401c2870e2e029a400c01d02ed1ffe213814902e11bde18084110ded172e08285ca8fa31f442ee47fd8c321fee35984068e8711242b887430e111fe62f082c30655185e274861707811d9e20587668ae311f42b847f78e12098434c47f5847a0a123f9c7bb06911fc618083c48fdf186425d84008c0b125430284df09fd1f6e2c385830baa18a43ed47d78fae0fda249c5db0bca1adc2d1850309260a2224fc289091e127a3f4c4df0fd116a618d8342858f0b1c20085ef0b511fb613181bf05111fae04680b48fd3138436445918a9e164412047e7898210023f2c3910671181618286048fc70abc39e47e181260d5439884c506891f7e20f83f705d612c425581ab09151f761aa851301ce16642e686b70fb70d1425e86f28fb30fdc1fc86df0faf006c15c4161881a0f6c0b047d58d820a223e9c44b09391f462e2832e8d6b043c35a41618b9e174c2f485ad0bea0fbc164816108091f3e20085f70be6175431483430f9b12f43d346f78a1e1bda3e5c11f03ce0a5a3e4c49107d51f1e11682908f8b17142e7478f871a1e3c27847c388ae0b7a2f5c5eb06551f06209815508fa08143d984028f7f041405147a1857e1e823dec46109e11eee2ea85f68507167414147b989e613c41c6845a8f6f0e6428e84f28f2f1a843d346938d260a2a094c42302511cfe08082868a9708cc32d448f8bf6167a073c5130f2d032e14f84cd07b60d7415f873f0daa170c2e485ef0b5a100424782c6807b032c06680e7007a152c2a747b58736021c19c47b38bea16123d8c33706721ebe00c82ba8f5b0e5c18583d88b6f007c03c80a88a6712fc27f43b7868e0d241918533076d06260c48134876f16dc1db85388f5707cc0fa85308c0704f438787410ad612e430147a1882a1eac26184c10e2a1e841a147ab82aa083420285f90bee16242ea8715098a0d0a3d4c35b0ba21b5a35fc7090d7e1272229c7a508a61a4430e84ea8f4f0ec427e47a588a61dc23d1c525061a0db41ec471b842601ec081871a8f4317542c346d586a21b52357c1c90d5d1d561a887548c1709a40f8860a87bf0d6c39b431f8c36171c195420383ee0f7c2a841f983f20c7c2a8408f83e2023c101479f898210123cec5b707be14ca0ddc1bb04c60a123cdc26909fd1e2e18e832a8907120c27f472d838e042c145464b87be1e2a133c1c50c95080e1338202860f1cb41834799875614023cbc10f050d1e5623084ee8f27199c23086648f2311cc3c7c45f05bd1e36138826f0a9d1e2e09c83ea846308c408482868f13097c2dc478786f60f0a171c2e305c20cb23c2c2ff06fe0f02172c32f05ca0cc212ec1bb04ba0a12135c4e304d611fc27f425b84b60a1c2cc86b70f07097c3b5478188fa13f23bfc3c5092a140a3bec44307ba0faa3bdc31d06f60cba350c6a109391c9e12f87268ef3166435b85028eef098c13285388eeb0db432f445b88da116c16f477389c6097c3794771827a) (ReplayFast.packedGroup 6 0xd8c1b5836709aa134c267825901ea1b1417a818505e2017406982b501aa034419e42b5833211ac2cb40d3856a034a02ec0050dce01743a44185828e06141fc82f388e20b7a15ac663056a19cc31b867109b219e41fd8374856b0a8c345863e81a71944397864e819f060c37a8249056a1d5416f87630456096407a83bb05e60bd432a83fd033204dc22f84590e9219540cc844101a60a64329867b07361b1c06783d50a0e19a429f84d90cca0fc42f386b70d371864333467b8ca6066422086690a7e136433c867b0cc90dd604983748cf70fc42f386b70de6198a32ac0d501a20ce217ac1a905e9194e329840f082619ea329c6530816195233cc50b0cf10ff60c182490bfa065417ac1d504ed034e19b80d306750bce15782f4856b060c37a82490ed60bcc0a385fd05ea0ad416f845d0456066c07a869a85eb051c19b83fd074a117416f42f38ed6060c0028249013a0bc419b80d304550bc60c18249000a0aec17982f105ea066403281a903aa03743b9c0f504ed1dae12487628eab0aac1d283368e8b13c417b84f28e5f0a8c32a420184d2080237ac24901861bd2390c3670d05180623e860089fb12bc17784ac834b14040d284fc8c3f043401180a6887b10f4112446789e2119c1ca87c28acf11443644385870a04241d88353102905e61c4831b069e05e2089c56702250a0e2b782828c3704f4079844b0e4a1c822e3c3db02aa103c20285f90be6162431485b58e021c52079c41b01e5096e1b882190d1d083e107825a88c7118c3ef42e1841a1e82161c5090b6903a61c084cb0a16136427686150d6e1e9c1a685cd06360ec430d85c70656187c2f082c30de6069438380e907860f0402c82e10a9a16f423e83088c0b143c302425b8a22096a13ec50904f91cb6287877e8e470ec43ee40eb86ae03aa30bc50f0c2d124e28884928d7f14343fb44538992114a31cc5090d7d06c61ab81b08b6b132431c40cb8822032a28ac2450b690ade28a82b6829714240a54571881615c238bc34f101d1c4628887ec80bf10ac02f470d89921e9237fc2130e59061622e81848d17084434544db8992136a050c40d01410b3604c82cc8bdb144c3b945eb8a221e0a1b2c3650f6906160a38184835b06b40da843e8bbf104c0e48162803f008c00f88108b631cc42a9c5890aa516be28d85de859716c416540b1811a01cc0584543853e13c4279844106f217ac39140b181f602c21a3c34f057e0c6c26683db081a0a7c1f785e70bda17342d78543068e0b24198808d003a01cc05946fd885a135a076c0ed012d1b3e21286d88d73061c11546af81260d543df40a38e2e028a347c42d0a4a135a345c1550d150e5e1c5839705bd1a2e20a87b28ceb1674144465984261aba31ac411057e17342f787e7068d1456214870c82eb1a5427440838106002201cc7cf007205d2252c44108961292263c39508b5129627882510cad0fee04c831300920f3e151865e83b30a3c14881d902290c4e108864c8547104423e850f0cb10a76374876a82bb057416641eb881a0f6c39741e783fa10120d9c29d05461a3a0d8c3db081a0a7c266880f03ce0fba0aec42d0092082c29381e909ae05740d884ad095e0bbc18a804b062506c60f584b1079e012c0d981b0879f122c16e83150627018c34541eb887612942458635009606c637f881f02e105760f4815d02e205dc0098039009607ac189848b087612c20aec1e90c6a0f3c18982950362057400280390dcd09ce25883fb095d089e1a385d5098d08261b1866283cf17542f640eb857e024c3f9840081431334391409f874a0e4c16f409d86760ce417882ba809310c4105804909b2138c32d86690cfe0b34366824704e6079c0ec8275009e089c0758290809318cc166867f013a0124218820b013e19841b384d70a0e149c36682090cce19942248616813f0ec436b85cd0bb6026c33486cd013e143c33381e90a2a028204fc09b0cd20ec436b86a70c5217342ed8355013e1e9c322847d0a2a07a4333409b86aa142c04d466b889e1c2231dc36d0cc502762188663013a0b3230bc40b08fa1e5a131c263090a13fa15ec2bd05e612c224ac10907061252248c36d0da1052e26c84491041026e1d8809a813f0c6c33a409d86da206a04dc31b0136027c04e814b0e6d026e1aa84cb0702026a0bcc4cb0df9026e1e185db0bba17342e2870701361d520a5c7c50e0d0126024850702f204dc33f82cd0a4e14a433186670c7612440a586168c7705e40a28049059a149c33385290cc619fc28381370c2f1b3433284490a7e136423e82cf0d721e9a248c049059a149c33385290cc619fc366861706960d9c24886608c2f18cc02482cd0a4e199c29486630c2e19841ad84918702132c24846178c66012416685270cce14a43318355041214fc2488379070a0ce400480830c8914fe2648664851b0a340db8114841310c415786f90d060b5416982f7006620ba024c20b086206e426b836706da082429f86170cb60b3431d81b904160d2c33180490cc2132c1c084910ccd18ee3318661045a09a43884617859a082c12287cb04ea0a3a29fc2090862082c26b836d06ce18cc33086630c8a132c18d876f0b8617341d886d684130b3429f8633037219a4050c4310416135c1b683670696198433186450636024c1d8827300f604141a2865b0bae))) (q (ReplayFast.packedGroup 6 0xf3a080c3b30201011e14483c70342011a084c657021219120b8c14d02e10796126833c8213042411d828683a7083413081d280bb017433141d3880618020cdc62d0c5617542fa8353082a0afc3cf418187da12d41f8414f87620d4c146405d8cba19340e983010a260174130814f0b321adc0698668829f098428986690ca6191202ec3010a260984334805d0b321adc069405d8a32144c180835904c219a426c80c50a2e017432d823304ba0a1417b81c703e2098428982f90762153c31786390ac215d42c481e5029e1bec10f8221012a060202ec4d90cae034c31786270b121a5400d84b90e29006e02e8249010e0ce419d8379074a0e4c04f84e9030e11042fe80090082006c0cd42d988ca14b20c0c0bd05b20602180c64d03a60d6428c8513076209841d3823109de1662118c6450462191408483010512092c2c74653821208fc14342778a2609da1acc3590cb9193e23f87e909fd0d661ac864c8c0b140c28084e108fd0d6630283b10c9d07661ac81d88c9f198410682610a2613bc28985db099d190e0e4863188fa1de41444403880618c425f87148c0b181432246378a3606a2302c6610762181229cc2f30cae14e4276463188fa104c30c84030d66208a302c6050a3218c410682610a2613bc2e185db0cd2199c1c084cb069a0c6c31b83c1065610ac17e874e8c73138c07a86ab0a0118de1a685348c63144c300462384aa195c2d786668c0b0ec430244038b0618a42c285f502aa104c20186188c1318a434d4605841a098428986050cb607c427185010c5e162438a46058a26093423386670c03098423e85030c5e18ac2c485f50d0d17f606086b905bd119e28d84668ba3146c3de457d82aa1d920e8c15501e9011e02d80470c0a15f40e844cf8762133a27dc13f09f516d602a83c683d705540f545a983921f543f84569899608fc2b44597876220522c7c3010b5e03522b4c6990eb5146628c866289cf139c19545198c9a146432e45398c42168c28b453584c2144c32f8669010b132c042451986e609841d8834b05c2197a28bc1c10fe90cf6061833c8a2b0934233c46709e5095612a8656810b0ec41c0808501a513ee15383ee89df15fc35b85b489ab133438f44d3806a10a6157842905a90e9e04383a6890f10bc24344cf869a1aea24ac1eb06a60afc3f944898496195a243c31105ad11c60e4863085f317b432d414b82960ce2083c1bb020e0a1c17c828a88bb0f6c207870c88430abc21082d288a70ebc3c343fd8a26197c330864507620ff21e7c3cf0ccd100e25d84fb08050586266816087fb0afc08483830ba20bd20b0c29f02c10fce1428287038e044a1c2c46108420fe2118c2310cb50c06180865706eb08ec322433d872a036a180c285050e0704084864285f3071c3bb410781fa041c29c42f784ca1cfa17ac3b10b510bce334823d0cad040608083c285e313641c242ef87621db43548706851b143c41240858636189c31685c50baa1fe203fc07f010909de11886230bd908ae2d18284844b05243704201849613c2042c085001105c609b81b902e1076628c872883af0e640db41d587e613ba00cc33700320ce20dbc33706721b7c3d741b580c601a40bb41a98856135a0ccc72507dd06561d887da8327002c34e414183720a3a000c0010ad205020c2c1c5089e18e20c1c2bf0685056e22784ea819305543b340c78192031c1e1414b86f21d6a0a3c31b076212520a1c23d08a504ce00a8036823f1a842a7411582aa081a07ac1f1040103762f480a0817f14741d084f2815b09143e5827503b1022e0a286bc80d70c0424d4065847a1fd434b86da8087074c32640078c020b3a002c15b05ba06d402e8249000a1bd40c18043028e001c03281d50332065417c844108d60bbc09b848700d6096413a811f01c2022c11285070dc61994333847d059e136429a85e680d7060c124804303aa0654099815b03320bbc17c805d000a001c14681b70a2a045403580e1015a022a032c15b0492060c02180f50296061403281a90286064c0cd80bf01b906a607a864c830b1d24326414b81ea09240c18043045202fc0c240f5829603d433340d981b202fc0eb414b836a092437a81830086051c0d4827703921994130814a8353074c02e82490dea060c02181470dc606d432e81c905e1056e12486f50306010c16f8763045602fc0ad8199087e075c0d4848885e319942248740830b064c326415b8086060c0ad818504ef092409b819503aa19720c2c1850dea1104124804303061d8c12c81b500ba051c13b8664852718a430c42778dc60b3c2f386b709b2142430c41858dea0b7c22c866682b71bd416f84590cce09240218183045602fc0c9864d0492010c0c1822b017e064c3b18185026a17f40ad41858492010c0c186f505be08ac05f8193028e116432981b50a2e09ec220876304b204dc0c2422585260a5c2c7827483a7083432e41b58dea06d43c8866881bb0bdc06e41b58492060c021819903aa08940d487730455010e12480430ec5064e0e98748830b136430c82790c4e07242f483eb0cd9051e0a380d1033503d60c18249044a08ac07a80430dea075c15a40d58c121932069c4d90de5034622e82f28087060c37a8249008600fc16f8275045603d413b85fd036a064c21f40cf8d1618ca02ec1830dea092406782250456) (q (ReplayFast.packedGroup 6 0x11c2cc85a10d6e1784107404789c60d6c289810f102a0ebc1d982a900ea1c442a785610d4202f40fb812f044616342c585e10c4e011a01fc27b064a00f400d86330492067433482610122003c02a866701be1914043803f06f213dc22f808505bd00fe0ce827b064a19a401e801b0c6609241308091001e015433380df0c8a021c1ad810f026e144c1548227043a19141248633021e19a4289827b0512046c0dc80e3032e0b7c1ca803e81bf0d6c087807b070608a410685dd02120032048c27b003600f40ce866904c2092431985130122191406f8255049a062c32d859909c61adc37940df84f60674334801b0c66092413080910c8a043c23380df0ccd02460af835b0a26031403d838304620b3c048419386b6043c28982c48317043c28980e703160a22006c51306b6043c15480910e2215342a38289102a0ebc0c985db0bca177435b85450b8a13fc054800d0659064e087851306b60aa4048871103b2063c083862f0a8a064c054419d84f60e0426c8513003618cc087835b04c2165a00bc465083e0ffc38c819d002e0ae2124c2db0c6500f613d8325007a0922080c4d9095e12c423b8441020213fa171c6a90e010b6e1fd82130cce0574326424984c219a41c084d9003618cc087835b0491040637484e8808f144c08080468147028c14442c5858a02462d085e1021e0d6c289820d01210b3e0878611038e156c33a42c58b3a16842ad85e10b6a02a2154c1cd060a1cac144400d801a072423f829b0051083e2718815075e063c077420d8a260ecc08088150bba04262e2810881230d6c1e384530b32166c2ce86b70b8a156c1ad80a9065a042417182c501de0242084c4b30e65014e02980a6819b138c26f84e10482165416d4091861216fc2de85a50a9a137c241403d841a006c331803d01220984007c22d0c9a043c28981090c8a003c33383fb04521b04143400f870601ec087835b091a0574143859b0b3a16842b185c50ab61784066800f06590426116864d021e093432d8109041e199a084c10f0a26057412e828681230984331820d007a193402a866707f6043c1ad85130122191403d83830452176c2f285dd0d6e168c2e2828902120cb40e6829905521b8c332876f0ef60a9425e80ee8553109c237875e8453144c26740918cc6083402a866707f6043c289822906f20dfc1bd80910bb617942ee86b70b4617a41448711038a0734327865701de0ecc0f384b30976124c28187c90cc90246331820d00aa08a41bd837f06f2031433383fb021e0d6c28982d90dc61994167865b05f218bc2d1828907620bbc1e2809109320aa2167c6630cce0fec1ad84e5043a13dc22082e70b3617a416742e7821e144c0738289020e07140e686270482046c2f48593076614dc1e284990ef90b66331866707f6043c28981e7051a195c0e286308553144c1448711020e073436486270bd21df2146c3b10cc508a6062866707f6043c28984e50452176c2f286b70b460a240e682f9043a046c1d9847d0a0508a6087835b028f144c358411b821e144c07382890e2207142c8405586b6174423386e30c8a01ec0a3400f801e0152083c5130512073408d403d841a198c114822d0426043c1ad8513051a191403d8383007a1c6c2db84cf028e17942ee84cd0b4615942e28107019a0cb42d382e7055100f603d82130ab2156c2b185c50b3a0334196828b050e06ec37f800f05ce070401e428d8426144c12682550cb6097c2dc825d8b321adc17c4229841a198c12e864507060a3413082290cc50a3603d835b0ba21b8c0a3425d841a198c23382610cce084c08780df8a26037a124c5130b2d08a60af80d5021e0d6c28986b5044f16842f086b0841b006c31941478a26051a02ac35b065a0f1c054805505c60b1418480290a9217020f3c46f09ed0796077802909be14bc2a340ef89fe03bc28041bf80a2029a095c3890ad1037e1d88642807f030c0f280df007e04aa0cbc45f030e065a0d0c41708321a720c7c37f05fe0f1a0a5c51308fe193c30281bf077e127a08dc5130e220a2432783b30e5903be1d9847e810f0ea423984f6810b030c0f280df007e063c09580ef0451011e02384fe80bb11f42f786b70fdd006e00d8662805b0afc20683db0aa2089c2f881e6803719740d08513010a01741b582190cd2136413080d30c4e1a5400d80870dde00d4218811b05ae00b421484a90a7e1b9c3ad800906f216ca043c51301a618b42ea86270d2a0ec41b5865f06a60afc17883430c8a12dc043814a803719a410c836b047e152c1798645003614fc213814909ae0b641fc41a1810a01741b582190b760f3c08dc21906d600d4218873d05ae0aac0d040858cc219741a6805d023619a41c084d9041a0984289821907620c6c04280d3102a189c07d85c50cbe1cdc01a8804841b0dcc1a585348237198408d865c83430c6402580690d1206d208dc34d04c2017410c811b041a16ec289824882370684130805d051a191410c85bb0a26093412e865b006a10c439e82ef05ae02341758319023602d2146c37304bb191432f824d05f218b42ea82bf05e906861a682610a26017410c81a1041a16ec124c6670e161b2c267420d818a0dcc1fe41a184c2017410c81a10b76191433383cf07621c2c01a84310e7a18b416b85d505d60c64383811b0fd506861b9864508ce) (ReplayFast.packedGroup 6 0xc9402b865f061a0b4c043816f005e0af2072c00b06da015c32f400180420002060c007001602fe12d8632817b199c19286e30cca19a404b80bc801b03fc00640bd88921364003800b08fa102c1ed82610c32189c31585e90bf602841f4849b0cbe0a6417e843106da0b4a03fc2190c6501561a784d4805700c4116823f05e618cc3228371000a047403f80b7018200ac0838008806311f422484d90e12185435b826109fd001e32680550016147408d836d04f6001c21280e1061a017c2e88461070a0b5c25584b1006206440d581ec800f002c08d8325000e02f402f400780aa002c02680070a3a039411680bf0275039601e865a800f0c94003403d88e2199a003c51d007a13c4072844103821b8c3328667027a144420c8006807b092c37186650cce035432b8511083200f20a1c22d0f7104ee11681dd02761e3c279413b873a11cc27a4139845a03bc1ba80e4825f1474095411b81c2002c02a851d064a046c095c41f08c21f6208dc0550cbe002c02684150cca133414f812b023608b42908656825710540aa82610016147402684cd053e0f6c08d865708d2080432d84e303e203d42c085850b1617a40fc85f5043e02841f784fb0afa068c21b81390af1046e1ed81c1027a066438741138a22199a072c65701ca0802085c64501df0e8437840e78cae080412580e588e6117c279838d05bd038633380db8a22074a02ac0550cd1036616e8462817b0c341b6842b0e6a0b4c16b80af10520bb43d1405580aa193202bc26109b21434265804d0e2e175c2e786a70b461a543148285050e1c243ad875709fe098c02b8435017901de35586fa80ab015404c800b01de017c03b408f861a10ac2928285050e06e407d87510f4501de02a868b0cbd011e14f84cb06360afc16485ab0b8a17a4023405581de036420f800b04c21494319837100aa038432f405582aa18cc26c850d0996013400583bd082a0d3c17083ab076a0154322811d07aa0de429c804101b613b2035c3330809015615f806b00aa023c30a82a1053601dc2f7873908090386070804105e50386005830d0c6614342658525009a0ef4070864501b604743ad83790f45038626c850d099601341c4806b020218840dc822a81b303bc13084d90a1a132c0058525009a18cc33283db081e038c0a1865700820a1414380e1037203ec32f87a308560c341bc8100808308b411f854b0c8a001408e807f01820e3c1cf810705be00240c3804101b20ad2070c04d0a1a103c071800b077a0a7c26c850d057e0a1414381bb00aa171c0e380e50225036e30a86210d6e168c07387568183001407080db008203040044109882607242ef816902a6008c0138306820f0e3c1cf85fc81df193404b81d30ccd039e0dd828701ca0fca071c2610b3215fc2f784ef022a0d0430940df820604aa068c23d03090136026827b0599025e28685110cf902462f98292809b0134288800b04f60244021825b0ccd02462f1815d0c7d015618d834f0121013633f80df0016096c333826101be19fc005825b06e2082c13d8055084e1b4426b80e30cbe00d439e82d705660c3c1e883cd079602d405b807100de025c0048377009a022c37380d103dd038e130866909b2038a02ac00b04160c94371866500aa19a436e80e70862197a073c3250dc6199402a86690016147423e8411057e038c02e84e30bfe196c1a7831b08220334244854281c7104415f834f0c321ff431681fd0baa1d3206fc27b008503360e287d28187108c23083f6817b0e1c3b0409189960e2418f806a811f08fc0bc4087885e1b4a02ac40b08920152042c23d0cd501ae265823f0d3d015626c827d04fe09e2028c31b069e060a023c4e70141003e32b800f0ccd00fe1a782bf0e9a1eec203403d827a112c003402987b6103c3b8400f889e09f2005c00b0cc50036085854e801709ec00d8325049218cc1ad810f033a19a401e851304c2024400780550cce00340c585990b3a168435b855b0bc2114c0c7814706f2011c01f80a9001600a41d880508053144c077814b09be0ecc29787f10a8e00a2023c44109ed00fe13d801b064a18cc087835b0492067401e866904c2024400780550cce00340c585a10bc2144c01f8305051a0f1201fc27b00360c94319807d00ea043c1ad8249033a00f433482610122003c02a8667001a062c2cc85a10bc2051c1bc8513031e114c35b80ef09be191c29d813b05b21992006c27b064a006c0ce86690c66024401e8261001e0154333824906b6195c01f80470cb6138c006837906f60dfc0f3866504ba138c087851305121c440e680ef0c5e18ac2a285890bf602a4005808f0d9211fc34e81a1088601aa006c35b021e08340064047807e09ec1928657007a006c3198249033a19a41308091001e015433380df0c8a0d6c0878513043a021c023837906f60dfc27b81e70882117c371866505be030c04285990b3616742cf86b70b8a156c2fd879901520cc4005829f07ce128c0f24085821e144c07382890e22090406681cd0b2603bc2bb85370c4e11ec1ee8439025e05fa023c35b021e144c10681930552046a01fc27b064a195c01e801b0c6609240ce866904c2024400780550cce037c1ad810f00e601d403e803f0cb6138c023837906f60dfc193832903ce199400082030b3617743138106808f0d6c08785130552)))) (q (q (ReplayFast.packedGroup 6 0xd8c28e82890b32167435b855b0a0202a41d5807307aa0f4c19f82eb00ce0c5a068c1c1050603ca05bc65f017a02bc05b80c18a26198a05bc0bd015e030428d85150c9202dc3a284f109e6115c1c882de818302f4057808b0186030432f40c38a26144433b40c18cce193403b80bf8cc60ec408785a8816f08b403b806b091102be1b1851d03ad01ae32686650836009c09e806a803719a4003801b04f60b34045866300831364286826101260ec4020882c81170d5c1aa866e81071a2c337405d87c2100200dc0bd0036001c13d8083059a017432d854b04c20d8c26c850d0c0e15fc2c185990c521c9c143869b0eae191407d85250756201a02ec65f00ba001611f800505e501761b1826104f60b3428680ab0cce14941ab82bf00ba166430a828701f6040c322839b00320f5404583ab08821ab4384405d81260172055c26109b2143430c862f0b460ac414381c50206195c002c0050c89028e08180a2810702f41b1801b000e026413d864d04362024070405d8afe173402e401b803619a2035c1c10d25006e00d866480bb205c398401b817a001c00d82330cb608fc28680990cbe0bcc32283570cfe098404980050cc60ec40058041832a1aa43f04005800a0d8c00cc39b0d8e0064041401b817a001c00d802b800e09ec16680218cc6098404987228037197c1b18097003603ec08186670c8a14941cd87ad0f61006e20684c90a1a09ec166835701260afc13086bf0f66200c1438451088e055c0ac8021004a16642e683b6801f11f42088400800f09ec31980b7017a00ac0208219084e006c12d86dd06ca134c21384d70a0e109c33386690c8a197c130847d09b208fc20882bf0d360174035862b0b3218540a685f5000e18940dc81c50ffe195a003c4d90cce11f420882bf080212d42758007001d010601580bd008218ca047c3990a3a1e52021c3990e41010613d801b0c9a0104334851d07321e54070404184f6006c32680b70a1a136406d86671012149420f804304c2055406c804107160b7c22a83f90df2197c20a82bf00d611dc256843f095601a40d3818d03d901ae3fd84fe8083055439083390cbe02ac20a82bf07aa0eac3ab862f0c5616242fa806a806311f426c85ef0be617fc314849d09421e04222844d06061d82015c0bd0c6609ec05b8665003600ac334851d073200c410c80bf036d00c613d801b005600c43344035845a13ca018c27b00361474021864d04c20e6405b815501b6199c018865b01ea16142fa81eb0cbe1cd4215836f061a02bc16b403181ce1a340e084410c0500ae264850d09ca00d410c825b0cce00c4015854a806b193413d804304c200d432b850d01b6103c07186670a4a010414281bb050e071c07d83650c8a03f4060865f06de0e2c04740c1899213640f582bf0be2171c34a83b509d6136c2b340bd8002198205bc371003502961ed85530e2900d60e08034812f13242868030810b11441f4407f82061964133828a80ef084c32640718afe1adc299873080af132402b406f869a0bd2032c2130211015e2088742809b09bc0a8404784d218e201ac50d00c900ce12f8276802f103c2be400d8066121a005c50b01a5001e220871c8003001c000842707ca002c192800d091a149400b87930252030c3a580d905720db439a816d010d005e003800b001a14940008261084e013433484cb0a1a005c32f836d0e6a0c34043816d02de0fe4080860f08820de417986bf01f61e8a00bc00b000e0004006804d0cd2096c319850d04c2037c32283250582015c11682f303be052400b400d800e0004026800b001a147401a83510cce14441308093008e196c03b85ea806b109c01a40538b1202f201ac07f0dba18ca006c00b000e000404b8053084e013401a835104c219a432f84d901260db434d862f0c5a168c2a285890baa1cc410386d703e605641dc800d0c5e1514049835100de2064052406f8c5e189c2c485c50e6212e436a4035812e109c03f82610cd2199c319865f099613641b886ef006a1cf434d82d7055a0acc317862707960f341e885890d2a02d405b8085011a01c403786570df6081c1bb80090292196c0a6818905bd014e029809704c219a426c87170d521a6a029c00700fe0b0404b8001084e0c9415f86690cce132c26c847d082209843fe80d1029a195c15b81490bb100060008664808f03bc0738645038a040c03d80a2801b1a8400680530a9d000600580010a3a001c1928047018210b4072865f06da0c3404382d30dbe20a2072c00b0a3a01341ae80930e2e175c2e785890b8a1bec26a865b00f6042a060c4cd009a002c18d811307b61474333847d0816098406084bf09c61cc432d857f0272039c2cc868081830984333851d0d3616c431581f10bf6196c06680e6817f10c424840bd8df6196a023c00b000e02fc089800b000e000405e865f0016147420682bf008e0984116866700ba179c2788441014102f628e86ef0c65011e1a782bf0cce098414f840d07b6013423e805d058e16642f38625092e0282000c6650cd202f406084d9099a001c216800b0a4a057c02683db04c20c6c07285b1047a0bcc0f981f5008e00043ba40e5800e10b4005852501ca03fc347404783be0f6c266815f064a0c6c2d881f303ea000432f830d05a6021c258846b105100061a8840d0362000402340ff8016) (q (ReplayFast.packedGroup 6 0x2ec06180d2804313cc05f80b700420eea04dc0af09e5006e264801a802b08d400a40318a1200c201bc09b006d015e28480568113147c044402586be0092038c52700e103561de831481a70f5c33140d187aa198a066c3d30cc5030e09386628183046433140bf871a198a05ec1250cc502ee187866281730c3433140b78792198a059c3a10cc502be1cc866281570dc433140a98a52198a051c1210cc502762918662812f196c043c243010d023e1bc8758811708440e8402181f20a4200ac021002902261b5806b03aa0cda043c077006a045c2bd4015846a0052041c10d037d020621384d680d31374034407f848e13ca03bc2970522078413a4073848e147c2794071842e002a035c21706d6135a034c23702b50016287800480771324224841707d100d614b828f024609d200ac4e304421c0c05c80bb02f5000e01a866700061982008c0111055002e21586e48007149c10b836b09ae107c2158003002a0cdc0408089081219941ed80090cbe193415f81eb0be217dc2f485d500d2002c3348125072e1c3432b871303c6116401d8297052a0bec12181ad01ed01a6096839900ce0e8c1c886630cae0b7c1a983b1027a10cc02e83ad0686025425b81b307dd005604482bb066a1b7c175852b0cca002e33486630cbe19340f586b30015000e04e833b0006005201ac6610c820dac10b803509ad019e12885ae80cb19a411c864480c3072c0b3405f89c61e6a012c025021a029a01bc50b006d012e030804b062209ca01bc381099613641d8831b000a024c3d486d704e209bc08685d70b9e153c2c485c507be01f40154015802a00da02ec3b10691011e12384f0808b11e402e404384ea10f2020c07b0d5d00f62f7857f08fa104c0aa8554806f03b40594035885a199a019c07b0996209a017c31d065d00ae35087ab0aa204c4102402183ee05f4381401b801a1e741f7881307d100663eb83f8801b0df43c5400786aa1ac2002c09306aa006a000c02b017a00143db80070002146c36280828003098400685130002001c04c80210092199c049835507621c2c0ca86a90d09003601580bd000a1edc33140058002001c04c80210092001433180350cd1001600080bd06ce00842188005055e10a416986cf0e4205b41e684d6800b02f40008367004210c401580050cce0c342928735010e0034169802f02d605bc0b682ab096212bc21d848b08ea06bc09a80190089001605e86650cd2025c002854a80370ec400d4021800200dc05e836704f6001c04c821b0c6e00cc03b802104c2030c3318667000e072435a85990d6e1c2a010c6510a260d541d88020806f19a4003803300ee198c01ac3550081004e1b38425055e0b541698063006e004c36c4033800e000404c805f01c21932015c033045a00aa019c00106da001c04c827b017a00d428e83990066199c186805f06c2003407880d70d8500ce05e8001006a010c332800701321234288847d081600f40248261006601c432d85ff019a122201ec511091a08b400380770c9a00f432d824b049a122432280cd091e01fa01ac0bd00020db41168035008e199c1868420808f08b405e866909b21434000800701321234023804904c21a6c055862f0cb616243034047800208b405e8035084a0ef4023848d01aa193400082af0cd21364286822d000e191432c85990d6e1a6c132859f0bf616742b7850d08fa104c24e84a1088211341ff813700c9011e1cd8720806b19a4286800106da001c04c853f006a199c186842b0a4a1cd402f82d7041605bc25884af04c2110423b870900e2185201ac669012e1992010c2610126006e0ca873105c61f82000c01b000e00d4000806700d6174411680208003000401a8427017a098400d800704f614741b1808f0732089416687b70d1a1b0c19b846d07ea01cc32d825701ae0f541ec83ab062e018c0348173029a044c0234073811e044c28e86c300e609ec166808f01de197c33380e70c8a0d5c04981c5014500d600d8007006a022c32d80c100ce182c331408b80d6146c28a808380ce1914010823b045a16bc32b406b879e198a033c0990492198a01ac0bd015e006a019c60709c6160c304400184c2006c0038001006a196c326821300d6019c2e8822d0066020a033c08b0186199c033865e80d701ac10980bd0f6e08b401e406b811e04ba01ac64d017a197c01a808b042601ac28d85d10f2a145411683790182192414385a10bc21ac4331406b8cce00d4061808b00cf084c05f40358a3a0e6434681430f2a197c08984410cce084c20e81c9050a167c2fd847d09390006130801b000e02dc32d865f00021932019c81d0bd900060338001018212343b480770cc600cc069822f00d5000601380670a3612340008077016e02a4330836307320d5c01a80fb02060a041ec82fd0cca034c20d82bf059603ca01ac0010cc2009c28d839904f6199401a84f301a2095412b84690d1902a601380670a361234000807709c619841b1839906ae02a407d810307aa0eac280862f0b461e24069c6230c8902a61cc851b09c602a401a828680cf01dc033808b0cce193406180be80cf193401380bd06ae044c03b866707320d8c28e84e30392019c07d83d50756140431785a3006a0a12054c39906c614742cc859d0d6e156c28080a9075601cc1e987e506161f0c34640678732) (ReplayFast.packedGroup 6 0x432e80270cd200a4271865b048e1b34003865f06ce198431d801b09be1384266831b0762008c319834b01261b5c2eb85cf0b9a15142e285db0ede0cac32282a508ce1694333850f07f60014041878c8053009c33480070cbe0d9c33084cd063618ec1d880230c660d2c000865d01261b5c2eb85cf0b9a1a9c2a285890b8a176c314876f0c8a094c23386670a1e0fec0028785013a020c0d282710f1a11ec29e86c90c8e021401782a70055009e003865f06ce19840118633006e18ea011c65f06e6001a00dc3790706008a006c29f063617142f480550656003401d807d00ea0e1c3ce40138036004a00fc0ab0005006e334801b015608243198661003e02cc322807b0195007e00d82090cc202ac319801f0cd2032c03d80238dd6191200dc3e50cd2000c31980230052009c00d864c8053094404d40278422009c05784170cae112c0e1813d01e615b42f4818105320cda011c01f0cd2198401184f30cd219841f280030c66094432b801b0c9a0c4c01381c30c35008e1f280030c660d7414f801f0cd20de4059864500f6129419685c90d22028200bc01b0c9a005c06186648037001c3328417091a005c000865d000618cc10a847d00460d5c04985710cd218d42f984d90892142402b85ff0c521a6c116849d04b2050200bc0170051000e001801b005302a4009401b8006005e00b80158a4e004a001c01b0002197410b80c709ae193400a8669000609a432d8247008e129c01a40158cca000432e800703d617c42f482170a7e117400a865704d2025a00dc01b0cca001c16086670002197410b8023079e19a405e87c700ad006e12c801b0cd2007c001c665000e000432e82170046123406380670006193432b813d068d008e33282c10cce0f3c2528571014a17c406e8660803f0004366401b84b2199429f80010cba00540548527002f001c16083ce802b001c1ed84d9057e0054333800f0a12024200ac3db042e135c2048007091a031c001864d053e0d3c18d834703d600b409f85f103ea006a003c0070027000432e40078cbe001c0328527018e193410580710c6610ac025809305fa02e41aa83b1002e00543328013008619842eb85450b12187c00f40158046161400a80c08047103c1d8835501260554102811501ae175c2a285730c3e0184010c7ab0f190056240840f07620d5404981550b0216142c385830b1617a42a0855d0baa178431480610c3e1b5c1a280950cc212dc2628321002a09c43c684f90d9214c41e082e90c950056293860d0cd2019c37686570c8a00a400a8441008e196a00bc633012619341378485022a16142c385f50baa005c0218664800f197c33380070416085c10a86330c9a055420980210cca109423e805b002619840498351007a155c2b585c30046007c2c285870bea175435186a50086130c25d83e307c20eac1d88069033e06f4026804f02c6142406881370cd202fc22d83f8803f0554102811503e609bc138878d003e2032034c3b906a2047c05d405b89a2001a010c007042a193433382170c66082c1ed841302aa032404985f90f8216242b981f503e6045401180610a621e32003c667000e11f413d86cd09b202a4283865f07621e9c010862f0c4e18b432d85890b8a175413480690c9a016c03b863300921f82010c667000e11f413d86cd09b202a4283865f0f4e18bc313862d0c5616242e285e90baa17842fa802100d21934043844907d61d9c0b88616810f193405483b104f61b34283865f0cca01dc319804906aa1f8436b85cb04b2198432287210df2091421e809e80ef193432f80990e7a033414c84cb06360e041a6832a80d311f426c87a70c5617d4010862d0bc2175431386950b8a0ec40af80c908261a9435186650982010c034866107020d3439b870701620f0a034c0db011e1be2021c63300261b5c33040218862109432680c90cc9001e333865f09ae10c4212864d0cca03242f885f70bd217840348669094a010c25984e30052196c32b824700e6008403b808706f2143c07d80070c65010e26b84310c9a109433280690cd203242f986290bf2162423e8155013a008432d8269011618f42828633011a0eac05e80b505a2034a010c247008e01cc3a28021017e0b7c05b8042813b143c3d34069819217cc314847d09b2030c28487a680cb149c0d4401b8b8a17a400d405b8892132426e84e504f6057c2058069013a01942af86150c3a1adc2fd847d09fe09ac136805a813b031410a84c900d2191432b824f03b6027420583db0892137405185e70bfe18541f486f709d20a6432f8379070219841b38336814711f435b805e813b02a404e406984d201a2042c37b0655006e042801a80b7127402d849a813b028c14b405b80b6073a04dc09d0135037e209875c818f085437e400b842e002c09540c382aa112420c84d90a12032416185ef0be60de42ff8629018500c623e850909b20afc20387fd04b209bc14a81b90061029605781b6805b00b405240698a120a740344095864602541a240598702170c2ed873700b20f0c063811081b70da4341405980b20f0a06bc4c503fe0d12066c6610c66193432f87e30cc9016602c83c080c304fc0b2402380460182061c47d0f02126c1d582fd019903062fa8016809f0304061804e80970b4c16b804b0265018e03180d281770c6c1728760816f))) (q (q (ReplayFast.packedGroup 4 0x14003800d818e135c3268217019d001e0048667000a02ac10486330cc21a2c049864d02ba1c5c2eb800700a500260148005002218cc0048665002614fc00b834b041219842b8800d0be100260088633000a000432e8029015200243308209004e08540404009802218cc002841108fa002433484d90a121c5c04986a7007e18a402f84ff03f6008a004c0110c660014013800500520afc008863306ba104423e80010cba0b0410a84270e2e024c2e785d30d4e00fc2e285ad0bea18a40a6815702b2006c0078045056e00e432d84b50976051413480090a0a01b41da80690e761c12015c02700090046002841108fa000432e802901520b0410b801f015602f426b8427057e19340aa80df006217dc33485d50056198401f8051011a0eac05a8063002100ae057808880530a8c0024021840e008410240238cb6001438b80078002197400380a9000a173c2e2801b0cd200cc3228023004f1a2c3264023842a02b200dc0010cba02a4002804700e602fc059845b0c8a199403d8054800f0014000865d076200dc36b86690bae173412380730a8a176c1bc8041029e19142338666800b000432e865f000e008c1b3863b0c6619841d880050cca00dc04986d70cd21b342eb85450b12006c02086fb0c8a196c03f84c7008d006e0248312800b) (ReplayFast.packedGroup 3 0x19941ed8005081a0b041d8868b012603ac326849508ee08540f4814d095e13f40da80d4800f00243338015000a000432e841f000e00341a5800f042a07a415f800b0c660574049805d0bae15142c480250df6196c0568645020a1abc0538079003a05dc0a680208017001c0048667000219741d8801501b2107c00282c100d61984005801900a219a422085cf09b2142c1c084cb02e9003e006834b000e000432e80090cce107c00a800505821934015863300d604ac33081550cd20ec418d84d90a1603a40cd80510de606942e6827100b10036000865d0012199c20f8015001a0012003c0010cba0024333841f002a)) (q (ReplayFast.packedGroup 2 0x1ba000c0070cca0f6c002840d0012199c00a80010cba002c319801f000601ac1a5866107620afc14f831b00de1d1c2e9816105fa17d4326840103d21d4a005c0090cce0054000865d000a001c332840d0132002c345864d042a031c0f4815d04121ecc330814d101606c2005c0090cce0054000865d000e) (ReplayFast.packedGroup 1 0xc31980050012199c000842d004d000e0048667000210b432680070cca001400f800306d60d2c33082bf02c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1569687 : (runProg 6 (evenMask 217) (s1569687,get4 s1569687 0) p1569687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h60 h90 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4017 u26 26) u90 90) u91 91)
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have u63 := (R (R (R Z4033 u26 26) u90 90) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1569687 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R u27 Z1363 27) u59 59),(R (R u51 Z2615 51) u59 59),Z3827⟩,⟨Z470,Z1626,(R u63 (R u51 Z2817 51) 63),Z470⟩,⟨Z768,Z2028,(R u63 (R Z3234 u59 59) 63),Z768⟩,⟨(R Z1046 u5 5),Z2341,Z3574,(R Z1046 u5 5)⟩⟩,⟨⟨Z156,Z1470,Z2685,Z3879⟩,⟨Z568,Z1727,Z2884,Z568⟩,⟨Z800,(R u57 (R u43 Z2076 43) 57),Z3304,Z800⟩,⟨(R u7 Z1139 7),Z2371,Z3618,(R u7 Z1139 7)⟩⟩,⟨⟨Z290,(R Z1525 u26 26),Z2753,Z3958⟩,⟨Z631,Z1818,(R u57 Z2926 57),Z631⟩,⟨(R Z885 u26 26),(R u43 Z2188 43),Z3335,(R Z885 u26 26)⟩,⟨Z1193,Z2456,Z3696,Z1193⟩⟩,⟨⟨(R u71 Z366 71),(R u63 (R u27 Z1560 27) 63),Z2790,(R (R Z4025 u26 26) u90 90)⟩,⟨Z704,(R u37 Z1906 37),(R u63 (R u57 Z3117 57) 63),Z704⟩,⟨Z973,Z2260,Z3443,Z973⟩,⟨Z1222,(R u57 (R u51 Z2499 51) 57),Z3762,Z1222⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R u27 Z1367 27) u59 59),Z2647,Z3840⟩,⟨Z481,Z1631,(R (R (R Z2857 u103 103) u115 115) u127 127),Z481⟩,⟨Z774,(R Z2034 u39 39),(R u63 Z3266 63),Z774⟩,⟨Z1067,Z2348,Z3579,Z1067⟩⟩,⟨⟨(R Z164 u3 3),(R Z1497 u125 125),Z2689,Z3883⟩,⟨Z572,(R Z1735 u33 33),Z2905,Z572⟩,⟨Z805,Z2136,(R u124 Z3309 124),Z805⟩,⟨(R u71 Z1163 71),Z2375,Z3652,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1534,Z2764,Z3973⟩,⟨Z671,Z1842,(R u57 Z2951 57),Z671⟩,⟨Z903,(R (R u43 Z2195 43) u59 59),Z3359,Z903⟩,⟨Z1200,Z2465,Z3712,Z1200⟩⟩,⟨⟨(R u71 Z370 71),(R u63 (R u27 Z1566 27) 63),Z2794,(R (R Z4032 u26 26) u90 90)⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),Z3179,(R u7 Z722 7)⟩,⟨Z996,Z2264,Z3495,Z996⟩,⟨Z1226,Z2562,Z3776,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u27 Z1402 27),(R u51 Z2653 51),Z3866⟩,⟨(R u43 Z500 43),Z1655,Z2863,(R u43 Z500 43)⟩,⟨Z779,Z2056,(R u63 Z3273 63),Z779⟩,⟨Z1113,Z2361,Z3599,Z1113⟩⟩,⟨⟨Z185,Z1503,(R u124 Z2693 124),Z3940⟩,⟨Z595,Z1753,Z2911,Z595⟩,⟨(R u1 Z827 1),Z2141,Z3319,(R u1 Z827 1)⟩,⟨(R u71 Z1172 71),(R u63 (R u43 Z2388 43) 63),Z3660,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1541,Z2770,Z3992⟩,⟨Z683,Z1863,(R u124 (R u123 Z3085 123) 124),Z683⟩,⟨(R u27 Z922 27),(R u43 Z2227 43),Z3385,(R u27 Z922 27)⟩,⟨Z1205,Z2481,Z3719,Z1205⟩⟩,⟨⟨(R u65 Z424 65),(R u63 (R u27 Z1572 27) 63),Z2798,Z4110⟩,⟨(R u71 Z740 71),(R u101 Z1936 101),(R (R Z3206 u122 122) u125 125),(R u71 Z740 71)⟩,⟨Z1018,(R u124 Z2268 124),Z3512,Z1018⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2567,Z3786,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z1440 124),Z2660,Z3875⟩,⟨Z546,Z1712,Z2878,Z546⟩,⟨Z794,(R Z2061 u103 103),Z3284,Z794⟩,⟨Z1126,Z2367,Z3614,Z1126⟩⟩,⟨⟨(R Z189 u67 67),Z1510,Z2722,Z3951⟩,⟨Z602,(R Z1760 u97 97),(R u57 Z2918 57),Z602⟩,⟨Z868,(R (R Z2166 u105 105) u122 122),Z3325,Z868⟩,⟨Z1182,(R u63 (R u43 Z2401 43) 63),Z3666,Z1182⟩⟩,⟨⟨(R u7 Z343 7),Z1553,Z2783,Z4001⟩,⟨Z699,(R u37 Z1885 37),(R u63 (R u57 Z3106 57) 63),Z699⟩,⟨(R u51 (R u27 Z935 27) 51),Z2234,Z3433,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1213,Z2487,Z3756,Z1213⟩⟩,⟨⟨Z451,(R (R Z1605 u91 91) u127 127),(R u51 Z2807 51),Z4151⟩,⟨(R u71 Z751 71),(R u101 Z1940 101),(R u63 Z3220 63),(R u71 Z751 71)⟩,⟨Z1022,Z2329,Z3524,Z1022⟩,⟨(R u57 Z1254 57),(R (R Z2589 u113 113) u122 122),Z3792,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u27 Z1364 27) u59 59),(R (R u51 Z2616 51) u59 59),Z3829⟩,⟨Z473,Z1627,(R u63 Z2821 63),Z473⟩,⟨Z770,Z2030,(R u63 (R Z3236 u59 59) 63),Z770⟩,⟨Z1054,Z2342,Z3575,Z1054⟩⟩,⟨⟨Z158,Z1473,Z2686,Z3880⟩,⟨Z569,Z1728,Z2885,Z569⟩,⟨Z801,(R u57 (R u43 Z2080 43) 57),Z3306,Z801⟩,⟨(R u7 Z1145 7),Z2372,Z3619,(R u7 Z1145 7)⟩⟩,⟨⟨Z293,Z1528,Z2754,Z3961⟩,⟨Z635,Z1819,(R u57 Z2927 57),Z635⟩,⟨Z891,(R (R u43 Z2191 43) u59 59),Z3337,Z891⟩,⟨Z1195,Z2458,Z3707,Z1195⟩⟩,⟨⟨(R u71 Z367 71),(R u63 Z1562 63),Z2791,(R (R Z4027 u26 26) u90 90)⟩,⟨Z705,(R u37 Z1907 37),(R u63 (R u57 Z3118 57) 63),Z705⟩,⟨Z992,(R u124 Z2261 124),Z3452,Z992⟩,⟨Z1223,(R u57 (R u51 Z2503 51) 57),Z3763,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1394,(R u51 Z2648 51),Z3841⟩,⟨(R Z490 u90 90),Z1632,(R (R (R Z2858 u103 103) u115 115) u127 127),(R Z490 u90 90)⟩,⟨Z775,Z2051,(R u63 Z3267 63),Z775⟩,⟨Z1087,Z2356,Z3591,Z1087⟩⟩,⟨⟨Z181,(R (R Z1498 u89 89) u125 125),(R u124 Z2690 124),Z3884⟩,⟨Z584,Z1749,Z2906,Z584⟩,⟨Z809,Z2138,Z3310,Z809⟩,⟨(R u71 Z1165 71),Z2382,Z3653,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1535,Z2766,Z3980⟩,⟨Z675,Z1843,(R u57 Z2952 57),Z675⟩,⟨Z906,Z2223,Z3373,Z906⟩,⟨Z1201,Z2469,Z3713,Z1201⟩⟩,⟨⟨Z386,(R u63 Z1568 63),Z2795,Z4070⟩,⟨(R u71 Z733 71),(R u101 Z1932 101),Z3180,(R u71 Z733 71)⟩,⟨Z1004,(R u124 Z2265 124),Z3508,Z1004⟩,⟨Z1227,Z2563,Z3780,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1411,(R u51 Z2654 51),Z3868⟩,⟨(R u43 (R u27 Z503 27) 43),Z1656,Z2866,(R u43 (R u27 Z503 27) 43)⟩,⟨Z780,Z2057,(R u63 Z3274 63),Z780⟩,⟨Z1121,Z2362,Z3602,Z1121⟩⟩,⟨⟨Z186,Z1504,Z2700,(R (R Z3942 u26 26) u90 90)⟩,⟨Z596,Z1754,(R u57 Z2915 57),Z596⟩,⟨(R u65 Z840 65),Z2143,Z3321,(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),(R u63 Z2392 63),Z3661,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1542,Z2771,Z3993⟩,⟨Z685,(R Z1865 u99 99),(R u124 (R u123 Z3086 123) 124),Z685⟩,⟨(R u51 Z924 51),(R u43 Z2228 43),Z3388,(R u51 Z924 51)⟩,⟨Z1209,Z2482,Z3721,Z1209⟩⟩,⟨⟨Z440,Z1581,Z2799,Z4112⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),(R (R Z3207 u122 122) u125 125),(R u71 Z742 71)⟩,⟨Z1019,(R u124 Z2269 124),Z3515,Z1019⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2579,Z3787,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1441 u90 90) u91 91),Z2663,Z3876⟩,⟨Z549,Z1723,Z2880,Z549⟩,⟨Z795,(R u57 (R u43 Z2067 43) 57),(R u124 Z3301 124),Z795⟩,⟨Z1127,Z2368,Z3615,Z1127⟩⟩,⟨⟨(R Z190 u67 67),Z1514,(R u101 Z2729 101),Z3953⟩,⟨Z605,(R Z1761 u97 97),(R u57 Z2923 57),Z605⟩,⟨Z871,(R (R Z2167 u105 105) u122 122),Z3327,Z871⟩,⟨Z1187,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3670,Z1187⟩⟩,⟨⟨(R u7 Z344 7),(R u27 Z1554 27),Z2784,(R (R Z4018 u26 26) u90 90)⟩,⟨Z701,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3110 57),Z701⟩,⟨(R (R (R Z968 u67 67) u91 91) u115 115),Z2236,Z3434,(R (R (R Z968 u67 67) u91 91) u115 115)⟩,⟨Z1219,(R u57 (R u51 Z2490 51) 57),Z3758,Z1219⟩⟩,⟨⟨Z453,Z1606,(R u63 Z2808 63),Z4154⟩,⟨Z758,(R u101 Z1941 101),(R u63 Z3225 63),Z758⟩,⟨Z1025,Z2330,Z3545,Z1025⟩,⟨(R u27 Z1346 27),(R (R Z2591 u113 113) u122 122),Z3803,(R u27 Z1346 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u27 Z1365 27) u59 59),(R (R u51 Z2618 51) u59 59),Z3830⟩,⟨Z477,Z1628,(R u63 (R u51 Z2824 51) 63),Z477⟩,⟨Z771,Z2031,(R u63 (R Z3237 u59 59) 63),Z771⟩,⟨Z1056,Z2345,Z3577,Z1056⟩⟩,⟨⟨Z159,(R (R Z1495 u89 89) u125 125),(R u124 Z2687 124),Z3881⟩,⟨Z570,Z1729,Z2888,Z570⟩,⟨Z803,Z2117,(R u124 Z3307 124),Z803⟩,⟨(R u7 Z1149 7),Z2373,Z3620,(R u7 Z1149 7)⟩⟩,⟨⟨(R Z295 u69 69),Z1529,Z2755,(R (R Z3962 u26 26) u90 90)⟩,⟨Z652,Z1831,(R u57 Z2928 57),Z652⟩,⟨Z894,(R (R u43 Z2193 43) u59 59),Z3339,Z894⟩,⟨Z1197,Z2460,Z3708,Z1197⟩⟩,⟨⟨(R u71 Z368 71),(R u63 Z1563 63),Z2792,(R (R Z4028 u26 26) u90 90)⟩,⟨(R u7 Z714 7),(R u37 Z1910 37),Z3158,(R u7 Z714 7)⟩,⟨Z994,Z2262,Z3458,Z994⟩,⟨Z1224,Z2541,Z3764,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z1399 27),(R u51 Z2650 51),Z3854⟩,⟨Z493,Z1653,Z2859,Z493⟩,⟨Z776,Z2054,(R u63 Z3268 63),Z776⟩,⟨Z1103,Z2358,Z3595,Z1103⟩⟩,⟨⟨Z182,Z1500,(R u124 Z2691 124),Z3885⟩,⟨Z586,Z1750,Z2907,Z586⟩,⟨Z811,Z2139,(R Z3314 u127 127),Z811⟩,⟨(R u71 Z1169 71),(R u43 Z2383 43),Z3656,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1536,Z2767,(R (R Z3981 u26 26) u90 90)⟩,⟨Z678,Z1859,(R u57 Z2954 57),Z678⟩,⟨Z917,(R u43 Z2224 43),Z3382,Z917⟩,⟨Z1202,Z2475,Z3716,Z1202⟩⟩,⟨⟨Z387,(R u63 Z1569 63),Z2796,Z4073⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),Z3181,(R u71 Z736 71)⟩,⟨Z1010,(R u124 Z2266 124),Z3509,Z1010⟩,⟨Z1229,Z2564,Z3782,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z1438 124),(R u51 Z2657 51),Z3873⟩,⟨(R u43 (R u27 Z509 27) 43),Z1657,Z2869,(R u43 (R u27 Z509 27) 43)⟩,⟨Z787,(R Z2059 u103 103),Z3278,Z787⟩,⟨Z1123,Z2365,Z3604,Z1123⟩⟩,⟨⟨Z187,Z1508,(R u37 Z2703 37),Z3945⟩,⟨Z597,Z1755,(R u57 Z2916 57),Z597⟩,⟨(R (R Z859 u89 89) u113 113),Z2161,Z3322,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1175 71),(R u63 (R u43 Z2394 43) 63),Z3663,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1546,Z2780,Z3995⟩,⟨Z687,(R Z1868 u99 99),(R u124 (R u123 Z3088 123) 124),Z687⟩,⟨(R u51 (R u27 Z926 27) 51),(R u43 Z2230 43),Z3390,(R u51 (R u27 Z926 27) 51)⟩,⟨Z1210,Z2484,Z3722,Z1210⟩⟩,⟨⟨Z444,Z1582,Z2804,Z4133⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),(R Z3208 u125 125),(R u71 Z745 71)⟩,⟨Z1020,(R u101 Z2304 101),Z3519,Z1020⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2586,Z3789,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨Z141,Z1447,Z2666,Z3877⟩,⟨Z552,Z1724,Z2881,Z552⟩,⟨Z797,(R u57 Z2070 57),(R u124 Z3302 124),Z797⟩,⟨Z1128,Z2369,Z3616,Z1128⟩⟩,⟨⟨(R Z270 u5 5),Z1515,(R u101 Z2736 101),Z3954⟩,⟨(R Z621 u5 5),(R Z1763 u97 97),(R u57 Z2924 57),(R Z621 u5 5)⟩,⟨Z877,(R (R Z2168 u105 105) u122 122),Z3328,Z877⟩,⟨Z1189,Z2435,Z3689,Z1189⟩⟩,⟨⟨(R u71 Z361 71),Z1555,Z2786,(R (R Z4019 u26 26) u90 90)⟩,⟨Z702,(R u101 Z1892 101),(R u57 Z3112 57),Z702⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z2238,Z3437,(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨Z1220,(R u57 Z2493 57),Z3759,Z1220⟩⟩,⟨⟨Z455,Z1611,(R u63 (R u51 Z2811 51) 63),Z4163⟩,⟨Z761,Z2011,(R u63 (R Z3232 u59 59) 63),Z761⟩,⟨Z1028,Z2335,Z3550,Z1028⟩,⟨(R u27 Z1349 27),(R (R Z2592 u113 113) u122 122),Z3823,(R u27 Z1349 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u27 Z1366 27) u59 59),(R (R u51 Z2619 51) u59 59),Z3835⟩,⟨Z479,Z1629,(R (R (R Z2853 u103 103) u115 115) u127 127),Z479⟩,⟨Z772,(R Z2033 u39 39),Z3264,Z772⟩,⟨Z1058,Z2346,Z3578,Z1058⟩⟩,⟨⟨Z161,(R (R Z1496 u89 89) u125 125),(R u124 Z2688 124),Z3882⟩,⟨Z571,Z1732,Z2898,Z571⟩,⟨Z804,Z2124,(R u124 Z3308 124),Z804⟩,⟨(R u71 Z1158 71),Z2374,Z3635,(R u71 Z1158 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1530,Z2758,Z3964⟩,⟨Z664,Z1839,(R (R u57 Z2929 57) u59 59),Z664⟩,⟨Z897,(R (R u43 Z2194 43) u59 59),Z3351,Z897⟩,⟨Z1199,Z2461,Z3710,Z1199⟩⟩,⟨⟨(R u71 Z369 71),(R u27 Z1565 27),Z2793,(R (R Z4030 u26 26) u90 90)⟩,⟨(R u7 Z719 7),(R u37 Z1912 37),Z3178,(R u7 Z719 7)⟩,⟨Z995,(R u124 Z2263 124),Z3469,Z995⟩,⟨Z1225,Z2557,Z3775,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u27 Z1400 27),(R u51 Z2651 51),Z3861⟩,⟨(R u27 Z499 27),Z1654,Z2862,(R u27 Z499 27)⟩,⟨Z777,Z2055,(R u63 Z3272 63),Z777⟩,⟨Z1112,Z2359,Z3596,Z1112⟩⟩,⟨⟨Z183,Z1502,Z2692,Z3886⟩,⟨Z589,Z1752,Z2910,Z589⟩,⟨(R u1 Z817 1),Z2140,Z3318,(R u1 Z817 1)⟩,⟨(R u71 Z1171 71),(R u63 Z2385 63),Z3658,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1540,Z2768,Z3987⟩,⟨Z679,Z1862,(R u124 (R u123 Z3084 123) 124),Z679⟩,⟨(R u27 Z919 27),(R u43 Z2225 43),Z3384,(R u27 Z919 27)⟩,⟨Z1203,Z2479,Z3718,Z1203⟩⟩,⟨⟨(R u65 Z415 65),(R u63 (R u27 Z1571 27) 63),Z2797,Z4107⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),(R (R Z3205 u122 122) u125 125),(R u71 Z739 71)⟩,⟨Z1013,Z2267,Z3510,Z1013⟩,⟨Z1232,Z2565,Z3784,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z1439 124),Z2659,Z3874⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z1658,Z2875,(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z790,(R Z2060 u103 103),Z3279,Z790⟩,⟨Z1124,Z2366,Z3613,Z1124⟩⟩,⟨⟨(R Z188 u67 67),Z1509,(R u37 Z2710 37),Z3948⟩,⟨Z598,Z1758,(R u57 Z2917 57),Z598⟩,⟨Z864,(R (R Z2164 u105 105) u122 122),Z3324,Z864⟩,⟨Z1177,(R u43 Z2395 43),Z3665,Z1177⟩⟩,⟨⟨(R u7 Z342 7),(R Z1547 u90 90),Z2781,(R (R Z3999 u26 26) u90 90)⟩,⟨Z690,(R Z1869 u99 99),(R u124 (R Z3104 u122 122) 124),Z690⟩,⟨(R u51 (R u27 Z932 27) 51),(R u43 Z2232 43),Z3432,(R u51 (R u27 Z932 27) 51)⟩,⟨Z1212,Z2486,Z3724,Z1212⟩⟩,⟨⟨Z447,(R (R Z1604 u91 91) u127 127),Z2806,Z4149⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),(R (R Z3209 u122 122) u125 125),(R u71 Z748 71)⟩,⟨Z1021,(R (R Z2325 u105 105) u125 125),Z3522,Z1021⟩,⟨(R u57 Z1253 57),(R (R Z2588 u113 113) u122 122),Z3791,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨Z155,Z1469,(R u124 Z2684 124),Z3878⟩,⟨Z558,Z1726,Z2883,Z558⟩,⟨Z798,(R u57 Z2074 57),(R u124 Z3303 124),Z798⟩,⟨Z1129,Z2370,Z3617,Z1129⟩⟩,⟨⟨Z287,Z1516,(R (R Z2748 u113 113) u125 125),Z3956⟩,⟨Z628,(R u51 (R u43 Z1773 43) 51),(R u57 Z2925 57),Z628⟩,⟨Z880,(R Z2169 u122 122),Z3333,Z880⟩,⟨Z1191,Z2437,Z3690,Z1191⟩⟩,⟨⟨(R u71 Z365 71),(R u63 Z1557 63),Z2788,(R (R Z4022 u26 26) u90 90)⟩,⟨Z703,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 (R u57 Z3116 57) 63),Z703⟩,⟨Z970,Z2241,Z3439,Z970⟩,⟨Z1221,(R u57 Z2497 57),Z3760,Z1221⟩⟩,⟨⟨Z467,Z1617,(R u63 Z2815 63),Z467⟩,⟨Z764,Z2025,(R u63 (R Z3233 u59 59) 63),Z764⟩,⟨(R Z1044 u5 5),Z2340,Z3572,(R Z1044 u5 5)⟩,⟨(R u27 Z1353 27),(R Z2593 u122 122),Z3826,(R u27 Z1353 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1569687 ok1569687)
