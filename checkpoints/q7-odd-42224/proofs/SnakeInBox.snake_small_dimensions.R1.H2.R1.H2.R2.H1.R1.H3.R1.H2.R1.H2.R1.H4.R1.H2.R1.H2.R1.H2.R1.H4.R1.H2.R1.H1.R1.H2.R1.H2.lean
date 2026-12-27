import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3490079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 16107864148) (lf 15235063971) (lf 15235063971)) (lf 140200686117023) (lf 123709890961569)) (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (lf 26941055131685) (lf 13490512069) (lf 68726792429613)) (node (node (lf 47832447000599) (lf 10469531676) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447573) (lf 990910679573217428) (lf 827477)) (node (node (lf 121508719763613) (lf 13893058618) (lf 121508719763613) (lf 121508719763613)) (lf 9224227824150620029098) (lf 14832853203) (lf 70926889394241))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 126459138850916) (lf 15369412773) (lf 15369412773)) (lf 70922862583865) (lf 15906676963)) (node (node (lf 10805715085) (lf 10469212167) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 6241787981) (lf 139104127393965)) (node (node (lf 7895918115861830975622) (lf 105564659515436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 9076798001593970114710) (lf 17249018073)) (node (node (lf 10805829787) (lf 123158187999296) (lf 10805829787) (lf 10805829787)) (lf 35738221912093) (lf 123709890978005) (lf 141304224686305))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 9445602264933595545760) (lf 15503777959)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 11879702701) (lf 1695943) (lf 140203773452463)) (node (node (lf 7969714099905612644488) (lf 13087703092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023607) (lf 66526963769417) (lf 141304224653501)) (node (node (lf 53328528777233) (lf 1966147) (lf 53328528777233) (lf 53328528777233)) (lf 106115557138589) (lf 1826911) (lf 3522821))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 117111478853765) (lf 1117024664420122824)) (node (node (lf 117108525703317) (lf 105563317338136) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 14430150867) (lf 2023635)) (node (node (lf 102815008776339) (lf 109963377180726) (lf 102815008776339) (lf 102815008776339)) (lf 12953526453) (lf 136903762026697) (lf 141304358756543)) (node (node (lf 123705863938193) (lf 14362001487) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956087) (lf 9371954918370892693662) (lf 3375385)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 123159664394326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 9445746397716005191888)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 130304007577771) (lf 745551) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 13892812828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163571348) (lf 1761367) (lf 16712130775)) (node (node (lf 6936696433977169445004) (lf 125356808634426) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227823600260169882) (lf 14967070875) (lf 141304359002353))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 139653278580836) (lf 125905692565637) (lf 125905692565637)) (lf 96718788228421268288176160) (lf 15906676933)) (node (node (lf 11879587985) (lf 12080021511) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 84628054252200188107210772) (lf 116559775957036) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 135801968320663) (lf 48934106603545) (lf 16980599003)) (node (node (lf 10671579287) (lf 138551351017536) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 139103053766813) (lf 141303956250817))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (lf 11879637129) (lf 1614019) (lf 1974503)) (node (node (lf 29139004497941) (lf 15033171975) (lf 29139004497941) (lf 29139004497941)) (lf 16174686383) (lf 53331750395977) (lf 16175194349)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 123709622509781) (lf 1153060609606779068)) (node (node (lf 53330676293649) (lf 16913031292) (lf 53330676293649) (lf 53330676293649)) (lf 103915996946589) (lf 53332690001951) (lf 3326217))) (node (node (node (lf 9887797121270329483268) (lf 3490145) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129204361732267) (lf 7822338331541218279556) (lf 1630363545496281130)) (node (node (lf 99516339626117) (lf 116558433779736) (lf 99516339626117) (lf 99516339626117)) (lf 12282388643) (lf 14430134419) (lf 2056371)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622837) (lf 123709622395033) (lf 9445881521099734106302)) (node (node (lf 123708011454617) (lf 1966159) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 106389051217826615441096736) (lf 3490073)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 138552827412566) (lf 15369281699) (lf 15369281699)) (lf 7084410014100092207262) (lf 9445746396616225063072)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 6936768500368374268044) (lf 1794253) (lf 132507057823949)) (node (node (lf 118207768879251) (lf 125354795368476) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 12617996333166656798742) (lf 17114783927)) (node (node (lf 8117414155484147122316) (lf 139650460008506) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026781) (lf 53332555817045) (lf 141304358969569))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 16644964472) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744829) (lf 1062975421309026468)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 15906611405) (lf 69826438324327)) (node (node (lf 84122774184073) (lf 16107536428) (lf 84122774184073) (lf 84122774184073)) (lf 9076626847213796245654) (lf 66526426882121) (lf 17114816699)) (node (node (lf 14966579351) (lf 1597519) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 139103322218701) (lf 9482770506746634698944))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 40133852274697) (lf 40133852274697)) (lf 1450149) (lf 1613893) (lf 16175112393)) (node (node (lf 86321931657363) (lf 1966087) (lf 86321931657363) (lf 86321931657363)) (lf 16174686381) (lf 132506252353741) (lf 16175194289)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 123709622509769) (lf 1720445434923434078)) (node (node (lf 123705863954589) (lf 117661166649416) (lf 123705863954589) (lf 123705863954589)) (lf 7084401006900703232156) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 95118293082253) (lf 3506535) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649251) (lf 8486430125394151096454) (lf 15906726059)) (node (node (lf 6641530511650192507012) (lf 16107372568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 6863008549520194945170) (lf 12544200349672429617172) (lf 1126035161941164210)) (node (node (lf 18143888236565) (lf 16107618358) (lf 18143888236565) (lf 18143888236565)) (lf 16711622809) (lf 8265118743802991411352) (lf 9408965512754617893054)) (node (node (lf 8265006124671624773784) (lf 16912449615) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691405495) (lf 106390194929469984315408416) (lf 3277083)))) (node (node (node (node (lf 872488965) (lf 3473719) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 16107962464) (lf 12148121765) (lf 12148121765)) (lf 9371810785588483047582) (lf 15504007331)) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (lf 8707709974640019669132) (lf 1925339) (lf 132507057627309)) (node (node (lf 100615985488019) (lf 139648446742556) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835849238) (lf 8191327264458147414166) (lf 9372063017957162926262)) (node (node (lf 6375612447) (lf 12885549120) (lf 6375612447) (lf 6375612447)) (lf 33539064438813) (lf 53332555767837) (lf 141304358772929))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 139654620758136) (lf 12282290339) (lf 12282290339)) (lf 141300197695649) (lf 196819964190758)) (node (node (lf 14161191059) (lf 1597575) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 647239) (lf 140203907735787)) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558581) (lf 66526963769429) (lf 14020102025498287898684)) (node (node (lf 53328528793629) (lf 15033172035) (lf 53328528793629) (lf 53328528793629)) (lf 103916399599773) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 10268778629) (lf 3539287) (lf 10268778629) (lf 10268778629)) (lf 828759099600830600) (lf 55530236715013) (lf 16712081609)) (node (node (lf 117108525670547) (lf 16912539772) (lf 117108525670547) (lf 117108525670547)) (lf 16174817457) (lf 132505178546321) (lf 17248952529)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 88521223381137) (lf 136352864600136) (lf 88521223381137) (lf 88521223381137)) (lf 1564735) (lf 140202699612375) (lf 3457297))) (node (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053937981860438178) (lf 12101460473106039095364) (lf 15772442795)) (node (node (lf 1237015) (lf 98966515908636) (lf 1237015) (lf 1237015)) (lf 101716973740181) (lf 121510599237781) (lf 991285)) (node (node (lf 85837127663781805736230924) (lf 105565599039546) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1414164371881811994) (lf 1794139) (lf 70927023808577)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 123710025179345) (lf 3440925))))) (node (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 136353669906516) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 141302345474209)) (node (node (lf 9961593105864873607174) (lf 3473785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055131661) (lf 14564270279) (lf 132507057873125)) (node (node (lf 47832446984211) (lf 13087506460) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 972894631594852500) (lf 827445)) (node (node (lf 103914386137229) (lf 116560715481146) (lf 103914386137229) (lf 103914386137229)) (lf 9224227824150620029082) (lf 16846135515) (lf 70926620958785))) (node (node (node (lf 78582687194285503361908741) (lf 3440955) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15369281669) (lf 16107995236) (lf 15369281669) (lf 15369281669)) (lf 96716463925156082222497824) (lf 15369789637)) (node (node (lf 11879456909) (lf 10470088732) (lf 11879456909) (lf 11879456909)) (lf 3154468903) (lf 5167947789) (lf 9298240007368016167116)) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 1777753) (lf 1153058410315055288)) (node (node (lf 10805829783) (lf 125357211287616) (lf 10805829783) (lf 10805829783)) (lf 68723839311917) (lf 139103322218715) (lf 141304224686273))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (lf 11879637157) (lf 9445602264933327044768) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 14228185172) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783085) (lf 1827023) (lf 8855513644349823500462)) (node (node (lf 7969822190145161576596) (lf 109963242962996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 53332287234073) (lf 141304224522429)) (node (node (lf 53330676293661) (lf 1966275) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 125908377247941) (lf 1925227)) (node (node (lf 99516071190661) (lf 13087473688) (lf 99516071190661) (lf 99516071190661)) (lf 12148170915) (lf 14698586323) (lf 2023603)) (node (node (lf 120407194820755) (lf 12214460470) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 119311307448473) (lf 140204578824383)) (node (node (lf 123708011454621) (lf 15033172047) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 9371950412022486253726) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 9445746397716005191840)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 876623) (lf 130307900350637)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 828761849185206420) (lf 1540282755513507910) (lf 16712130743)) (node (node (lf 8117288054694580748428) (lf 16107651130) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 16846119067) (lf 141304359002337))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 16108011622) (lf 125906229436549) (lf 125906229436549)) (lf 96718788228421268019740704) (lf 15906676901)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 84628054252200188107210760) (lf 117659287601196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7010591510958326464662) (lf 53332287348809) (lf 16980598971)) (node (node (lf 12819095707) (lf 139650862661696) (lf 12819095707) (lf 12819095707)) (lf 68723570745373) (lf 123709890928845) (lf 141303956119745))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 13745036271621) (lf 13745036271621)) (lf 1450151) (lf 1630403) (lf 2040039)) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 53331750395921) (lf 132507192107217)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 119311441764553) (lf 1139548160517701820)) (node (node (lf 87046200935750735069642768) (lf 17047249022) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 69825498701855) (lf 3195149))) (node (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 8412634141899923931268) (lf 16040960235)) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 981886983952629915) (lf 123157516910646) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280857) (lf 136904298930329) (lf 9445881521099733975230)) (node (node (lf 123708011454609) (lf 1966287) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705591) (lf 106390194929471084095537184) (lf 3522841)))) (node (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 139652339056726) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588751548590) (lf 15772459235)) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486564) (lf 1925325) (lf 132507057823917)) (node (node (lf 100615985504407) (lf 16107405340) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973103861798) (lf 122610110882003) (lf 16577781975)) (node (node (lf 8117414157133615890572) (lf 12885450816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311931) (lf 53332555816989) (lf 141304358969537))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 16913399932) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744825) (lf 1892455)) (node (node (lf 1234000593027235859) (lf 12885426183) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16040452263) (lf 14832738445) (lf 69826438324271)) (node (node (lf 119307280507029) (lf 136350985551916) (lf 119307280507029) (lf 119307280507029)) (lf 9076653869361651826838) (lf 48934106505241) (lf 16846250171)) (node (node (lf 14966841503) (lf 14227767363) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 139103322218653) (lf 9482770504547611443392))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1515685) (lf 55530505183301) (lf 1974501)) (node (node (lf 99516071190675) (lf 1966215) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 132505178579089) (lf 17248952557)) (node (node (lf 10404368998033204142098) (lf 16107601972) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297269) (lf 136904298930391) (lf 1720445434923434046)) (node (node (lf 106113677910169) (lf 123158724870216) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697948) (lf 140202833862871) (lf 3260687))) (node (node (node (lf 95118293049477) (lf 3506539) (lf 95118293049477) (lf 95118293049477)) (lf 129204361715875) (lf 8486466157489704943750) (lf 16040943843)) (node (node (lf 7822122132367603810436) (lf 136349643374616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 121510330785989) (lf 1024121)) (node (node (lf 51129505521691) (lf 136351656640566) (lf 51129505521691) (lf 51129505521691)) (lf 1531963) (lf 9150562459341049888920) (lf 2105473)) (node (node (lf 8265006124671624773776) (lf 16913129596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 123710025212121) (lf 3326235)))) (node (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 136354475212896) (lf 11611185285) (lf 11611185285)) (lf 9371806279240076607646) (lf 15772442787)) (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 98967589650476) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 9076798002144061571222) (lf 2039929)) (node (node (lf 2080595991) (lf 13893107776) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 53332555702301) (lf 141304224751857))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 139654889193596) (lf 12282355879) (lf 12282355879)) (lf 141300197630113) (lf 196819494158374)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 778319) (lf 132507192090799)) (node (node (lf 88520954912905) (lf 102266661453876) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 53332287332377) (lf 139105067180253)) (node (node (lf 35736342732825) (lf 15033983072) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021037) (lf 139103053652125) (lf 3252619))) (node (node (node (lf 10268844169) (lf 3359067) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 46734412128261) (lf 2040049)) (node (node (lf 117110136283283) (lf 17046757502) (lf 117110136283283) (lf 117110136283283)) (lf 16174686353) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (lf 12416639129) (lf 123709622493385) (lf 141304358985951)) (node (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 140202699579551) (lf 3522835))) (node (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430763) (lf 12101460469257547055112) (lf 16846250155)) (node (node (lf 30238247673875) (lf 100066027552796) (lf 30238247673875) (lf 30238247673875)) (lf 103915996995749) (lf 119311307415701) (lf 1024101)) (node (node (lf 103914654638235) (lf 13087752250) (lf 103914654638235) (lf 103914654638235)) (lf 105016045559979) (lf 6376087579) (lf 70927023611969)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 106115691372703) (lf 123710025179297) (lf 3473693))))) (node (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 138552693194836) (lf 15235080355) (lf 15235080355)) (lf 105015911309471) (lf 123709622460577)) (node (node (lf 1302673) (lf 3506553) (lf 1302673) (lf 1302673)) (lf 59926672416781) (lf 14564270277) (lf 139104396091627)) (node (node (lf 47832447049751) (lf 109961632350236) (lf 47832447049751) (lf 47832447049751)) (lf 6936804533563976614036) (lf 990909030104334484) (lf 696373)) (node (node (lf 121508719730837) (lf 117660227125306) (lf 121508719730837) (lf 121508719730837)) (lf 9224227824150619963546) (lf 14832853147) (lf 14167680482238421467232))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 136354743648356) (lf 99517413499013) (lf 99517413499013)) (lf 96718788228421268288241712) (lf 130307497681093)) (node (node (lf 10805715081) (lf 11543085063) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 1253401) (lf 109962706092076) (lf 1253401) (lf 1253401)) (lf 135802505322663) (lf 53332287348821) (lf 17114833147)) (node (node (lf 12819112095) (lf 16107700288) (lf 12819112095) (lf 12819112095)) (lf 68723839311901) (lf 139103053766869) (lf 141304224555201))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (lf 11208532105) (lf 9445602263833815416992) (lf 16175128805)) (node (node (lf 46730922074131) (lf 14362001415) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 1958095) (lf 9372026984762365821102)) (node (node (lf 7969822186296669536392) (lf 12080242740) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 66526963769369) (lf 1153060609606910172)) (node (node (lf 53328528744465) (lf 16643981379) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472877) (lf 69825498701915) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (lf 96218878664867) (lf 117111747289221) (lf 7315742763)) (node (node (lf 117108257235077) (lf 109961363914776) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 14295916691) (lf 2056419)) (node (node (lf 120409073868947) (lf 13893025846) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 136903762026649) (lf 140203773386943)) (node (node (lf 106113677861009) (lf 15301640271) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956063) (lf 1843297) (lf 3424537)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 16107880534) (lf 11611185315) (lf 11611185315)) (lf 140200551833775) (lf 9445746397716005126304)) (node (node (lf 1433759) (lf 3391869) (lf 1433759) (lf 1433759)) (lf 103915460010125) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (lf 846776247694688404) (lf 1540282755513507862) (lf 17114783975)) (node (node (lf 8117414157133615939732) (lf 136351925076026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 9224371956933029675162) (lf 141304359002305))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 136354877866086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96718788228420168508112928) (lf 15369543845)) (node (node (lf 7674638256168252833928) (lf 12214255623) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 84628054252200188107194376) (lf 123156845821996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9076653869361651925158) (lf 66526963769431) (lf 17114816747)) (node (node (lf 14966579355) (lf 13422362691) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 139103322218709) (lf 141303419248833))) (node (node (node (lf 40133315338245) (lf 3424597) (lf 40133315338245) (lf 40133315338245)) (lf 1368201) (lf 1728707) (lf 1892553)) (node (node (lf 46730922074117) (lf 15301640199) (lf 46730922074117) (lf 46730922074117)) (lf 12953460909) (lf 53331750363153) (lf 17248952559)) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719541) (lf 136903762043093) (lf 1153060608667254972)) (node (node (lf 88521357631641) (lf 13422420040) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 105785658223678075989245982) (lf 3162383))) (node (node (node (lf 95117487743109) (lf 3359079) (lf 95117487743109) (lf 95117487743109)) (lf 129204227498147) (lf 56630687899719) (lf 15906726115)) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 1744981) (lf 1859763)) (node (node (lf 981886983952621714) (lf 125356540198966) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526425) (lf 136903761928345) (lf 9445881521099197104318)) (node (node (lf 7084274890716363292816) (lf 16643981391) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705583) (lf 106390194929471084095471648) (lf 3195163)))) (node (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751548574) (lf 15369789603)) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (lf 8707655931444491223180) (lf 1794243) (lf 139104396091597)) (node (node (lf 118208171548823) (lf 136349911810076) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103861782) (lf 122610110881943) (lf 16577781943)) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 53332555767885) (lf 141304358904033))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 17047617662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 141300197744817) (lf 61029808136231)) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 15906480269) (lf 69826438291503)) (node (node (lf 88520954929289) (lf 138550008840236) (lf 88520954929289) (lf 88520954929289)) (lf 9076653868811560468630) (lf 66526426882073) (lf 16846119099)) (node (node (lf 1318945) (lf 14228676692) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 139103053717709) (lf 9482761497348356702400))) (node (node (node (lf 84122371432581) (lf 3473751) (lf 84122371432581) (lf 84122371432581)) (lf 1351817) (lf 42336097181701) (lf 2040037)) (node (node (lf 117108257235091) (lf 16643981319) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833297) (lf 132506252353737) (lf 16175177937)) (node (node (lf 10404369013426501148690) (lf 136351522422836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953526455) (lf 123709622509721) (lf 1720445434923302974)) (node (node (lf 123705863954585) (lf 125357748158536) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401632412) (lf 123710025162911) (lf 3293455))) (node (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (lf 129205167022243) (lf 1646665) (lf 16846282987)) (node (node (lf 7822230218758660702340) (lf 138548666662936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11363464596172608667668) (lf 121510330785941) (lf 991333)) (node (node (lf 85835946946058649289785356) (lf 138550679928886) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11584834534455803985946) (lf 9150593986187843141784) (lf 70927023841377)) (node (node (lf 8265006124671624741008) (lf 17046683727) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405471) (lf 123710025212113) (lf 3375389)))) (node (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 138553498501216) (lf 15369347237) (lf 15369347237)) (lf 1581121) (lf 8634112179769926238370)) (node (node (lf 82209907429036952849055752) (lf 3244417) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719399) (lf 1679437) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 100067101294636) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 9076770979996205891734) (lf 1693423836756377656)) (node (node (lf 6375858207) (lf 116561118134336) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 68725987057693) (lf 141304224751841))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (lf 15503581351) (lf 7121298999747529801888) (lf 1612349146650951718)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 909391) (lf 140203907735783)) (node (node (lf 119309428072601) (lf 105565196386356) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136309) (lf 66526426865737) (lf 139105067180221)) (node (node (lf 53328528777241) (lf 15301640259) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3293443))) (node (node (node (lf 13490069641) (lf 3391835) (lf 13490069641) (lf 13490069641)) (lf 32438747504683) (lf 117111747322053) (lf 1974473)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607889) (lf 8855446076609906966728) (lf 2056439)) (node (node (lf 120407060603027) (lf 105565330604086) (lf 120407060603027) (lf 120407060603027)) (lf 16711622839) (lf 136904298930389) (lf 141304358985919)) (node (node (lf 123705863938201) (lf 14227767375) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244511) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 1053944579064422562) (lf 12101460473106039095304) (lf 9224444023324234498218)) (node (node (lf 30238650343447) (lf 102265050841116) (lf 30238650343447) (lf 30238650343447)) (lf 103915996995733) (lf 121510330671253) (lf 1024085)) (node (node (lf 121506572230805) (lf 109963645616186) (lf 121506572230805) (lf 121506572230805)) (lf 105016045559963) (lf 1558297154291458074) (lf 70926889590881)) (node (node (lf 11208532131) (lf 125358553464916) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 123709890961617) (lf 3522845))))) (node (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 139652204838996) (lf 15235113123) (lf 15235113123)) (lf 140200551866551) (lf 141302345441441)) (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (lf 90673421238059478307602444) (lf 647245) (lf 132507057873069)) (node (node (lf 84022336846697872777953286) (lf 10469629980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846777897163571364) (lf 990910679573102740) (lf 17114800375)) (node (node (lf 121508719730829) (lf 123157785346106) (lf 121508719730829) (lf 121508719730829)) (lf 9224218816401005428890) (lf 16846151899) (lf 141304359002361))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 96718788228421268288241696) (lf 125909316706469)) (node (node (lf 14026940553) (lf 11543830572) (lf 14026940553) (lf 14026940553)) (lf 11879702699) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 84626873552489231146975240) (lf 13892943916) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 135802505322647) (lf 66526426882133) (lf 16980599019)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 121510733455517) (lf 141303956250849))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (lf 1368229) (lf 565315) (lf 1892581)) (node (node (lf 15944596496389) (lf 14362402902) (lf 15944596496389) (lf 15944596496389)) (lf 12953460911) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 7969822190145161576584) (lf 13893009460) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 66526426767385) (lf 1153060609606910140)) (node (node (lf 53330676293657) (lf 16644595832) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 69825498701911) (lf 3178761))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (lf 102816082665643) (lf 125908377182341) (lf 7449960491)) (node (node (lf 117110136316053) (lf 10201194520) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 14698602707) (lf 2056403)) (node (node (lf 837756402579759250) (lf 116560447045686) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622745) (lf 136904298930377) (lf 9445881521099734106334)) (node (node (lf 123705863905425) (lf 15302516836) (lf 123705863905425) (lf 123705863905425)) (lf 34638576148527) (lf 106390194929471084095537232) (lf 3473689)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 136353804124246) (lf 12148056227) (lf 12148056227)) (lf 140200551833759) (lf 9445746397715736690848)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 1679555) (lf 139104396091621)) (node (node (lf 100615582834835) (lf 123155772080156) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 1540279456911376406) (lf 17114783959)) (node (node (lf 8117414157133615939724) (lf 138550948364346) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026797) (lf 1810525) (lf 141304358969585))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 130307497435301)) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 13758931085) (lf 1957999)) (node (node (lf 88520954929301) (lf 125355869110316) (lf 88520954929301) (lf 88520954929301)) (lf 9076653869361651925142) (lf 53332287348761) (lf 17114816731)) (node (node (lf 12819095703) (lf 13423370312) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 123709890928797) (lf 9482770506747171700960))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 40133852209157) (lf 40133852209157)) (lf 11879620745) (lf 1859779) (lf 16712081637)) (node (node (lf 46731190509573) (lf 15301927012) (lf 46731190509573) (lf 46731190509573)) (lf 11879686289) (lf 12396576851988690042896) (lf 16175194321)) (node (node (lf 32437539397651) (lf 125356405981236) (lf 32437539397651) (lf 32437539397651)) (lf 12416639157) (lf 119311441764505) (lf 2089087)) (node (node (lf 106113677910173) (lf 116561655005256) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 123710025195735) (lf 3211535))) (node (node (node (lf 112709673787525) (lf 3457383) (lf 112709673787525) (lf 112709673787525)) (lf 129205167038635) (lf 7896134315035445444742) (lf 16846266603)) (node (node (lf 117110136283269) (lf 125354526933016) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 6241820693) (lf 1728691)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 16711688377) (lf 9150593986187843240136) (lf 9445881518900173848766)) (node (node (lf 8264866511433774596240) (lf 16644694136) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705567) (lf 106390194929471083827036192) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 126458870415456) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751483038) (lf 15772475619)) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 1925315) (lf 139104396091565)) (node (node (lf 118209782161559) (lf 138548935098396) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501730326) (lf 9076798002144061571270) (lf 16577650871)) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 68725987057749) (lf 141304358904001))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 138555109113976) (lf 11745419427) (lf 11745419427)) (lf 141300197728433) (lf 196819964190790)) (node (node (lf 10403094675) (lf 1597447) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 663631) (lf 13503516619794991923246)) (node (node (lf 119307817394327) (lf 139649520484396) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 53332287332425) (lf 2072701)) (node (node (lf 18144022470681) (lf 14362894422) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021045) (lf 121510330736797) (lf 3195139))) (node (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (lf 1515697) (lf 55531042054213) (lf 1876169)) (node (node (lf 99516339626131) (lf 16644104312) (lf 99516339626131) (lf 99516339626131)) (lf 12953460881) (lf 123709085524113) (lf 16175177905)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 119311441666201) (lf 14093889002892771967038)) (node (node (lf 123708011454623) (lf 16107765832) (lf 123708011454623) (lf 123708011454623)) (lf 9298010295745849426076) (lf 140202833862815) (lf 3408145))) (node (node (node (lf 918820095555379332) (lf 3342703) (lf 918820095555379332) (lf 918820095555379332)) (lf 837765199746654370) (lf 44535120437257) (lf 16040943787)) (node (node (lf 7822230220957683957892) (lf 94568469331996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447603) (lf 121510599237829) (lf 991317)) (node (node (lf 85837127663781805736280084) (lf 139650191573046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371881812010) (lf 9150593986187708924056) (lf 70927023808609)) (node (node (lf 8265006124671490523280) (lf 17047347326) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117051) (lf 123710025212065) (lf 3391773)))) (node (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 139653010145376) (lf 12148056197) (lf 12148056197)) (lf 35738356228129) (lf 1876069)) (node (node (lf 9731940489) (lf 10201653272) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 5436448837) (lf 130307497500845)) (node (node (lf 6715326495144419672198) (lf 102266124582956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841255) (lf 9076798002144061472918) (lf 16712130777)) (node (node (lf 86441664369572614550798358) (lf 117660629778496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311925) (lf 68725718556701) (lf 141304224751809))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (lf 15503646887) (lf 9445602264933595545776) (lf 16040911015)) (node (node (lf 7748434236364146507923) (lf 1695879) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1369121227842879504) (lf 1712335) (lf 140203907735727)) (node (node (lf 6789122479188201341064) (lf 12080144436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558553) (lf 66526426865689) (lf 141304224653533)) (node (node (lf 35736342732817) (lf 15302418532) (lf 35736342732817) (lf 35736342732817)) (lf 106115557138605) (lf 9298167940976811278492) (lf 3449251))) (node (node (node (lf 13490135177) (lf 3277151) (lf 13490135177) (lf 13490135177)) (lf 32438613270563) (lf 125908377215173) (lf 2040009)) (node (node (lf 99516339658901) (lf 98966247473176) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 8265082710607389065360) (lf 2023651)) (node (node (lf 120409073885339) (lf 13087719478) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 123709622493337) (lf 141304358953151)) (node (node (lf 106113677893777) (lf 14228774996) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956091) (lf 9371954918371161129118) (lf 3277079))) (node (node (node (lf 647199) (lf 3424633) (lf 647199) (lf 647199)) (lf 1417261) (lf 114912455614661) (lf 1941613)) (node (node (lf 47830836387863) (lf 105563585773596) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 990910679573217476) (lf 1024053)) (node (node (lf 121508719730843) (lf 12482895930) (lf 121508719730843) (lf 121508719730843)) (lf 7010609527555859234970) (lf 14967087323) (lf 70926889590849)) (node (node (lf 11476967587) (lf 126458065109076) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 141302345474265) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2444379891716bf1a3c4894b2789c61412590c3c30b2d2c1e1e1874895e306d42134ae78592023a56fc0e50a052b461fe876895631c945934a5185ba0b2c04749b586da110a326c4730c9a11ba472c3830b121dc20fbc1ab02cd07c60f8808503ed024e04a8093085521360d685890bbd20f6440884c880b0fac18a4287850e023c0ac840507050a1e13382868efb1b943a5459f8e2e0cba2cbc78d1561013641e848c80971bd447740178096005c02688e4850f100c1c0401d8f0e1d2200bc0f9012e0254049804d0122007400d801f0032012400b8ad115be0bcc1b3859f050e037c09f81db03ba265445a899715e2268454b859716be26a2143c77d135e22ec4cb828712091df61b38ad716f60d9c56b82f30dee2bc44da8a97160e2d722cbc77d0b2d167e56f8ad101f201340488049002e2c8445d89af152e0d9c57380df027e1bdc4e78a5102f6167a573c8bb135e2a5c20e83670dee273c0738ae7027e05140d0855f03e52df6388832e96f71bdc4614b21809203e45908adf95a2013456f880c96f31024205808e96ef197450c4b758f162dce2e9870f0ed52dc610682089097083412c45978a72165c42584f096df09ac1c34b6d8cba28d25b5c0e116d316e4270850096cf1be447c4adf96ce2b7a589c3f316252d9e37c8ad09673171c3aa492587060e1c0d28b38860b0b040474287860a0a1c4924b658e1e283a5b1c3bd0e912a7e203832e94a32a7c0768a5096c31bdc4fd4b5f879a167a5aec6f314092d6e4e388d70dfa167c1e68a3696b31c9c394849a96af16e41e3874895b3250c37a8ad896ab1be437b894896a719745a8c6f912a52d3e4ec8b4d8cba28c25a5c3ff0802023a5a4c3f1065d2d1e11d808e968315945a04b238caa2c8a5a2ca2516871c0c4aa4b4181c2051249ac39b073e24d259fc955167b1c145014b3b96462524380894e96730ab40474b3787962cd6109830c9667084c59547f7911e1fda598c6090c22069c0f64b2f8e22103c1974b2d895a12ac3a24b2b87960c1a594c7250e892c9e35e8768964b1c0c5124b238e061c144fe4b2186ce2b4432e8ad716392c7e1a08970963b1bdc5004ae786ce039c54f8a5194a20c2a1c4c73107112b460268ae715a12c6e36e838294a32944181897a962b08e41748330949b08e412c4305859a0db45798219077e2a5c58a83050406293258cc3fd0e221da258bc2df060d2c561488293096a01da589c3f5011d1ff611d87fd07f22c463718332850f22ec4d782f3050d2c3e11c82e906552c361548b0b834a023a584c6f515a71be44a747fd87f20caa327c7c30ff90a1e54b8b0713b61bcc56989d9050e193a583c3c30b3d2c16163808e94831bdc49947fb8dea28c22cfc36714810eae1078306850f0eac340859f0ff60a1a581c2e3060d2c0637b8a2495ff1a5c3a347bf8f7e219a405c7470e9a1c9c53047fb82f2202c43c87fa95fb174c57dc70f0a352be63ee87ed91161fb257bc0db12f52bd61e18308954f0b940698308909717c4553884a95e70b3410c836104b12bc649e8ad713392bbe34e874695db158c06a814490db1ba43a547c58f8a21b431b4aeb85c20c1a574c65714492b9e32e865f14612b964da801495a7250c56989ce955b2ab44a14ae38ada158c501497b89ca02fa458c97b11620052570c65d14012396472865d11e12b7e32e8952959f2b3c4724add95b2250a56dc6570cbe289256cc94f0ca2254a56bc0e70ac60512569cad30aca276256ac93d12ae1e7c4aa4ad386ce039c0a24ad1955e2762567c65711dd2b3654c89d49597195c4fe4ac986a61c2c3914ac79542218a562c6210de12b0e0d6816895831c242a68722957f0fac3aa4abd8252204e40988930fc12aee041848d0f9e222c41e4ab9865a0cc40d78120956f109c5358314956b16bc2804ab38b721d22558c7250e8d193e4ea864f13ad2abe32d89d6955b08844ea4aab8bd62aa6418886990d621a2553c88f10c92a96270851c950b0b9406d830891232a14448481d8f862072551c599038617aa550c89311212a7e183830901b6294254ec2df065d2a6e39586f090ff220443f4a998ca6275a279ca610c2618c423384f30de22a5e17282e300292a560d480bb023d2a4e3e2884f0a192a462e385ea951f036c0778014951b16e43a54a8b912a205e440881695132254543c88110a52a1644988289507138428b48119022223c3f14a8181aa139428047c78106014c3e688890f8d29fe076830c94fb16742f54a7b83ae07ac0474a7985360a5c0ff827c911b223c4464a7786be29d62b2872294e708841854a7186c210fa537c6c90e8929b6449886c94d720a4534c8931025299e100861c94cb109c43f8a63910220b2032c17902ee01940a7814d0f77000404187b711161f3a3dcc0010f761ee2419c7c3106529862d285b50935297e29080f9062929761fe840707a1296e447884a90f702140438410907f000424687b910f620fa52cc5ad0e89295e1e18746901b1be44a142bf81060afc3e688891019295637989da94a707840e8808e94a3083c10f8014949f07fc13c8497892e0052526c0d30029292e080852f0a1d29262c985c30bd5291e523852d0a822742523ca090a62274a522c45f09fd290e4b4852d12d52906183830901a6038c1078014947f0ce41a08954947b22bc45a834111ad) (q (ReplayFast.packedGroup 6 0x2b9242dc8c710b9215e451885a9077233c42b483991b620ea41ac8a71071209e45d88348c9b1ca45ec44c18982193224dc8bf0935208645e8826807300e4410444b808e112a239c4c108e511be260846e88e31304238449b9172126a009c01309350026004849a8023004424d401593860052444c9bb002922064e4801490f3238c00a4873938e0052437c95f002921ae4ca801490c3250400a485d936e005242dc9030029215e4df80149077272c00a48399246005241ac9af0029209e4d88014904322dc00a4495892a0052225c44b002911362268014891f123c00a444988920052227c44f0029201e41388068fe7209c3f947c9904e1f22041c861010500064308000809b222c02647b791161eda3e5c88b0f951f0644487c0816720d40594023906a008a400c88110711f5644787d48fff223c41047d190d61f423edc86b10ad1f3643c87cc8fb321e443747d790f220ea2bec8930af919a643986688afb216c2be47d590ba15f20cfc7ff033d1f46400819e81671f6c059409d8fae02723e6c7d90139020e3ea80828f831f3404147bd8fa2020a011c7c1004500063de800080cb0e640324b4786b62d1a07ec03d01f90a1e173828691cb1cd44724b5b8dee2d6a3e3c03b0f8d2f662718bd897071a345c1464d8896193259bc2e3166d041e01e8106846b00fc11a44cf896e133a35bc4bd0d6d173625d85cc80a700ec029410b807a042a084c03d02112cce2038c34953b1c2c54e49058986241226fc2e3166511a6224846880c3010403044bf897e137a26ec4bf09b9048602181208247010c091411f8086047a361c4c50d85090602282408bbf130c2ef44eb889a13aa235c44908d51b1626286c494cf113c533461d889e18722f1c4c30bc5177626185dc8bc3130c2f04473889611ca237c44b08dd1b1e26286c688e3112c2384be3855e2fc24fbc72513ed2bae0208be282fb05f4575484d8986213254ac043152930de1fe8799088524463298910870b0e140414c358e221cc43b84c338dbe18c23dbc7b7000130c602b8258904b20d4412481f9126207a586c0a916190c161678304985f18541044c2d82360cba615c5d309aa154430442c585aa0b140474c2984d60e02613c733070109b61368208882b0b3c0474413882a02342094c25954221f2611c05b0ede0524259802b00f5308638b811d065d307e374876a8b07160c2bf876a983b12c425982969837010c02288db0e220cd260cc6bf0db5305e08b8518982b1ccc137838098271ae43b44c11894e12c436d4c0d8e6619ac3388c0d0ed1303e02d813e981b1b8c1c048759222194c489480393ce194c4f547d38ca624c228fc0830f9a222440145198a321b8428f438590ea1f4a1bfc3850dd20dfa605c5830b0a0e0a604c6990db5301e02e80ac980b1ae434386da968f0cbc1968113168d300e2c0857f0a2d30061fd83f9011d2ffe16b8b048ceb1c443b6876b098a1ba433a832d047e1b0a5fec40d081e023a5fdc9c309351dbe02d80ac8edb1dbc36e876c97f30b5c04746818d02288a5fbc02904b12fd607c851a97e7194c4d24bf18cee09e25f7c20d04d60a425f6c15b03192fae2e1850a90a71dd43aa47bf8f7e214a5f4c6dd0d2a1d123fec3550ff92f9e28e851f09ce177a5f2c369061d2f8e052802702760182420c361061d1236420848c97c31bcc51d4a6b94c229ac2134bdf85c20ecc1864a9d86a62a725eec5b90a012f6e270854b0a012f662d2858c97af133423e4b0b86620cbc1588b0a97ab0cac122830a97a70b7c1854bd18dee281a5e7c30b0dde140a5e6c3c1061d2f0619f83db084629ac53040fd81fa03ec3dd4b9b8aa61c8a5acc2391571298608083148c7711b431d42c385a60b0c04749f7901627dc5cd47e591021f924fbcb9517851fae5e08a388f871f0c3f5480b8e4a202c5d247cf8f9e020a408c8110259202e3928bc30e4a27dc39389cb1762281c5308b590dce1b9434d846310161414318830317812f2e1b88a7497930f0c0738308978f03b41844bc58df228e25e1c6f514512f0637c8958977f06b40b64bbd854e09ea5ddc23f06592ee612f883e97372e6c51c4bb78f4628d25dac6e9176708841b0830697631c943808b9314512ebe08d8330975b0e440dd84269757094c1864ba9822e14725d3c53b038e04a25c3c0bb170d2e862cc8ba0974b28e45d1c65b14692e8629b845709e12e7e08b832e973b15643914b9b8f3628d25ccc56b0e452e5e25a8192972b1c945c9c65314692e4609a8258971f1a843a64b8d84720cb25c5c4630c612e26155820304f92e1e0d4816c970b1c7409488850fd321ac3f44a6394c61f925c1c3bb04de0a625c0c5410e392dfe08b833096f7151c38e4b5f807a00fc18b4b278b4a2c9a427c893109d2bae05b8a978b0a05a24dac1e505ae26d2547c3ad15d524160d380a9011d13ce37c86f511f2244411086f512221bcc48b84f3120a2d7c54749058dea244437b890b09e6117c48286f911f2228c4818467152e1bcc48b85ad09fa243c186854107861c743c188fe951f240c48486f3122e1bdc48586f51222118c5ac845f120a1d143b9871d0a622a3c270890c951f1bdc48586f911f2148c2a3850101ce2372279c6f712161bd448886f3122e1be447c89091206228c5bd86310dbe1b94375861509e62a3c2824b7b8dea) (ReplayFast.packedGroup 6 0x1e243868ab09a4316ec34a874a9a3f0a6c148868704f934760ef81cf011d33962bf858319ca1d9a68dc5d30f2a1d9a575c6bd0e1a1d9c0d9876885a7197c3c9864b059a0b4c10c83bf060e2f9421f82e315d60ffc12082589a3313842a685009a2f0b5c16382d906de1c1c3c98b4b088224143b5876d0e5a192c3614cb9923e0da465c4d15810e0182689c6b11575341e1b28d06862f0404299846d0a1e216440e83169a230b8c17288b0958f1d5456385ea9a1f03e43894ab581da2ad2686c0c30f71342e07085069a1306c40914d078e0e1e4c39145c38b92170c55d4a778e1629da682c70b0dd21cb4397832d0bba1db431f865b0d85307e0d181a7183d340e28a832e9a030f9455d4cff843601cc14d82910ce209f267ec117175214643778761065d33ee1df8c7c983f307c1974cf98e921b4c3a54cf7999e144267acabd062933ce28e8517036202d408f4be78a3214745f386ef03663082595c219165533c623c863714da20da677c4e109fd33b606f83088c2f185c378402981ca140c014814499d716942804adf88c22b7a674c5c10ecd339e39485a50e9133961ff86c299c718dc582c8710fb6142a1acc36f19c20d6460081cf160a10fa670c1df05ae111266fc7270e8d33760d385e299b715743914c418a1a31040944cd987862eca66bc2e3069e2d6266ac7070e4a1bc2669c1bd025133465508b38999f1f6c4384ccd8f0e1da25ccc36b1731332e10f849699931e1c3914cc78cb61a9a65eccbd198b263465dc65b13152f3e1858bcf05ca0b8c65d4cc381f217043894cc18dde140265fc80b191132f637a89890ca6262a65dc467089132e61cf83931275247e1c9891e996f1c242a68a82996b0da465742ab85620acc3b442038556080a614c2ed185132ce177815b0705080e101827895cf0b6c57349df8ef6277a3ddc04f0f7532c61f08314995f086417083b3060d2d261738b48995b196c5194cab89fe32a62808ca7806611aa652c5ab09a21842651c2df06a20cc2650c717022e2a9264fc2e905d61122604c81b0fb6143216ac2d509a6302263dc5d31505304e3998795080e1c4460942d386ca0b4a63cc7e510cd247e1c5839f07460e9449d891f11fa31e41128213116231ec1728308993b171c3a842d3877e0b4a64dc8f704c620d264cc8fb01d221ba5e9c3c901ae0c322bec35317a50fa617282e310e506de0a681b702ed0d661ac8c0108810f9e1f483e70f790f760a8857c85a7110422282d31695065e1ee8197084d325e07480d710b9065e0cb8378992b1ae43968766920322844808aba98f30c1c18782e505c631e21cbc393072e24f2649c3eb0ea5324618682e505c60052359c6b30ea5323e46889c115752df61fe8b7c991b12dc25d85e6937b0b9443748cd93ca26f44668aba8ca3139c37844698ca211a2645c71105be0d341fe832c93e727cc0098009002222024efc1c7084d223e4ef888e99131a3c3a249e797f6279a643c99b0d2a2692642c6970d422f625fdc68f0d362f664f58bfa93cf288c4f38695002600245ec4c8392a61a3c4a74c658d2e3192640c9310d1e24ba63fc7270e52251a63ec2df069a0c1a63dc0d718f303a44584c7783762e1263ac39118e7070c21345918b2217aa638c03d007604aa637c3c3079a23fa636c2df069a0c22635cc69146a1e8450f4c698f161e2450c449f8942127c2784c6787960f3447b4c658d3a288a631c44d089e1bc2630c4b7097617ba3d2c7a50f46286262fc9e30f4227a262ecbb713561e244d24bb78f1a2eda62dc9590f1a24f22bec5910b8a15f21f7c5cb07dd1df63be863097371c245cd4c59912e1f6431b4c578202171c5d34c5587be1d52629c0f902510fbe1f7875498a327bc3a687490d0a1a5439489ba989f1c9c344874a911f00244474c4d87be2eb24e5c3cd0e91266e4cd89ca937f00244df4c4b84c22aea572c3df1671251e4a38ae4989319ac3614c47865a0cc40d78c45816a0482621c1c70376243a4b2c96500260024008886e974f14ec5d3850d1883213c3f04c3f94b613c258bc353162d30f659c896898770f1c0c94a898ea21656544850a891b16442ca848c982b13342648c148403080437849c38012270a61cc1ab0366163261ac6970e9926ee00489ba982b17142e58aba97e3249c4988695138f00244e34bd9802220ea58dc9470e9a1d2434286950e522b960098011001221824e5c01300220024435480981d2035c43947e78fae1f9a131c2e501ae0c22000c0011012098a4e4c7490e9a1c9c39486a10011271e00880131069270e0098011116126fe009801110ad223e009888e9377004c0088872936f1e7c3ce89a0936326c447b838f11f926c61c883a1123d26be2ce81c302ed26560d480bb0245257e1dc8071052125063738500924726e44f188c90f75240e1358c270025238e1778c150021231e43c853510b5230e444854510f122fe39a858c8e27146428d871308e122f630986f087130b9c203838891770bbc1768494917312c42568504916f015c05648a78dc62c6a0b0c2ef09ca04340b080be91470bb41c3489f829204fc2a7812291271bbc282416582ca1252447c01110b9222e2248504850f0ee4143401591a60052444c8cb1111220646c888090f3227c43c487391ae21ca437c8af10dd21ae45a886a90c322ac430485d9186))) (q (ReplayFast.packedGroup 6 0xb8c4de4dab843e21ba16ec44508820b745a54da986c21112234c631095611a26d3c6f312e5228e39988a29b4b1bfc4ba4da38e6a057c1c14da186c2367e10f830e984f19c46134d9d83be01ac0c94d9b8e8e34842d4868512c9366634287469b2f0e143ef810a9b2b13141968209055a105a6b4c0df1ad1147e348868313e5072e28f81ca9b27204c18a4d9187b20f6c3b5873119890c660958813063133ce2708a8319e606c46bd8005023d1a1e34c868713e535d60af88be9a9f202c68dc5a50e89303e1b68c0e838b01440e24cd7801a335a60fc711183d1ab6398872d0e5e2602352c6a509261ab268bc7171a2d07162a181c48aa7111c2a944c38a66130a60ac4bb182933d619d8cf48b8712ec2e14cff800e33fa66bc00f19ad323e4f48c8e9203241c4804c57867e315a481c2ed12052c2e6bc8b0a96b300345ac4c1f881e307a4d7c3a5135d30c61678c30992f1e5c6a74c858e2235d2640c70f1a352ea638b8ba897a70b945e94ae58ef62b925f8cbfb17e126fe38b89be907f1c5c41f4c6581da325a5fdc68d1909271e3448bfa938731946404927924e271a4c0c981138526ee4f789ba82c303540b04baf808a2eba688c2e11a21130602384c088e7011c2394471808e11c26c7c79b15fd3636071847d843e0c2a0e2c4cd038a11f43f3c7e7025500a60148d270245362e34687469b1304042978cd29b0f1c1c5d14d8588da14cc0948d4d0fc1360e13183ab1aca20e26c0ca0309c2283a1f9c3f3070e07fc13c4ca18a46150c295853711e6283c6508a029a9b213c2874d4385d621ca699c6471459345e46b805d00ae11c441f88729a0b0fc4173832c9863086c61844838a42120c28d4d0381d603644304ab99af22ae2237c04708dd100e173823b08060cb2674c3c70b761d32672c6ef0a2d0d663cf83c706b10d26672833b069225ca672c955068624e261bc65b186d2e860658ba0986f25c419f89a496b3003c5ac4bf988d61412568c1ab082d20fe274811b0a4117ee26685ee8aa7114c22c883e898b0cc40d7832c866706cc29042d38cb6154c6708d63066e234c4f58a33098a0b4c19983c31a85131619b8d630aa628cc32587070e46338432f89a51a9a0cfc26289708aa71954289c6fb0cb6288a262c4c50aa6153428985f98e4a1dac3b382b50d86124c24c866b0e8a1d1c1e685bc8a271c1c391854d0aa60b7c392864b0caa14542ec851306621bc411c82470c3a2c5c249866d079a16f43a244c58e0e1c94262864b0e46195416f8b2b0bf60c2418583cd048e0944107821f04aa0cb4198840f008604845fe80bd0de2187424984990ce601ec3b385f90bb917ee38382df1aea1c94262864b0e461954568840f188a0cc40228239049a092c5fe8bf918c603bc01585710bf21d9c36184990ce613ac37845f98bf617e40564bf98e4a036c05c85710de21874339866d0ece17cc3a24ad18e0e0b7c6ba8a9d0cea06c462248ed8c6e14443578ce8898711b40808cf70c6d0cce38383fd0986010c022833289870ff4383872317f219d42618ad111da3474672844297f30ff404687fd1aea1ba4175876b0a2a0482568c7070e462e6c568808d0ffa35d4175812095a30ff433a84c30bf6175c5fc8c3691db0ff4476867509862b42476c087011a0b1c4764ad187fa19d45688ce585ae092c04781b106552b461fe86750e0e1c8c2218c1f011e028456886e91a063412568c70707fa110c60f843f0cea192c3918ad10d86124c24c866b0cee17742a685150b7a2a7419783330e8a0b9c123829507ad338632d88f085a71c9432587070e46196c32a8d170b2e1d24222843f096218040d283f716960ff46708d8119ca1a9c1698d329b0312c438384990cd616f43b38ac10bb935fe2728d7d0dde0c2a6bec20f043e11326bdc5030a0212ac2354d79808601141984d638caa1e3c3a78d631aef1bec5114d75847610341964ccf999e143a6b9c6730de12d661748b58971b0ba45c64d718dd614126b7c23f066106a605d81a887c70f8c35a87529adb04645974d6b841e087c41c43ab85c60eaa6b2c0e91ac935a61da83089acf1cac17083b70705359610f8be49ac7196c6b0ca330f0e28d26afca050f362802636c3c118d935766ae87a90f3e28ca6aec9a50f3626a26adcd4b13561e3c4d24d598dfe1bec4a74d578b1e2b1a6aac50109fe036c2244d538cf20ab413c4d518ce209e26a7c3ff0d7e1da26a6c9a5068a254a6a5c7930f5228d26a4c99d0f5228026a3c599158d3516430834510d5131626284c30ecd350e4b8833b12a523b60f7844286370fac18d45258a4a23ac4fd852f13f123ae29d85291411149647488ed0a4a23aa6a0c77b167126361db83c3131a0f7c4d341a98352048269fc5d10e5e1daa013c143004e051a5d7c64108e12c46174844a87530ea41ce89a8937f0bac5d74909921226fa195cb110655338e236852b0b8e338a655c4e10a9216b46554d3d93de1a2434d89ba9a7727bc34a8685137534e615682b104111946397870f0ca134de1cc83789a6b126c0088013089a112c42d85d30e1e148428b8555023d34ce00980110012126c1788c629a630f2453f4d2f8b2617142f54d2d86da0b5c1638c01011e044c1994d2b822e1c5c2a78aa49a530d6c08981469a4f05240d181449a4b174c38785169a470a8414e86389563) (q (ReplayFast.packedGroup 6 0x3a961a882df1af20edc3958dcd01a6038c6314ea395ca2622750c6f30dea0c2c513821704562202745ce8b1d3f19244a94e8b8df23a2a74ec3cf1c053a6e02c80148bf707042fd4e998de6245a74bc90d15ca23f274ac7490e963a4e34b87b29d1303847444e918bbe1482747c0d301c621ca746c72b0e8d3a2e3258dfa9d0f04dc74340dd81a203744404e8981a2037442e489198ea22445724e8783b22c2a426c4e9023602fc426883e9d0b083c10f88729d070c2c10f8d7a9d030d3c11f82df0c32083c6ca4e7187560c24738830696d303b45b44e7f81b603bc6314e7d82b602fa73dc99f0f06282273cc72d0e5e004a73bc77f146539d626384789cdb0d6c7364e7382262cba738c03110e508a623382290c6139be3d18a309cdb08fc19541d383ca074c0474bb984c22ee2735c6910d0626ea734c72f0bb21d9a733c6491459399671989149cc706cc2084e6187b2109a72fc223042221ca72ec69f0d1626ea72dc54f16d539660ec808e8f1f1e3c3c88a189caf00240088013107539562d384629ca70eec3a34d1d80123472666c725199939463c48a308d831b04260484b98620b3c42588729a1716e46854e4f8b5626ea726c69d0c61392e39784629c93023c5a58c209c8f35e45a58b1280ab01540a44e4580b2009c0a28b0d00620962721c24d028d3906325865f08e138fe51c8797146130b66a18c2d10e538f669f89ba8c871c943c58766898313043214e3596f6275a1cbc2f31c6a0e5c1cf89789c6b38d44d44395872a0e741c688fc9c771fa40944a17942e192450c4e39884e38de715882c9c6b0e344c749658b5216ec4b2439592f20e5447f4e338b5216ec4dd4e318d1218c2717c653146138b63248970917b1cb445e4e2b90fe1c72714c7890e91389e2da8e2093e713b46f689f29c4b08ec0474dc9831a06440d180a103e92c46270854b1b91183e1758b108aa315443074e2380120044009885a9c43004400480131111118e23384631c3f126c70ec0110026112270dc78d16ad386630a86f09c2f16d42d286b9137538563a48dc50b4a26ea640c6bd19012a7e1738a9e9c271e2c3ca8a329c231cc417386f09a870ba46a14c87934a1a146434e0f8f123222706c65b1349382e32d8a00808f010c023851c9c132d2c3b587690bb6381e35f808e9c0b010c022832a9c07202c55949fb93f616cc4854de78c96379a700ca290f2228526fbc781084d34d61e78aee99e71384679851c8cf719ec104480389c237da14cc803053101c6401807097ff200c5ff42dd90060b7220ac80308290a1e40182869a5b200c696435990060d6268ec8031a692f9e4018be69803200c68e4ae790062b9a004c8030011004640180109393200c4e448e39006238a161c8030585004e401801297fb200c6004b0d90062c325a5c80317f92d1e4018b4a9627200c5a342c590060b12585c803161529464018a5094f7200c53d492590062492529c8031625023e401808e926b200c52943a7926a26a41d3892087530ea448b839f11fd37fe4018c0b0022002424d8c6296e330c45b888729bfb28b46fdc649146137e627f80330a01329e2d285b513752cb627f8501165a329a6fbc54b148937d6058815315f2042a6f9cd19141537c63cd89129bdf117c28345ef940624542dc8a36894317ac25085ee93e7281448b85b70b4e27ca6f6c5b90b4a16d44844deb85ce0cc26f4ca2d1bcf196c5154de585be3362604c5c71811378e3cf83b10e8d37863ce87229bab0f346ea4ddf868629826eec03508d5314e62985189bb7087c4f54b8b8a9e2e2a6ecc46d0a15375e074807303210fce1f9838286af0d5c0ed843c9bab037c6e64dd389ca11324f5c0e3061d200e4f5880293df3344414480393de1bd44014dd185be0d441854dcf821e0cc26e6c2df06a20c225cfc717173d34e610c8bde98e70f6c63a4c6d873a31ca5f7c3b7061118b628285010c5a00d4242846a973b03b46364b8b81ce2f3a4f5c65b13d52de619c83e10625298e1a7830692bf06ec5e046878e122e721dcc3b702bd0c161b28306853316ec2d48012851f0d841d5415f86d20eaa0acc70512a501c60af83b9001a09ac038830517de2c34106828f053205643434305877209ac038830506fd228e531812682bf0ee4006800702be09ac0388013060a228a2ffc5f30bfe1d9a481c0f917091a1e258818e882b0034003815f082a37343438a32882b0ee41358071041a0a62038c00d000e057c1dc807500e2240a143c26b001a001c0af83b9050e240c1bf8075060b0564147c00d060a2fba10ac2150d3e2e2a143c00d00e2257c58682a9050e06ac20a428784d60034003815f0772063c45185b7002501c6135800d000e057c1dc82ed00ea01c40098b1316f2186c451873303560a1c20c8d39056a0a3c33e495f84d60034003815f07720bb41068bef12be01d4009861b114634e40d5808e9b9b1a8434680129b97084c6984c3d987a25aa6e4c45d0b6e13fa6e3c7870e4a37163a384b10e9121b6436830c9b8728e450d8dc18f2a28c26dfc18d0322028403c4b6f87d60c4a45dc2e10611057e1dc815f0e6a22ec5b74dbd8b2a2ce26ddc5b317621d2264cc30f060e0b8c64c4db98df225ca6dbc467112536d61b7843e9b671a0c35c86da9b6319243634daf8d2a25926d6c2b50db5369e6d38974937b) (ReplayFast.packedGroup 6 0x3b5e04582df06b6041c76580431d993b5637b8ed38dea27f2021c0e7028a0c2c6c68043041e35f422485029da33ab45014ecf94461c045004ecd9d9a2c745184ecd8ca63ac675887010dea280a765c0d3021e0512758c9431449022e758808b1d83196c4a94eb581aa039400a4eb181163a7e32a8dbd8cb62bb63818a2293671be450d408b9366022c5768c9d9d6225525eec65d13b12bb60458ebe95a72bb4072844a8117022c76048a98df224f2045c08b1bf61be474f408b81162d0c37a808b95f22f7404588a90cae2b4a454c7170df222a44a54bdd81161b840838a89068e2f725f3c3bd0e921d1c6138e3297bb041c04586e115122d5457cce2f14492a260708bdc92a3194c3d9493f81ca21ca045c08b0e061bd44aa43478c3e2cea045c347011624fa4a1c6f713f924fe1ad810708e22f9c75a8af91153171c3bd8955115224fc4a28951128623e4523846d15112be62388c9d0df228b44ec8cc519422be264ec5c708e21dec1ad82e70df227b44e288d5145a276448a8ca108da327407c832f07b236f275aceb5141d3b1e5aa8b3e868f0d1c045c6571d8d011602180450112022c7028deb082d3b2637c8a0e868f0d1c763cad314490d1e083835b08e22f9c3298953141a1ecc7638a3113160d1c6124ec78e560ef466587470b52271a67bc63b0a5611b467b4e9381c23a4a5f3c11717cd1b1607083cf0b723a4c4a086c494931abc3ab44a18942292455d439587220e52762c3b7060d3a9638b8117028a050c0528b0a9d2716e41e789410e9530963bd852d15ca309438e4b6d87160e843a4874b1d26246a574c4c70be116462e285908c1f1bbc3078ba8820f041c5d1810706b62ba4752895905be2db451c856f01ce0c2c1108bc29d4b041c5e24bd1841a096416082cf011d2ba62ac854f17a228e2083c10715d2351e32d8a1895d3041c5748ea51c1a171c762877b06b61c2c2b2852301a6037c0718133153a2c541ec885d1a8e215a762c5650afa0884705865b1d871c045114ea58e1615641ad8ea501a6038c0998b1510b53a962ac870b0afa130408782471945348e32d80149a27196c5064b77849a04fa5adc391071a23e2574c1070aca2b2e32a8b3a94fb08ec12c4107820e29f45bb8aca95c7083c10f888895970b7c50d835b159615bc073830b0442285637a8a149597153c5b04a7d820e26ce50d86f912990f96213842501320aec0e541fd83b20f92083c35b020e0b7c0fe89b3134d2886107821f10d526ce37b86f5133a268c0738a7283fb041c16f835b03fa043c0998a2105be0d6c37a830b041e087c110883a909b083c10f885c8983083c10f885a83fb041c26081fd109a2b8c3808ae8909b28b43bd82df06b6148c23889d9136624540e1884d141e15bc2e3846d01ce142c184884f150e218c44a8a7d1a822ab64c68a36909b0b7c1ad8717162a3a3c4268a219d0a0c2a4d9c2df16b626cc50149ff8dfa28da4d9c0e705be0d6c1858221144a3754429c6fb146d07f60fe85630dee1bd456541fd820e07f416f835b098215bc073830b0442225c42985c711831bd450548978dea2882429c10705e607f42b782df06b6039c18582210612148c37a8333155a282c1db859515ca32f231ccaa110a6350450843338de61bd451341fd85be0d6c26087170a9e155c58a8d7906620cbc238822f05620ccc0fe85c10a4220fc6be844d01c60c2a0fec3d90ef6148c37b89ff13ba23044d989cf1216070c3798755158e07f4502889b1132225c2cd859307163a9441988690fb210a420b85fb0c72348c0ca8d1286670b7c06f8332820f041c760c93d1d671be44d34d01909e142a1f2c1cd011d041e75783e5020e255264ec46d0b8e14445438895109e218c3bd81c31a5e17ec2508c9d0eaa0f8c3588d00820f041c758c6ff146d041e501854f1d16171c2608a2d15c6276423688d5138a27b43bd8523020e3aa4544c1c30a162a244278a870d621ad443188951a5e17ec2508d010ea92be62e38eb2820f171c2918311024a05bc7588cc507be2b941c6889b113220943ed83790a222fac058819b02a62be408343e587ca3afe3798ebd8df2255a2cac46d0b293aee37c86f51d73253c75bc65312a50f9675783e50ac62b821f2ceaf07ca171c37c89490a9e252a75ac6f912950f96757877b0982148c37c88a9127e25144a889431292153c4a58eb508da338c75885950a161ac435a88f90eaa213c0e183e510c6128469785fb15753ad64a1893b12963ace236859515c9222e226888a9d6316e439583bd15661d2c36987b283b3016c0ec813e9cb3073472c484d85d62132712ce051c4a0caa757c4ed0dee2cfa743c59903861dec5634333822e1c5c1ad8d79065e0cc4743884d04720ac409f805900b61134199808e9a8f070c6a341fd86a20b7c184830701a6038c073813310ba07f46514e9789e6309474b492987160c2406980e301ce217448584df074224a2756c70114493a961a882df076e0c241838133194607f47524eab8992179a729c72b1ca53aa648a8565121523de47b8d8f12253a2e507856513f1332e3a587490d1e1eca362ce930e910e561ca893a8c33246c1d088f889831c5474582df06a235e411f8ca3065a045c08781330c92186426082b50d8a3aa41078cca9d531c5411f8ca30266374230cc61908fa113a753c2251111)))) (q (q (ReplayFast.packedGroup 6 0x7362dc80e106ce3be41e681fd061e0c240e687b2879f005c07084ed0ef601d42a785630116148c04183e1020a0e364aa838d077a309449d438d8b723b9c0a042b787c21dec4f7842683fb16e40708ab30e9a1ba437387290e4e22e44a88946839b087c37488931a4211aa0a0c9550dea253a082c5231d16252c1a08367098224340e18e39121a24a41c882e11309020e49c896912c22fbc2e3895b15ca165415b4075802e1dec04580830aca196c067897107c20ce403a8105024631b44148aa11a82344a091c65b122504161b8856501c22a2468585b9020a13944ca8123010a0734693818d0316016468c410586e215940708a890b722d040a186eb0dde13940208059036a07f44458427046e0954104882904b609c440f8377197501d62b2839d07360e344988cbb00ea244a067ce4109c21c2432f8cb7154a19540d885df092216946548cee81071dec00b84cb07c20ce4041810502821be4507852b13b2033c48a8d0b08be2c920a0c08309960ce41f083cf002d0416082808309960ce41f0877b002e14dc37c8a0f181203e406787370ef613b448a85ef01c2342c36289411dda0ef46628ae5113620cc412842706f206d40a581410316016402d86a08a6f0ce41f083cf8ef613845b586f911ae2454636882914d22a8465880f90e061d5451285c10cae1c4a082c537002d020e265833907c21cdc3bd801709da148c2a78563118a14dc37c89ed1d1627642e38c09020a1ec475485ef01c21c0c59c8a25113622641e78ee71066207441287db12660ef42128eeb16f2142c662829d010611b41bb880504be08d23d8c77b06720f8406745378e6e13b41c5839d07360e3437c85ef12663b8c66244cb811636e215bce2d12dd005e15b8017140a2d7450186fb0caa27f215bc2b7002e0c6a22dc1491a4e02a40f944158cbe276a209ccb51d81037646c841501ba05140a1805903fa220413382ef02b63b5c1c343dd8cb61ec218dc6fd19590ade00b810883f3255c379895482131bf404ec6f7146d005e04e8e0b002d033e63688291542350204ec01700cb196c32a8ec2802f005c50180650a82019e57089ce80cb3bfc76e8017133a280c1a083e112162d5200bcf1113063b7477f808b1d5e0d9c1ee8a3d068234d47858915076e0f2c2098cc51266005c29b8b4e802f16640e183671e160e2c1f08ac70b82171c5078ea71d0a0194534801680cb3a141b38f0b071623544e289ed0fea20a421482b9057a0aec5188ef507d221cc18581f90182019200bc59907c2070c56385c70b96171446a89c513da049440f8aa11a6e0ddc3a9814f04b6097412f82610d5e0adc117831b02121f743ef804d0f6e0e14033845b019e005c15e84cb187e027215bc5c7141e170446a89c5056e10a441888690be230545a742b78572096415b8a3100b6017c04786491de11f36238851887bb0f8476e81251e2a0e2c1e683b707961bdc4f689c511aa245466289330386224463a8829105e29a440f8aa107ba101469b837707de053c12e825f04c204243ee87df009a1edc1c280670996005c15e87cc9e2b0d9c37b8f0a83930724215809b0be1260e76e8eff0a463c14783899d140625241f0834112173c4c1e683b71216260c71b8c749e270d9c1d58aa710ba21344f54f118dee269a787c3ab154e376c4354f0d87d20c2a785c3ab1d1e0c3c18482e51d0913061b383cd01be098c260830e9e0f1bdc719ca310ca63b4269ac3cd01be098c676ce85061d25461b38cec879f1a741e78f071c661c9c4a88d349e1312f425d87569e0f25443a64f058e0a3c0e37c8a028c8f194c3238a2a9dff3bfc0458f018cb625c277fc08b12cd3bd61b380591b1a0964672865d175d3a9e1b380d309d204440a2805f0e252fbe1b383b705c20eac5f78d8d01a621ba64cc8fb19320f341318dab841e36aa749c1c30742109a64cc8fb079a098c64c4b3787962cdc1878a851d4d330e66187549a330f3c350c4af00f10a1e1c08ef5070d01d6685872b077a16e43a584ad1512138c03a868d093501d65448e93050e01d4271844d0d421a34004436b8e12138402380e706d63bcc68c85030e860c3c5428309006a3bf617184489df7070c1d2842691231dec4484eed8a021d243a584e31dd93bbe1e68a890b721b9c2718eef13953be61e685b91dcd106604384189def0bcc37f8ebf146d302660483149deb06ac0b44ef386d61c8a778c471022a14626b4c2e11ad131fe63f8b1a9db71e6c69087490e8e16a45afc685128d01d639583bd01a20bbc0ad8cb3070e09bc1338edb0312063403a85a9002123165af88c49b371e6c6cd87489ddf1d2c776cd3b0f653bae0e482bd08552fd637186ef17ea0c52774c0970be133963718ce49c4f16947134ee79996313c37387291dcb118c2824ee38e563a52770c02f08d52d7e01e8c0916bd3b7e1708bee9dbb1dec3bb89a69db7069420c4c7f8b7631fa76cc2e115353b5e37380be9cfb0f841ef895a92cf25cc37b89669ba713a473e410780e60fa2045c08b1746041a3f5cd7b006a140a083c08b020e374c76687ea9ba7022c5038ba30116357e37b8a388117041c1ad808b1d9a374c38586550e46196c3d88a230e6e1c046af4ecd85be0d6c4418ecb0085374e04582df06b6041c76b8ecd1107017c02c804101ce0c2c10782211ba635ea3ebc7d71105) (q (ReplayFast.packedGroup 6 0xe9e1708dd31d0a0c32026c4cf108a210c02686b30f81014e5658ec6803f007c02943978ca6253a1c6c79b18fe3b6a19ccce111e5070600b88f10cb6070214bc5bb05031a543a641c1802e05ce37b88f282e32a546e4416185be0d4c18440978d361d2a029c53b09e217c40968097093e11dc26780530f92211a09ac72b16c5040e5918f048117040460440239b8a008a020c58f0b3237c43a44023981616f200bc017174a005c0118be080531b9c39a87331dc9008e00b8ba3002e008c4ac808b12ee26ac50f8a390f060d0401483cd076e24644c883db18ea20b443f86f7140e2f0c1b388db0442195c5c583ce80530d9c1d58aa71ad627ac41c4023802e2e8c5e280178116005c4658023143a05cc19c894d01ce0d9c0208d7f0de6286c2b2802902c101d66a38a1a8047005c0458173067225341b3802314361594067865f0052010a011c08b002e25ac19c894d00ea07044d0817306ce039c59b89b107c21de41a08023026a00a44418149052e0512014c3671196039c6bf82e505c6222402c80288047070403a836701ce2cdc4d8892d121e261c291854f0ac628244e98a1706821de41f088c91372278c38e887d110e29a440f8aa110662dbc20283771a6e065c1f18753084a109c11880f90206199c141828102a205c415e81b5027e248c55d804908aa008a19cc0171a8e005c4d94173802e351c0b942b78dee286a0e0c36701be0f345538ae3061d01d61b3807482e7005c50d801716c1045617280d30615020e3098e3080eb0edc17083ab154e36344444017802e01d445a808301ce0d9c6bf81731352070437989a7022a1b8c0b041c18aca1bcc4d34173802e020c03a83671e1e0e2c07388b51afe022c4ae8c6f1dbe0f2c4bc892107d605cc09a81050a02267c2c785b51336198c70685c71166264c4cc8edd134e2ce4296889b11322b1c4128869036a06e40e08d3706ee179c0a4815104ba017c55d84c9132d05ce45989931332148c2b2854f0ac63b744cf89970b8e2ce444d8899104a21a469b83770bf605340a8825d04c2128455d81731d55020e03a8083127909be70689a6810701d47068082820b138c675408380ea3aca03bc68d077609bc5c18293059e01da03ac017011601d404180e706ce01040828565022a07f637186e102c3197c106411587ba2f2a082c0e706ce04146d38161022a1bcc0f9c6fb11ae28941108bce839b35fc280416187c2039c1b381050ef613b42918563022a1bcc37d8e8b13b228942e38b3911321f6c285846d1a6504561b38a3714220d0415b81c3122e35a4612898e820b0e2c06e830f150a0eac10f888081bb0e2c45d891e80830d9c073854f09c2140c2808041095603740c085bf0afe0e341ca86e305c20b8c672851b07aa112c08a8adf03e611c43208c3081bb1384281830f06122a141d5821f0dc6011c224408381063b0400b808300ea0dc4082816101ba1bfc1b885650cbe28442e3833907c21dec4ed852b0f62302431c891701f220a40708af10285037619c83e106e215941c5839f07520e9c1cb80dd142203e4604852b0829058603a808b1b4904161ee8ac0810701d40fc8ef700eb005c03a80830aca0dc432d865f12a6039c02186e30dde2f2c32a85010fd61d0c187404381ce220c02184e50419020e03a80170ef6022c082816103fa039c1b3808307c204d476f81cd068227b44e288d51dde283c48a8f0b198a171c0e183cb15ca24cc44d889910662094434842906ee0de415e82bb04c2053451884a10a562f720e6c1fd002e039c1b38105011601d40b0808307c21dec0e6805f15ae052414bc0f9036a2ada0e6c1fd002e039c1b38edf020a04d4045807502c2020c1f081cd052e10645078891198910663bd83e10386109c416887f079f291c38e42979d2e245209ac36701ce13845b585030a0216940208297071a0e5437182e319ca146c0238449026a087c56f845b175e09621cac3671106010a1c6c00b1d4d0a5e0d385de841b0c2c1108e8280830d9c07381490286010402c888302223bf2041c3670ef625cc5f78e7d041a25a45218c3d0b8e020c44c805f15ae1f6c07c850c841b0d9c270820d00be2b5c56f8111137a010a106c0e709c214042da858f0a062fbc1b38c99038605bc73e88af0ef625842a08ac70b823a9c6d58b8b08d6016422d8ef512e107f6045801700ea04140b0877b1272255451f83e103fa23e40e18427105a21fc56c877b170107f603a808b127228fc00b810501c22dac1c6894a82c30e2c0b080e706ce0c3c18482190dde0b8454489b082c30e2c45581fd11f20e541d0872b12362db42d285b5128e1a341378e530f660b4414b8293041a086c24b807702c2106447141fd951216e40fe86e709c61ecc3a58d2116bd041603a80170ef613b404585230a9e158c04183e1020a171c1e781c308be13041b384cb068227b44e288d513b23c2c1e583b7126633145728ac7113622642cd85931066209443484291a6e0ddc2fd82bb029a312a265c1c3056d130651f82b688bf0f3c0b7801709da1dec03a854f0ac6022c291808307c204141c5839108be039c1b38929061e087c688445f838605bc2e383e10ef60e543958d5716d90f3e045801700ea148c2a78563010613b41e78ea911f20d0407383671dbe3a5a1e7c08b002e01d4291854f0ac6020c0e68a3f079d) (ReplayFast.packedGroup 6 0x1bbc28088b30c0605220fec56501ce07f2459c05f00b235ea457c1571c1522b607685b9079a1404377830890ef34ec3a2480781de036c43c46b78aba13021f7c21f07dd08d6534881f15422dbc1bb8753054a199c11a86b7100e21da455ca370df62be20ffc34f03fd22961a787151add22461a7859f0e2e0c1c18483ab1c0a046c0188c62910719e4101c2070c3902de39583b705c20e046b3834f04060c1c18483ab1c0a00c405b84968b3f0d3c2cf4203879e0d3c101832a818b24cc0628d3890cb0cfc6c9851a90130eac131880919d9211e1e682631ce11096004801318c508d611a8b6e80ef2e0c0158076833323cc3f889548133109c21280990331165629885948f931c443e448458e4a386a421c4a709521d32250cc61094120f61748d94808335e4020482f8e562f9a03bc49300ed033e2a680ce80870d9c02148258e2a3a02001c0031c89207638b8c2c900b1c4470447f98e2e33f222dc7a108b51fd61b38f0e8fe71e0477d47f186ce3c2a3f7c3df11211f7e7508ebe801b00345e847c986b6391a3e0c39112bd0b763cb82dc82330bac08c47b786a22a9a3d8c3511d951e9e1b38d8c8f371c9471447758e22384239ac3c91bad1b162a08ca08d671dd459c46a183ca303a10ac6150429042638b81088c8316b471346398e1e39a22fdc7071999179e3838cc88b971c4454f428f87860a3a2c8c72b1bc5147e347851e8a6f0b8c6e544af895e3b82295c2df1379146e0dd80cb025113be068801489bf1c5c5bf44cf8d2e394a266c66d0c39132e6bb8a3289831c2c1a98de089570e2c4d884c109961d24255874689971c9c3948908898316c45c744ab8d1a127e2d18908826b16cc09a41cb86be1c8a0ccc199039508d61bb81fb046905ce0b9834b02af019418c41198232055c05f448d8e2e2e3461644779a7626ec22fc5b10e89116e62885b10b4626ec69d8cde82e705cc032845b0ca62c7c518445b89da116c1a08ed088b713b44b3445580b605220b9c173088f13b40328ec688330b7c0668d94882b195c4ed43ef841e22020dfc3a1037e0fba0b9c6f702e50fbe15e842882e705cc18cce2f1d590afe32b8a9882e705cc19b801f0e1615ac5cc8de10f4e1bf451942b7842e08ac00a417399c205ca150cf0112e5098610f885683ff1c545dd41c191ea0d2c51b40cd85c23b12062c933019a245200fc6fd0e9e1074276801f195a031201ec03d1b2d03761c583a3074a037448f8307006232bc1d58c9a82a70da4760410989d2046c28d40cd80e22022062c01f0211025e3fb87e2808b2ba436d401f803e351c0224053983a12cc60882af14f101362dd8096808b0adc00fc065003d00ee10f820f0029007e029801f038200ec1a58e32808313145738258807f0b7c185821f041e3a14616811b09d226fc05f82b115a100ee1e683b700760f2c520803f07be32f201fc5990196071c29d877b007d00ee37b8914803f070429d8053002e3c1c00f8c3702c22c5c018803b02de03cc05a8a9d07b23a1c2e085c70cb6197c3258a0d08e220fa01dcc37057e058200fcf070382071c29d877b00a600ec02683d907c20f7c65d8d67029601040658599074205dc3fc87f70fca20f4432801e80831cac1708d67070201140b080b7008101360e3853b0ef603140658599007f3a4c026803e818b071c29d877b03fe32ec1c78427105220b4418881f15421f9443483ef16721644062831102c203040948df506f103160e3877b0a760e3c213883110d2164441687e518e220a4550875307de3c2440f8a69008a10145b7837706f20a9413080c501f6054c09687f10fe60e14026805105421232062c1c70ef60e3c2138829103e01141bb8a6916de07ec5508753054a0de429d883110d2164441687e518e20fbc78480cd018a054c27787ef0fe217c43dc8385099a0a8632f89ac808b01144b887290e4e36bc20c41ff85c207fc1b482a1060d0afe58b82a180620a760af865b08be005201fc83110d2071c29d877b063200fa0ffc3691dbd01164b88d9b11f500ee783805300760f641f083df19761cac1708d670702011405b8041196a2472022c2e102c20c3448e82270e0225b2020c70b06a62c5c022803103fe318a01dcf070382014c01d844702be0da402086e91656072632d89308083163c3a480410f36024e06b80e9002900ee0e3853b0ef600ec22a804d012610540e4404d905a20c43f288691dd204b201dc04d1976071c29d877b08b6313414e88a500762284456835302c2137c13180e900710a760268cbb0ef6071c22d8c4d085614ec56385cb09760da4150829d19310a86223836902be2c5c1e7803119350a7615f82a1053a1d4c5458b6e88bf035c489445b8a762b1c2e5883110d200fc22ac0c1088f057c1b48be50612087c10c82e51069106647d897112ca1e6c3a6441598f204b218cc77b0b962b1a026c41905c21cac026841502be0da465a8307123a00c462b8835125602dc05c87091ace0e1c6a98ed8809b0b84395870b06a6058458b80450062057c5958c63016a02dc05c8deb070e3b6433c8202807f14ec2f88591105220ac4168aa114b61f94026403b807a00ec01f8318809b14ec6388f09025a13c424f84470099106617080c1082b0da418443dd85be0d3c18443cf85be0d3c595401f825a007c278404d88ee01321d4c6f71461))) (q (q (ReplayFast.packedGroup 6 0x196c51c42bd8cb6283a109c3b507b904d63d0872b0e8e1d246e28135042508de11b820884bb1ccc4d942358ca623c2109c685093d07f60df89fd0dea007a0dfc6f7003d05961a88e051baa0edc76f8d670f6e0eac0718165016e044c0b441738666007a0b8c2df06a22e7a07ec313062a08cc11880fc82af052c2e0864c823b0f3450b40fb8a5e2a42054c72b076e1d2a04ac09505761f1a045c23910e5007e0458b4d003d022e32f801e810737e427f845d1c3d01de00a8213126100fe5498862803f07f471781fd168a022c0fe89d911ae23544e2898702ae1d3c20e80a91436071c3bd8543007e047400f84e1142e25cc1f08077144a05cc1108083198a0e446268829106229a440f8aa1125a21a45b7837706f21d543a982a3029617043338c150c9a17c469e858f10da13ec3be40838e560b84665830d194e13f4041407783fa00fc00f8a1712e613b408e80a91436261c4ec89ed11aa271439b81570e9e107403b8cc502e224cc10c80fb122a17bc53f86e91d2903ee1f085430ef6071c1c88c4d105220b4418880110d234bc07d417180ee33140fe803f003e285c4b983e10116138408e80a914361dec4ec89ed11aa27140ab838f132a20a44168aa110021d542e280fa80ef007c01f80a9130e022c0fe873702ae04943a7841d0e5605c40b781bf1266086474a8bdf00ee329a0b8ca1709da24542f780ed02e20e9a0dfc1fd007e007c1708967142e25cc1f0811d02ae27640548a1b0a861dec0e3808b11ae3a4c41688310fca21a451881bf0b1e17ac2e08bab09c2030427c8d0f025106fe4c3872b007e33e200fc0a903fa007c501417389da1cdc48a85ef057904760ab89ef02e6280a01fc1fd1c5e00fa01ec03d04ba0dda01fc1fd130e0f3448a83cb12660edc662898d0716055c4ec80a91436150c3bd81c7011627b446a89c50e9e107451289eb023a3a4c414882d10621f9440088691a5e00fc07d8972807f0d3c38b803f018203bc06d812910e603e458a40fb95421dec3a9875514d2150c11a8b6f080a0f8c31a86b1046203ec2a9411d93d6261c1db808b03fa055c092874f083a0cdc19f897305be1c5c4b7803f01de036c1818873162a08e4412811d082e19840438061008102a64c381fd13a607f4518865303fa02a4518877302ae261c1e6808b024a1d3c20e89eb0b5a13842a48cab09fe124c26884ad1662021c16d8db10db502a60df81fd130e0f3448a83b7198a26340458157024a107420c8bad10522a844f585ad09c2152465584ff094a12b451887a1194a2cc430480a90b82292436d4419930e0edc045850903fa235c0ab874f083a0cdc19f897302e61c5c5018d81007e16b42a48303125208e441284190dca236433042bd81da3b9a0dfc1fd1c5d022e0fe8e2f03fa28945a181fd13b2055c507853311aa27144c38737057a286c00f81c70ef6280c045838b155a0edc1e583cd198a24cc48a8ae51136226451888330fb621a40df84290576399c2e3853308da338c28886b101fe1282045c15713de285c4b983e101150af64c381fd13b2055c507853313da23544e281250e9e10744ed8cc507be27ac2d68a1f0f42116c4d6838b079a24cc48a81bb0dae25cc19f81011782298415d82bd102e206c41187e906ee0de4095812904be053405787ba8daf1e842d688d705be0d3c36b8d7f0616141410f846b0d2a2fa42688247065a13145738dad082d1b5e1a782df0b5a1e844d6845b01de036c181887319ae08e436f86dd0412296433886d704f6345412c4a1f83fa28c250bc2df069e259a4f7c337067e259c16f897293d707f476849e38e02280a4edc98703fa0edc4e9c45b146107f632a81fd139f196c4deca2311771c0c4a943b994c228320fec1fd130e1d3c45d80cf0cb60ee22a9cc150aa611e21dcc157130e07f445d890b13ae283450c85c70772331457288990fb6192c6ec8a2a87730da41dc891f1dbd22ee1b486550aba22ea4dcc369079a3594131815f10b926ce3388386916b1b9c3938729116926b61e58c349023032440849ab9b1e254a408c81105e926862908a950b1926560ab89df084e286c0dd89150a922ad24afc2e112bd264e07780db10e5261e4c185131c5d260e28989778c0628da4b7c157066e0d140b9848d12aa280c10f80ef0615259e5428e7092cb0b44518495f876a29fa4adc4af0a09242e48589d3121614bc4e8495194d2298249fc41d186d144e32a85129247248c280493b81d6064a496caa114d2330c20245138a2632b2495c2e101bb0da406e49299bf23552491c4ff1bf2036422449219c82247248fc0ef01b6005248ec54d0e1233ca485c5430a66282247ac2190792238e187830705c6319246dc0651401232e2d08e4e83e7035449f4157919607cc0ab8b4491b316b43d08b2d14b2138c69d48cb83e638ba464c0350891231637e8a0283e719540f948b588c613fa0f9c8b519c207f43a7841d002e07cc1b88cad11771e742d6865f115e378245ac1570dfe3b0202ac0e500a922be37086dd165907f60328e0a83e715ac00b415782ae0da41b388f2839b04142d687a11a76250452c415782ae1d3c20e833903fa280c46b80e7002e157c0f98a370b5a07320f9c33902ae07f4501874f083a005c2af80e703e5180e37d8a2483fb0ce4457874f083a005c2b280e70caa07f453a865f0086) (ReplayFast.packedGroup 6 0x20be38785d31902325423b85a30fce11c433a453b876e134a0e0c6fd0381027604e841906960d1419b81250dfa07041698955122a0b7c42344c1881e177204ec7050139123615a8410882f1be4518409d813a105c2608417091a253429d81c70046254c32d894d12aa1e0c71c4825897e1b6a33ac4e70bb22682246c417013a23e42d98b290e02320a20bc48d0cea008c4878c43082e13cc3c18a648ceb1bdc33a4823938e279c3428a22903b06942084675813a06fc5d8867510120f341b4881782be35941318014901306fc5d88675146112360df809d0f16123437b84169003196c51b47e78f2a30aa2a8c79509aa174c2a847b78e22235c4dd8b4b0e5a1eda3e3c77f14611b5e028804f01f919663c08a1888f71f9c23d4645880e0cb2275c6830c261bc433e84eb001e09da2cfc2df0432298a24fc2df069e35e2210c53f0a76286a20fc6530c390c6e37b8872855732d449b40238556008c0df8ba28557008c0df8d5e85331c144ac41ff8f161772011c705004502f65138a330c8a28ba011c023069602f43e38954817b06fc09286fd004607045d884190842107c1a5833f066e0f6427682df093e02f418d86d7055502f638882df065e03e419681bf1762107409281ff047202f42f2853b03e20a64728859f0ed6218c31fc5c115250a6616f8711065a08e464281bf17623814507881d1842392410f830b005628c43888ae7053222da05ec63f14361e2c3b587690bae048462280bd06161bc41108658893f0f3424f880883830b4c0e0479b93a6286a3a9ca310f1231443a385a91a75127e6c38787093d1c1e5cb874a8bf71874378421381822e12011c4ed0426027401185fb1d8d1b3e2f3865f0ae117ee109809d00463b02260c78912a5127e3b487490b0637143a3866b07c5008e37b802288b7030469c42af8cee0abc3614097838e032c28d8097052d0f8e24d85fa85430f2c5774023837e2ec428483d909da0494011813501f20a841558a3085430b7c0df8c1b0e222ec4294850909da04943c486d70d9e1dac48a85c1098104d616f87110ea5008e0df8bb107b213b415081350dc61c1c4b98a3107b61e2466283b7105e116c011879a826b0f6428481bf17621bf409a849f18860f8c5188a191ac2244c3b580cb0b822e9a1f1c1bf176214a41ec87890ed6170462080cb07c5127e5d883d909da0f3433a8971146235841ed89cb0e8e33142d48bfb05c2127a33ac3cd0f121e6c3a385a90a4b196c69d413587b206fc5d885290f161dac24685c1026a13060dd80cb188104d647d891307b633141db8134891b0f346dd42a182020a821cbccad146d084e37e83d9037e13b4092821307b60e5c291853f0a7612345d8863f0a4a252c4b484c1141d18fe5ba896b129a0c6c50d448d92ae28444ba8a37091a28721cbc21307b60f6404e8397129625a44008a0c85570b7c388878706a62a7431f832d055619d2400c2df037e306c3888bb109da107409287890ed61da42e086b90dae283c367890d1002282473d8553154520063c48d3f1c461a542d88b288d9f0f3436746d78e221e243b4876b0c7e2b242f98a6e872f0274109839709da254c32d8ec6872f0f641ed86f7072d1b3e3c48d210f361da42c186b90bf70044212459f8ed617042f58aa30b1e272c48a4397837e2ec45ba870f083a049415082df18360c6c5188789100a1dac3b485d90d7201be16f859f023601ba18dc70f0f0e1b5a14cc7890d9e1da204ec6fd06360272109c6fd10020f6440b82130a7e14ec4758cc5129a208c50c421387b21bf440b88010532084c5198953141a262c1db82e111210a5e2cc817684271bf41ec8831197a196c38886fd10020f6417383970182032c109895711f21e241de8da3052e1da2109c2e70e22084c3c483b70ed61da46e287470702176435f86b900261a5c13c42138426245a1cbc3d90dfa200441284ed1d8e0b9c38886fd10020f64276882310ce071c1ec82e70dfa28dc481859e85330f6437e8817100206fc27683971466254c4b88a0d13160edc170870f07020ea438d8d610bf6371c6c887490cee37fc2ec8298872f0f6437e839710610a5e35c8297128d219e3c483b70ed61da43a48dc510cd20c64008a11129626143c483b705c21e6c6e2874718161a14711439787b21bf440b8801072e32f2412c82512aa1e0c4a648258e1e1dcc3b486b90ed617644118783146e20944dd439790621c041cb48318e020f6437e82e10e1e13b44188653144e1e241db876b0ed21e6c433c5d90d7237fc14cc2990b7920c63298a270f1220961db8dc490471c3c50e8789076e1dac3b48dc50bb21ae471048179002384c5b98a11129628344c283b71b8a1d1c3cd86850b46388a400c7250e62263a3e3c12505a51eee760895489a71c144aa448d86a61e445cd406f869e30844dd8a31091a3a1457384d300de015c18580ad01d207c233ac34f0f2219d412385d7188a15f23dbc7950ed61da42eb8e068ef71b343b84753869e0cba32cc6730c3918fe16f8353065a2a743b5876915920aac0d8863f0ae2177432c84990d851b5e54e876b0a2a2b22333cae7180d18d62c48ac28b8b086418645539c56219a250c0e904560c3224fc7311b4632cc3b4838109d62f8c10386f088532f8c3b4441986960cfc49f8972882f244c1f1c65b12290af615e8a0c874f)) (q (ReplayFast.packedGroup 6 0x6600c81bf00460a6200cc6f7037e008c00c80dd13220e4c51d83911232024451c40dd81ba06fc0118d5e81bb008c0df80dd123200641d082aa81bb1bdc0df80231472024401181bf14720b8400c80dd1475042e388823b081a0cd2084c2e7070622440d480b680471bdc01140cb832202840c6409797f604245f84023837e008c5d880190716025c065839d073623dc00c838b0f0e371c0df8bb100320e2c3a485a907361d1c5fd892702131a1449840cb8046025c3c3801909da04940658109021633145ad839106d212ac367410b8cbe06fc6c38bb100320e2c27681250216363c65a895282170e2c3c387470e92371c30c865b06d219542f386a70ae219ac2ff4109837e2ec400c838b0f0e1d1c6e38d8709da042466289b116b60e446c7868d0c9612ac48485d90bf104263c381bf176200641c587470e92371c276810911f20e844d5891a82130da40af864b0caa0b845cd84cd0ca216f2065c023012e06fc5d8801907161e1c3a485a90e8e2fec01180190716025c0b7810906d235940af80cb19360e3c6624109871a254a065c16f06d23594170829d061102760808cf4812f006404b839d122a06fc0118bb107161d4a04bc023037e2ec400c838b012e24541d0893314621e2457f409792aa2024011c0231466006404b8023073e254a04bc097004628ca04bc01907263314037892b0031008e40080970045015e02b821b006d008e00c839f0045025e00c865b146e01be1d283a30726031466240198dee06fc00c806f146902461b483cd1b0501be0df8019074d01962c385e28047196c4aa40219556109a00cc065013a06ec01180190ee6008429f834b1c7100860108018807b1b34599402194621e244ff401980320d2c6fd809d00320d2c1628419068a255419b81bf083a00f45d88a3100421a3c7564021879e28b450d82df190a1c4446b816f09da04943a38745076e01a42078b4b15ce00843b38c950d5e09ec3298a250cba27640378ba1141e212423687c480df0b7c2bb84710212146428b8e8506461bac02082091a2d01a616f8c850e22235c2c1832f0ed61da40d886b9011e01bc2ee403d803204940e040198dee0062010c7650afe30442de4019946219245188019037e027416289ff1762286c2cc89c513da235421080cb0376008c276803d084620a4415882d103e1fdc52d87050fca0a5c0bc84f112aa146c05884a300423b4407c868f026a1d1c20383cb198a24cc0a88bb906ed00f62768a3113fe00f43478ed0807b28c401e806900321c440df809d058a27fc5d88a1b11ae10740b7812503e210843a38091192a1dac3b3840716961abc6628705025a25544dd82df0b021bc466b841e812315fc2ee840f036204d4269406993fe06fc2768cbf1da100f65188019062206fc04e82c513fe2ec450d859913da235c21080cb0376008c28488050122025c2118829105620b440f87f714b61c143f2829702f213c44aa851b0296066c05884a30042042c3ee87cb00d200f466284071acd025e0df809d02de27fc5d88019146203f438881f70ece1b2400c8711037e027416289ff17621dac2038cc50ece1abc64a816f01fa235c4028091143616644e289ed11aa107409281f10842032c0dd8747025a26ec2bc84e7090603e428d80970fc61fa40a687f714b61c140bc84f112aa128c142412d857202442cc89c513da235406581bb093a129c25980ad009204b43f187e90fee1c1414b8179036e25540a88285879624cc15d8285050619a455d41f78572235c0df809d058a27fc5d88a310032201420e816f024a13b42ec85bd092630443b2870500de255207ec7110e922ca465f86851a76139c2ec858d0ed60df40fb800f05d6187432840199462027416289ff081606fc5d888d702de13b420e816300321af457586390b7a2b9c6084019813a27fc205870f145a006464a80fd1376139c0df8bb10ece1afc3b5841d08ee10440d7848288ef02744ff840b0e1e28b400c81bf17621d9c36489ff037e2ec429d874681fb28b400c809d058a27fc0df8bb10816371438781bf13fe2ec43b386bf0ed6107409284ed0a7610440d7865d0aee1f3200cc41d013a05bc16289ff037e2ec4205816311ae13b42ec85db1a7616f425384b300321d9457386da803325cc38781bf13fe2ec450d8599138a27b446b8421019606ec01187690d7e023c0488477105220ac4168a690fee1f940bc812d003203f223bc091143616644e289ed083a05bc09281f10842032c0dd802308460ae40568049025a1f843f18a690fee296c0bc84f1004203f20b1c70f0e922ca469d863909ce176435f858d0ed60df40fb816308210b1637b882f0bca06fc51889ff17621e6c321809d02de20bc0df8bb10a52117c2a888d70e2213b469d84770f6e1ae4043808509b61da436d82c514ba0b7c2758ed08c871c442d185d116521b243b3452988be154438885d316ea325420784770b4614a22a8c7111826101c71e452989ce32042e987e70b1a11c441f81668907148424184708817008c2948972856b2dd42e9870f0c860ad464a8c8108be102c40e84110aa206bc23885210dde139c1f1440b88be1c3c2e98c9516ea14242058d1d0b46139c2c6837d0e91117e34a845e905f1bdc41748318c9211c2417c09d004606fc0928973146227fc5d8882f0a53283c294810110c9) (ReplayFast.packedGroup 6 0x1d845c6809112a503160008cad000201bc0118019018a331465c8107023e054c32d81270cb2310c65c897107b6109c4148a690771054e49c894d12960f6c0e3878114d5049e1b488f4823f054c0d84107824a066a063c0ed12a503160008413004502be10c857c813b2a5408f81a3031101be0e08001813a39440004063810e0b3c67f40498bb21932000ca37013a008c3b980010e22073400c8a03142e0b7c1a782191a620ecc1858915198a030407780db037621cc11c8b15171a131407c83d9001a2eb402488a2800328dc04e80191406008c03180010dfe255410c81a90c05018e3a781c71b85000651b809d0046049c0e68973146e1dcc00c8a03083a08640378427105220ac4168a69103e1fdc44687e51b82286c3da82d10002018c50781010a5e04a2031c70f09c2018a000c0191406271446a827f01822f7c662837906ee02bc12d8107122a16740638739062619940fd82a30001018e10c80c5198a0ddc12d8107122a16740bc873900c619fc14a4107879234c40838290818b086446b827f018a080c0a589ae84070ecc1708bdf0de20e1c1038e7e824f25cc51b80191406008c0e6821904050276011809d024e0f3c0b1c95502c628c2093ca37004602740e687110032280c0928a1705be0d3c10c806f07920c2c48a80c101de036c0dd88730472335c58a8b8d098a03e41ec800d0092049c3f2882d084e1fcc3e3825f1435027601188ab013a28c2106cd8b1c29027600c8a030e9e3a7448a81bb0e4a25cc20e869705a206545948e5314b20f2c2da8ca7198a286c4aa8c050d720f6c064865d13b212fc2a1887b013a2d943b4420387b20f6c66283b317be30a44c9404f88b2013c23d41cd8dfe25520d4c6e50e5e1cb472e84630c6101a637f8952804701a46b1802281230b7c73f820c804706a4034809100460734388835d024a2d6432a865b0c96288c45d865b11a61c94388835d036219543a782df123e15f46bf82470de213142668a671a9e19cc2ee8766839b144c03441a980d2024401180fd86ba2b02048c0191c1601a6011809101fa06a47288019140610740348a310e4a1c443a7819514ba0f443b5876915621ae46538b29197e34ec27185890eea080c1c440698032280c20e812514620b7c1a787250e22235c66b8e7f0616087c1108d7f0de2073414185a500d10a0e5948649099901a66538069098232520e6c5ad08be0734282855b08d506a607e80910032280c011841d024a327446b8711142e0b7c1a78cd707aa100c2e58731035239fc1c48d7f04f219e43ba40fd8122008c1418e510122008c1418019140628c439287110e9e06541428a5d15621da470b80fc850b1c9446b84e10e221d3c16f834f0de2192407e8ca70c3639fc1858e85048e26fa141c0191406107464e88d70e22285c16f834f07aa1cc4203832d171a091c73f830a84bf14245018285052e20c20cdc65f04bd008e4c380230122048c0af8f010f0e0a0c0cd85e50e9e361c32d865f12a6283448580c9020206ec14c419b837600640cd4299813a04a46c8863f0fc10a0e092865f0382097e32a892082bf1e1c3a78d870e4a006478083690cb6192c2f38a011bd2197c291854d13ae28340af810108da298440c881b0fb21f6c4764023930e02444998a31004625540b1c6531649008e518891502c6008a0cacd991c2905d62e4814d0fa1058e2f28789122a06ec00c8a0312e6271446a8725083a049432986490cba289451689d90a86058c507857502020c5c2368233038a05d437082990b1e16946538d3b0cc61ae43a383b7198a1f041ed82b912a21b6c41b8863098e17a423c84530b8505d6507810108da071418b8231046617943c48019140627144f688d50e4a057c4a887e11b12030406380c3020a1ee469d87bd1652065465385dd1929058e3c488d70e4a1c3c0b185b50b4a329c69d86b9192a1d1c3b485db076e21ec5738824804728c43c481bb0032280c4b989c511aa1c9439b874f083a286c3cd802314b216b415a8d3b141e138c2e8858d029605d466283b706fa2554558876d019228b43658d850c12156c4ec417583760e843e083db062a205453487f70ffe20a41ba842704be0a0c3c28175113a031c68642c589621aa215dc6551aed066e32a8f01024a196c32f8e410c96066c50089d7123a37a41b48a0d1d8204040648d848557093c78642978e1e174c3f38c9511950a165018a0f1b02152469240918032024414b87250f0e0a1432a89ce853b169c5ec42978a2602420dbc6550995047606e89528123024414b8019140604740db42998aea2cb214bc091146e327400c8a0305be0d3c076830b026b08843014091812204d432a8dbd00321c943c38ec1050b272c2dc89b8826b024409a81b792aa1c0c512816f00321cdc2f78a310e4a383a09ac01902de1cdc2f787251ca2272a048c8ab1e0206dc4558135039232b400c8091038e1e041d18427105220ac534888d1c1603b45308655050a196c34042858e72163c37d8df281230f6c0488cc4836f06dc45541f78a9231ea0dbc1b7026907c66ac8a328383006470541b780320da432d819a83631d3c6c3879119b5066e3a78d870f1e280466d8a1882bf0f646c887690b821abc26141359d8204b632d80dd8dfe28ca048c3b505c20da432d8bc71401008e50180f90202283c6c0854915f9))))) (q (q (q (ReplayFast.packedGroup 6 0x3c417c82fd05b90596044844d0b5e03b4491884510c2157477b40f5811220e43cc80f501e60be417e81e3088a0594220454b8bca157c320837485e302244588725089a113c2478495092e0bc424f886b003221746aa888b0a46030463288570376152c4dd834b0aa2109429582fd07b61d243b98e37175915461a587110e1e21bc42d815302022af22a5ccd505fa0072178c089089a113c2a1887319aa0bc42a5886b1a8a00022a5c0890f0e2ca400e8725091e125c1e28b190d92195435345438df2218229fc7171752045c2aa8e9088930f0c6d44181811221e4224844d0a4614fc461818110b914ee35f83ff0ed9022604488d2855f18cc441425d8c660aba011c02304b914a63198c48899b18cc266451d914a097228dce6d04b908f611e825c847f08fc12e45138e1a097227ec71504b913de31986c2848318cc12044f18d7a0972275c63314cd1366319861c88e718cc23944d38c661b1a263c6330cc111c631984708987192412e449d8c661c62044c089093913063428744895718b418644a586da04fa251c70f0ce9127e3c68b0681131bd404488ce893b196c46b449b837e2172242c01304f907e637f81f889071cc43b4876b09062f8c1c0837f05de18d2241c00f05da18d41c1447d89ee13f40a4447b843a393223bc211149904de0e981370ff9097612e8a2a875f1cac1d8879f0e910e8e1b683a286af0ebc1f8835688d313842a7850084bb09745158653112d117e3c48b2888b3039c54085010dde0e521fac2e515ed0fce5348a5e84bb196c516417d85c23b7c06683f502fa09741f9416588022ffa084c1650e560422229c44508820fec5ff44298a0a22e423544238ef21c72210c5c107b20082039c0731275107e43e871c8827361c3c9876a881f313c2338b27001110360708c3a88171a0c348800888070b4c00043cf8f461d1a1e4c1bd1021056e171820f14fd032e177815b0195051602f854f06b61c5c08b8d2b162a2b4c0a243b98b122efa088c4e9022214720cacc51032a1c9c65343a3888a10fc0f28a52808710741d18e0b00861ea41d9c2bb1ab90e9e32a8a228087159432f8bcb0dc6196c32a804303e10e8e1d18e0a874b31643ac43a38f3e197c2b28bcb0cb61b8c32a804313790076392801c842f001c10b8468873f1cb46b98768873b118422e8e1c87371bd4497438d934e0dee37a89a286eb126c00980090022112422684fe81fb00640928001140e284c07e8a3886bb1b9c39487270a0a22e4004846a866b0fac496431d855a19f20cfc0c91b1105362e4814d0a222a1c0cf431385c62cd201fc1bd020200fc07d42ff8b8e144215ac6f3003d012e025801e85471be400f42998e22191211ac3b11d19066e67088f3009708d402540fd81fa066a14bca53184d0a166b8863085070b7c1a78a7284eb09d41c0425f86f60ab413b42078aca179a101c93d04032fcc0fdc7031345073662e8e028383124424c86a683531cac3a4418b8e660a1a0c4c005001e043411680d3027d06062d684fe82ff26dc3a3400d847200320b0c7830e39022632988d2804708f4360400b81da0b7c388800b069e35e40118d7f0a09008e38882df069e35e4076830b0016008c10b862711921394044402381da0b7c1a7830b0e2235e4005802308ba35fc316402381da0b7c1a7830b006a0c241da800b095e11ac24884a50046062a044c505117a392c378400b869e1c4416f800b01da35e46bf400b839a05fc2db85a70b5e1c4416f80ed030206240fd8005001e0464008897b02c21cb40e0811b06161bc40d486730ee2002c27b846b0cbe02220fdc71105be07ec39686f10c36061c16f8873089e0d4c6bc41fb937600240098d22831306042db85a70e220b7c45e86551375060638882df02de060445e86f313e5061e16f834f08f906062dc833282c307340bf85b70b4e16bc16f80ed023225ec0c0811b0bb902260768503039a05fc2db85a70b5e16e43888b9d05be0bfc0b087eb006a35e40448449002225ec396811b0de206a432e87b50ce61d9a0b0ce790401002e20782df01da002c2728b4b0a0a140c0c38161023625ec0bf83dc82c316bc076818902c237342ba41898b6e169c008871109ca0b7c39686f10ce616bc20785dd0ece03b42dc874f02fe25ec08785750312356c169871b008e23c20c3c0ed09ca14142db85a700221c4416f872d0de219cc2d785b90a06002c5ce80230a9615842ee87670f6a13640e681870ccd073607683dc8113022408c844883831cb430b41818e220b7c4bd8011063a1cb437886730ee1008e0768b9d0e220b7c1a783dd190a127c18583c902f6060472c89351afe087c10785010a0a222c4bd8023023612142ba41a98bba161c24c85fa80471c6c32d82d3134a008c478418b8e220b7c0c58193170e0bfc19783311af22d2c12182450159062632d857482f30b7c1a6832c82bf194c19940cb819624920a9c3db1bbd04b61298bc6824f1bcc000411f8ca62802062c7110e6210a41c4400180023a7c06241078776394c3a485a517f503160008047004603141e78ec0818b0004023815f1d8102460e38df6808f0004096804680df140c72a8500808f0004037874f1b0e008c09280c506ba196c0238b590122254a057c6e90ee1024648f80ae808f0d7432d874f1b0e197c2a684e11582011c7208cb70eb6) (q (ReplayFast.packedGroup 6 0x1ac431b88710fb63762135c3ed0d6a0e920a8c26b0bd213246478beb02a21f54428426b8b26166c647405180a22f5a0f8c359173a07c2133ca0101f208dc506871b04ce1c2c4b881010941099e1b7841d07661c8a11bc7090a9a3904552418b8b82171c65b8a0c823b1bf46ae407785da09c411b4069931604744d2806901920dbc5184071801e09ac038828680d300a4519818b00d20c1c54282b700ee09fc352411d93162694014811d02c20ebc518826714462d440c58cd884cf058414e411d831612643378671023a099c411428b86c62f22133c8bb04ce1fea08ec6710cde062c064849914620474133c365150a2f1c143418b85da0bbc00a40298052099c337818b070e0b844a980dd04ce19bc014818b070e0b844a984990e06208a0c5c9a50052099c24c800509961cdc2a5855102d206840c581ab0ae20a2c5184571934a35741b784408aa316e407582968a9712642658823000a00d42a5895f1175152e24c818b05c222ea14bc8931b3a0a5a133c029134a099c265c11d000e0014170891f061a0adc11286a4894328c402188f084cf05841d781a91462128421982671dbe2d42250c72b02c20ebc518838105170b845a84029934a00a4338816105161244411829d875e1fea145c67102c20ebc5188267081e09e637a8a2284cf28c40778b5082c316d42d28bd8805319c44d2802902c212c414e416181d619c413c8a331b3a224c0b08da317b212d40c9840904ce1a94250806884f3119c25686a2805328cc3388007000a26942a184cb08ce0a2c16286a904f2124404682ad02d200a437f80ef12a500a6014889307050a2e145806905c20c122a1ca3308a71bcc51840898112114a09bc089026d0e8e04483a281970224065429781120a5a1cec089073914ae0448e58866b022419a449b8112232224bc089125112560448d7e891f022444541d38112074a227c0891cfd11360448d2c86b302241ac4425811235f2204c08918010fce0448c9e870b0224573437f8112318a1afc08909290bf6044849685f3022422642f18112123a161c0890e250a7e0448bfc8513022458641f781122d2a0cec089168d06060448b1282ef02245284165811224120b0c08914a5023e044808e82ab02245ff40c98de628ca00ec9a507ee2c74518874f1ab6303400e80c901121d3c39883f7082605541bf81ad058636d20aac3f7051236d200ec74f1b0e00746e3858317b103d61d8811c81931a9405bc655146102c61af85590ff21c8a04dc7730ef2380a023c0c919a5005e044841d007221e43a78017091e125424b854b093500e6044848f092a125c09280471102026c05889bb030200e405b84228163026c38d801f000220e204dc089008e220420e844d089e0cfc1a58d450a5621cc00f8cd51071011e09286f310e6007c41c82d30de61cdc00f8047107100e604488390032217424b85430072222c0588ded07160e441d08d110b8a20d201cc0190a8604940c088390182319401c885701ea0dcc1c8809b05e103d60c080f502c22222058c089003221742a18725091e125424b888b0b72026c4c08d11076e0a1c18685c5149e023420481691acd026e04484970032217432081c70f0637b42c785430e4a04940c0844d0896026c42d870f18c614ac1ed8c73004220a42e083f2813702241b984970032217432087831bda04940c081f702ca1c44443886f106631ca01cc0891042125c00c885d110e1f0c05b854305fa19043c181c70b1e221443485eb106620e417c8427033a00e4216829f0be2026c1c2885f0f9e1fb46f6864f02ee04a4058857b0b9a05542a881f685fb022400c885d10720494226844f05e2222c1b98ed90eea030407a8c650e1e21bc44488571b12216a17cc0890716006442e844d089e123c24a84970c8237b41c883a11302344441a8ed90eea1c3c43785c510b603046c440b78ef20be42a180b7084a163c17e44258112006442e88871066123c24a84971116319442b8c4d0742260404b80a885fb02241c5801910ba221443488870f8620cc24b844b0c8237b40e385eb01f631341d085c110b6344441a85c5018213e462940b781120be400c885d0a861de44428869110e20cc226844f091e125424b80b705fa222c3208ded038e277c07d8c4d07c2216c4c0886f0e2e3b6217ec0890c9e20cc00c848f092a125c0608c6510ae06ec6268177084e26040a583d91acd02de044801910ba150c3bc87c31066123c24a84970b1e222c0608c6510ae06ec6268427025226041ec83e101f202dc43742f98de622020fbc089003221741a5844d089e125c2a18ed91162059443e888714d22a8441981530a56318c39288390ef22b94626864110ae03b444541658112006442e834b092e108c41c82f102c2190207ac08910f2006442e80f50bca20e42478495092e260435681f71376059407886f311021e2c32082dd876e06a20fbc0891b0e10920b2c87900322174076854281eb022443c8839089a123c24a849701ea21ac00c885d02ca344443080f10b5e07dc4914165811221e4435801910ba11342478495092e05942d780ed124621840fbc55d03631be44dd41658112112c3718879003221740fb885b0182123c24a849710ae03c40dd82df0a560be420c83db020206c418a89bb1036231c71d40f581121ba4371883901ea005464b8a7b02ca) (ReplayFast.packedGroup 6 0x1f60168c5f13d20d940da80650afa15c44a285f70bea02ac26a84710a32068c03e84e116d2140407381ec80fb00b44f48c5f06ca17d426a89cd0afa06d44cc848b0912121c040807f00fa277429e8457119a161c65f4365836a266401680650aaa15242a64281805a16c426441b593d200b43d28571128a0f0c0da872705010c162d8874c836b00b43d28571128a0f0c6cc85fe805b15442b88945005a26641b0828f078606d44108a850bb506d62b88945005a26641e1821f108203bc2ed402d82fe1e0c016417f80ca15c44a289ed003e0da44fa878708061a1c473402d80ca15f42b8894509161224243808100fe01f425d84bd097205fc016833706820d2c4b188e705be05146ea84df13ba24041178aa310c629b431e402d82fe15c44a2830506ca22144348c610a3a06d40e188e7120e0d9c1e680df04c6064c1d5830f005a20821b2c17f0e390c160bf858f0aa632320bfc0650afa15c44a2848b0912121c040807f00fa12ec25b85230a7215144ee88e71cb6039c0a2836b06ce240423489631dbe070c2c7897f0bda2aa4639406593d215ec4f080650a5a15f425d84b90af101964f0806508b226640bf89ed0bb61e942b88945078616b4583874d0e4e1ca4300858282ff278403284590afa122c2448487010201fc03e817f0a46159c2ae89cd13ba115c32a88cc82ff15c44a2899906ca1e941e187230dc61b74182817f160e18ac2d689e50e02277222cc571128a11644f6801f1b0e16644fa849f0e463bcc19b860a893f15ac2ae854c88b312ec25c845913ba149c278850a88b316b462f84590c12127c2c989f510162ca44f486078b5a181c2fa46098b5a17d43bc89f5101627a4594860789aa1a3c3658b2d0dc21d9a22ccc5f0b5a122c2448487010201fc03e85230abe239c1a584590ef227d44f486f516521a3c466406598be019222cc609083d0dae1a0834b0c0d01961b5845913ea278403289990ef2164c24f85db8dee27722c9c7790afa15c44a2848b0912121c040807f00fa12ec25e83cd076e161c480897f0b5a0f7c3ab889b0b2a20cc4e6855b0b26039c473834b1899164e6f786f513c9127e2d6857d09760db43a489cd0b2a164a032c4590ae225141e1836100c90dae22c89f50ae225144f6801f0b3226641e1836500cb127c3a48065034e0daa24fc5a30bb60dac2f144598ae225143a78c6908b227b46c3849f0e46341c77983371332182e00088e6893f1c942b889450ad615742e288e713ba127c00c899888b315f44f084bb097211642bc4609897612e468044598ae2251429185270a6a277447385ad08b113c642a87d909e215f2303c9631d9a239a302c0e708d204142ef85ac85031ca42c185b10501180634a89e88bff1d246e284c98b46160a1b6c581037316b43a4414d8372053219dc36d0991020e2ad8082833f0cec0cf440d83b61032062c407018907961b681e48807049420144138e9e104a044c355011117f619d8a608b03156c2c0453b8f2e14ea2fdc5ad13f508063d1820083f31cdc0fc45e58bca1eba2b7c5e50add15de2f2857683df17940f741f58bca07d22dfc5e50b7d16f62f285bc8aeb17942ba45f98bca1eca25fc5e5097d13762f284dc8bbf17942ef45dd8bca17722f0c5e50bc101d630680748bef182c03a45f58c1201d22f9c61100e9079e0f3807483d707ac03a41d183a201d20eac1d500e9075e0eb80748b9f173c03a45a38b4601d22d0c5a100e917c6300807483d307a403a45498a9201d22f7c60700e915562aa80748ad315a403a45e98bfa01d22f3c60500e9136e26d807489af135c03a44d589aa01d22edc5f700e9175e2fa80748bab175403a45d38bae01d22e8c5d100e917362e9807489a3134403a45ab8b5601d22d8c5b100e917263ca80748b5f16bc03a41dd83ba01d20f0c1e100e916ce2d980748b8b17cc03a45c38f5a01d22afc55f00e916b62d680748ad715ac03a45b78f4201d22cdc7ab00e915762ae807483c7078c03a45998f3a01d22adc55b00e908063c482008b2712ec25e87250ea227d22c3c1bf13b9160e0098011001220821d1c3b10f460b641d145818dce1c9c39480828a9b1534473457d898627a223cc7d708f1159e2b3807488af12f425c84b708ae33c22bdc65b13d915e658284f08ae31be42a8c9ed0cb627a22a6c01913b9152e32989e88a3b15140e3878318c113c625c84bd0c6d080637c8201003e2e92265c5130ed513260e9823b17221ff222ac2cd077e29c2220c35b07db043c2e543bd80b61f221d7c2eb1b9d0e9616f834f06150d3616f834d06150e1e1b08b0283cb079422a435185be0d443fe86a103a60a7c5ea813e86e30b7c28e42ef85ce0a6203ac2ef00e90dae0d9844086a713c43b342ef9432194c50a40838c82020a15bc43d0e86110a14ec6e10dde074c0f283f9030105160a284711a5509c61de8a8c84d70a7c221426786da10d40aa823782260caa0f8c113011d033e6f38655019e288a0a8c71b066e0dbc1b889a511e2007c0008a34819f1534238861f0e061bec4a98a3306d624741a986b70bce033a07fc0e708d101461b784ed01f2099c11b85230aca15842ae8a0d11e2275c2378a1901fe04044b8871f0caa379c51181f11226014451a83fd153a22ea028cb491316062c028884f1bb10146236826b037a20dc431805102a2))) (q (q (ReplayFast.packedGroup 6 0x2e437886210c461df406a856f07ce14fa019c033005622dc26e84a9094e1df2194c7a302bd0ade32e82b70643092c13342b7849a1c6c09b835b087a0ff432b85e501e22c22126c24d0ad2197432b82b70f1a0cca15bc71b0bca0f0c584424d8dee101438d824d098e1e8c199428581ce2c22126c1f906b610c45cf871b026e194c20a8285065e0cac1908c33049a1e9409f84fb0add0a1620a865303f20d6c2188b9f086e1c6c09b8405021e044c09c813304b211dc11d83291402157c142847d0c62107c15b86e50c26179427b8770883f15fc2ee4285850a123a20ac65303f20d6c3a08321021e04cc3ef43218e362df42f2855f140107e61ad86ed05be0bac1748415083e096419d8321063e110c21e8147027e1c841f9848d0c621d0475781f9089912760f98a02891b1c8416f8b4505be2c22226ca0501ca220220fc6e3049611321f9c03307e5105637184150492113220ac2df05d60ba402c886100b60a7c1ad833b0886105432d82011ded105617582e91d3510166f384c307a30f4451843e386b6096419d805b04d50f4637986f50df228cc5118de512a50dae2a484e10e1e0daa142c22308ce0a121e7c1e703aa023a1e4c4e505f10d961f185bb0e0d0d8e13f83d086871de451a8e770ee6202c20e8513067a12343b3433d8ee61de440584cb14690a96272846105f1026627184910a6a04041a082e1109e14342e08d75095602640608c7684c301d42fb84d50ae5082e2f18074832f156c26a85f2819b124426880750366178a04cc09916cd02f6395836481333a6404c88dd02020d0c279887d14d2101447e803f076e1cac05e88ff0f4a1d2437b85fa817b026446e8101068613cc43e8a69080a23f401f80190bf606a42db8912813300fc09280bd11f23a6419e88ff0ef20d04279887d110e29a440f8aa110660d9c0cb8099044209841b181fc81330f8409288a1019a045447e801716de2afc64980e3054a0c3c1c58098832f0f84450820f075603341c58c6711fa065c10543638abe16b4540433d817a23e474c836307862a9c147885704c2038c14043118dea21d205ec9130e06244201fc03f017a0fac1f083110de632f419989a905c20eb45d94311807e3afa163c2c703a500fe05e83eb07c20f64296877706221bd437b86f9007e32f2138c0ef081d05a6008801302d100fe25e872b0b8e0ec419e82e107921e8c500806905161d2c13888f10b1e00fc48940fb8f7e03ea1e4c3b1035208d46058822867b254c64183ce86230c441a181010b8e14b43bb850d109e107a188c6f70e9e1c6c1888509093a02f41f583e106790e8e212830c867b1bd437c8cbd067a237c1d1893c867b12ec19e836106ce238219ec2e10e56033476f83ab0442113c4fe40bd8b8e14b43bb84b7066e0d0419e8343017a1bdc37986f5167222642ca87db15ba143407c841507922b3c26089d500be2b5a260c0e70442195c1408996882b1bcc20a833289770edc1e18978817b12dc1a1833d068202f21d1c3a312a50f261e488e8817b0cdc37986f50dee02f425d8647129d12ee25d84bd8c8e268a25dc3c30c8e0eac47789fd154e039c41d821f050112de2968777096e107a25cca33079a254a25bc77719a1127e2e181e90885122e06d80ef05e107ae1aa82d903d6170c21f41eb8b8607aa244c3bf0b3d0e662e1839886a30f6c53541d9972628a437a8ba48233034c087835081a3043c06881d90232023a03fc36700fd0ed61da8bec890f16b43a241e183c2023a23dc5a91395115e22b8a0088f31a3c04183b70e8d115e329845687930f244ce44698b4616c4447445985be39ca22bce0b1da6280a1f3c7170b4615fc2738c030a42045c2bb41eb853e07ac044426391c6098c426436b8b9a145a14dc29b052602840d2836a83af075c0f5808e8543202c15043e5810632221e4ca0507863c4a1ccc4db0bce09aa1b5c2ad011d0d962fd874886a7168c2d880b4869316242ef433189c6168452243058782098a17ac51306a50afe38788bc850f020c627804d002105a60b48287011a3542140c3c31081025604384d30db500b60168094813300b404c420b805a0f920dac02d07cd068e01687bc833b13442f9417f8f4a0c12041c0830ca602da08fc65512a903c61e18c7c81071bdc041811e816b266c00880130012005a041c2bf0e4e1ca42318b950dce1b9432980b50c621a6c39e873b0022004c004850502fe005c4358bb501e205bc04140b58ca6191c32a87270e52118c372847b044608441238253044202d4092819c816b1c9c0b0820b16a200b4393872908c61b9c28280c1116a148c5ca872b0dba1ba44e28955198a23cc4398933010602d41cc8331069225cc17a83eb101e29a42fe86d7141e0f242a4419d8ca606740bf88f0833b1c9c0b0417f8e4e1ca423186e70a0a035400a40838e4e1ca423186e71bda1414372861f13ce18c401886530422244c5ec80d905e102062c5816c80ff088408a402d8a96279401686fb13e101f626885ab0be9019626d819c805b06d44cc817f036a2664016806513d2317c03e85ad0502161c4fa870f0b9a325203ec02d036a2664032807d0b9a27d42c381b5133200b4032807d0b9a27d43bc85cf0baa317c4f483650ae225142708cef06d6181422888e7010201fc4e6408181061604260407f897212dc5bd854708f1) (ReplayFast.packedGroup 6 0x137c11f84710cbe2d34238405f80ee0d6c00184df047e051475280e30162017c60b40b18232009c1ad807700063a9407184df047e051438b81a5023a04bc5d484e70bbe02c4763412f86b601dc0018ea501c6137c11f814500bf39047634003823201dc08b835b063e000c3074027823201dc08b835b028e009c02f805b0c1e137c11d823f025e023a08ec11900ee1c5c08b835b0aaa047430784df047608fc08f8b0b011e04e4097c1b308e2305a08fc05b03ce051a08ec0770aaa046438b811706b6009c00181e7063e2c2a08cc077022e146c0a28171068e01dc08e81190ab22be208ccadb0231047603b81170a3605c40a28b548233045c1ad8b9f0a361bbc2388ba881a30d6c7528555022e13a406880bf107e06ac2c483490b9605aa06ac0d512f501de03b8a0b0dea0af203fc7110ad61e3c0e5407782321c441ad807f001e0ba411c821100ee0104506407f823e216c03f811c823f038408ec94b0caa3b2208cc02b133e284c00f811d12962304015899f0506039c08c411d8056267c1518a12823306fc4fc407780b2016c03b885a81c3038c0c340cd858229f203bc2e90f91010e37a8acc8057010c01986f7005501be26d84c6805700ac019806f00ee21345aa4077806604645aa406f80de00cc01586f50de61be475c82df05160fba037c10f01aa01da019c06f0cbe00cc55740898f3e1c8a03bc35b0ffa074c09f406f969e00ce202835b0066051408b87170ffa022458a81d3028e04fc2ac8a031d1e3aba019c02b00ee043c0198e8512aa397c592403380ee043c015865b0066088c1088014806700cc32d85651d9d00ce03b84750056010c019829d025e01bc32a865b0fd63b3a037c043006601dc097829d021e00ac742895508ea1c145018a310ca61faa021c255005500ce03b811302aa043c23a802b080a0d6c0a4803100660a7c21e8303019a01bc3858b8d09de010a019c02b06b605240188077021e11d420280cd00de00cc066835b0292195408e80e11d9d047603b811302aa00ac018810f08ea010c10c820f05e20472021c02b006201dc08780f709da010a08ec4dd00f61dba066c35b0292196c015803100ee043c742887312aa0844592403386b6052403b811302aa043c0198323064e03340f585c30cb6136c42585f3030a308a066c02b006201dc0878475080a01bc2cd8bcb11b501be4398211098d00ce1ad811302aa01bc24f803280ef0d6c3fe81d30112051c015835b00ee0474066832b0486127c51840cd80ee04741ad802b0ffa074c044813f0062350c5be8a31053e0b5c01587fd03a60d6c044813f006207ac2e183990ede0a340c180cc823b01dc1ad802b0ffa074c044813f0062350c5be84750ade13e40f980e101aa28c41088b15161e289436e83fb07e21bec2f08167146e19343d1887680ef159403b408980560d6c122805b053e0caa03bc65b140200ac76787050442047a015c131011228341ad813700ee00ac0a3811d01121564518411d811204c450684050112051458e408986b601dc0448239026e00ac09f86530cb6050c08e8ed4828707cc768413180ee04dc1ad802b028e04c42b5814306321bdc0a140cd80f612cc066414380560d6c03b8137028e04c42af84568057022403b802b06b6016c124826a8273017c2b48146826304c432f865d07a104c6284813700ee0d6c098813902860a7c02d81470ade196c7618042828704dc0448077005607e41ad89b508860cbc71282490e1615bc6944139826e022403b835b0caa15bc7214131826e022409c8130826f022411d802b026d04e6044823900ee00ac1ad813908860a7c35086531d6904e616c82491d6a04fa044c02b00ee02241ad83e302aa10bc11b4131805629dc03b835b047608e408e813100b204fc09bc113064626d4047413180ee00ac1ad8137146204c4439413783f20d6c1858b088263043c16c86a104d5047614281f280ef0b1c19d406f86b604c422140338b3628c2015c02b00661e8c3cf8a30806700ac20e80331aba28da019c03300de08e411d80770056047437e849c823b10743d48eb5023a3522098cd2902a900ae202806f045e00ac09880f9026e11b42988ccf0c7504de037823b026200cc03b810f047204dc07180e516a904de17e835f05e2209c32e8bd8826300cc037823b03a60d6c721402b806601bc11d81d306b6390c019806f047601dc0e98239021e044c08b8155011e216c01588b70db2283203bc1d306b607940f8814280df07e41ad826704b2016c14f832b021e04c4037830b00ed02e63d189d680ef1f7c3d18b5080df0d6c133825900b60a7c1958113011e04c40fc81810616043c38586e10dbe0cec21e8059006621cc03b820904ca09cc09b873707ae1bf4501806f116500ce01980b90ada2d3209bce6f146d02e6019835b01720a7c21a805b04b208e419187210d42127473789fe817304e401981f9080a0d6c5cf80b9045e04dc07c872113b2148c3908a0f08da093443887db05fe38fa126c7210c76283a09bc0b9047207e41ad8b9f027200cc09b832f0e1615bc0f98b76827300cc2b585c3146102e61ad8267065604e412c403383f2101438d824d0066170c2b487a5098e2ecc75f403386420ca420282b708e2093438d813703f20d6c21e829f07f60ff402d85e504b208e41918325098e04fc041803306fe)) (q (ReplayFast.packedGroup 6 0xe6a057c5051172377418640ad8c2a0bb437840ab89c615242e782c3152a22fa053c0830e91022e1748e1880ff1e940dc40778f1a0ec46e2406f8f2e14ec0eb807480db1524677406b8dce017627084e50dc20b7c1a784250616039c5ac844e80b70b7c38886f10b5a31a40dc848700b6113c26686250a09016e16f800f000e18541028ab9060210a202bc5ad0ab6125c152850680ab158c76640498fd61394212404187fa104c3b686e90e5a13dc159832c807b0724499403386c22a141d58e8513262102013c7a5089100360b1800d004e00cc51b824701e100ce0b1800d047204d401988c4806f08040ca400d82c6009c0068221144a00dc5018a170786214a01bc00d04423ab2006c027001a00cc50180f113fd003601382df06aa0034007803d0dbe1c5c1048cfb151e0c1c01b827b011a04843fe4037800e003c01b802706aa0964338867700822c3c14f8431014e1b6c51840418e2e00dc013835504b200340908085169a018201ec007001e0d5407882df1a0a05e466b83f909120e1c1e08977185e09ec185803d09c203ca01ec61b0cf61bc2013c0371bfa003447989a7003e00640138a391406255438882df069e002c50b8c8500820bbc262832d007a023c02a83a501b6311c4c9816709c201241ea8057057e185461782150ca2121202bc259013e131c02b8b710de2194413684850ec61d7416a4057855e186c14a86990da61b2431c89ba8093138439280490de2185430d84c7194e34ec22f4055808200f44d3801f14720034479802712aa0d3c17780191406285c00582df0e2237f410c82211d0a0c0c10f820f07aa26fc2728d7b0e4a15d43788c69099a121a020c00d11e6269c0138955069e0b7c00c8a03003e28e411c8993030e0c2c01c8d6d0432003447989a70032280c0138955142e007c51c800b069e37f41108e850606139402083d50b961dd405d82af07110106272800b05be1c443928edf0de213ac24c867302d60fd4191811b073e07fc3b8403d801a23cc4d3802712aa0d3c00f8a3905be321400c8a03142e002c38880371bfa0bbc262808f00ba096410c82211d0a0c0c1ea89bf09ca1c9437884eb09261264339862d0b5a1d0c2ee8766806f00dc16c8a30806f003447989a7003e00640138a391406255438882df069e00dc2628385146100de11c82430067264c1d24031806a2fda013c01f068a000451c400d9462130c0068a31004e194c512803104721c0c4aa89e305be00cc4d3801f14720d6c22c871103e6002c0c38a17092a0e9443983d5021e25ec392816b0de2126427540319462194c512803705be00c201bc35b0066269c00f8a390e220ebc5188653144a1f2402d80411d0a00c6381805e804f28c401989a7003e28e4001835b05ce172c1f68299004e1f2407c822f047208fc02c82db0cba27640188a39080e1cc451887111b86136c0f3876b018a02b40358634806318ec43887db08da142423986c50a1d009e6a18033134e007c51c835b07da022c14c400d804e01544398b4d15f2276402c80270066269c00f8a390e220d6c001861f13c607cc018818705ce172c3988299080e003407c822f047e33dc26385c1007a1daa018c61f0062009c01989a7003e28e40f98965030e0d6c02c821b019a14ac3888259047e131c01b87c903ee023c37481a70ef6307a01bc0ab00da00dc68f846507a61e2434b8c05052a353c24240558062009c01989a7003e28e4388835b000a0bac087844102161f24597852b059e02845a68e3303e613944bd816b09221264397858504fa2fe410e8ac5052900c60138033134e007c51c835b00620bac08787c900b604fc06984470939009e01989a7003e28e41ad82e9077a009a018cb4d10e6016401989a7003e28e41ad8031109608fc02a8e8f030d01564ec80030a1200cc4d3801f147200c4237805900be00343628b3d000611b41ad805900aa07cc09f80f900ae353441b403186b6016410d80cd000614243e4808f05be044c694800d027e03942b74027801e0ba411c884b0f91008e2e885a300e9003602f802303ce075437c835b011e033410d823b001a007c03b8e2503ee28e441c870b075d008e1ad806f1d76007c03b8147027e15ac2af8a0314721c443e481f700461bb43748d4307e60cac71280310476174c38080270ed628942e485290c6101de1ad810f0226023c00680cd043621cc03f8838804708fc27e80030a120d6c3e481f70dda0cac01181f080df01bc2b5855f1d8d015e291835b010a0034167810f026621cc0368057015a114473a406f80be01bc3298655082d01be1ad811f021e0214006806f047e130c618801480df0d6c08f810f010a003402f807700de1be4439406f859e01ba03bc71b0e16007c03b8e01039501de1ad811f02921c6c00f810f010a00343808e8900ee0394705407781ee01dc41c406f80da02b426b806e80ef1e3c53b405f9d6e3b040a040278e2207dc05787c8800701dc08b87170006155c0138471047e328c2a786471675009e03b80030a9e156408c835b004e0bac4df823b01a2034c763402780ee045c38b80030a9e15641ad8b15004e0c6c42e402780ee000c2a7855901c23b1a001c35b00ee1c5c08b8b1500be000c5d4811105f1000e02f807706b6000c26f823f028a009c38b81171d4a04ec58a844b0f622d5403b835b0006) (ReplayFast.packedGroup 6 0x257c054804d043e0f24057409f808228c437c806711e212e409382b51469019e0208a3100ce0d9c5a84067808228c403380df16a101a6020845280cf0104518804f144601444a98221061e1bcc25c40518082105a027c0410ff500ae01588e2802b0eac5538014808f00ec18740418576003e00789a50e36027c20188f102a228cc10388da801f0e9c380871b001e33140a88e0b0082254c20e804700d2164406e40478e36003c66281511c1603d4020ca8f075a00ae542803a801f382c20e800f0766033c4b8802b008e0b4c51a88f1141a0544385865f13ae14cc23780511bce1954033846d144601040c58cf7150e08bc44a870312a604b40278a32808f011c4898359036d011e01588f1019e283432f89d70a66014420e8de708da011c3b98d5d1a96166c2ce82ff037a03ea023c0cf141a0544385865f13ae379c236802b11e214cc0288067037a010442c8a870f862254023812912a60304096834d1466091c027cc8b02f228d41ec86b280831c2c28882ff0b820102007ce0b019e2834028841d02a22704468800f122604846c38d5b146a1954033865f0e462f2c6f382d31446275c29188f108da0c5c0de81c5046608c4027812f0f72053c06180b310b2292a097c1b5029a068a090c00f1226382c38d83eb09420aec0678a0d083a05445198d5d025a254c2fe8813024104b614783c3150a247c01d82808243067c03385ad0aba197c32a88ae801f382c20e871b025a254c37f8a331aba003c5ab81210e522fea067c65f019d04b60a883c1102d01060208a3482430f1c67487470e4e1ca45ec411f852200f2039c07301da14dc5e9848e823b039c070411b89aa15a42db85ad01ce065c2fa810503aa178a08cc6130b6e202c35c867d08f20a8410b827704be0a9c3b685d71b65020e04188230e95045e37b845681cb0e0c1c0825d11ca03943b8411380962382088c3cb007901161c58887110a20cc434842d05720112084c227007903de211801e81d71a1434a80b481b316dc64440c7935a00f2022c58f0e860112062c693007901de1d885970e560fdc3c68077090630340d486e3114e16940b440b98b5a1d2a058ca61020211b440d87db0a1d029e1f28b08814716d422f409f946a007c706409d803223ba044c3eb06ed02062d68cef0e1e17346348a8308fe17d203fc1f70ed501e61e2803c80cf1574391402989c200a2030c4870e4e1ca405a880a806f1524541402f876e0422014c549066900960e881e080170b9417e4005801e00141e383cd115100160078029000a002c4cb80b901d603b4406400b801e00a42dc800b004a2acc053874d0e4e00bc35380ed0df22c6a012c029004a03dc08b4025804a2d4c007402f8dce1c9c394839d0a09009601485b9004a00a4076800f005e0f744ae402f8b7203b45ed899f007e0732005c00f005216e4588845d005e267c01b80610016257401f809d0226316a030c117006d002e38d800b013a24f2005c5b901da002c28285f90dce348201bc4910b72321c3a6402f88ba00dc3d1802f0f46124c24885b90a0a224c37086e709ca0d9454681cf096a06440b6837300d100de2dc8b570e9a1b9c34a88b9005f03b45a8400f8052003c01789a7078e00da017c029000a0184706879f16ae1b740448561155d003e0148005005e003c030c36f1c1900be01485b9134e25541e38024801f1cdc00788ad005e24f456a86dd16ad003e2b08997078e003a017c8ad011224f2014c067000b00144ce83c71c163c0c4a4836104c5001600283c7079a080a007c00f0f3e031c0754005805e0014014404d81062a342dc8c4f009a03b413880791b7e118c317815d14fe0b8c247402988ea003c2dc8953004b02c4089400f8b721e8c58d80ed01d50016017884500fe16e423a82f301b203ac3cf8025151a1b9c36e872b01061ca44a08505095e064c0c8840d039e10240ef8439087603145c3857501021484002800f08e20184116823d04b1009623a80eb0f3e00a4012862900f316e42078c4f164e1414143801305f100a62dc84ad096a22e4283840d0221009623a80eb0f4607043cf85b90d4e00a4282850709c213942ba840d03b6063401282fd00f20214051809f02da0d5c0858433113d00960ed818d03820a5c0128b87094900a623a80eb0f4616e4257846b0326064400281cf005205b2075c5b9014e1d341ae8b5681b300bc2dc81190f3e029c3a68b570e4e1ca406c80130d2a2bb206cc0d901d60bc466341198df200de01b8a30817b00344b9402f805e080a04ec201134900be2dc811300fe00bc0968a7e805f03b41ee87f502b616e423a86e30dd21bbc66082e105ca2a3445c8a21091e2f94138802f0aea064c0c8809d03420ee4290816d08e2130c0e0407f80fe02f455981178b6e2692089c0ed0a0a224c272842514fd02f62dc84750dd21b9c04181fb127a03b44a080cd015e064c2f7874c80ff16e40b787a503c601fc05e86e70e4e1ca4089801300220dd4004855d10e6123c07686f91a05044e2dc874d108622e425a807501b20ee40c7411189c215d2085c73305da09d204bc0970e8d03de3d2836c81e31184077850281cb06b42ee40e38932025a070c4e10a921402069c55b0661034637a89c2819b1b9c2c0808312b503160d6834881771e0c63940b181da056c1b08841060a126a01ec03d0fa6)))) (q (q (ReplayFast.packedGroup 6 0xd8a002c1170e4a16dc09a8457037216b404c855f01ba01d434a81a503da05ec002864d002504d608b865b0232168c099c5b102631bdc4dd41198e4a16dc32d8c8901eb1c0458040e58b4616c44cd40d9822e1c942db80d901ea039208bc7250b6e196c34280990e8e115c594874f022e1c143dd81191da1045e39286850132045a097c341024d04b60a4813f0a2a3422094c7890029049e37a896c8247007c4d340ed81da031a090c1dd018d042e00f826e8213197400a41078b5e031a065c0cb0079022612d808881f71e94243408186d615240408470818f048c1888914813331a4243403981ce036c0778039100d00f602381110e8e1c9c394880b0dd2031c04c80b5005600f204cc361013101f627f8df908d61244268807d19ba17ca051c74f1a9e028c00940dd8e4a011c24340138026037207ac69b0b622ca2072c5a31335010608480410c61027604e89fc81c3196c00a409f9126141401dc09f00760c3206ec0110012034e01c8878807700ec1e4409d813a268a029c27f0381001613f8004807b014c01e40d19a7200f2067c2290079032e267803c81930a6c01e407180e200f2061c455007902ce13f817c816309fc16240ad84fe097a055c27f0311027e189803c8137083401e4099965600f2049c9c90079022e13f8bbc81072bcc01e407b84d200f203bc27f00f501ce345803c80d309fc355406384fe1a9a02ec2cd0079015e13f827680a329e401e404f8d3e00f2026c2930079011e34b803c80831a7401e403f877600f201dc225007900ae168803c8053086401e401d877e00f200ac041146200543238278802b0074478802900d228cc0288953076e005200ec04114620324014804114621cac01f8a35003a1be400c895314020edc023802b0ebe00ec48f804f0c3e02b427184f5010500ee014804114621be44a982e1007500ae01f8029003a0064500804114621be44a983b705c200ac05481610216247c01dc30d044209e2015c041146200fc014801d146a1be44a983b700ba15143c1803b069e25c41708019140200ac48981bb066e309c02686e10e1e2834080806300ae116c5c2406380760104518803f0052007437c8953069e25c451a870f141a04041db805d0a8a1e0c170802b122606ec19b822104260c3202bc6a7170a030445c404d8e560e0412e80e511ca13844e382af1535007651a80290e5600ac4d28c5d003a041c03b403f8e9e00a4395802b12260104518803f083a1be400c895314020edc02385f9017201341d080d0809b00a43958041146200fc37c8953076e1d3c00c8a01083a00ec19b802b122606ec3bc834f12e20f8402385f9017216b4092842704f220a44e3809901a602ac50640478052010451886f912a60edc39582dd0e8e05843448278807f00ec0208a3100ae269201dc041146200ec58e401d934a0ec400e859680770104518803b134a04b45a8403b8052010451886f90032254c50083b7008d00a60268029008228c4028895306c204b40644029808228c413c804d008228c44d280290f06262c0158913007600fc4b8834118e620b443f86571702275a01fc04114621be44a9871100c61c94064403b808228c44d286f912a60884014898b0056244c51a803b12e20d3c1d2891f01ce08e430a883d11e21c5c1a587ef141900ee1ef804114621e0c37c89530056244c1c88341007e31cc5068829105a29a440f8aa110fe0c541bc875501f2052c2e083f50e3a148c2a28bf5072a23c2014c0411462269437c89530056244c4c58391007601cc51a877907be00544788019069606ec5d68a011052011c1a7897106a21bd45068a230cae00a2039c04114620174064404787562a1448f804680bb010451886f912a61c9463481b914020064478801586ce376c00a403b808228c44d286f912a600ac489898b072200ec1b3834f11e225c400c81bb1402019c2d6805c80cf01042a1403b807601360268a008077010451886f912a6019c478803b07960322033c04114621be44a9855f01ce125428085ad019100ee4d2802b122606ec4c58391008228c41ea85ad007625c402ec05d146a31ac033804f809e288a033c5ad1652262c4b883db069604944e385d101a6193427189d7152a151c0338a0d06a202c419e81ab0685019e2a48afa80bb0f6c0208a310056244c0dd834b07221bd43bc8a23175a0d444148a0d100600a201dc02b07aa04940208a310df2254c01d82df0b5a28d463587250e222ca402e86f10cda018c35388b9095a247c0368b5880c70174141808b123d00ee4d2802b12260104518834b13161de41ef8bad105a21fc13c86571c6900ae0158a0100760562026c041075100ee03388f10056280400c803b134900ae0208a3109da1be44a98069097200aa01dc3c1009a0c141d5803b01262f32015c04d00562802026c0411462013402bc36116a1013619b804114621be44a9834f12e203244d2809f00ce23c400c8a01008228c437c895301da16e4026872b12be00ec06583b4809b019c47889a5003228042dc8057008228c404f86f912a6018c026827880c7010451889a50df2254c03388f1003228040768219192201cc39a8063034207d202bc04114621be44a9806711e20064500809f02b603b42d780e1141a01a4519809b00ae275c059898b02a629a443e8b7a8167056c07682e11a72) (q (ReplayFast.packedGroup 6 0x31c0d081f5010e012c45c804708d604e4049404b8e961c9c0284049805e04240b98049011a0264025815b105a21fc41481fd003e107407b852300c21504296811312fa274476684e1066a2582025c01f03fa026408880150022011c37a89890052005c1a7802b18ea0e444b6804d011220a2024c01502e61cac1db81fd021200bc024804701521694038803901a101260fe801f0132056c416887f0092039c02580610e39056e749808c8093007c0fe83b705c20c342118523009100be1f08173003e049c1ef83d9003e00bc37a8988820f007c04c8e36802f0eac54280391b3e005a044c81f0111029e257807e81170ccc51b40698376041a01bc08b01e600da013c0110cb628dc053865b00d20314013406989320044258806880ef196c03b84570b42056c0ae80a7814e180a0aec01102bd056e008807708ae168432d8a3700fa0cca03bc65300ed047e7308130823b196c19c8019134d023e08f811d011d056632d8976804f009c512415791de0d2c4d140698ca601a2009c013133505563798a2682a71e8c3dd83c3016905463dd83c30331053e2e08132829b045c36d414b82de07ba0a4c16f0b79051e0b785be828b05bc0b5414382de059a063c191018d03a607480c6828316e4063413b879a031a06bc0d7018d037e06f80c682731d3c2fc41378e9e106a09ac77103b104ce3b381d882631dac0ec41298ed20762091c76d03b1047e20081d8823b0ffc0ec411b8bb2076208cc3f703b1045e35c81d881ff101c0ec40fd8f2e076207dc78903b103d63c381d881e71c3c0ec40ef8e220762022c045002102ce1d880b281cb0cfc1a840bb868202ea06ec01f01f9036632d8c50810300a4040407185da01c2064c289019102d632d819480fb187c03e40a78cb639aa051c0ef030d01862a38060801f196c00740998ef2007a039c48b117100061a286f90001013e00c8457024a013c0674005883a1dfc3c18a27000a288a027c04f00e6004a000c01f0002076204ac12903b102360088014811717340ec408381c21bcc5124081803a017408f403b8dde00ea03fc193018d01f6411851f146501d62d480c680df169c0634065810601745c4811e80c329542a2801113ad016e0138a30807b196c2e181231b85009e32d88530023001400887290b6e168c583865b07ca2d142db80110b460f943948005160e2c22002c5b70cb600442d183e5000a07640918b09000a00442db85a307ca076401e80270e02115a01ec03d0b6e00442d187290e9211ec06382dd000a0f941c581d90cb6048c02d89a313121de41a583df189a20a440f8aa106f2055c62a403d8b6e00442d183e5000a066c01e84e30abe047408d807c807b00442db85a3000a07641f28065004d004626186530cba00140ec865b0022048c5848011000a076403080b50d2a16dc03a8457090e1cac37386e509a20d4c01e874d01960f3403f86db09a6021c046808101fe15240374081802200142db807d0abe07b4105407f84ae0944125808b061608242454075802200140ec865b0dee048a037c4d10d2a00140ec83530b6e06742fa81a7070a02540f64061800a076432d81230b6e124c34280610dea009a032c00500b7076432d86f50245009e0fe89a2802316dc32d80110d0a1c9c07d8a571d8d009635d831c8023196c0088d3b1376196c2db85b107ca28940bf83c300471c0c3dd4011804616dc01283c30e8e1d340bf86e90b6616b4004801105b20d84013830903d203ca012c5b7004a16c4053403d8dd21d12012c6f9128d008e37a89e6800b16dc32d8725000a008c3478025160e00f42e88b091a7500f601280050b6e01bc032805a804b008c08b865b0b4634ec2d686f708d1008e08b87250cb6026403f8005007a07a408b85b7004600942d88b21128e196c0d840258b6e0014012803d00de174c0bb808f0db61d944da403d800a1c9404c85b7010200940eb80750cba00f203ac0810b6e001401281d700461c9404c81170cb616c403a40818e4a026408b865b00ff134422f85a300eb04c4234403d8cb601bc2f985cd0ae500961658c18800b001401285b108bd009608b80250cb6194c03a4025800a168c22f4005804a001439285b70cb634ec2e885a30c0e046450140258dea1a543478005022e1c942db8e570ba2168c303811913f9001608b87250b6e196c00285d10b8a3224012869500e9009600285c508bd001639285b7000a136c2f4803d004a157c08c845680ef196c07a407593761bd472b405b8eda1b2c594403d8e2201fa012c5b70e4a00142f48c890cb60e3439285b705ea001426a84710bd2134408b8013094600142db87250bd2179c32d82610daa0262002c1170e4a16dc002876b0eda1b8435f805b004a023c01e85f1079e06845f4858d002500f62db865b022e01d401185b10b5a26ec37b888e804b00142db876d00b6045c042802500ea008c2d985b10b5a0024008888f00262a5c38282db0ede251c03b8d670079009600285b70eda17c4012405b8b6e045c07280258d922ca2002c0050cb6269c06c837a800b00142db81170cb6009400c819b03ce01d40118132804b001408b85b7004a157c0f3846900e9009608b85b7004a028c22b4025800a021c39285b705ea045c34a80470026008c012805b08ae06e41be864c80b71c9443d8457037202042ad84e300b6) (ReplayFast.packedGroup 6 0x2bd4183802701b6250a004c083144e00044d187a30786038451286e90e8e2c1c41185a5128500160298148800300d438d8eb1004a282c004802111de06ec00b8019000a004c1d08a23000225b40728989066603ec16e40019446009401088ef0002005c00c806b01de335c3798a2713ee00bc26186f109321362012c0170032009408d86f3144e00be4fb8a23104603ec3a24025802e03cc0178009004223bc0dd8025000a004c1d086f3144e27dc38e8887144620cc07d811e805f008447780170032018429a8545141600dc240806c804300640738025002e00140048367092a141428085230ac6157c010896d0de6289c76f89891c6e02ea010c36701ce0b7c05180ef00423742012c0170032002420e83370682055c4b680e705be028c035805501de3744282802188d6009c248810f01aa00bc012832e803300642d68332803300140098009074210740e1801911de055c00086f30a8a289c00b89f70b4a16d472b803912da008451180fb1b31008600486f3002e289c4fb85450386163c002801307421d0c1db8989009a03941ed8a0b004203cc0a7403993ee163c03580ef0de2186c339803907ba1d0c02440198de60062017c0ef01fe0cba00cc0e706ce12540048a27002e3b7c4c4802f12da0d041ed80bb003220a4291854114d222cc4ea831501f22b5a017c5a50b6a395c1b380e71dbe27dc24a82df074a0f7407786f1004e1d0c339810f12f604a4012c1ab0289006651385a50b6a395c00b80090386001451189f701f61a1408b8747008a1c72004c41d00320024012830b061a0da409d815514490096129841d003200240418024804f087c107883a804b289c09d8308803300d420e8009000223bc1b382e305ca20ec10f830f02760552009c0e1144a1bcc51380170006288a004c0df01da0272001c0fb0195000601280410666010401e8013005e1bbc00c84570002049417182e501a60094013858f05be106417086e90dc61bb42d685b50b4a0504001878300120e84025804d0cfa015c15681350b82154c2f5404d822e0052025c58f0dd21b8c39f866b009304a421081328083004c092800105c60b94069801908ae1bb4233822b0c6201042d289c68083000409282e305ca034c11586ed0032115c2338631007a004c012871b0082168403b845300f9010617182e501a608ac37684670c620124037840b002900f6377801908ae000409282e305ca034c012802700260b7c20c82e10dda00f423380cf009e0104062806f0b4239dc379871d131e25d44438833017500f6092800105c60b9406980130032115c374803d0b6a169408880030012038c04a8746807b0ccc012402f8032115c0e38068804f148c0788060804b004c2c7800105be106409282e305ca034c17086ed198a00bc01280e112e628dc1ed83930096009c01e8a308097006422b8781012220ac44687390cfe1bec0678a24804f0004170802501c20b7c00f8013024a0b8c17280d3083a006422b86e90dc61bb42d085ab001228c401381170cfa04a4099807b1cc5009600082e105c6004c00f804b0032115c2d5812505ca034c2d08009002a1ba437186ed004e00f408b81290cfa009402b404b805e260c01780010026049417182e501a6006422b86ed08ce08ac024863100de102c05b404985c61bbc3768467045618c403981470932194c058402f805e000400c8457003e1ba40708111012a026a017c0010032115c00985b5024a0b8c17280d30b4a002400f802f0092038451840498dd21b8c3768525016a045c09480ad0cf900be00f80428027000409282e305ca034c00c8457007236dc009802f003e260c021c0f501f628c201dc0e110a500d60708a24805f000400c8457024a0b8c17280d3007236dc19980130032115c092800105c60b9406980391b6e000c04a40118cb628dc2ba80108027004c000812505c60b94069801908ae00e46db802f0cb6022c3798602805f019c009c12500020b8c17280d3083a006422b80391126119423086ef1bf236dc16f82e10dd21b8c3a287490006044409d82f7005e004c031866b026606cc20882a9056200c2009c6ef0dd2196c00886850aea004c08d8c3902861932017c6e90dc604c4094866b00c6004c32d8011023615d2000c00100bd005e00f8b09000707f400f841d02e600bc1a0834b0226000c02a8126800707f400f841d0696044c1a080031d9a049a001c1fd066e007c00b813b076e00ec2d681c30b1e10741a581130132148c01a80030b8e17ac4318aa10dea3a8a01dc337003e07f420e834b0226039c24a85050a02157c01a80a3074a000c235820f0b8e0bc4087837100861bd42ca8ea2806b04bc00f402f82e607f400f841d021200bc0248141027603b401d852300c2250428381130e9612bc01a812100fd00ee0fe80ed0276050401d82e1015201c4057403b83fa00ec076813b0282013402881b900961bbc038c4e50745012e2828501095e012a028c6e90dce02ba026c14101721d344a080cd009717bc03f403b83fa03b409d8141083a32f4083803b022600d43a586e90dce25041848505027a029a01ac13b03fa050400f871b083a00d437384e30e9203ac09c403581da141428088b9095e11ac03f8035027a0c3a01dc1c7024a07f4076813b0282007c38d8099083a277c215838f0572027c01d84af00fe))) (q (q (ReplayFast.packedGroup 4 0x10c19c811d017a003422b833f016a03741db85090a5e04046628bc107b60ae4530881b0fd204ac6c4801b018205d401684750022004c0828524800f00ac1b3801501c2010c084802508ae039c24a800705920e14018803700b20aaa01bc7f1001a0d9c4fb800f006e045418586e302620594096403786ce3a1417d80ab021a068405f4031802a0e141b381af006209241278036806306bc0d2813e800f039c01389f7002a010c070800d0fe20edc261836700261a542928b2708d6001c3d380310dc61b2412082b10251004e4fb8745002600f4653808510f6045c01c403d93ee1d142da8ca7097e053201bc04301c200541b389f706161b8c1f48059027e096414486d1025100ae010802a802f008401b80170057008c000400f804e000401b86f5002a011c07d802b00061cdc00789f7001a1eec01e803f0e0a115c3a285b5194e045c36d865d097e021443d8129024603cc20f403d802a02d408140398252048c07985dc806f00844c140059b8a1d1c0028748802f04ec4fb8043002e1d1c03a8525002900d600e8032805f1bec00040278042038402d8000804b1c0400040218dea000200cc0010dea09ba00bc13b0e910006000894f0df200d2009c7291a35002639582dd016608d2000ca230012020c513800113460f0c0708a2506c2) (ReplayFast.packedGroup 3 0x3992002c0151306196c0928003003e09bc01582f302a1000e01780050022000c003800b005201741b0801d0186111408c808f0192028405280810ce20192001c00500060052008c0131676004475e401396760e5c008c005000e2edc4fb807919ce025a005c0fd14650016010801502b2000437a89f7000e00ac1e18bb71b8a2c1c52b802706c20a3c0058011000a018c0198a851b0e1c8c17e84f91b410046003802b05e6196c0a98eb080170f0c6e28a57001e018c1e18361051e004457a8da10015004606b80e905f9003e3a380d900ea1492003c0190042000401d802b002e003c01380070e6e0e840e1801501c2)) (q (ReplayFast.packedGroup 2 0xc00080050dea042a002c0010dea000400280070046038401a400780021bec0708a37002a001400181fd04de1e8c0658b3e800b000437d8021000a02341cb40058042005400086fb000a000c0158397003e09bc1e187a3000e196c006836105b2112421f8009034a04dc043814a800f036432d800f0e4e) (ReplayFast.packedGroup 0 0x150ca6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h84 h116
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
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
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3465,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z847 65),(R Z4136 u56 56),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1589,Z2474⟩,⟨⟨(R u7 Z316 7),Z3861,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1077,(R u116 Z1847 116),Z2771⟩,⟨⟨Z503,Z3966,Z503,Z503⟩,Z1326,(R Z2166 u122 122),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z694,Z4055,Z694,Z694⟩,Z1495,(R u101 Z2307 101),Z3280⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z4153,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1613,(R u116 Z2568 116)⟩,⟨⟨(R u71 Z362 71),Z3897,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R u37 Z1907 37),Z2799⟩,⟨⟨Z541,Z4002,Z541,Z541⟩,Z1381,Z2222,(R u116 Z3095 116)⟩,⟨⟨(R u71 Z733 71),Z4072,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1514,Z2356,Z3304⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,Z1655,(R u116 Z2630 116)⟩,⟨⟨Z440,Z3921,Z440,Z440⟩,(R u84 Z1209 84),(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z594,Z4021,Z594,Z594⟩,Z1401,Z2240,Z3199⟩,⟨⟨Z773,(R Z4095 u56 56),Z773,Z773⟩,Z1538,Z2382,Z3338⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,Z1032,Z1753,(R u116 Z2694 116)⟩,⟨⟨Z479,Z3945,Z479,Z479⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨Z637,Z4038,Z637,Z637⟩,(R u84 Z1431 84),Z2263,Z3247⟩,⟨⟨Z799,Z4116,Z799,Z799⟩,Z1560,Z2433,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z4140,Z859,Z859⟩,Z1594,Z2482⟩,⟨⟨(R u71 Z327 71),Z3866,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1106,(R u37 Z1879 37),Z2784⟩,⟨⟨Z515,Z3970,Z515,Z515⟩,(R Z1337 u122 122),Z2170,(R u121 Z3028 121)⟩,⟨⟨Z699,Z4059,Z699,Z699⟩,Z1499,(R u101 Z2317 101),Z3292⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z4157,Z909,Z909⟩,Z1630,(R u116 Z2579 116)⟩,⟨⟨(R u71 Z368 71),Z3903,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u101 Z1934 101),Z2803⟩,⟨⟨Z569,Z4008,Z569,Z569⟩,Z1387,Z2227,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z742 71),Z4077,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1519,Z2365,Z3308⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,(R u84 Z1002 84),(R u101 (R u65 Z1692 65) 101),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨Z452,Z3925,Z452,Z452⟩,(R u84 Z1215 84),Z2022,(R u116 Z2886 116)⟩,⟨⟨Z598,Z4025,Z598,Z598⟩,Z1410,Z2250,(R Z3207 u122 122)⟩,⟨⟨Z778,Z4100,Z778,Z778⟩,Z1543,Z2389,Z3359⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3762,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1053,Z1760,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z483,Z3951,Z483,Z483⟩,(R u121 Z1276 121),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R Z647 u69 69),Z4042,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u84 Z1435 84),Z2267,Z3259⟩,⟨⟨Z803,(R Z4124 u56 56),Z803,Z803⟩,Z1565,Z2457,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z4145,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1600,Z2487⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,Z1123,(R u101 Z1891 101),Z2791⟩,⟨⟨Z523,Z3974,Z523,Z523⟩,Z1341,(R Z2195 u59 59),(R u121 Z3038 121)⟩,⟨⟨Z703,Z4064,Z703,Z703⟩,Z1503,Z2330,Z3296⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R Z4162 u56 56),Z932,Z932⟩,Z1636,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3908,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),(R u101 Z1939 101),Z2817⟩,⟨⟨Z574,(R Z4013 u56 56),Z574,Z574⟩,Z1391,Z2231,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z749 71),Z4083,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1530,Z2369,Z3314⟩⟩,⟨⟨⟨Z159,Z3718,Z159,Z159⟩,(R u116 (R u84 Z1009 84) 116),Z1712,(R u116 Z2685 116)⟩,⟨⟨Z467,(R Z3931 u56 56),Z467,Z467⟩,(R u84 Z1221 84),Z2051,(R u116 Z2892 116)⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,Z1423,Z2254,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z788,Z4106,Z788,Z788⟩,Z1547,Z2411,Z3385⟩⟩,⟨⟨⟨Z287,Z3791,Z287,Z287⟩,Z1060,Z1814,(R u101 Z2736 101)⟩,⟨⟨Z487,(R Z3956 u56 56),Z487,Z487⟩,Z1282,(R Z2139 u41 41),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z653,(R Z4046 u56 56),Z653,Z653⟩,(R u84 Z1440 84),Z2271,Z3263⟩,⟨⟨Z807,Z4128,Z807,Z807⟩,Z1580,Z2461,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3577,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R Z4149 u56 56),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1604,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1127,(R u101 Z1901 101),Z2795⟩,⟨⟨Z531,Z3979,Z531,Z531⟩,(R Z1366 u59 59),Z2218,Z3050⟩,⟨⟨(R u7 Z714 7),Z4068,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1508,Z2342,Z3300⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨(R u84 Z945 84),Z4166,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1651,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z422 65),Z3914,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨Z581,Z4017,Z581,Z581⟩,Z1395,Z2235,(R Z3182 u61 61)⟩,⟨⟨Z762,Z4089,Z762,Z762⟩,Z1534,Z2374,Z3321⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3724,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1017 84),Z1728,(R u116 Z2690 116)⟩,⟨⟨Z473,Z3936,Z473,Z473⟩,(R u84 Z1226 84),Z2056,(R u116 Z2902 116)⟩,⟨⟨Z628,Z4033,Z628,Z628⟩,Z1427,Z2259,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z795,Z4111,Z795,Z795⟩,Z1553,Z2420,Z3395⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1072 u69 69),(R Z1839 u52 52),(R u101 Z2745 101)⟩,⟨⟨Z493,Z3962,Z493,Z493⟩,Z1317,Z2156,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z678,Z4050,Z678,Z678⟩,(R (R Z1470 u25 25) u61 61),Z2276,Z3271⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,Z1584,Z2466,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4137,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1590,Z2477⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3862,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1079,(R u116 Z1852 116),Z2780⟩,⟨⟨Z509,Z3967,Z509,Z509⟩,Z1331,(R Z2167 u122 122),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z695,Z4056,Z695,Z695⟩,Z1496,(R u101 Z2310 101),Z3283⟩⟩,⟨⟨⟨Z61,Z3593,Z61,Z61⟩,⟨(R u84 Z906 84),(R Z4154 u56 56),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1627,(R u116 Z2570 116)⟩,⟨⟨(R u71 Z363 71),Z3898,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1141 7),(R u37 Z1912 37),Z2800⟩,⟨⟨Z545,Z4004,Z545,Z545⟩,Z1384,Z2223,(R Z3101 u122 122)⟩,⟨⟨(R u71 Z736 71),Z4073,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1515,Z2358,Z3305⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z997 84),Z1657,Z2646⟩,⟨⟨Z441,Z3922,Z441,Z441⟩,Z1210,(R u101 (R u71 Z1999 71) 101),Z2855⟩,⟨⟨Z595,Z4022,Z595,Z595⟩,Z1404,Z2241,Z3200⟩,⟨⟨Z774,(R Z4096 u56 56),Z774,Z774⟩,Z1539,Z2383,Z3339⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,(R Z1046 u5 5),Z1755,Z2700⟩,⟨⟨Z480,Z3947,Z480,Z480⟩,(R u121 Z1270 121),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨Z638,Z4039,Z638,Z638⟩,Z1432,Z2264,Z3252⟩,⟨⟨Z800,Z4118,Z800,Z800⟩,Z1562,Z2434,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4141,Z864,Z864⟩,Z1595,Z2484⟩,⟨⟨(R u71 Z328 71),Z3868,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R u37 Z1880 37),Z2786⟩,⟨⟨Z519,Z3971,Z519,Z519⟩,(R Z1338 u122 122),(R (R Z2191 u41 41) u59 59),(R u121 Z3029 121)⟩,⟨⟨Z700,(R Z4061 u56 56),Z700,Z700⟩,Z1500,(R u101 Z2322 101),Z3293⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R Z4158 u56 56),Z910,Z910⟩,Z1631,(R u116 Z2580 116)⟩,⟨⟨(R u71 Z369 71),Z3904,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),(R u101 Z1936 101),Z2804⟩,⟨⟨Z571,Z4009,Z571,Z571⟩,Z1388,Z2228,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z745 71),Z4078,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1520,Z2366,Z3309⟩⟩,⟨⟨⟨Z152,Z3708,Z152,Z152⟩,(R u116 (R u84 Z1003 84) 116),(R u101 (R u65 Z1698 65) 101),(R u116 (R u84 Z2682 84) 116)⟩,⟨⟨Z453,Z3926,Z453,Z453⟩,Z1217,Z2026,Z2888⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1413,Z2251,(R Z3209 u122 122)⟩,⟨⟨Z780,Z4102,Z780,Z780⟩,Z1544,Z2392,Z3373⟩⟩,⟨⟨⟨Z284,Z3763,Z284,Z284⟩,Z1054,Z1761,(R u101 Z2729 101)⟩,⟨⟨Z484,Z3952,Z484,Z484⟩,(R u121 Z1277 121),Z2112,(R u121 Z2942 121)⟩,⟨⟨(R Z649 u69 69),Z4043,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1436,Z2268,Z3260⟩,⟨⟨Z804,(R Z4125 u56 56),Z804,Z804⟩,Z1566,Z2458,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z4146,Z895,Z895⟩,Z1601,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1124,(R u101 Z1892 101),Z2792⟩,⟨⟨Z525,(R Z3976 u56 56),Z525,Z525⟩,(R (R Z1363 u25 25) u59 59),Z2197,(R u121 Z3039 121)⟩,⟨⟨Z704,Z4065,Z704,Z704⟩,Z1504,Z2333,Z3297⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R Z4163 u56 56),Z935,Z935⟩,Z1639,Z2594⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3909,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u71 Z1174 71),(R u101 Z1940 101),Z2821⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,Z1392,Z2232,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z751 71),Z4085,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1531,Z2371,Z3315⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3719,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u116 (R u84 Z1011 84) 116),Z1724,(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z469,(R Z3932 u56 56),Z469,Z469⟩,Z1222,Z2053,(R u116 Z2896 116)⟩,⟨⟨(R Z621 u5 5),(R Z4030 u56 56),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1424,Z2255,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z790,Z4107,Z790,Z790⟩,Z1549,Z2414,Z3386⟩⟩,⟨⟨⟨Z290,Z3808,Z290,Z290⟩,Z1062,Z1817,(R u101 Z2738 101)⟩,⟨⟨Z488,Z3957,Z488,Z488⟩,Z1288,Z2148,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z656,Z4047,Z656,Z656⟩,Z1447,Z2273,Z3264⟩,⟨⟨Z808,Z4129,Z808,Z808⟩,Z1581,Z2462,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z4150,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1605,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z344 7),Z3886,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1128,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z535,Z3999,Z535,Z535⟩,(R (R Z1367 u25 25) u59 59),Z2219,Z3052⟩,⟨⟨(R u7 Z716 7),Z4069,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1511,Z2344,Z3301⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z4167,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1652,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z424 65),Z3916,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,(R u37 (R u7 Z1973 7) 37),Z2836⟩,⟨⟨Z583,Z4018,Z583,Z583⟩,Z1397,Z2236,Z3192⟩,⟨⟨Z770,Z4090,Z770,Z770⟩,Z1535,Z2375,Z3322⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3733,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,Z1730,(R u116 (R u84 Z2691 84) 116)⟩,⟨⟨Z476,Z3938,Z476,Z476⟩,(R u84 Z1227 84),Z2057,Z2909⟩,⟨⟨Z631,Z4034,Z631,Z631⟩,(R u84 Z1428 84),Z2260,Z3240⟩,⟨⟨Z796,Z4112,Z796,Z796⟩,Z1554,Z2427,Z3410⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1073 u69 69),(R Z1842 u52 52),(R u101 Z2746 101)⟩,⟨⟨Z496,Z3963,Z496,Z496⟩,Z1319,Z2158,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z681,Z4052,Z681,Z681⟩,Z1475,(R u37 Z2291 37),Z3274⟩,⟨⟨(R u1 Z823 1),Z4133,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1585,Z2468,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4138,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1591,Z2479⟩,⟨⟨(R u71 Z320 71),Z3863,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1092,(R u116 Z1858 116),Z2781⟩,⟨⟨Z512,Z3968,Z512,Z512⟩,Z1335,(R Z2168 u122 122),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z697,Z4057,Z697,Z697⟩,Z1497,(R u101 Z2311 101),(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z4155,Z907,Z907⟩,Z1628,Z2573⟩,⟨⟨(R u71 Z365 71),Z3901,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),(R u101 Z1932 101),Z2801⟩,⟨⟨Z546,Z4005,Z546,Z546⟩,Z1385,Z2224,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z739 71),(R Z4075 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1516,Z2361,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z999 84),Z1658,(R u116 Z2674 116)⟩,⟨⟨Z444,Z3923,Z444,Z444⟩,Z1212,(R u101 (R u71 Z2000 71) 101),Z2856⟩,⟨⟨Z596,Z4023,Z596,Z596⟩,Z1406,Z2242,(R Z3205 u122 122)⟩,⟨⟨Z776,Z4097,Z776,Z776⟩,Z1541,Z2385,Z3341⟩⟩,⟨⟨⟨Z264,Z3759,Z264,Z264⟩,Z1050,Z1756,(R u37 Z2710 37)⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨Z644,Z4040,Z644,Z644⟩,Z1433,Z2265,Z3257⟩,⟨⟨Z801,Z4120,Z801,Z801⟩,Z1563,Z2435,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z4143 u56 56),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1597,Z2485⟩,⟨⟨(R u71 Z330 71),Z3874,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1119,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨Z520,Z3972,Z520,Z520⟩,(R Z1339 u122 122),(R (R Z2193 u41 41) u59 59),(R u121 Z3036 121)⟩,⟨⟨Z701,Z4062,Z701,Z701⟩,Z1501,Z2325,Z3294⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z4159,Z915,Z915⟩,Z1632,(R u116 Z2583 116)⟩,⟨⟨Z386,Z3905,Z386,Z386⟩,(R u71 Z1169 71),(R u101 Z1937 101),Z2805⟩,⟨⟨Z572,Z4010,Z572,Z572⟩,Z1389,Z2229,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z746 71),Z4079,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1527,Z2367,Z3310⟩⟩,⟨⟨⟨Z154,Z3710,Z154,Z154⟩,(R u116 (R u84 Z1006 84) 116),(R u101 (R u65 Z1703 65) 101),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨Z455,Z3927,Z455,Z455⟩,(R u84 Z1219 84),Z2029,(R u116 Z2890 116)⟩,⟨⟨Z602,Z4027,Z602,Z602⟩,Z1421,Z2252,(R Z3210 u122 122)⟩,⟨⟨Z785,Z4103,Z785,Z785⟩,Z1545,Z2408,Z3382⟩⟩,⟨⟨⟨Z285,Z3784,Z285,Z285⟩,Z1056,Z1773,(R u101 Z2732 101)⟩,⟨⟨Z485,Z3953,Z485,Z485⟩,(R u121 Z1279 121),Z2117,(R u121 Z2943 121)⟩,⟨⟨(R Z651 u69 69),Z4044,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u84 Z1437 84),Z2269,Z3261⟩,⟨⟨Z805,Z4126,Z805,Z805⟩,Z1568,Z2459,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z4147,Z897,Z897⟩,Z1602,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1125,(R u101 Z1898 101),Z2793⟩,⟨⟨Z526,Z3977,Z526,Z526⟩,(R (R Z1364 u25 25) u59 59),Z2203,(R u121 Z3040 121)⟩,⟨⟨Z705,Z4066,Z705,Z705⟩,Z1506,Z2340,Z3298⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z4164 u56 56),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1641,Z2613⟩,⟨⟨(R u65 Z415 65),Z3910,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),(R u101 Z1941 101),Z2824⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,Z1393,Z2233,(R u121 Z3150 121)⟩,⟨⟨Z758,Z4086,Z758,Z758⟩,Z1532,Z2372,Z3316⟩⟩,⟨⟨⟨Z178,Z3721,Z178,Z178⟩,(R u116 (R u84 Z1012 84) 116),Z1725,(R u116 (R u84 Z2688 84) 116)⟩,⟨⟨Z470,Z3933,Z470,Z470⟩,Z1224,Z2054,(R u116 Z2897 116)⟩,⟨⟨(R Z625 u5 5),Z4031,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u84 Z1425 84),Z2256,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z791,Z4108,Z791,Z791⟩,Z1550,Z2415,Z3388⟩⟩,⟨⟨⟨Z293,Z3823,Z293,Z293⟩,Z1067,Z1818,(R u101 Z2740 101)⟩,⟨⟨Z490,Z3958,Z490,Z490⟩,(R Z1309 u25 25),Z2150,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z673,Z4048,Z673,Z673⟩,(R Z1468 u25 25),Z2274,Z3267⟩,⟨⟨Z809,Z4130,Z809,Z809⟩,Z1582,Z2463,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z4151,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1606,Z2537⟩,⟨⟨Z360,Z3889,Z360,Z360⟩,(R u7 Z1135 7),Z1905,Z2797⟩,⟨⟨Z538,Z4000,Z538,Z538⟩,Z1373,Z2220,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨(R u7 Z725 7),Z4070,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1512,Z2345,Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z950 84),Z1653,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1196,(R u37 (R u7 Z1974 7) 37),Z2837⟩,⟨⟨Z591,Z4019,Z591,Z591⟩,Z1398,Z2237,Z3193⟩,⟨⟨Z771,Z4091,Z771,Z771⟩,Z1536,Z2377,Z3325⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3735,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1025,Z1749,(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨Z477,Z3939,Z477,Z477⟩,Z1228,Z2058,(R u121 Z2935 121)⟩,⟨⟨Z632,Z4035,Z632,Z632⟩,(R u84 Z1429 84),Z2261,Z3241⟩,⟨⟨Z797,Z4114,Z797,Z797⟩,Z1556,Z2430,Z3424⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3858,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1075 u69 69),(R Z1843 u52 52),Z2748⟩,⟨⟨Z499,Z3964,Z499,Z499⟩,Z1320,Z2161,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z685,Z4053,Z685,Z685⟩,Z1476,(R (R Z2299 u41 41) u61 61),Z3276⟩,⟨⟨(R u65 Z840 65),Z4134,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1586,Z2472,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4139,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1592,Z2480⟩,⟨⟨(R u71 Z321 71),Z3864,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1102,(R u37 Z1873 37),Z2783⟩,⟨⟨Z514,Z3969,Z514,Z514⟩,(R Z1336 u122 122),(R Z2169 u122 122),(R u121 Z3026 121)⟩,⟨⟨Z698,Z4058,Z698,Z698⟩,Z1498,(R u101 Z2316 101),Z3291⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z4156,Z908,Z908⟩,Z1629,Z2577⟩,⟨⟨(R u71 Z367 71),Z3902,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1158 71),(R u101 Z1933 101),Z2802⟩,⟨⟨Z567,Z4007,Z567,Z567⟩,Z1386,Z2226,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z740 71),Z4076,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1518,Z2362,Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u116 (R u84 Z1000 84) 116),(R u37 (R u1 Z1666 1) 37),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨Z451,Z3924,Z451,Z451⟩,(R u84 Z1213 84),Z2011,Z2858⟩,⟨⟨Z597,Z4024,Z597,Z597⟩,Z1407,Z2243,(R Z3206 u122 122)⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1542,Z2388,Z3351⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,Z1051,Z1758,(R u37 Z2716 37)⟩,⟨⟨Z482,Z3949,Z482,Z482⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R Z646 u69 69),Z4041,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u84 Z1434 84),Z2266,Z3258⟩,⟨⟨Z802,Z4121,Z802,Z802⟩,Z1564,Z2456,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z4144,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1598,Z2486⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3875,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,(R u101 Z1890 101),Z2790⟩,⟨⟨Z522,Z3973,Z522,Z522⟩,(R Z1340 u122 122),(R (R Z2194 u41 41) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z702,Z4063,Z702,Z702⟩,Z1502,Z2329,Z3295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z4160,Z917,Z917⟩,Z1634,Z2586⟩,⟨⟨(R u1 Z392 1),Z3906,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R u101 Z1938 101),Z2806⟩,⟨⟨Z573,Z4011,Z573,Z573⟩,Z1390,Z2230,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z748 71),Z4080,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1529,Z2368,Z3311⟩⟩,⟨⟨⟨Z156,Z3716,Z156,Z156⟩,(R u84 Z1008 84),(R u101 (R u65 Z1704 65) 101),(R u116 Z2684 116)⟩,⟨⟨Z458,Z3928,Z458,Z458⟩,(R u84 Z1220 84),(R Z2034 u56 56),(R u116 Z2891 116)⟩,⟨⟨Z605,Z4028,Z605,Z605⟩,(R u84 Z1422 84),Z2253,Z3211⟩,⟨⟨Z787,Z4105,Z787,Z787⟩,Z1546,Z2409,Z3384⟩⟩,⟨⟨⟨Z286,Z3789,Z286,Z286⟩,Z1058,Z1813,(R u101 Z2734 101)⟩,⟨⟨Z486,Z3954,Z486,Z486⟩,(R u121 Z1280 121),(R u58 Z2136 58),(R u121 Z2944 121)⟩,⟨⟨Z652,Z4045,Z652,Z652⟩,(R u84 Z1438 84),Z2270,Z3262⟩,⟨⟨Z806,Z4127,Z806,Z806⟩,Z1569,Z2460,Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z899,Z4148,Z899,Z899⟩,Z1603,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z341 7),Z3884,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,(R u101 Z1899 101),Z2794⟩,⟨⟨Z529,Z3978,Z529,Z529⟩,(R (R Z1365 u25 25) u59 59),Z2217,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z707 7),Z4067,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1507,Z2341,Z3299⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,⟨(R u84 Z944 84),Z4165,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1647,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z418 65),Z3912,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,(R u37 (R u7 Z1962 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z579,Z4016,Z579,Z579⟩,Z1394,Z2234,Z3158⟩,⟨⟨Z759,Z4088,Z759,Z759⟩,Z1533,Z2373,Z3319⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3722,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u116 (R u84 Z1014 84) 116),Z1726,(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,(R u84 Z1225 84),Z2055,(R u116 Z2898 116)⟩,⟨⟨Z626,Z4032,Z626,Z626⟩,Z1426,Z2258,(R Z3236 u59 59)⟩,⟨⟨Z794,(R Z4110 u56 56),Z794,Z794⟩,Z1551,Z2418,Z3393⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3825,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1070 u69 69),Z1831,(R u101 Z2742 101)⟩,⟨⟨Z491,Z3961,Z491,Z491⟩,Z1315,Z2154,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z675,Z4049,Z675,Z675⟩,(R (R Z1469 u25 25) u61 61),Z2275,Z3270⟩,⟨⟨Z810,Z4131,Z810,Z810⟩,Z1583,Z2465,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z4152,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1612,Z2541⟩,⟨⟨(R u71 Z361 71),Z3896,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),(R u37 Z1906 37),Z2798⟩,⟨⟨Z540,Z4001,Z540,Z540⟩,Z1378,Z2221,(R u116 Z3086 116)⟩,⟨⟨Z728,Z4071,Z728,Z728⟩,Z1513,Z2348,Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z952 84),Z1654,(R u116 Z2627 116)⟩,⟨⟨Z436,Z3920,Z436,Z436⟩,(R (R Z1205 u20 20) u56 56),(R u101 (R u71 Z1988 71) 101),Z2841⟩,⟨⟨Z593,Z4020,Z593,Z593⟩,Z1400,Z2239,Z3198⟩,⟨⟨Z772,Z4092,Z772,Z772⟩,Z1537,Z2379,Z3333⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3754,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1028,Z1752,(R u116 (R u84 Z2693 84) 116)⟩,⟨⟨Z478,Z3942,Z478,Z478⟩,(R u121 Z1265 121),Z2059,(R u121 Z2936 121)⟩,⟨⟨Z635,Z4037,Z635,Z635⟩,Z1430,Z2262,Z3244⟩,⟨⟨Z798,Z4115,Z798,Z798⟩,Z1557,Z2432,Z3427⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3860,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,Z1845,Z2753⟩,⟨⟨Z500,Z3965,Z500,Z500⟩,Z1325,(R Z2164 u122 122),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z688,Z4054,Z688,Z688⟩,Z1494,(R u101 Z2304 101),Z3277⟩,⟨⟨(R u65 Z843 65),Z4135,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1588,Z2473,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
