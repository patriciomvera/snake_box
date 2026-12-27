import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2264135 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473689) (lf 286725) (lf 286725)) (lf 123705863954585) (lf 35738356211743) (lf 12913288357932668993566)) (node (node (lf 1433759) (lf 3473729) (lf 1433759) (lf 1433759)) (lf 31338833174565) (lf 9445602264933595480224) (lf 7584161895)) (node (node (lf 118208171532435) (lf 3391851) (lf 118208171532435) (lf 118208171532435)) (lf 11879702695) (lf 5167947789) (lf 62129856946257)) (node (lf 1286173) (lf 93696104730988573316399126) (lf 122060287959190) (lf 141304358887647))) (node (node (node (lf 11074084997) (lf 3359011) (lf 11074084997) (lf 11074084997)) (lf 2885984291) (lf 140200686117051) (lf 106390194929471084095537184)) (node (node (lf 11879456905) (lf 3244363) (lf 11879456905) (lf 11879456905)) (lf 92919941079177) (lf 179226167279687) (lf 131957033337000)) (node (node (lf 31337759285257) (lf 3539315) (lf 31337759285257) (lf 31337759285257)) (lf 62125695639569) (lf 62128917192777) (lf 9445818464107210014928)) (node (lf 8117288054694580748428) (lf 12953526455) (lf 123709622509769) (lf 8657969217))) (node (node (node (lf 9740205143287027277828) (lf 3506473) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11342749859) (lf 9371806279240076607646) (lf 9445746397716005126304)) (node (node (lf 1677893651) (lf 3424599) (lf 1677893651) (lf 1677893651)) (lf 11745452195) (lf 99135754527523827993837576) (lf 893035)) (node (node (lf 101715094462601) (lf 3473791) (lf 101715094462601) (lf 101715094462601)) (lf 16174686353) (lf 1080987069898653840) (lf 13651140118577370775602)) (node (lf 10805829787) (lf 94905178124558541550665754) (lf 122060556427418) (lf 3260675))) (node (node (node (lf 1155085) (lf 3309881) (lf 1155085) (lf 1155085)) (lf 10847144912193109418018) (lf 96718788228421268288176160) (lf 1603338648525766692)) (node (node (lf 30238247673875) (lf 3490145) (lf 30238247673875) (lf 30238247673875)) (lf 846773498378748044) (lf 8560262138234951729288) (lf 69826438324271)) (node (node (lf 50031738724379) (lf 1572928) (lf 50031738724379) (lf 50031738724379)) (lf 12684927125) (lf 1531274456344330260) (lf 8657936445)) (node (lf 18143888220177) (lf 12953559227) (lf 6241755165) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 34638576148527) (lf 140202833862871)) (node (node (lf 5435957261) (lf 3162439) (lf 5435957261) (lf 5435957261)) (lf 57728185999399) (lf 5167980613) (lf 62129454243881)) (node (node (lf 963857191877664914) (lf 3309935) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819226795) (lf 14832771277) (lf 111225344864161882050265136)) (node (lf 85837127663781805736280084) (lf 855785096552431766) (lf 1777753) (lf 140754603065534))) (node (node (node (lf 13221601413) (lf 3522851) (lf 13221601413) (lf 13221601413)) (lf 3422904355) (lf 140200686117039) (lf 141302345490653)) (node (node (lf 7674638256168252833928) (lf 3178833) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034123428) (lf 14362935495) (lf 7315742763)) (node (node (lf 84628054144109948558278664) (lf 3219847) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11216124835161333678096) (lf 12396644407632368042000) (lf 9445818464106941382832)) (node (lf 8117414157133615890572) (lf 106115288719513) (lf 123159866687688) (lf 141304358904001))) (node (node (node (lf 110510650499205) (lf 3309867) (lf 110510650499205) (lf 110510650499205)) (lf 11342749829) (lf 35738356260897) (lf 876643)) (node (node (lf 1946329093) (lf 3359067) (lf 1946329093) (lf 1946329093)) (lf 15772115115) (lf 128106595147973) (lf 893005)) (node (node (lf 119309428007061) (lf 1245208) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607889) (lf 6241853523) (lf 7986798679)) (node (lf 10671579287) (lf 105015911211163) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 10537279629) (lf 3506491) (lf 10537279629) (lf 10537279629)) (lf 127005338443943) (lf 141300197744829) (lf 108203214782563847118798918)) (node (node (lf 47832447000599) (lf 3391845) (lf 47832447000599) (lf 47832447000599)) (lf 1062952877562298508) (lf 876635) (lf 140203907735787)) (node (node (lf 10404369013426501148690) (lf 1638472) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366442385556) (lf 52232641470487) (lf 1711438235333001276)) (node (lf 53328528777233) (lf 12685107357) (lf 121510666272924) (lf 3358995)))) (node (node (node (node (lf 872488965) (lf 3391773) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 69823216705567) (lf 140202699612319)) (node (node (lf 3288604689) (lf 3375433) (lf 3288604689) (lf 3288604689)) (lf 57727649128485) (lf 630853) (lf 7047028777)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (lf 16040583343) (lf 15906611405) (lf 141303419363565)) (node (lf 88521223397517) (lf 855785096552431766) (lf 53332287348809) (lf 2105473))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11476967587) (lf 140200551866551) (lf 123709890961617)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (lf 8560118009301034107016) (lf 44535120453701) (lf 109412288176133265261609002)) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106114751783081) (lf 114912724066449) (lf 974931)) (node (lf 6375612447) (lf 12416524441) (lf 1794139) (lf 141304291786944))) (node (node (node (lf 92919001391241) (lf 3309873) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613411) (lf 70922862583865) (lf 7315726435)) (node (node (lf 10537312403) (lf 3211615) (lf 10537312403) (lf 10537312403)) (lf 12685025451) (lf 119310502125705) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 126455112319016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 5570600981) (lf 1007723)) (node (lf 14966579351) (lf 103366643761306) (lf 794717) (lf 3178761))) (node (node (node (lf 13758472325) (lf 3277117) (lf 13758472325) (lf 13758472325)) (lf 127005875298467) (lf 141300197744817) (lf 108203214782563297027211302)) (node (node (lf 10256777044239291965458) (lf 3539301) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3288719399) (lf 1925339) (lf 140203907735727)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 30239992635415) (lf 103367511405016791359471638) (lf 69826975096895)) (node (lf 53330676293657) (lf 12953559197) (lf 69825498701911) (lf 3178773)))) (node (node (node (node (lf 2483200005) (lf 3522847) (lf 2483200005) (lf 2483200005)) (lf 8264866511433774596240) (lf 96114251522628260181950494) (lf 1144036915530088606)) (node (node (lf 10805715085) (lf 3490121) (lf 10805715085) (lf 10805715085)) (lf 89464347826477860678582308) (lf 13691846853) (lf 128108608430249)) (node (node (lf 31338296188951) (lf 3359091) (lf 31338296188951) (lf 31338296188951)) (lf 62125695688745) (lf 1712209) (lf 141303419363537)) (node (lf 121506572230797) (lf 35737953558553) (lf 6510288921) (lf 70927023743073))) (node (node (node (lf 22541666230281) (lf 3375401) (lf 22541666230281) (lf 22541666230281)) (lf 2751766563) (lf 140200551833759) (lf 123709890896033)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (lf 58827831894059) (lf 57729259986953) (lf 130857723322538)) (node (node (lf 119307280507029) (lf 3359103) (lf 119307280507029) (lf 119307280507029)) (lf 11879653521) (lf 123709085524113) (lf 1007667)) (node (lf 4228112407) (lf 34638710399019) (lf 104576584825608357357961242) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 3424567) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540137507) (lf 35738221944865) (lf 7315726405)) (node (node (lf 10537312389) (lf 3342687) (lf 10537312389) (lf 10537312389)) (lf 15906201765) (lf 128107668906121) (lf 69826572574823)) (node (node (lf 7969822190145161560200) (lf 102266795671606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548473) (lf 6241689621) (lf 8523833435)) (node (lf 35736342749213) (lf 4362575931) (lf 6510321693) (lf 3244301))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (lf 1035927981531660455) (lf 141300197695649) (lf 127558852591782)) (node (node (lf 100615985504407) (lf 3457383) (lf 100615985504407) (lf 100615985504407)) (lf 7449468971) (lf 6241787981) (lf 1080995317913796782)) (node (lf 120409073868947) (lf 93696104730989123407855654) (lf 119311441649815) (lf 115457138711704186634616894)) (node (lf 88521357631641) (lf 35738356244527) (lf 69825364451359) (lf 3277079))))) (node (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (lf 123708011454623) (lf 69823350956087) (lf 12913288357382577635358)) (node (node (lf 11678236816) (lf 3506497) (lf 11678236816) (lf 11678236816)) (lf 22542605918217) (lf 9445602264933327044768) (lf 7047274569)) (node (node (lf 118209782145171) (lf 3457387) (lf 118209782145171) (lf 118209782145171)) (lf 12819243183) (lf 7315628109) (lf 62129856716849)) (node (lf 33537319477269) (lf 105015777091751) (lf 118761685827734) (lf 141304358756543))) (node (node (node (lf 13221568645) (lf 3391779) (lf 13221568645) (lf 13221568645)) (lf 6644080675) (lf 106115691372719) (lf 106390194929471084095471648)) (node (node (lf 14026940553) (lf 3260747) (lf 14026940553) (lf 14026940553)) (lf 97318121824393) (lf 179227241021511) (lf 1925227)) (node (node (lf 48930482233353) (lf 3252619) (lf 48930482233353) (lf 48930482233353)) (lf 62126769446929) (lf 53331750363153) (lf 9445818464107210014896)) (node (lf 8117414157133615939732) (lf 12416639145) (lf 123709622509721) (lf 8657838145))) (node (node (node (lf 9740205152083120300036) (lf 3522857) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1351843) (lf 1581121) (lf 9445746397715736690848)) (node (node (lf 1946329107) (lf 3490135) (lf 1946329107) (lf 1946329107)) (lf 12550791339) (lf 99135754527527676485877768) (lf 925805)) (node (node (lf 119307280507017) (lf 3506559) (lf 119307280507017) (lf 119307280507017)) (lf 106114751733905) (lf 712787) (lf 8523800679)) (node (lf 10805829783) (lf 94905178124558541550600218) (lf 1810525) (lf 3285391))) (node (node (node (lf 42333143932933) (lf 3359035) (lf 42333143932933) (lf 42333143932933)) (lf 100616656707747) (lf 96718788228421268019740704) (lf 1603340847549022244)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (lf 1062952877965000868) (lf 8560262142083443769480) (lf 69826438291503)) (node (node (lf 32437673615379) (lf 139650862661696) (lf 32437673615379) (lf 32437673615379)) (lf 1548453) (lf 1531274456746983444) (lf 7315628093)) (node (lf 35736342732825) (lf 12953559227) (lf 123709890977949) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 34638576148511) (lf 123710025162911)) (node (node (lf 2214731785) (lf 3211591) (lf 2214731785) (lf 2214731785)) (lf 57727112241161) (lf 5167980613) (lf 57731273269289)) (node (node (lf 963870386419859607) (lf 3342703) (lf 963870386419859607) (lf 963870386419859607)) (lf 16040452267) (lf 14832738501) (lf 111225898279995991730552880)) (node (lf 85837127663781805736280076) (lf 104465954168998) (lf 6510288983) (lf 140754602934462))) (node (node (node (lf 11074183301) (lf 3227941) (lf 11074183301) (lf 11074183301)) (lf 6644129827) (lf 140200686117023) (lf 123710025212065)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (lf 8560081976655523119240) (lf 15436677319) (lf 7449960547)) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11879702697) (lf 12396716465226405969936) (lf 9445818463007429755056)) (node (lf 1302559) (lf 101717107875993) (lf 123159866687640) (lf 141304358772929))) (node (node (node (lf 92919001325701) (lf 3326251) (lf 92919001325701) (lf 92919001325701)) (lf 1351813) (lf 70922862583869) (lf 811043)) (node (node (lf 10182728842672787832836) (lf 3391835) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 129205167055019) (lf 119311039013063) (lf 16175177963)) (node (node (lf 119309428072601) (lf 100066027552796) (lf 119309428072601) (lf 119309428072601)) (lf 8855301943827497287824) (lf 5973368853) (lf 7986798647)) (node (lf 12819095707) (lf 104466222637226) (lf 761947) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 3522875) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 106115691389105) (lf 108203214782563847118798886)) (node (node (lf 47832446984211) (lf 3424613) (lf 47832446984211) (lf 47832446984211)) (lf 1062952877964951692) (lf 181426532859980) (lf 132507192090799)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 52232641372183) (lf 1711434935858593852)) (node (lf 53330676293661) (lf 12685107357) (lf 1826911) (lf 3391763)))) (node (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 69823216672815) (lf 140202699579551)) (node (node (lf 5436088337) (lf 3408201) (lf 5436088337) (lf 5436088337)) (lf 31339370061833) (lf 5167947781) (lf 62129453998121)) (node (node (lf 13745439023113) (lf 3457393) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959783715651750) (lf 14832738445) (lf 132507192107217)) (node (lf 121506840682651) (lf 104465886920854) (lf 53332287348761) (lf 8658083953))) (node (node (node (lf 1122313) (lf 3260711) (lf 1122313) (lf 1122313)) (lf 11476983971) (lf 140200551866543) (lf 141302345474265)) (node (node (lf 5570224147) (lf 3391829) (lf 5570224147) (lf 5570224147)) (lf 1400875) (lf 57729796874311) (lf 16040960235)) (node (node (lf 88520954929301) (lf 3473789) (lf 88520954929301) (lf 88520954929301)) (lf 132503030849705) (lf 132506252353741) (lf 974899)) (node (lf 2080595991) (lf 106115288604825) (lf 6376104027) (lf 141304291655872))) (node (node (node (lf 110511187435657) (lf 3277107) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 70922862583841) (lf 7047241797)) (node (node (lf 86321931657349) (lf 3244383) (lf 86321931657349) (lf 86321931657349)) (lf 11879669901) (lf 128106595147913) (lf 62129856929895)) (node (node (lf 7969822190145161576596) (lf 131952670539816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 6241853509) (lf 1007707)) (node (lf 14966841503) (lf 104466155389082) (lf 6510321693) (lf 3227913))) (node (node (node (lf 13758603405) (lf 3326269) (lf 13758603405) (lf 13758603405)) (lf 127005875364007) (lf 141300197744801) (lf 130857454854342)) (node (node (lf 87421443301523) (lf 3359079) (lf 87421443301523) (lf 87421443301523)) (lf 4228259887) (lf 15705260236) (lf 140203773485287)) (node (node (lf 120409073885339) (lf 1884262) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 103367511432038939215052822) (lf 69826438225983)) (node (lf 53330676293649) (lf 1548445) (lf 53332690001951) (lf 3277077)))) (node (node (node (node (lf 4630683653) (lf 3178785) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624741008) (lf 106115691405495) (lf 1843297)) (node (node (lf 11879456909) (lf 3539273) (lf 11879456909) (lf 11879456909)) (lf 89464347826474012186542088) (lf 13691822212) (lf 132506789159081)) (node (node (lf 48930482233367) (lf 3391859) (lf 48930482233367) (lf 48930482233367)) (lf 62126769446959) (lf 62127843418185) (lf 141303419363505)) (node (lf 88521223348365) (lf 31339772715033) (lf 5973286937) (lf 70927023743041))) (node (node (node (lf 40133852274697) (lf 3408169) (lf 40133852274697) (lf 40133852274697)) (lf 2751766533) (lf 7084410014100092207262) (lf 9445746397716005191888)) (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (lf 1342104577880973346) (lf 57729796874309) (lf 1941613)) (node (node (lf 88520954929289) (lf 3383707) (lf 88520954929289) (lf 88520954929289)) (lf 16174686377) (lf 132505178546321) (lf 811091)) (node (lf 6375596055) (lf 34638576115739) (lf 14967087323) (lf 3195139))) (node (node (node (lf 900803498022609028) (lf 3473719) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628540203047) (lf 96716463925156082222497824) (lf 7315431461)) (node (node (lf 702645114753925252) (lf 3375457) (lf 702645114753925252) (lf 702645114753925252)) (lf 15906349227) (lf 8560262142083443769540) (lf 62129856897071)) (node (node (lf 1269787) (lf 1490998) (lf 1269787) (lf 1269787)) (lf 12416491669) (lf 1531274456747098180) (lf 8523833403)) (node (lf 35736342749209) (lf 4094124061) (lf 761933) (lf 3326221))) (node (node (node (lf 148437157003280) (lf 3375425) (lf 148437157003280) (lf 148437157003280)) (lf 1035927981531652258) (lf 7121298999747529801888) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 3506535) (lf 118208171548823) (lf 118208171548823)) (lf 4228243495) (lf 7315529805) (lf 1144046262788374702)) (node (lf 981871590655615122) (lf 93696104730989123407855638) (lf 122609976533143) (lf 115457138711704186097745982)) (node (lf 106113677910173) (lf 35738356244511) (lf 69825364418591) (lf 3375385))))) (node (node (node (node (node (lf 141839281831940) (lf 3522841) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 69823350956079) (lf 123710025195735)) (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (lf 31339370061863) (lf 9445602263833815416992) (lf 7047274537)) (node (node (lf 118209782210711) (lf 3211631) (lf 118209782210711) (lf 118209782210711)) (lf 16040468655) (lf 7315496973) (lf 111225898279995991999184976)) (node (lf 51131384602653) (lf 105015777091735) (lf 999917878962077846) (lf 140203773386943))) (node (node (node (lf 10000375941) (lf 3424547) (lf 10000375941) (lf 10000375941)) (lf 2886000675) (lf 106115691372703) (lf 106390194929469984315408416)) (node (node (lf 11879587985) (lf 3293515) (lf 11879587985) (lf 11879587985)) (lf 101716168335497) (lf 179227241136199) (lf 7449976939)) (node (node (lf 48932092911641) (lf 3449251) (lf 48932092911641) (lf 48932092911641)) (lf 11215908654132681310224) (lf 62127843385361) (lf 8892402629997261095088)) (node (lf 8117414157133615939724) (lf 12416639129) (lf 119311441666201) (lf 70926084087873))) (node (node (node (lf 84122371432581) (lf 3195179) (lf 84122371432581) (lf 84122371432581)) (lf 1384613) (lf 35738356260921) (lf 9445746396616225063072)) (node (node (lf 1946361877) (lf 3539287) (lf 1946361877) (lf 1946361877)) (lf 12550758563) (lf 99135754527527676485861384) (lf 7584194637)) (node (node (lf 119309428007063) (lf 3539327) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607913) (lf 745555) (lf 8523800663)) (node (lf 12819112095) (lf 94905178115550791936065562) (lf 6510321755) (lf 3293443))) (node (node (node (lf 1207006482650996740) (lf 3391803) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 127004935774371) (lf 96718788228420168508112928) (lf 1603340847951675428)) (node (node (lf 30238650343447) (lf 3539297) (lf 30238650343447) (lf 30238650343447)) (lf 1062946280492531852) (lf 8560262142083443753096) (lf 13503521126143666995246)) (node (node (lf 10404224882845128286226) (lf 117661166649416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548437) (lf 1761367) (lf 1711438235333132380)) (node (lf 53328528777241) (lf 106115557187741) (lf 123709890863261) (lf 3293455)))) (node (node (node (node (lf 10872832132) (lf 3326235) (lf 10872832132) (lf 10872832132)) (lf 123705863938193) (lf 69823216705591) (lf 140202833862815)) (node (node (lf 3288473609) (lf 3227975) (lf 3288473609) (lf 3288473609)) (lf 31339370061861) (lf 598085) (lf 7584161865)) (node (node (lf 963870386419851410) (lf 3375473) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819226791) (lf 15906480325) (lf 111225898279994892218925104)) (node (lf 85837127663780156267462668) (lf 104465954168982) (lf 5973401673) (lf 1153061708313116862))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (lf 87650737709102135901454371) (lf 105015911309487) (lf 141302345490649)) (node (node (lf 1543675923) (lf 3244369) (lf 1543675923) (lf 1543675923)) (lf 8560118005452542083208) (lf 15436792007) (lf 7449960491)) (node (node (lf 84628054252196339615170568) (lf 3391869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953460911) (lf 12396716473473078755344) (lf 1007735)) (node (lf 2214846487) (lf 12953526441) (lf 119311374549144) (lf 141303419248833))) (node (node (node (lf 110511187370117) (lf 3178801) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 35738356228145) (lf 7181492323)) (node (node (lf 86321931657363) (lf 3490139) (lf 86321931657363) (lf 86321931657363)) (lf 1053944579064422562) (lf 114912455614601) (lf 16175177933)) (node (node (lf 119309428007049) (lf 1277980) (lf 119309428007049) (lf 119309428007049)) (lf 3959873587) (lf 6241804357) (lf 7986667575)) (node (lf 14966579355) (lf 104466222637210) (lf 6241869853) (lf 3514795))) (node (node (node (lf 13758505101) (lf 3195197) (lf 13758505101) (lf 13758505101)) (lf 100617059360931) (lf 106115691389089) (lf 108203214755541699262988326)) (node (node (lf 47832447049751) (lf 3457381) (lf 47832447049751) (lf 47832447049751)) (lf 1433647) (lf 1794253) (lf 140203907735783)) (node (node (lf 102815008792731) (lf 1753174) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930775) (lf 103367511432038939215151174) (lf 1711438234393477180)) (node (lf 35736342700049) (lf 1581245) (lf 53332690034775) (lf 3424531)))) (node (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 69823216672799) (lf 1008928926708973726)) (node (node (lf 5436219409) (lf 3424585) (lf 5436219409) (lf 5436219409)) (lf 57728186064937) (lf 565253) (lf 132506789404873)) (node (node (lf 31337759301653) (lf 3482023) (lf 31337759301653) (lf 31337759301653)) (lf 1450033) (lf 15906480269) (lf 132507192107185)) (node (lf 86322065875085) (lf 1515577) (lf 48934106505241) (lf 8658083937))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 22541666164741) (lf 22541666164741)) (lf 93469629776035) (lf 140200551866527) (lf 123709890961569)) (node (node (lf 82814444134824463330082835) (lf 3424597) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438747488291) (lf 44535120453641) (lf 15906726059)) (node (node (lf 84122774184073) (lf 3506557) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607919) (lf 132505178579089) (lf 1007715)) (node (lf 4228112411) (lf 864792845495894168) (lf 6376087579) (lf 141303352131776))) (node (node (node (lf 110512261177481) (lf 3359031) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 35738222010417) (lf 7315677253)) (node (node (lf 10537345173) (lf 3277151) (lf 10537345173) (lf 10537345173)) (lf 12684976293) (lf 128107132035269) (lf 69826572574827)) (node (node (lf 7969822186296669536392) (lf 1376296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 6241853461) (lf 1007675)) (node (lf 1318945) (lf 1548349) (lf 6510321741) (lf 3178765))) (node (node (node (lf 918820095555379332) (lf 3277119) (lf 918820095555379332) (lf 918820095555379332)) (lf 819750800968704162) (lf 106115557171361) (lf 130857454854310)) (node (node (lf 100615582834835) (lf 3408231) (lf 100615582834835) (lf 100615582834835)) (lf 7449485359) (lf 1679437) (lf 140203773485231)) (node (node (lf 102815008776339) (lf 1966192) (lf 102815008776339) (lf 102815008776339)) (lf 65425170161687) (lf 103367511432038389123694614) (lf 115457138711704186634747998)) (node (lf 87046200935750735069642768) (lf 1564735) (lf 69825498701855) (lf 3211543)))) (node (node (node (node (lf 4630814725) (lf 3244321) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 106115691405487) (lf 53332690018337)) (node (node (lf 14026940557) (lf 3162443) (lf 14026940557) (lf 14026940557)) (lf 89464347826477860678582280) (lf 1630279) (lf 131957033582760)) (node (node (lf 18143619751945) (lf 3424627) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 62128917192781) (lf 141303419347177)) (node (lf 121506572181645) (lf 35737953443865) (lf 53332287234073) (lf 70927023611969))) (node (node (node (lf 40134926016521) (lf 3424553) (lf 40134926016521) (lf 40134926016521)) (lf 1315073083908046852) (lf 9371810785588751483038) (lf 8302034753247350751392)) (node (node (lf 84672462880915) (lf 3359063) (lf 84672462880915) (lf 84672462880915)) (lf 1342130966160039970) (lf 48933703852041) (lf 7584194667)) (node (node (lf 101715631349911) (lf 3408255) (lf 101715631349911) (lf 101715631349911)) (lf 12953460881) (lf 132506252353681) (lf 811059)) (node (lf 6375858207) (lf 94902964506261946789871642) (lf 14832853147) (lf 3227907))) (node (node (node (lf 900812294115631236) (lf 3506487) (lf 900812294115631236) (lf 900812294115631236)) (lf 10846928735012546469922) (lf 96718788228421268288241712) (lf 1603340847951921220)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (lf 15906201741) (lf 7969930299079227113608) (lf 69826572574767)) (node (node (lf 32437673631771) (lf 117660227125306) (lf 32437673631771) (lf 32437673631771)) (lf 1515685) (lf 1531274456747098132) (lf 8255266875)) (node (lf 53328528793625) (lf 4362575901) (lf 6241755165) (lf 3162383))) (node (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (lf 1384489) (lf 9445602264933595545776) (lf 130857387475110)) (node (node (lf 118209782161559) (lf 3539303) (lf 118209782161559) (lf 118209782161559)) (lf 7449468967) (lf 6241755205) (lf 1144045712696983726)) (node (lf 981886983952629915) (lf 93696104703966975552176150) (lf 122060287959238) (lf 115457138711701987074490430)) (node (lf 123705863954589) (lf 69823350956091) (lf 12913153249393756520478) (lf 3408153))))) (node (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 69823350956063) (lf 140202833862875)) (node (node (lf 3288473613) (lf 3547567) (lf 3288473613) (lf 3288473613)) (lf 26940786663433) (lf 1613893) (lf 62129454243913)) (node (node (lf 819742003801809042) (lf 3285391) (lf 819742003801809042) (lf 819742003801809042)) (lf 11745452199) (lf 14027432133) (lf 111225898279995991999184944)) (node (lf 85837127537679366701088780) (lf 105015642742935) (lf 122060220711062) (lf 140754603065566))) (node (node (node (lf 11074117765) (lf 3457315) (lf 11074117765) (lf 11074117765)) (lf 6644097059) (lf 140200686117047) (lf 123710025212121)) (node (node (lf 14027202705) (lf 3342667) (lf 14027202705) (lf 14027202705)) (lf 6789194545579406164104) (lf 127008023060679) (lf 7315742819)) (node (node (lf 84626873552489231146975240) (lf 3187075) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11216124826914795094032) (lf 62128917192721) (lf 9445818464107209818288)) (node (lf 8117414155484147122316) (lf 106115288719529) (lf 123709622395033) (lf 141304358904033))) (node (node (node (lf 92918464454789) (lf 3244331) (lf 92918464454789) (lf 92918464454789)) (lf 11342749829) (lf 35738356260913) (lf 843875)) (node (node (lf 1677893637) (lf 3227993) (lf 1677893637) (lf 1677893637)) (lf 15771984035) (lf 114912455614661) (lf 7584194637)) (node (node (lf 88520954912905) (lf 102264782405656) (lf 88520954912905) (lf 88520954912905)) (lf 132503030800529) (lf 679955) (lf 8523800631)) (node (lf 14966595743) (lf 94905178124557991190806554) (lf 6510321755) (lf 3326211))) (node (node (node (lf 9731940485) (lf 3440955) (lf 9731940485) (lf 9731940485)) (lf 100617059377319) (lf 106115691421873) (lf 1892455)) (node (node (lf 47830836387863) (lf 3375461) (lf 47830836387863) (lf 47830836387863)) (lf 1062952877965000844) (lf 876621) (lf 132507192090855)) (node (node (lf 10404368998033204142098) (lf 131954818023496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1351829) (lf 48934106587159) (lf 1711438235333132348)) (node (lf 35736342732817) (lf 1548475) (lf 123160135155916) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3375389) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 69823216705583) (lf 140202699612375)) (node (node (lf 5435957257) (lf 3342663) (lf 5435957257) (lf 5435957257)) (lf 26940786647049) (lf 4899512325) (lf 7584161833)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (lf 16040452263) (lf 13758931085) (lf 132507192107241)) (node (lf 85837127663781805736230924) (lf 101167352037526) (lf 5973401625) (lf 140203706269886))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (lf 11208532131) (lf 105015911309471) (lf 141302345490593)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123400) (lf 1646665) (lf 7181459499)) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16174686383) (lf 132505178579145) (lf 974947)) (node (lf 4228128799) (lf 12953526425) (lf 123159866572952) (lf 141304291786976))) (node (node (node (lf 110512261111941) (lf 3211569) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546787) (lf 35738356228129) (lf 6913024035)) (node (node (lf 10268876947) (lf 3162463) (lf 10268876947) (lf 10268876947)) (lf 11879669925) (lf 128107668906183) (lf 131957302051020)) (node (node (lf 6789122479188201341064) (lf 100066832859176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 6241804309) (lf 1040507)) (node (lf 12819095703) (lf 855787295844155546) (lf 6510321741) (lf 3547567))) (node (node (node (lf 10537246853) (lf 3244349) (lf 10537246853) (lf 10537246853)) (lf 127005338427555) (lf 141300197744825) (lf 108203214782563847118569510)) (node (node (lf 10256777031044749778962) (lf 3506533) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3288719403) (lf 1925325) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 1835104) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680279) (lf 103367511432038939215151126) (lf 2089087)) (node (lf 53328528744465) (lf 12953559197) (lf 69825498701915) (lf 3490067)))) (node (node (node (node (lf 4630618117) (lf 3522845) (lf 4630618117) (lf 4630618117)) (lf 123708011454609) (lf 96114251527134608856825886) (lf 1144037465621479582)) (node (node (lf 9731940489) (lf 3457353) (lf 9731940489) (lf 9731940489)) (lf 57727649128457) (lf 112713432342661) (lf 132506789404841)) (node (node (lf 18143619768329) (lf 3539313) (lf 18143619768329) (lf 18143619768329)) (lf 35737416622121) (lf 8707854109071898083468) (lf 141303419363561)) (node (lf 121506572230805) (lf 35737953558569) (lf 6510288969) (lf 8658083905))) (node (node (node (lf 40133852209157) (lf 3326247) (lf 40133852209157) (lf 40133852209157)) (lf 1351717) (lf 140200551833775) (lf 141302345474257)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (lf 58827026554915) (lf 48933166964745) (lf 16040943787)) (node (node (lf 101715094462613) (lf 3539325) (lf 101715094462613) (lf 101715094462613)) (lf 12953460905) (lf 132506252353737) (lf 1007699)) (node (lf 6375596059) (lf 1531963) (lf 6107586587) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 35738222010401) (lf 6644342821)) (node (node (lf 10268876933) (lf 3318163) (lf 10268876933) (lf 10268876933)) (lf 11476967565) (lf 128107668906181) (lf 62129856929839)) (node (node (lf 7969822190145161576584) (lf 139649252048936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11289668611578869858322) (lf 5973254165) (lf 8523833451)) (node (lf 18144022470681) (lf 35738222026781) (lf 53332555702301) (lf 3195149))) (node (node (node (lf 253969) (lf 3326271) (lf 253969) (lf 253969)) (lf 1035923583082487970) (lf 141300197695665) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 3424615) (lf 118207768879251) (lf 118207768879251)) (lf 4228243499) (lf 5436448837) (lf 140203773452463)) (node (node (lf 120409073901723) (lf 2080894) (lf 120409073901723) (lf 120409073901723)) (lf 93694038668630720082395158) (lf 122610110881943) (lf 115457138711704186634747966)) (node (lf 87046201075363972919820304) (lf 35738356244535) (lf 69825364451415) (lf 3227927)))) (node (node (node (node (lf 10000343173) (lf 3326241) (lf 10000343173) (lf 10000343173)) (lf 2617548835) (lf 106115691405471) (lf 106390194929471084095537232)) (node (node (lf 10805715081) (lf 3195211) (lf 10805715081) (lf 10805715081)) (lf 89464347826477860678565896) (lf 56630687899719) (lf 128108541313192)) (node (node (lf 31338296188949) (lf 3506547) (lf 31338296188949) (lf 31338296188949)) (lf 62126769446953) (lf 53331750395921) (lf 132507057856689)) (node (lf 6936696433977169445004) (lf 1405154423445192728) (lf 12691792317210438467608) (lf 8657969249))) (node (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (lf 11342749859) (lf 9371810785588483047582) (lf 9445746397716005191840)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 1342130966965370923) (lf 57729796874249) (lf 7584194667)) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (lf 16174817457) (lf 1008921229187940496) (lf 679987)) (node (lf 86441664369572614550798358) (lf 94905178124558541550665770) (lf 14967070875) (lf 3252619))) (node (node (node (lf 900812294652502148) (lf 3522871) (lf 900812294652502148) (lf 900812294652502148)) (lf 10847144907794660253730) (lf 96718788228421268288241696) (lf 1603340847951921188)) (node (node (lf 17044108140563) (lf 3440993) (lf 17044108140563) (lf 17044108140563)) (lf 15906152589) (lf 8560226109437932765320) (lf 69826438324327)) (node (node (lf 32437539397651) (lf 1523770) (lf 32437539397651) (lf 32437539397651)) (lf 1515669) (lf 1531272257321074708) (lf 8657936477)) (node (lf 53330676293663) (lf 1423172670715281436) (lf 761885) (lf 3211535))) (node (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (lf 26940786663461) (lf 9445602264933595545760) (lf 1908841)) (node (node (lf 100615985488019) (lf 3359083) (lf 100615985488019) (lf 100615985488019)) (lf 7449600047) (lf 7315497029) (lf 1974385)) (node (lf 981886983952621714) (lf 93696104730989123407757334) (lf 999917878962077846) (lf 115457101795695841518534718)) (node (lf 106113677910169) (lf 35738356211759) (lf 12913288357932669026334) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p2264135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20a595c0fd02ad284e02880a8917322e4509876c96531da4593c7370ab52c962a18570964708fc16282e096430b1411a4b1f82de068a58ec34700aa0aba58dc6ed0d2a19d258cc9310ec92c5e3a787950ef12c56034820503511ede49387b700092c4e074812c962303742b84b0f81c204b23e9c9230fa5230637686728f9718843e588c0941b0e9c5064b0d813e007c0a3805a96171d54584c5d90ed12c1e1d68368914f229c2754b05825e2aa42324b038a46130a507c38f071a0c3450744d18b0213442c34b0195f229943b44aff87de0da257ec7390e7a1dac476865e95f71934327898a95f317442ae4997932e2b9257bc7370ab92bd607280e113212a8e1ec8aa295e709341c749ff891a27fa578c76b15df29942ae4aed84a219b2575c76715d3277c3864ae784c627aa572c0e90e9a0dea571c49f0cd92b8619e832d01050c96192884d909a01ea56fc8ed0cb9287e0f2862491db287c47648039426200a402c6c30ecd1ffe49287fe8f9f1f3c40247df8fbe01ea56ec1cd02fd2b6e43f885915492b6603d88a9124e1f7256bc88508c12b56135838a907b249441e4ab9818a2ae2569c0dd07ea0e324f2c9e50c49264e231899310792b462908624959f093424e86789383040c1c7483f87ae20fa450c8a109d520fe0f1845e900320fc48a8800916727044594acd91d220ea4ffc6470cb9246632385430e92157c4ff88b112762462565c0fd0b052b26246868d0cc92b1e2cc81f102552b162e98abe9587198439d855e957f165c55f4ac1891a281255fc48d0ac52af607e838c9573079455c4abb8b362ae601f8130956f081c0d4413b82760a9a55ac69b0e55228e131838a8f8713ac3e188a2956709343364ab180e60baa557c25308120de2556c30704660b32555c8e310052aa64c987fe937308044dc4aa781fa0e3a552c74b04ae0de2551c75507ee1d9c4d1845c95431a1412b8298953f095c345829a953b100c3cd845c917b24ec45e4a9b88360f3254cc0b90b7a05ea54bc21106860ecc2414a9580f61064549c7e3120e21d2548c0a501052a3e07d8580951b18142be4a8b81f2020a544c40308b926f64de8862950f26544954a858666020a541c349066a020a44ec53b01051ee63dc889d09d52a0636c85f10ef529fe1bd837901d6096c12c899094fb149c3864a7b895a1a642544a79879a16fc3c74a778e9e1d9a4c0c74708061b64344898081170234045846294eb1a94355865c94e707342df861694e3150c2b7477d849a09ac4b986470e8619aa3bdc77d0e5a1dea537c75b077d29b639987390ef129ae0348a5e94d31d541fb876914cf268c2304a65926222d649288b494c71d1c206837a94c31ce43b44a5f902a020c52ec16d085e0f3240ac2c3102928761d68a1c94b7129c2c34a59913e13aa52bc34d07ee0f0252ac3e70799205621683ca8f9b1f3440a4a53886610d40414a51849a08d2527c6090f15293611f82a694970b141e84a17883a285a524c5f10ef1291e0e08a45879a0f44518c1c51461290e1958082948310c41c64a3f8ef228f649c892a947710a4215808294730abc11782b093e71e7c2e8862491e727cc4794a3788360e3251ac267010528ce16282e294630c2404149a7934e063a408c92f102128be35d8724945b091419d82b0945710e41c64a2984d60ab2513c4a70b0528963aa876894471cdc3b44a21916a24944094a1f922a24ca50ec337048a0ac250dc263071d286617082e30a2a01d250bc41f010528564768915116d28361338a0c9427238c49a4a118606283e0e28082941b108c1c448178f9e205a505c3310105282648788e9925e23a2503c4210799141e27184e10a0e126a3e5c7cb11bd28162a1855e94071fd4403c929100d280619b8245075a0a9a422c9291089269e4d3881093ff150c3a048eb924a23aa4fec3b112a927ee2d2896c93f30d143944833920e20ca4fbc93911b527d60e6817a93e724ec48649f1881a1de242ac85512761fea4f7c07b09d61f7c4f6c929113d27ae1c5838f039e04224f4c9a308c9279e31089e59106238647188e093c71884496c92d125e23724f0c87d08c9277e4d0890e93bb24e448648f7924a23da42fc7cf10bd276e2e981eb0c4127660ad83c0927324ec49c49d7873a118a4eac8f7124a24fa4e9c1c90176041a4e8c5f10c41273e0f18464939b17ac3ba49cb927e21664928858939309ac33c49c78ade271649f89c3924a23024e0c92f0ff926fe3a08769123226f649d892a9377177c3b449b98426020a4dbc9190e8126d603d80430fba249c3e849b38b861d924d8c06905d51f9e44787c980f61f243f349af8bb218824d6c069015109ee119827a93571f3445c423185d60b9c11882cc934b07c44d249a99346117a4d3c92f10f9269622f8769134721f44d0c92f1259267e29e8640933b0eb423e499b91ce266649d88f2932f21ec4cac93b10a9264e492887e9323001403d87bb12521f7a3ecc18f031201940af87d90f7f00143dec7bf0f79263e48a88ec910b1f3c442498d925e22ca4c5c00509d61ef449188a0931314f41a38728930f21541bd484d8fba249c426498587d60f2417341fd841a07f404149838d2e09ac157498184ae0e5c335873d06f125fe12d86db0cd525f607685f3080225ee2b7873f06f5175e28e85d70c4925e62e485ed0c41) (q (ReplayFast.packedGroup 6 0x157427e855e981b13dc3124185830a1572605c1db07f6117a208c75b180a10440954c0983b606ec0954c078a8a16cc2ae45b98a8a17142f785b888231d6c0dd8410980b06bc0d8877883ef2d7c0fb4c0386a62ffa600c75b0bea10425ffc2390c962d044db4bfd8eb6103c36e877697f7157c24a87ba97f3063c2b18061090e00c25fbc6d10ce92fd6429893e97e7092c1b448338eb61d1c1fb834d08be21ec4ca88631272298c1bc8a6f07822fcc3bc877701c2039417e82250b6a059c12f883310152fce1fe8bc497e310945414bef87ea1dda5f6c83104c12fae36c87430ee92fa62a285c50ab91af636a86bd0e0d1046208877897cf1d144b64be5810201f41a549dd93ba1c1a41fc3fd107d2f8e1fa86d10f112f8612680dd07252f7e24e86d10ce52f6e20284070f891ee629587b911512ae606285d317b62ae25eec8e911252f6e3fe898d157d2f663ad83fd14912f5e35986f897ab0e2c1c781cf17a702dc0844b95873a0c7c0f88b9508c52f4645e87fa979f26342b14a0994121c1a5e6c599018a174c2ae4bcb861a09da5e4c75b14912f1e005800901b52f163ad8aaa972b220c470887f112a1ffc1ce8b9497871dd44e2856c978317142e788a6977f14643204bbd91c21892524c74514912aae3a186d90eed206e07485430b1e0e6c42b885d131a2aac461855d025a04ac43c85b3007206c40fb85ff1112206a5ddc7c5111a128a5dcc74b04ae1a145da4bb7912a24425dac6470cd92ece03d87e31092202c15e8167078d2ec62f785f513dd2ebe01c81ef02612eb601f8693053d2eae1cd8131025600e457a4ba9806a0a6a5d3c54701c202d25d2c5470ab92e8e3a382530dba0de44e5877697430364068800c973f1ab403d89090dc92e7628e89ee96ff1a445bf4b9b893a15fa5ccc00510920af25cbc1a9034a03440bf4b9583e2166401f86930a422aec26285590c492e4e4ca8aa4972324e43bb4b8f881a1d1c1a6839b14c60de45c2c253049e2bd252fc85d118615c252cc7e7094924ee3a38378925f1bcc33949298bb207ac0c4410d839202ec086492787d601a417049258a7a1e9c322492386361afc4f7492187d626c248fc7c911b1247632287830c79246e20d83e3075211ec57080f9071924565b584f2922710c41e9490780a614ec054490385ba0b64018490182da10bc1e748ff88620f2a471c3e3065a0cf447148f98c9626da471ca17010605b41e7417982f2003246bc3eb16ad233e1f58a5e90f31d345c247c790f21f1a43bc87910ed21ce43c8872909721e4425483790f220da40fc879103d203643c880c8fb721e43ed44eb91ae13aa03dc8d700f5001646b80048f83241c3e048c79246231a418c923106120ae491882a8fef248c3fb488d92462232466c92914b11eee49487ba90db24a443647d792521f5a3eec9270fb9222649388ce910f249c444422d910e08b20dfc887037d210e443884290a7249442947ef924a1fba3f5c9250fd522564928894905324bc4144825925e2092410c92f10411fa649787e88fc324bc3f04865925e2192411c8e310451f9647187e49187238c461489991c62262413c915104d1fb648a87ec9197245448948c9922a23e244bc915112d1ac649d86b08b7324ec2dc48199276206205ac93b01691d0648f8740914b24843a04853923a1d02414c91b0e811ac647f86b0904f240c358482592021ac22dcc8c90b71208e46685b89043232c2dc44eb914a13aa1abc85306ad08b6414822c9033208411647ef904a08b23f6c82704591fa6411822c837f20640df40b58fd202d23f5c7ed01691f963f780b48fc31fac05a407b8fca01ea3eec7dd00f51f163f0807a800b1f1400247c18f8200123e3c7c7000929fe3a48a7e896316442584417863e105a51ac3ab146929a61ec8a6892fb1d344be4ab98b2e2ae2535c3eb14d52e162c78b8495031e64540497f8e9625fa5a2c1f916892c7634d8b1c94c70d345314a9988621e3a13dc30704f5065e0cb8a98971b1b645c5c6470cd52e2657b8768970f129c3394b858a8603a42b747e38fc601ea5c1c025015127b62fe84eb13da23424aec0e912b91eee3dd80049703011c1534b7f891a1302435c88710d5218e49d8862942302945084b7d82060e324dbc93b136d0cbe1a0832f01052dee16283ca935b014c4d64809858e08d23dec167000a1ef4404489f89d61b9444f892912092de62d385370c792dde1e482e096eb04141c645138a22144c1734b738c121e3a5b8caef0ed12dbe07e857e96db0fac5b5c2c907952da628485110e4d2d9e0bd83cc96cb17ec2fb89ee96c71ddc3b286d10d761c9a5b0cb410ab52d7e5af807a8963187c258856c96bf1f74493881a96bb01fc03e8440930f24ec4c34a938e9e1da22c2c4a70b09105e18c8321082e2a4c03d47e3920e1f8a5adc33f041626b25acc5110bcd2d5e2de83cc935b14ec4d64b5580d2067a5a9c6cd0e4d2d463a78778969f0fd42404b4d8d2a1bb43944b4b830217a25a4c6e90d961c9a5a3c4a70af92d1606680f302a52d0e39b876496831cec2a88660967f03dc2c04b3d8a86157251ac38d071603e451a4b3b81ea053a59cc26707152cde394872b0a221acc2794b35839e020a599c5bb0af92cc6285850909b5273636889cc965f10942118082965b0fd45524a0b8686282a21cc4370872) (ReplayFast.packedGroup 6 0xbc43354d85841636126c7c6e7170d36361a283ad0551362e37386749b13127468b4d8786762ac2443c887115136160fd8082913b2d346c0889c9b0718243d387869b031bb43c381d30f1135fe55282570e7a19aa6bec7350ed535ee4d0898d0ab61cdc3b54d7983aa04c26bbca3d0eed35d618a82ae9ae70cec3914d7184f60b826b7c1f10f461192544c797151135b63408d4c9ad723b453b4a23934226342e887a3144632126b4c07f00b52646129824f1321359e65e812e97bb1e7c5ee4d6581ba12742c14d09873634226b1c1f11ac316642e886209abf1cfc2b849f78ef227dc3104d5d8d8208e44c54d5b8eee272c1bf4d598e9603a424f8b2493bb27743bb4d57927a23a432e4d55825a354e06080c70f7535462e589ee976f1c345db84c49a9f322c1be4d4d95561b644ee4d4b8b8e35263a987688a071da43b385030b8e22826a3c7a10e1a2ba457589170b8e17543a888851a8535161fa81d508f5350e22e846519ca0ffc0f989ee9a830c740f984649a531b646944d3f8be617b44f74d3d919222da65dc5eb19752ba6574876c9a77197469cc7350ec915de3c58577071934de202840713dd1afe35f8d3692470c6c49189ef1a6f1d443b34d358dba1b544f74b018a8617445804d338e9e278e4f187689a631b044f74d2f88be2aa40974d2d83ca26ba695c3110879225e44b84c49a0b341446e4d299556349e4ea866e971b1a045c64d258b861da2691ca77080626a2690c4dd090e197268fc271072515ce67585729a3b160c2be81d1016e041a68dc85f11c93466285849a9a1b1c0c5ce87570eed271e42e8859118624fc686477b87160e3c1fa80dd138e1dea689c7571a25345e2a1856c9a2b306415d4d138eb227ba5cec52717393446074859315ca1cfc2b74d0f8e76198a686c56f0e6e2922685cce10875342639f87311871341e29086930e1534164c6855c93af07c44eb4d038cd223ec47b88c3127e15b4680c737196d33fe1058cfd8686121267dc37d10aa04b267cc5430aba15b467bc98d117d33d632e8cf3942a156a678c1e30aba22cc0954bd18ade2f440954cef92fe2bd2573c3a315cd33b60f2812a99d7230c47d4bad873a0c7c5d64cbb99761e1a674c5eb0b01339e429893099cb1004671c1df08bd2b5e49b81d515ad2bbe06285df15de31aa670c30d061e1e2266fc7310a86151c33687bb1116128266ec52f0a2d336e2468691157e28543324cd982de0f3264dcae5193621e2542c347150930863ce8c2099af121c26e47d78312063c0da80650fae1f7a3f3c66b0cd209543f384a099ab070c0834cd38a6e1392668c8c910b5333e1ea8480999b1ce43bb4ccb87522cbc664c38b071a09cc5454cc7874a0e3a662c0e701c62642645c34f06a21eea29ac3410a6a2d4a3e5c5990f9621e24f4c9e90ed92f76290859b007e1b0c645848d0e6a19745ee84c499871bd43c44cc194ee32fe4ef8706997b1ffc46f4cbb8da219a265cc98f12661d9a65bc7450be21dd25efc745117a24e42b68bdf0ee932361cd8c8c97ff165c2e88769126223ac45a892b091a1a4455f8ca9193e156c36486c10e7e1cc42a38b41114e2ffc11d87c6996b03142ef8c7f18d532ce19f8cb187da1212657c30f04e932b62af8cab916604b2654c48d0d22329e32e873b0ab532961e080af0d530efc1e086a902ce328e40688a699430e7406281e31575327e2a285cb193b31f43b44c7787da31da64dc8c310b9252e621894a9933040c5134a058b1e281264bc5990ba231fc3b24897912e22da4e7c31f139d2cf62c78b3c992b166429381ef13e5324e0ae81d7031132462cd852103ca27ca645c5990d861a3c01f848d1915323e2e885430e8a17c457c856f02221882646c40d069a2f244e58ae4991717442908765098a322644a8930990f22d447586650cba08dc39d8369017e157a642c59915f126962e889a499070d342068aa513962f12205c40b08121f12640c9a10ed131fe49888b50ac531f649888b50ab531ee25388c098671e9c61949b1867a26c263cc0690351130e25284c28dd71bac3934c7788fe121419e8a3a98eb06cc0b34c73835a06ec3104905908a24143724c7186a6192c414422384460a6a637c3550a8e20a2636c2fd05ea0a62635c75507b626ea634c6490cb92abe1a68aae98530d340728c2898cf1ba43c34c659142192c3df4c6381ba12742c34c61862e101422e4c5f908a1f7a62ec69504e219d261dcc3b08f52b0e474898d092a08ec5614c5b869a2a9262cc40d0eed315e20683c6865321441944c55900e059a629c5450ab531463708776989f0c740f68464989b0774072812e98971b543bb4c4988f62dd45704c47884e0e32622c1b30781310e06c800c9883176c3638764987f0c84049870c9833192c60c4c3d8da619a261dc9b1165d2fc61d0848517e211fa61cc379170a0dea61bc1ed0f8930d65f0812e986718244cf84390f1930c601a823b053d30be14f821f053930b635682bc985700e4130829c97c32f8414e4c2988160dea613c7070e1a0bf4612cad90a51308e2f58778984307c422f4c1f89ee14a260ec03903c204c260dc41508261f7a60cc2390cbd305e01c81ed026107a60f48624982b0a64009829c8daf1eec3df87df0dae2282609c5c50c41304627c84f70ac523e645387c706a623e2607c8cd09fb))) (q (q (ReplayFast.packedGroup 6 0x36941708e5791c610fa72ac6c30cc9394e3968766960725dc4b787a712e900f601e8b029277103449d4a4b87d605cc5254e51818e2b0a5d2c0c11749393e21083ca9c9b10741e74a098db22822725c5d10ac539263bc82ff0ee9391e0f78039025d0b2e20e82cb07953916242847f069228ea721c98d1342368229fc69b0a7d39060b983cc9c7f1ad41e54b35890a11fc18180a1166938f606783e904122c7a71dc0ad01e138e63f187f901e138de36485d50ed938d63a78d9f14ee1da436485c713dd38ce2ef85430b1a2dc25afc8fb071608d4184843c90ab2d7c0fa469390aa0dea261c693063e00fc1ce859b08c6264c43f825704a6093c3ff8895026204bc0638d5301d22bd44458525098538c65668ac89c5f29b45524e2d847e2c824c9c9930539389671283d097ef09345fb4df385921b2c37386b89b870ecc028814e92471e84491477b8b161dea419c399106533c60628cf0991f1e5464741158e9204525eec68d17b934363c98dc2996f1e8c6f94ba781822e9a258c5d10f2a1d3c3b4892b127232dc2c588bd0a861d142f8856d126222d42ad893511c212c452482ff14e206e4310861f01261f1444684a309ee1f7445486d90a551e663cc8d0c92470c8c491477b8f321dea66fc73b19bd20ce3cd883298730e6c61c4ddf8f3e377a226c7930899323e2c58c8e91331d2444c41158b2a045208fc745023d170639885c09bb71e8c6ed436d8b160db26fbc6831bed25ee3a6897a9a471e5c6914d118e9a34426bfc74b1afd26963d189a499831e4c6604dd58f2637526f9c3dd1be52c062c58b0095cf002c5734b958f4a2e526b5c7931ad535b63c98d6c96170f6c5854d598b1a35626b1c7a31ac5361e3668d86993f1d4c64f4c4f873a313a60bc39d182d2e9e1a88ba692530f744944b8186722e024ffc68313fd0e063a383809ba31ea46e845b98eb216e24d8c3f113612f663ce8bd8948f01f45234d8f8d2a363a61ec5450a8e1f1c61e4e2b846609da61ec88f114e128461e46898d120c7c14c4e2995ca389e42f88a499e3177c6784e25861210fa711c2c3079538863238543093e1634246866d1a7a157a5c9c34d07ee2e4a44cc58d093e150c3238683091a198447388ef117a22644d585710982157c06e8033017e055270fc09f00b933b616483d0977b14645de49cf8f3e1db228bc0e90b2633b216ccaa902550b561ce89ce859f019c003802f00420b5416782d9079a02a428b819302f530ee1f88c3a86870d0c6db4e1d80aa011c2558e030019386e20d838a9703091c5c044cf8b0e133c2c04e199bda0aa411f800c9c2f23dc49f8bc49c2b2cbc5ba80829c27099c216838a912f225c2ad4e119536383e084838c9c1b0d0c02382b097871a1c36c87991785382e49888eb159138261328674976b1a0c5da4e0793421daa702c5eb13ed380e08185869c03148c0f986249bff0fac0b781a695c71a0c3238ae28a07367c281448f8916123c4c54dfd891a198208ac49f091a1a0c32381150cd923ee1c781cf0715045647a88fb131a230c5028115164937ee0e985869bf3150c2ef80c515e114862ce85210f3e37d2653c76b126222d44758ca69bef17446fb89fe9be717640f58df2965326344d08b289bef23b43b64df583ca17646f9c625125a1db26f8c267086e0e2a6f7c6c3197237326f6c2a900420aba6f5c3391bd3011c6f3c247056123ce47987068233164c3ca81189bcb09ac1c74de38a3200cc26f4109817604226f0c7430db21b0c3408d6d0e0e0fd4486838b133209346de4ddf8d86174438389df0ec927362538b87139a15f26ecc743080a1b8c3bb4d0583d6174c6824d6d8e9e1b0c6b641198e8a17c408c4bc9881a2f226eac6c3198122e606285df117215725fac0c50bbe2dc208fc79d0eb62f641a68bf48233150c6ec811f0232375457c4ddd889e278a6edc1f11bb3164c2e8862111b6237445e898d14e2045459e4dd789be2a06286849a8ef7150c3a485f115021b64126877a9ad71b0c6b58dcc9a030f946c2847a95031b643a28dbd1a0223dc06e893f071a0fd45404dd599ee29c26e9c41b08f937462148dcf8de21e226e6c6c31b91372e3b2893111d6198c2a889be9b93191c340865e9a0b3414310436d8e8a17c445e893914e20db45244dc791b624ac30f87650a321aec3954dc38d861d3c6e14dc58e862e326e1c7651b7f1d0c6df4dbb965e36ea6e0c3f306d136ee6dd80829b7f1b6449589991b7934062f886d91b7a23ec47b88c3127e34042b74381869a10341c04dbd8c8e1a04335496b8b32163c4b54dbb81fe0e32354c6a914ed36e602b82b09b6f01541584db58f3a29223aec7e3101627bc0b3875d0781369e0f8839d1b4d04260e481089b6719d4267867c9b63228415c87c49b5f181c3c54b9184e20e3a226c74f0e861b6453b8cc1125611345c840238046126a6d6c5df167936ae15480a10559340e2ec89e296131d3c5844bc3893e1d142c885f11a061cd439d8bc29b530704548467b8d32129c33d4da7807e167409845c18e6e308c2e04da586120c3411a4da3817217026d0caf70ec9367e3a886c10ecd36762af8d9b8e7619722e4c5c90bde18826ccc24d054d31963248c649b2f0ecc1a18331165e020c1c8c0f9072135262e68d4894530eac5144d95875603e40ab4d9382b2070c0aa4d9185ea) (ReplayFast.packedGroup 6 0x2ffa76fce49113e1dd276cc13f1db13b760cb88cf001a08140348edb82de067a76cc205141d3b5e08180bd14e6380a652c24104920032622cc4519493b560f887a30e5a16642e889a50ee2278a769c3a304d609045af4ed1804200bc26f49eb801627aa5f3cbe712ed3b3e0b780bc9d9b0f2c1e682c302da020a765c9ad119d3b2607c8a2a9b2f09ac6cb4ec78a16179a762c21103fe020a742c79f1d0935ce34b8d729d871b34760c6cb09e53afe30787869d7b03dc0aa4ebb8a02005c3eb4eb987fe0c6c22e4eb7840a020a75ac205029e034e06980cd00192856398872f0cba28542b04eb38dee29ea526cb810672293400649ad868208144d640a78e42029c3914eb184e219e2757c08308722dd2444c43914691f5644487d49d533aa47444e858b2e3a124b2c58b0b2e2592664c43919913ab60298082997f32fc3b34d07863e341a755c731091a165c2ad4ea9891a2b7a753c3fd12bd3a9663e8a929d472df40064a7b8cfa29ec33a4ea18f4225d274fc6f30cf9280e0d98a029d3b25b43a489729d371aec32e421b8346069c0e1809904353a662d086429d2f14ac30f4e95817e04b2749c6ed1b052d1e2d08b4696932d2427949eb84e227aa748c6ed0d2a1c82747c695118131ee34a8c7a9cf717443cf8e7a9d1b10e43c587890c263a2e3788082854b12ac2be41d1894e289c33c857d03a2041c15280070a0d3a2639687a110092b463d28ad09d0f1bb433a4e858e621cb42e88d1e9d0701cc1708513005606a2740c26b1cff1a6425386789cfb263c32e4e7b97ca321273cc0a3014e0aba73bc68f0cbd280e0578167140603c2566cacd0cc139d62cd896889cf1cbc39984e70f760afc11649c78be2271a244c4890ab539ce4188bda83d3149c0f4482d8f8e223a002c005105a08f2533ca670ed939be24f856c8d8f1b1c3b64e6d81b201bc0d34e69863e1172732c6c70bc21db272ec5a700b939664c8837c89f313e44f74d4584ae2e320c2c3a9040e11ea0c1c1830309347e24686c30ab62f9653287649497035457f4a498c962062504c23304e9264e6a987de92c703d41c7495185a606641e8493b84ae0dda48ec247004a0baa480c245160d21061a6893a903f17c45248d450c41207606e83768fa30c7423046279512268c53b437f86a203841be41f591f6384c041419787d60b1472e81f50c4e0f2c21a87d112ea0fac162837f1c5a39bc1e5895507ea065c4b047e58d1e25d2313c37f1a3e39bc7168e5d058a0fac3f286ff04860b845f28e5916f50dfe1f582c51cba07d41bf89010fa2189c1fa8b7a900328246e447d1865e1b34173462787d63974162837f1202399447f89711cde090c17082e9062a1aec313896312e9189e4ba89770e9e35344b9437f83ea0fac1628e5d0fa220041bf8a110c4e08fc73282e902da39b21bfc2c516460b9c366837e90030fac5bd47eb81aa06a23f2c1f507d60b1472e8e690d9a25d23e8c27d0c4f0fac1628e5d04860b8411a830104f107d61f582c51cba39a472e82c507d6090c17088e312c2292c27986cb12ea0fac72e82c507a205b473281f512a90dfe12183f5058a0b8411a8da5062a09e447f895083eb07d41f58e5d058a0f440b68e6516f60c7c3d082c507d6090c11a8da504f223fc1c189771bc225ca0fac3eb16f60fd40cbc6c3063e1e8434786ff1a3e39bc71683eb14960b1472e824305c20ba411a8e7517ca029405080a71ce6093473b83cb07a20e5c0ad81f506fe065c1b481a9076a144427986b30c4e054473180dd0c1215f41bb84a710ae25a447489a1091a34ea313c6270c661e1a0cbc397017e065c06a891d12921624721887d10ae20ec2318377022e0a721bfc96f16b206a405f80d51292275c2cc8e4310f907d612680850d861e8410e85c30bb6172c2e881f506fe06a2261c9ab10810dfe05f848d072e0c7c347896f01aa24744a483b50b1200fc40084c3190e0a740d680e1122220ec3838e510dad07d62e18085043a0604126822f05c202940d480bf0ba2176c1cb86c3063e1e8434781f511ce23c447589951086244414e8c150e1a39e429441f58ba2172c2ed83970d860c7c3d0868f0a9a0dfc4c9829d107220f44ca891106ee1c3438381ad0a521b5c4578ba7103e07d22a6c68f0476125472a437f86fe245c3868529115a22ac73c87d30f7e322c42e80410a8e03843f2437f910a217c2318e6b0cba153473c85290e1a243448887eb0f6e1f44020811706ef0dfc39983768fd70d445d387eb008206b43e9881d03e939e645688ab0fa61efc645804101c20dda73bcd1f12b539ce7378e2d1cba0b141f58e73048639d6170823506020d2a739c3eb1a3e39bc03f807d087e2dea400c03f0b360a74400812c9ce3210c14e4d1f858a09c41218234826f09c468f8137071539be72e82c507d6238c73749638f421e4c4b14e6f84860b82736c511034939ae39e872f06f139a612182e897db2fb45ed4e6781d217f272ec3eb1cba2dea716c2651c5939965918a438672290a4abc2e705c21aec11b865e92a71b0c4ba495192a6255c6b689509cc7072c5088303010602840a88159070a0432730c74f1491397e254867c9cbb0b1452583eb00e601a42798a1714a60f440e588cf087e36941888e5b85be1ae272bc3031cad25c672d86850d1e25c272dc9530d02254272cc2c507d6)) (q (ReplayFast.packedGroup 6 0x1d944bd80ad0036196c32c813d93220a6208fc95501aa2f642018855023e018c0878acb07e61d3c2e887f516a217ac2bf8b3f12ca0f644af81970b020034125813d06d125962e8874f15262ffc4958cf912d115fe2fa85eb080625cc12b86850c8e15fc42d857d1192127433647f581aa24f44d087690eca0f6435d895312be28a40cb800d049601bc1758efb065d15fe323868504ae1594552893b06a20374077857f0fea1274645866d13360502283c507005e13820a0c23b12cd04f60a0813d12c933e649c8995094e161406e837706f6093439c87770da219f2514c0cd1451338e12b8ae2823f25bc4b0811f12a932be1ee8cae823f1e7408f80631596256c4a685d308060f740f58caf93522a4a5ecc06312b5047e08f896e8ec71d8c2ad411f80c6047c5e1c95515972584550c39712b5047e4aa896100c6226442a811f0b12018c06a895b07e60da455089fb0be212c473083d9128a250c4af885f1186092c4c080dd12f52a8606a83f306d216a44b4874f17fe0f644af824b032e0034514c0f71d9d21563ce8960905b20b425147f38e9e310469a411f823e25ba2c8c6790ce608bc657414b812621520a4c8b70e6a39f208fc96112aa018c44c8a290aca16a42c88145029a052c0a483950b12018c1f9895b095e199c0c0810f154226044af834d0a8617c45ec811f128a24f44a18649131a230c77a84a310be1fcc44585cf1ded2a8612589648fe7150c3f984950ab51fce1bc837b049e03ac3dd87c111161fcc25180cb19f129ce1bc837b01d62642514c79d028a05340a5814913f625a477083f306ba25941ec895f13033b3c0cb800c92cf1254330496580de06a40cf80310b7a3b1a2c8c97312c216444aa84b100c622643ce85f1072a16244ad854312b220e445888db12561d3c2e887650c42156c22c865b154125664ca89391c5d16464b985910ef727ec4b44591828a052c0a483950b1212bc2d484ab0b222584031839512aa1e744ad84030ef621ec4958ce318c2117c0f98e3492a3100c1fe89588b232584257869f12aa12bc25580630b222266201895a8b23018c2c8879d07aa256c4ba877b0b0e1ecc2f58a730e9e17441ec819f0346371c4a8895e8ef71e744ca8939154a29b42f585868b231e7436c8d07121a26544cc898112b515ce44984c080c725dc4b08063075628a42b980510b223c041358a3511f63bf4041459180c615cc02883ab1452164406780f5141e054a2c8ca2900c615cc02b84ab159625bc02b805100960eac4b2896d12e61644006826303e915ce51485731bf625ba2b9c5731452018c1d58d9512ce12b444c896f12da25cc1d5877b12e922661d5869b1132379c2834967875603f478b8a1b1dcd15ce4b78a2900c60eac2558acb0ae625b44b98bc30ef6259a5e1cbc312e915ce1d58d950ae6388644c8ca50561365606780f502a922661d58a85068e03e45078d948ae725cc33f896d0be225a41d58eed017e388406e80f90ae62a1444c4e21998e09347104eed8756364c0aa8a8501ba15cc44cc24d054e08dc44c4ee58d363bb22c8c9691dca257a2b9cae30b22127c2b94eed8a76138a031c96f12c2018c51489731bf73c044b685f1074a1e746fd894d03d6174c2c58eec9e030e9407e8f1717223ba26fdc3a501aa37ec78b896c9df705b4780406380c625ba682cc611df2117c77d846480c7018c4b04ce981ea0032031c79d1452018c4af83fd07b217442588a9312da24ac07e893919d22c5a14ac0d51299018e78580bf0f3a0e94514806312da17c42c5854301aa34144a640638ba21d3c4aa879d0cce03f42c1838f071a3c14255824d04da0fd4217821d095e020c756808502ae0754102894d07ba2c2449589371262266449c8885102e22d458b845f08c2063c787829500c6140466f85609e170e945148f171e1625b278bc0fd1e2b05540a9809f141d304e2f78c129e27214c4334a29945225da788c23f14860a9a772cbd9093e250c4618ef49daf099c1534a29945225ba699ca85056128a64b08ee5075628a407e80f5027225b4652836907aa12c2514cee5145234cc78589fa9bf73b742584d33895616a43ce83ab0b1237ec50d894d1dd207ac2e98ed7194a0da41ea85870bd634ca6fdc0d51bf53ade0288205029d07e60fc8eb698471cdc61185869e1f1e743bb8dd91db31b7c5d84dfb81fa0eac1c6838f1db20c340a780511bf6020a5e5cbcb198d3c36323848d19e733cc3304f0b89623c261ee8edd12993c1e19782ea9e0b0e3c5e5838c9c570c1c7154f0388ba117c18e88549e0307e40cf4eff9e023bfa5aac16f16aa020a780c39304660f2a77fc39307960c1c13b4efd862229ea681c1eb07ba340a62fcc5f05793bee18e8bda9df307640f387c49def17144664ce3880e338a77ac5f11a2d3bce11c87be9de31f145ed831708c53bbe24688e9131a2d8455f4eeb83be1882514cee504d6331c07e80f50286329451486990b513b961d2858912de25844bb879d1dca25340f58eeb13f617c42e98eed8c42236c45e893914e203741c683f51cc13bae772894d12d225bc4b0897712aa1e743a783dd17fd3ba60678ee781ae0032772c97712c225bc76e8ee5096227ea76ec0d5074a3b72772c9770e9e0e9406a896112de1e744aa896917fe3b761ea83d906d2257c1258edc9dc7177c68f4ee18e9e) (ReplayFast.packedGroup 6 0x19ac6868e1d0cfe34cc4ba4c6d88861dbc78741018ede110c0804a2f85e20bd46ad48078e9e1ca439586d10d76201c3bb47f5938a29b2327c0c71df912ce0818580889f1d3c43d887d127226843bb87650da228ba080c79d00c604041ca87f507ea100c1fe844f088a25242cc839d12b6257c4aa874f0ba204644f18a9312da1dcc4958931126a2dd41c588a31c26266445a88e1010609341358ea3174a18940428973001e2f6c3df888d0c9e19c433584b309411fd61ca879d1e1e16640f88399073a256c3a785d113ee17bc2fa8c510fea257a628c5990f3a17440f8874f13ee17d42f78955048a0f9c1b480bf18a221f449e87771e4625341ee846105ea23747174c518ba216645118e4307ba1aec4a98f0512992d8e1318b5e8feb0f6429fceed1525040603187b302021fd429f492987d20da23fac3fd08060fd44a4895f12b609141f383a306d202fc1c688a314aa03745d0815b158e253449488110ff914fe3ce89490b3207c43a785d1134a32bc1ea83d912be253412287f511b6239446e8939110a26843bb84630eca1b4418a86bb12a62ac43938723124214fa3fac79d0ba21d3c4fb85ef04fa189428c87f513ae25d419d89e51d8e24f44d087650d761c9c171872b05920b0c34b86fc93cb1d3c43d887d127226845b149d78f3a1d3c4fb85ef13ca1b0c77d8807947a1d92080c063020225244aa879d03e216642028407100e03141ee8a2310fa23746a082d513ad201e3ce81f10b32101420385d1100e2a4c49b8935110a23846b78d41063e275a403c40312b60ff44af894d03e21014203879d088e1c844038b19810a233a403c5d10e9e16643ef880713ae236c46e898d13422e943b281650d921b042dc89ee93af1f2445785d10e9e304c31287f513de14ac360848d0ff33b9c3b247f58d923c6c58c47218ba21d3c3ce86c30d1e1d946ef89350ee623846b1410180c61ecc4a4879d03e225543fa8f2b0f3a07c42cc810110f621f443f8883127226344d0883d11c2304c4ba874f0ba21ddc3b28ba50c4a1b4435286bb0a3213ec393872109d6229c18a867f121230c463682990dca09443e34101929a3cac610879d13ae0c7418b81f10b321fe41b583b5020224f44a189a111c2304c3a785d11e4231443b2410199b60f543ce8e6112da065c5d08369049600340b78ecf19b204047124cdb87b2257a3fcc79d13ae0c5c18e81f10b321fe449e894313422384609874f0ba21d947708c518c4a13ec69847f98e9e1e740f889d7062e0c743bc85f50fc61fe43ef87771b6a3cb479785d10ef217d42f78599192e390c66d849111ba31443124f2d8ba217d418b831d03e216643ce80c11aa603c47968f2f8d4a1b245d84f2d8eca24dc49887cf11d604bc14b8c189e572554794c79d03e2166418f89d70e9e174443d887d13ee279449c89a10bde310477d4ec78f3a3b847634f27861608c216cc2d908c53c9615983c69e47065c5d049e58646149c4f284629e4307c43ce85f51dc203944fb88db130f1ce44c34f1f991630e278ec6911ddd3c6e27b84fb1a1d314629588ab115223343ee875718a13c66062839d0ffa1ffc408898d10fe063c2b1845f18c2313c75d45018a021f5a787c06312913a5e3e48bb1115e3a5a77dc7771df61de2785c5df195d3c16467834112413bf601a8130909b213419345cf8b9e14743124efb8bea34d2689cd1313de34d432488248b8317042ae4ec79d8e1dda53fc5f514d91d663ac85ef0ef1018e0318976947303546e048559b262a12344c2570d11187630e8b248f33125c018461d9116128a031c06312dd124e24983618192158208fcc8b14fd018e51c811f00c6258442a83d50f3216242c5859712b60ec44b689690806174402b8a9306c224ac49b8939110a0fcc5a8894d0c3a341c2308315056219fc34c869b12e625d44a9844c8f33215413e85d107aa2a4c49a88e11dc21d3c4958939126e22144ad840316a21ddc2f78ef703d61e6277bc3f312993b9e4988d0f91d622d4687855a9473047c0318a3912c135c61628b7b07a236940e5843e9473256c42a8403052a174c0f58ef70b16165c4b683b112d21d3c1ee8057161224ac49b82451272221440b83690eee118405f8ee90da20c540c78a391dce018434c8d709def100c0f585d304fa1d3c1ee8d03161217bc2fa8eed925624dc49a8939110a23843bb87998f321182775c0bf06d13af61228368852b0ec4122829506d10d861d88ca506c23af2773c67b055a25cc34d8aab12e93b862fa8eea9d8f118c3ccc62505ea1e6273ec1f308c602543124e2f8f3218926fdc797072e0c7c3618626823f047c4b74ddd94c22a925f9c3cb17e60f426e3c1eb07ba117a5cecb9d0dca227c485851f0f91341e0f5879d0fe933e669a8d130eed33362a1854701dd3206458855a97e7072c0bd4bd981ae2fca5c5c35101dd28ce3ad884113961de2514c16f19da13ca22bc74f0f3a115c2228ddc88af1d3c3ce8b5113ee24f422b8c80823f047c4b0497b84ae2e2a4b3c2571081047e08f895492cb0bc417a8851999a0de23ccc09500f61e644288326823f215408f81eb00c62b2c5ec84030feb174c657457f848628ca08fc94d12aa047c5ec885500c62b2c201896d0be2162c2a1874f0ba212c473089f7128a24f44a181df03e6116442f8843131a26844618af90ab6)))) (q (q (q (ReplayFast.packedGroup 6 0x25b45ea80dd093a163c59288bf134229dc1ea8ebc889b1e5c3408455088a113200cc2810732256c65c8973072a0e744aa874f0f2e1dbc1228019129a37046b7c94d08862e8429f8ed299731bfc3a7879712a611542228c50929f1a3465c48558d8612343b38931116a23ac6ce42818f2e253c1408d6f129234941ca82d90e9e21544b485a70d32015c6ef894d13760f7449b88851ae205640678ee9194a09941564d7183aa26e423082691ae921562468d7112ea21544a68d25072a2fda42acd250d2e1d3c1ca82d91b6a35cc4dd896d125624e45a887770bd61b4459f8ca51c123ba4006804b10aa0ac26b8c74f1a4a110c5658395048a35c400cc68d0d8612344dd85df07ba24c465c88b511d6197439d864b0031377e10480d502b1366e6cd85608033158400c80c3000935be4a78d6f129225cc6ef896900ae11541ca89750d3628b26efc4af09560e5416c874f091a091451c894d137624ac49c87790bd635cc6da857d12d936d62a1858d19d535ce2c485a319d6150c4b64d71947225326b7c2811a4b110c5e14bb580a20562579c99915e62ed256bc5db16c90a064a4839505b20a046928ad714f717744b9826b07160e3c47d80f514f60c440418969194a1a646d54d2b9e0225ca56bc74f129e25241408d25072a0b644b989551a5625a42d38d5b04e60e2c216831112be19d433e83d90d2a134c4ba895302b20c7c56b87669ab7169c4dc815302b203e47564d2b872a1dbc22183671dd209c411a8b5f858a2d7a692c39519d30b6469285dd12e609ac246838b071e23ec07a8ca512da16342a1876f08861d3c6758ce9129a0da41f48d2b14f534963a782d912e6123464e896d0b463c0264ec4af0a861634675894d1dba34cc2e18c9c99d302fc06a8ce9129933ae2ef8c7d137532e624686c319723952674c3dd1c6517762d180fd1e2e286c774439f8bba12442ad42819292253c1ca82d908aa0a041cf886192d225d42d380570d363654710439f850209f43a7894906d6253c16c839f10c233a44dd8295929a0fcc14a4ce98cce12bc255874f125624c449c88eb16a21ddc4ff85eb0dbe1b2463684eb0bee25b2140c94f05022522244c3dd0bbe1f44244428185021a144aa42818e9e0e5416c8ceb050226ec559c969129a169c67442818c8e1d3c1ca82d9125624dc4988999127222144758b510eee37642f586df12aa25a42d38ab312da0a044a68ce98412035451c81530496090c674428187ba0a043e886c916c91f460f387d0850317ac323865d0cbe1244140828d0cda118424e81e716de2d944b64ab381fa2dbc663849d156533ae3a7839505b212bc67589bb129a34cc76e8d249a67253410480d514720fcc1258243162a003402e8b3a99d7199c25784ab125624c44cc893911d62d442f589550c8e1234330828115c625b4636c5a316dd31463b3893111d627fa22ac6810d8611525fbc245147126ee1ee89ba88ab1d3c22684551a992f3e2a1858d1cdd1d8e3b189fe977b172c3b444898a862d942c6848896cf1b643408dd4958f13c45b3466f8b1a127c5928ceb0cdd254665289548b6f16dc2a38168929f253c1fe83e712bd253e20183fd07ea0e543b7844312922b1c5658951129e09146b88bb39dd20da2563c395158e08cc4af4ac7872a275a4f2c24b04860032119c94b06d2035c1c583cb046600324ebc24b048600344a5c0f5071924b60f687de900f265449c884117ee1dda25fc39d125612fc4ca824f10811ece43d899510c6311453144bf869a0f643a78797073a24ac49b899510c624e44428a63155e30a453783c116a21ddc62780af088f1ab42da8bb2843705bc10d80bc85b3004c4b741018d82197a06fc0c101be0b62045cbcf0ff9004e2e8874f02021e74221876f00c6004c1ca8c6d03e216643d9844713ee17ac2f884bf12aa0e8c4ad896d125a25d4403833b129639f404588db11ca237449c87cf13421ddc09787650da2037435d8d730e4e161c2c084cb095524b62e8874f0f3a275c620892d0b9d201e3a7879d13ee17c44b685f50bd61dbc22187b300c625d419d894b08c6213451780dd0b0e16042d7869b0996201a4a5c883177a279225fc5d10e9e1e740f8859913ee17d41ca89a507b2341c221827d1e520ed44af874f046e25344ba88cf047608e478280850d761d9449b8931110a22d425f8ef088af2e844a644478026111c201895b07462552223c4430ede018c080801318da115c1ea83dd088e0ff413e83b512be0fd411b83cd07ea25345b581730e4213cc3bec9750d9a3c1222bc407080a100c1ca895b074625542cc81f10ba21e742588a93126e24c444287cf116a313c6b78ba5051e38e409740138e9e040411b845718da004c68389a507aa0f641b4877392be14fe791894c802708dc3ce85990ba21dbc22183f50806004c1ea83dd06d202fc75383cd017214fc1c680dd158e1ff44c68e430cb6158a29fcd71129512fe5d287be8027101c202840307ea07c43a7879d1526278c4ad892b126e24d43b9838b071a266444287cf11c203746b78625025e0254009828f12aa26d425f877c88af174408082370f3a31b42cc8399073a046422b895b12aa25b42fa85ef1a6614fc1ec8c5112bd14fe2cc81f10ba21d3c3ce853e9a6717ac1fa84450ee60e2c4518b75152609341358267125625cc04189990c8e) (ReplayFast.packedGroup 6 0x102119c9d7046506c620183fd07ea25244af895b07ce0e8c119894b19490106020897481bf06c43bc404192aa0104141831f0e9e1e5c00c82d90c36254c347844901be0982224c68f0e9e11144a6831f07ea0ff42018405080e2a744af895b0892291462087650b962c6425e404192aa1e5c00c82d90c36254c4a4868f00820f541ec83dd12be25347918edd0412065c4ad84030d62170c71e814b835201bc00640418d1e252418f874f1baa37ec53b8aeb0dba256c49b83a5110a117423283f5080e024c1c5814b17b609342ef87d3008122666278d5115250a0e3cb8899050625d2400c5db0d921d92141c66712e232e44aa86c30c8e1b643a78019063e35b438388010892243448b890f13321f3c47489a105062e3244ccd5512ea344c44c8d6c9aab1e5c4ba8949074a3784689c31f12a932e636c8dd5063e0452560c54315822bcc4584b1188061d3c3cb8019145e21ec43e89951272268459483770eee367c2ed8cb8945f100c3a787971512117c5178d5495e7127c45e8b1115e52d9e2cd848d0d1a367432e80c1018e3192567c5430b1e03a41bb8acf0ae10aee03d8d1310920aec1a7822506f120be32e8c690c9639ac466882f04bd2b5e36a8d35119a03944178ad706f524b60ed892c9593166c2468ac9098a19746ce80370c960304002421f8b1a2b0208ac6d90d861d3c53b8d6b16ce24ac191831b133224e45c68777043e100c08a4ca18b36123442a811d098920fe6508aa9107d35560f6884c977f07545df4d1590f606c256bc377069e097a352c4030e9e1e5c00c8d59118a22fc4e18885134224fc22e845f14ee2a4c5a887771bb202443528ad6985b076c4f748478f7e1ef442383c305f230b22b5c89b128a13042b58b5099730bf444f4c37910a1f3c4218c4f185e1f7c6628d549857037449d4c258a5213e23b1c48d0a86127c2608893131a23a43b14c158ffa04b227cc03f0f2e21ec448892b189e302c63084c51526367c27c4bed8792067a5afc59b0f2e2d7a401c1e3018a200c4dd4bb783b630da5d6c4030e9e00643b38d230c4e24ac49881db03da0c5c4ca893911d61f243ef8f1f0eee242c24a823b0dca1aac3314b5f83c6177c78c8ca0906b24ac49b8939110a06c45a84529869a1d3c4ca886312722abc1e0877716a216d444f451b877e089412f426193ba118c36e81db03da09843f985cb0ec9037e18f868f1102232c386887d11d230642a6887f107a1d3c4ee86dd04c21d942e58c410daa006416c861b01be229c46688a1106e22ac5af8c2b0a510986347831f00320b6430d8937126224cc4428843116a23ac465846318321c340ed81ed02460a7403d88350a3609825afc68f10f621f44ca88e90a9a30643df80e106a20dea28dc92b126e2654442884308c630c40ed81ed1e3e1f7a06fc74f063e1a3c4ee86dd0daa00642cd803f091a2d7c5db82390a3614945d687650b9622844f787bf03b6037a5d6c92b126e24c449c8885112a2d4423184c116ca076c52c4b5f9c622eb2522c68f126e24c452287cf11d6093460c839304c2037441788351aa601ec01c8126948b1a3c49b89311266210c45a88eb119630c414e8c190e1a00e452287df0bb612446a987bb0a8e158254ec6c3063e1d3c3b38937110a1194627893111d622d44218407080a100c3478c1915d6048c5f6829c8247048c08e8c11148927b60b789c903451ac63a78765063e277436e892b126e24cc49c88851196118c3868c05029512f620284070fbe21141fe831f1a6e34d435e8649121a243c35888e91a2901063618765126e24c44998843116a23ac4658c15053a1c3402084bd1951250601f829c8d4f1d3c6208403153a3ae422f87690d7e0c8c0ed8d508237095c201874f00320b6430d89ed18c2117c62781db0f92223c46c811b16be24ac53b87690bb627bc35286a70eee25144a0885f119224ec6bf867101d21a2c2504b5f932a2564733893a8237172c2a287691256265449d811b02222dc24f6c74f10f621f44ca893912b2268449d87770ed203a407286df0bb6172c4f64a45807200fc61242838cba1d9414185530ab204c2514c069148927262f185e5145106c6630845f03623c0a401c8030255264e0f18f0a923b09544c9444587ba0b54140c9a3137509762f281a8822b39cc12e4019850200644ba839912b60e744aa8395022a1a5c13588fb150a09141544115850200644ba839912b60e744aa8395022a25a434d8445048a0cec51687730552013c131800d01fe02f40e5838c8ee71a6c542844d04ce0aa222ac0ff02d602f2226c69b150a36dc0414445850200644ba839d12aa25a434d874f0f2e0e644ad8395017e0d9c19d8a2d0552013c02a826304ce2e840068083129a02dc4dd85df071a24c40e988b509a22cf44b6436591463a8a08ac28112e600644ba8797073a25541ca84af0b3612342558245067604541b483e70899045608a83d907ba1dca08ac2810732256c1ca839d12aa1e5c2cd81150e9e0d9422282450ede110c62886bb05c6247422a826316bd11563a7879705022e84006894d016e26ec5fa892b1272308a08ac10f072a25b45ea824d022911161ca83f5088a0e344518c51016e1aec48e800c889b0fcc4af8cb512990066140801912d21bfc08787970732256c1ce8955072a254c226897304d61a64740838f1392)) (q (ReplayFast.packedGroup 6 0x3ba46ad405d891225241d282d912521dbc221886112da03f455e85a30bba331c78b830d01ae26e421e8a3f02ae182c268805c90c312244af875b129224a4430829512be1d6c430897307b225241d281f512ea0b6430d801912aa20d43b485c3118e1de44a188c3122e2aca463c949129a08241d285eb16f234ca430c97312920b6400c81f516c626ec43081e7125624c44aa893911d61ddc3bc8dd90dbe2d9432386850922167e364865c891325241d281f512ea0b643b78233085e10b44dc84890cce33a44b486950b4e3ab46ad8f0119a6035c24d84ed0a1618645bc448992920b644948233085a26e421780830e9e0e9451f896d0912253406a8d5b12d2123414a8c9c89132524119842d085e020c16c89b9147e25b44b980850e9e0e9430d801903ea0f745b185df137621840ec892b126e24c44aa8939110a22d43bb87791bb2341436f8489118e167c4b480bf1ab528fe3a783a505b203f42d181571e2e014c06a84ab129a31b44dd85eb147d24a61fe895f08060fd44a4823312b521862a183a510c216341d28861091a33aa119c3a507ce08ca488c67f0c8e19a2184c16f19b20f4418482c903fa10fc0d289ed03a601cc6d184f2836706cc0578e38902b056c79247f387462b523cdc3a31bc91a4e1d1838c8cf70e6434981148893168425544458d86166c68f85db16cd07d637f80410e8e256c37f80410e861cc4397872d17461e6c3b7844317ce25cc222895504d60e8c4e0838b11f632940fa895f1da610f41ec800d06220c0c33d8ded12a625a433f8ea883eb0e8c13581f51b561a644b4859b1a3e177c4a68d6f1251111637f804117461e6c18f839d088a257c1fe83d908ba21f44d089531ca5111637f80410f362e8c3968445129a0e7418f876f17ce1cc439783e9089214fc0cb89530d1e1c8400689e500de20544678085172a25a40248031090e197447888eb110a24c448884630eca1c1c0ed85cb0fe52e56222894d0b362e5468f896f0b8607f40d4472182063b3a224cba3073a0c7c37f80410e861e6c4a9872108912e8e4a48ba30e8e1d143a1876f12b62f9c4b98f010b4627ec4b78e8512d106b60d68c050e720dea0a5c0d30295146e1a6875b0a3621025d9c939132a1b74129885094db24e44ca81b7036629b41bd46c589221b146cd459f8b3e1f2446c8bb313dd167e2a285f7180e1584246859e976717f424885430ac12e8e37f804094e7150c5394b8d8f2a38d2167c4ed059d1d8e2c6876296c71e5c7854b558b2e3bba58cc6831e1928ce3a38a3292f71d2c4bd4a098b162822539c731187925c61f58970908b1d3453944e7908a139a167c07d059d1fce3c987f284bb0fac12e4b098e9a38a2571c7931bc11d8e341876295af1d0c6944acf8e62308a313c7970c4d2b262098ba293271e5c4c945dd874a1772337c7490cdd28ce2068a32953b1e8c6814a7b87d62d524f6c3eb13d9292e3d18dc68d130e5c344497b8d0a25ea522c795161128263a28ef493bb1d3467149d78e8635124e4c7a91c8926061f589c892970e944a549178e922f3a480c0551dc922563a48ae290670e946ca457f87ce15fa417c3f31cd91ec63ca8e608d6308446e146a787da240222cc3af1495111e1838a0886471cec2b04105820a020a15dc1e708c906c6645837a822b078c062812a808301044ba408f83da0c8c2314041803206c43cb86b11326010413e876f0886253412283f3011e257c1ec811512b60d3441981db03da111c4ca8863057621041128a6e888f21ec49586a685770d343a7899510c624e453183c114de2d443bb8bfd01c2111a08ac3a306d22d8c5d0408f80321e5c35881b1132625341f98041048a043c3b784430f620b641db853f10620e8c4a9825d12e2023c33f868112e604540fe826903a30c4433a411587e6068c0d489d300de2602047c3a312b6043c3a78115112a1d9404785890b36163c2a9896912da0aec4b9869903a10aee55586471aad023e3a787650b9631044ad801904fa110c0478323063611644eb89dd128a24f43e7885f11d20aec48b882e93bb25cc3a787650b9631044ad827d0ede2d443bb8cf90bf62b5c0d5896d10ae10fc4c688e904d22d9c73f896893af172c3a78aab0c8e251449e87cf10be23a415d865d122f039436ac5590255023e2e5874f003235344ee86d50dba2334496846310f621f443f8881132a23a43ff88cb105e2b5c3868559011e04c244ac0190e9e09f416c892b126e24c44998995117a24e44428895116a23ac4658b5115561ddc2f589730da2275c3818ac9122d275e2318bbf0e1925c60cb85e30bca2724279800d059201bc1e882e10396395a12ec1971c820f2c66c82c3059200340fe825c822b1d3c13e80190ece04543138d23125624c44b98995117a24e444a87770da21c0c650891792d21a645c38acf12d91ac60d880410f2e1ac2189c2c306250976279806f04b91ac620183fd07ea1d3c4af895b07461ac4418c94d07d214fc75e46b183c603141ee85df1376098649b881704bf06240ad8a54836301043cb81b104be098225ec3b117ed098614a894884bf1d3c13e801907ba177c4dd8caf1256079c0ec899512722aac3bb86dd12e625243e287f7106209844ad828312be298c420834d199a097c11389be850709141d883e71c5a2eca130c3b105b233a453d41b18362) (ReplayFast.packedGroup 6 0x117c36487b286131d1c1cc859b0f2e0f642468c9f196a07d41fe80e90d4a122c6058b1083a307d44ba827d0746074424787430611123e0e8856507460ccc3cb8969002e166c2468cb5129a0f6464f81f512ea09f41fe810f091e302c22f845d03da0c5427c897304d61a5c2ee89831bda35a227cc1f50e9e1e5c3238683109a37644ea8d90891f1d3c3cb801710f621f443f893913421ffc5a888011b3e1f0c12283f311aa0da42fe80bf181107461d183330f2e25a400b859b091a32d44a683d9193e07d44ba827d07fa043c3b7896d17ce150c75285c30916302c22f845d03aa07b418a81d112e61e6c1358697130604245ea8ded00b6025c0d041d183ea1d3c3cb8683093e213437182f103a1122e2a1874f10f621f44318939131a31c45a88777140a17ec06080c7108d0cce0fa897504fa1dbc1ca80190e862f9c184c9730f3609ac34b85dd02060ccc4a882a881630bf44af8969002e2554058895b07b237ec3a38691073a0ff43cb859b091a046c5d68c9f0d921b0461240b186d602c20ddc0170ede25b45f38595007e0e741ec83fd0e9e1e5c22f8d2f10f621f449c89a116a2367c54985b30ad231c424740b185fa257c1fe8017073a25a401f869107b2186c3a787970b3620fc246894d193e0fcc27c8863127206ec1848565016207540ed81ed09161ccc39883c11d4a056c50185c3034602fc656448b8e9e2d443bb85fd11a6235444687e3094a1b8424587c281630e741ec845f1a5e21f450189a11ca20f044008d9f01620d4c4c54309802e0e744b4859b07b21a442468797193e13e449c803f07fa1d3c087876f12da2f9c2d6854316a21ddc75285eb0bf6170c2ed830903aa18f428c84c51136224c44288e91342318453a889886130f641fe879708be34bc442856a8377166c3cb848d193e00fc348839d0e9e1d0c6288dd916a21b2436088cd11a224b422f8d2f110a15ac0dd85fc85fb0bf43ce804187ce09144ad87470806005c1cc876f088601044c9833b129a14fc0cb825d061225c4006882f00de2dda3cec42d05f910be1f58b6d1c8213ca216c42f085a0e8c709801703ea25d42ee89730e8600644c988308bbb0e8c13e879b04d61a5c081810512a236aa216c969085a25b2217c3a312d20fd43f989730d2603743a1874f0f2e005c00c859b100620c2216c3a30e9e1e5c2468db510610bf600b842d021e110c1da876f07ce1e744aa8017085a256c201810f08860ed44b48017073a0f9c01f859b13260bf44a6853f01ba0da476789e4885b255441a85dd12d2005c1ce83e703ea264c4038975129a14fc217842d0e420cbc0fe808313ca01a441bcbed124d20d61fa896912aa201e355801716be19322eec969002e255401f810f0ede110c4b685950bba0ed44ad840301d20f9c17e879d87ba25343bcc53f09130da44f2830993020c2217ec017073a0f9c3cb82fd1a5e253429f81d5091117762ee89688d570f74326c94d0a7e0972245c48b0d9213046448766891f165401f8691073a1e5c22f8d2f110a038c247856a8bbb1dbc5f3896d0e9e1e5c020848d1b6a253429f83eb04ba10bc216832f010607f4034843d16ee067a294c24d06ed146e3268668892703a424944e98e8e201a249c995117a357c57242fd83c60e743a787971a5e2c14097831d0ffa26843b38d9f1a921b2469b4295863a0aea017c02f001907466938776823f0c7462f40ef8c8e389c55240df8e8e1e5c22e862710f61b243608528802f1dbc00b872d0e861d1c4a48be712e6256c07e8f010b4616943cd896f12d225543ce8f0917fd005e3cb801681771ddc3bc86e509d21ab435585fd14de150c789405d869a26544318939108229bc3bb82fd0d5a146c37288371215005e02e895b129207d416c861b003224a43a7801712be0d341ec80bb13fa03bc4a6811f106a035410487690b86176c1f981a302b6367c1e0852910ca21ec49e80de81df03bc24940bb802e257c02e895b129224a40e88493052a0b644a48493129a082406a83d90e9e186c00c827d106a1da42e18a3907e62c544f2824b034602ec0a98e5d029d124e1ec834d0e9e00640fa8b63137607640f3892b126e26544318939110a2104537877715120bc45cf41d1802e257c1ec805d12b6252416c861b003224a40e8811f052b0a544aa411f869a095c5528a33132a345200bc05d12b625240fa897505b224a41db811f12e6005c4a680d507d208246f9819713da052c2f282f58bc613ca08fc94912b60bd44fe82d90ede03bc4a680d507d208240cb89ed13ca052c4b8825c81df1d3c00c83dd16c6177c4dd81d903ce24ac49b8931132a24e44ac8885116a2a9449d87771bb234141a886df0fee047c07742f5876e252416c85dd0cce124c00bc74f05b2186c00c81f507ba2d8c2ef89bb03b2079c4958937126224e44428817116a1ddc3bc8a8905ea1f8c03d87df11aa202c48486e509d21aac2fe8543137e0d4464581690192158400b818c8bbb252416c897303a2124e4a680d507d20824244c369087b27b44f241d18e9e07d400c83dd16c6177c4dd81d903ce24ac49b8931132a24e444288b50eee1de46ec8a890dbe3be43fb811f109a2a945c5893a823f1f7c2a1811f09262d9202ec949091201741d281f512ea0b643b784430cce33a44b486950bba0e2c47d81d1087917761d2827104e6))) (q (q (ReplayFast.packedGroup 6 0x1f3c3ef8d53018e322c060899100f621243f188d5045a1cb439787310e9a0dd4300812f0472208c14b810113dd08b61db864b047208b415f87510d82372a1b3c7df018e03042e585590a9e31942448c8b136e0dd41b3444f889e122e2ed86c90ed9113e216844e89131d444f7444f87fa10ba1b3c12f051e0a5c1b3442f9b3e27ba202c3e7080a20c44a6833919b20d740cb8e410796003449082c9008e240c28684f2885b0fd40428404880f26841fe87690eda2ca43a884ff0f850ed61da8368880b0f9c766894c8807176c36343fd8ea62ef21b3cc650cc10cce147812e85b30154054425987461dca125c11b18ca19846ae865c83eb03446ff8a2913d906ce037824b1e0d037e1d8869b01bd032e3f880ca823f322c4db411b8b96314a078c5110bd1037e02b8a2c81770e9455e40b186f20dec12d825915e901060ad81888033164c4e840178b12168433d80e912d9004e00b801912de0b643a3895b0082004c4af83d91daa03c41ce895480271d1c4ad81f512ea004c058895506ce0ccc683894c8163004c0fa89750e8625cc34a876f17ce129c3a3895b002e0e7468383e70a7e253439089e506d219e478283830d9a10ba020c2d90e8625cc3a3895b002607d44ba86950ede2f9c2538eb1002e25bc2e8859903e21d3c3cb83fd0ee2257c6b08a9d11ba25344d08ba10eca1c8435d89e51e0900660fa8975002614dc00b80bb0b4206cc00c895b0732264c4a680df12aa010412283f312be361c0588973094e363c54684f281630d341ec895503ea25d419d80130d36005c1cc89930e8e1d3c3cb8647016221ec43e844f132a218c4d08c6f0b96176c61486a881630d341ec801707321d3c3cb8a8908be302c0f680b1109a2514177886b077d037e00b895b0732264c3a381f50e9e1e5c087876f088609f41da811f12be0f6425f811b10022a4c6cf80df0b960c5c18e8c2d091d047e4a683f30ef100660d980130b4215940fa89750a6e005c20389730e8600644c9894d023e255434d83a3048a0cec1f982a906d2098c5d0436792aa0e8c1f48a5d09f20d9c3b9411f802e1d0c00c89930c8e186c0fa89750e9e1e5c00984af0d0a16744af83d9023e21ec43e899911d22684637814110022a4c6cf85cb114222343df84a115d9047e1ec86850e8600643238797002e313c630845d1816047c4958d9f0859047e00984af0f92223c25088d907b21d0c3a7879710c6266449c87e70cda2d4436f82510bfa047c2da83c28367004c2d0856503ea25d429b83f507fa100c202895f12b6101c4b981b312aa0e8c1b28b7504921dca0d9c6470e861aac3a78797002612bc00b839d0d0a19340f189bb018a177c4958937133222143e78817189e11946828189111a06cc2508127050e19b2203c4a719321a5475884db09c6003424b8022817707d400b876f12da2f9c00c840712b6100c07480bb04fa010424540bb8c36101c3b78be70032005c4ad840313262534087844312aa0ed405d895f07e63c8c244448b92be0f641a68a63193626542fd887b145d101e3b78be70032005c087840712aa0e8c573848b132625345d083f31d7913e61d18e1307d229741b48083194a2c740b78cd9070e02f2245c76f17ce006400b896d0b1e1d3c3cb810f07ea0ff41c6895f01ba042440183cd07d22532203c76f17ce006430d81f512ea004c00b8407132616744af80bb87b21dbc5f38019002e264c4b685430e9e1e5c05d887b10fa24e44d08c7116a2200453b8d9f0bee228424584950caa31bc3df40bb8ede2f9c00c896d0a86005c2c7874f0f2e313c630845f181602ec496864709f2172c2ed856913dd16764a6853714d614fc0cb88cf041a0d0405489ed0ad7012400640bb8ede2f9c00c896d03ea1d3c3cb8013095e005c6278c6108be302c3e487c51776236448580bb1002367c44c40bb8b1e24ac49888bd127222d459280bb01c604441a987bf092a28122b4cd9f0dbe35da27ccb71137e0d4c6a9442d8e9e1e5c00b88011131101e4b68543002e163c3a7879707ea0ff44af86ab17ea19320e8c0e90b2617c40e84309810e063a17ec74f10090bc64d0880483a3271c57287f51a2100b6016836883771ad41e840b19556376442640ad8f9e210c5f0812c80bb172c2a28b7080270174056801300ba25bc058895f07fa0f64078c74f002e0ccc4d240b1885a004e02e8013015b256c3a382d8802725a400b8955007e0e7402e896f0b3a07c43a7879706d6004c4af83fd07b206ec6838c211a5e159443d887d10fe218c49c89a10ffe140c53b8a931b4e1fdc36485c7015a311453f80f08027005c02e896f12aa25a4348839d01620744683894d0a7e1c840fa80130ba212344f289750e5e3aac45b8f05131e3a6a0e8c565002e25541fa81d107ba2534217853f0e4227940fa877c83a3101420383f506d600fc348839d0b3a07c40e8887d10fe26843ff883d171a0c7461a41d1880a101c01f839d0b3a07c43cb8d411de22e343fb89370f9e369c71d812e816301743b78be705b1017630d82fd12be02c413e83d907fa1d3c3cb8969002e07d42cd848d196a327c0e8895b07321d1c184848f03b607b4178862715121b24360887b13de24e46ec805c85e31d1c0fa83d907fa1d3c3cb84f900ba24ac4008d9f109a1f0c17888d50bfa28ca247c34d07b20ff43a787971a46) (ReplayFast.packedGroup 6 0x16644b74407802a004c0f885d1134a117c39c872d0ea621ec43e8883132a101c470837b11aa358c0728602889f07f44cf85e302461ba427943fd88060ff4491444b944625ba0c4c1e3018a0622217c6b706161be2216c5450ab9105e03382e487f7174c0c443999336197218ec21f19ee245a16ac6710cd612e425040439aa6322c021882884c313cc27a89ee83430c545a9412383fa17944cf40ad8f4e1e2c3c4860d1d1500560098977002a257c1fb83fb07f20fd405687910f461e8422884530026256c4b78975149e36bc043878b0f12150c2c785eb0c1a1bb437886e912e63a7404184f3010a1f7c0848393071a0e8c4aa8277043a354c5e88cc50c9e1a1456187fc8213020c08780dd02122f4c678894d03fa179403581a0815b00544af83f707f60fe41fa80ac81ff031458040ad92be0f64009895b015a25340f180c518d6177c49b8931126a221440b88b511c2063c0c48b3d00c2058407f896f0b320dbc31286030112247a07fc96d0c36021c04686ff05aa255412287f3074637c475786f906721acc35b82e4815b256c4af875507b2110c08780ad12de07c42cc85d113c61da42f5892b126e24c43c5878f117a22143e788b50f6a2e9438c87170e221c6c37686f10dd2048c4aa839d1a82193c3e287bf07e60874118827700de01a41c9800d01fe020a091c9730746048c1c6896d0b5612b474e80dd0a8615c42ad849f090e136c4b4412387460d946f48eae815b256c4af875507b2004c087861b07e609844b6816505e60c74347839d063e1d9c49b888508ca24c445a858f15d6048c05680c7186d0c7637f895285e70fcc0c08955050e09141d180d106d1059630d8b0312ea1e2c3c48daf0c1a0592130c3f30c36004c2b28a4f0372021c3d3831f12a61d9c4ef8260851f1fcc3408972850f25544a88ae70746115c1b442618aca023436887070d1e06e64aa81b9045b040c34941b992aa25441d1836901b20d920b2c6f10dd207f404184f30bca01ac5cb4015802a004c4bb845308961e843d183f5002605941f381b8844f16fc4fa41b9879a056c4a6896f018a177c043818914422cf20b2c3f50302088a00ac01502ca06d61ee894c82cb059400a83dd07aa0fd40da81b387960b245bd83cd02da336472082fb188600344ad89e509e601bc46781b312ea2f744b480490f3106ce36681b2836b043c1fa801507aa0dac66c83dd08860d9c79189e5076905961fa801507ba088a093ca9914f227d200ac3f5002a078c0f88222816b0e644ad408d92de2dcc4b64087960601de527896c80871cbc113837c806b2c0c3c4401587ea059406285df002a0e541cc839d04c20f9c2ef80c5002626ec3b6873714aa0f2c0ad82c30312204c45a8b3d15ee32142c4859b12ee256c4b6895512de25a44a9860916ea12cc652844c802b0fd40b2803510fa00541798464806b031412f4015876e05942ef80c507ea004c12f887d08ca023400a8937102e06240c781b5010e2a5200ac01307ea059406283b7082e097c43e8465011a1ff42cd85df137629843b687350e6e1d4400a831d152a06d40dc83e70312049c1e5880f10260a3c1438035056602d445a822d09fe158200ac5df0eda0ff406283b707ea2954364815b0312204c45a85610f86228443a87d3083201dc0dc8127002a010a12fc5df1022097a046c401076e05942ef80c5011a0c743f1880b06ea24dc4988817116a06240c785b71d761582046c1650bbe03141fa826102ca26ec3a887370e6a177c3b684010d86177c3b683f5018a2134046808707ce29540c786c90796056c407881305662e9c3ff88b5024e15841b9865b092a08b220bc5df018a105c232887d131a268457b89ba882f177c0628417126e24c43e78817116a04c40c78563011a004428044178bbe03144dd876d15ee22ec3e788170262063c04680110a0a1f5a202c8030e6e33c20b2c3f502ca0e7417dc36712a905961fa816505f60bcc17b846510f621f443f88830ffe23841b38955066726844c682230b321744312864f0ed22ca45d2876d09f61cd43a8865b045905961fa8165066606f4111836f944623746b0433387ea0ccc2cc82228667004c1fa836712aa05941db8333152a05941fa836712aa0ccc03d8849076e0dd44958937126222143e788eb025604c4327837306de2bd4232828f052e292460c86c1057d0dd61fe848b085d0d9e29f84048667305c5548c4e82cb0f9c1fa80bf0182031c202895502ca06e40de82231ac2239444284650b32358446e89a10ba21db447287cf11b6278c39a875116520f2c09782b3051e0a1c27f822d87fa298440c898a844719344b7416580260fd405f840512aa031c06083b7085a2a5411185990b1e15542a58557066624dc498893511d6264403d87df1aa605944248c8b045a08e42734165817e10144aa80c7018226441db87e300f61f7c6a988d510162124645822d0c9618040b2872d10461f7c6a989ef04721b04331433387fa1da43b687510d9227ba111c42d00260fd405f840512aa031c06083b7089e24ac49b8931126a221447584650fc601ec3ef880b1092059411185db1322322c6a9822d0f9e0dd419984e684471f3c3ee88a90fc623543ef83b7082e238442180c701820d9c4c88c8b1aa612243128d610a5600fc097837501d2180c3a98545193e26fc25d82228913)) (q (ReplayFast.packedGroup 6 0x186c00a801305aa08ac074894d12be06c42f58879118a217c1bb824d031207b64b986ed1636397a0c4c01712da00542c782d5129a004c30d822b12be06c42f58c9b069e150c43c88bf131a0d4425f884f01d2231442f8377110a1e9c306808f010a1bfc0c480c70f7e24ec12d8bb7064e116a0d8c7a718ce1e1c3c586f1006e294a0c4c74d01d2163c2a1801510f2326c5e888c5117e0d441a7885f131a12fc1bb825b1259023e0418a531b9d005e047801702473a8400a895312de07c42e8845f13461db200bc609011e3a844a98975020e005c4b98b4712d2166c246868d193e197439a873b100a29942224017811e3a844ba810712a6182430d8017002a191c34089ff1b9219744b48237092a16842be8581093a037409185530eda24dc442845f08ba13e40f1831b12aa25345db83a307e620ac1b4823d043a2e82091c6810c8e041c32e84950922372411b89ff022a076c0f6812310f621f444089991342232c74483fd184e19b2091c405129a005422e84f906360ff44aa89b5126e0e8c1f987cf1d2a0da208ac01508be21f443f89a10ffe1b543b64107802a23c4475888512621222047c08f08a2005c00a896f0ad207c42e889a50f4625342ff845f0e721cd43a887530eaa17ac43d887d12be26344d0844b165210c454c83e9174a1db406384910cb60f2c37681b913160acc4b982511031023e00b87a7149e10c46c186f10da218246338e93002a25cc4af8e8d0c8e021429e8037129a078c062808f0b12166c259857d0b02190c31d8969093a0e141c38a11013e026458e89550d0a041c39985df12be1d544f281150d761b2416641158bbe1d543b58a15126e24c42488495102e23ac60c87d8820f1a142ef80c503c61d543238015031219a427988fd11ea16c444288171342116c0c78c930ed60c5c2828d30811f1e9c3048c671b061bc47468037129a177c74989730c8e1b44527808f0b4215f42c0849d01ba0e141c3811519e22c743fd873112aa26643428668811f031425589690b0e123406e85710ac500de0fe812305ea267a00bc03b12de182400b8565006e199c5a38ea112a6256c4ba89690b360054246868d193e041c43e889308be3ae404781db14b20dd42608931126604744c788b51b39041e4c688e91342100c5b34037802e3a84304801512a6256c4b989750d021d2c32380370b42160406e80b108be117475c81db125a0ff44958931132a23ac0d884950cb902c643d887d132a26841bd8739100900de4b9874b095625a42c389ff18a203744c388e6802f00ec4b780371d26360c20386d10c1200542ef895b12e625544bd801711fa162442f8c2b0b0100de2278d830de2043c74984070f4e293c30486ff0aca00dc2c4859b0b0225a40e785370d362a1404181070e5601540038a8119a500de4ad80b1006d113e4b7803b8076256a203c7a71b06293c378844f080e07f44a6444f8de218243d384ab0b0e073c041844f1299180636189e88bff279c22f45fb8ffa0dbe4c6825f818a36b20b4c96f0ba611440b4825f073a1e4406281e3002a110c3da844b06de1bfc43e87fd11ba17ac2308625012a0bbc4af843115321c5c2fd42ef818a31ac3aa8aef125624dc39f8863102e0efc64982ef109917ee06281e308a20e744aa8395071a03740948033145916de11083be84bf031400a879103c6117c43e89a102d231ac4af843104bd05a63c880c503c6005405a845f10fa16dc0b489748b6f1e9c22545b38dda1a5c5428e790e51167629d8ab48ae322cc08a456992de031400a844b10fa292a224c08308721bdc3c442cd85ca0acc16683bf043a219c43488eb0f9a05043ec41898eaa177c06281e3002a13b42858b3709ba1a6c24e8955122223f447a8885102e268422d8c9303121dac18b81610d820982043c0870b0d0a5e17783be802304c40c780110fb10a062c384cf095505a60f1801512b6177c3d0845f050221ec43e87390e5a1d443a98755132a20444d0837b0312100c07280e1194605a2043c4490b01005e4b980c503c6005400b855d116222ec4ca8999110a1f3c6bf845b052e04c201bc96d12b6257c1a685df12ea186c06281e3002a004c22180871b063a4c3788973002e10ec3a5855d038a22c445d8407132a1f3c4b48037026102c6058896d05ab150c0748cf0816309f42ef8975018a078c00a8565149e360c7498a530da225cc042874b002e33c42ae80e5116222ec4ca8999110a1f3c40b845b0262063c426801104b602c473582d51916222a00bc9730e96182400a873f0ad219ec25580dd002e16022b4c0150e7e161c06e867a85030a0422f45578eaa1da449888b51256218c02e8b7118221cfc1e081b70eb9152e2f58c9a89271d342494501838a10ea27fcafb0cd61ab43f64465986616b449280ac880f1e9c29b86091d3102b621c80ac80771e8c2328406806f00ec01b80b083eb05bc4c081f484571d3411544f98f4239a2203c599080d13d65528cd1177108ae3aa858f0a8603a41a6837b19362c2442b8865131a0efc11583c089cf191c58444658f46119225fcd5317f512ee4d4876683430c540d08ec10e4d12e622e831503422d22115c5b5036e1abc11585ff11a2354c607448f9e460972245c69b1311122622f845d03b60ff2232c01503e2269422f8739132d114e00a887b1256117460583fc88a3) (ReplayFast.packedGroup 6 0x21f447489a11a72197a046c9690dfe2c6c4b9874b04ae24ec323868510ae216c42e88e91192238432f866d0c4a1b2425088870a55022e1b584310366088a01bc03f0b363c8c00883d50886043c11b89e503ea3b3c10d896f01ba170c0f8803680ef00441ee894d07b2257c79183d5002a043c1228367086210cc529895b00d20ce449382eb05920f2435d819f034e07f404f85c316b214444b784510c1e1b3c3d180770d360aac63d827a80ef25a42d78087091a1604376869701ba19d4126837710ae26344d08b430ab501ae307858080771d9439a8e76806f3c743fe812e806b011c12380308023004c4bb8015088600441ca839d016a255401a8ea112a625d401b845112de1ed40f885d1139e24ac49b89351332221447084611ac627cc56883150bd61c0c4b4878b048a10e402a82a705620934135838712e60a0474e8dbc806f004401a89531d4202d41ce810f006e15942a1858f117201aa01bc61b002200d44ba89531d4202d41ca839d12aa37c44b68eaf0c1200ec218895f0eaa00dc4b485a100aa16042598387149900ee03e896d12ea3a846f88693011a1fcc1b281030da20a3c37c8bd7049213c435b803b12be1d5465f8315082d00ee48983cb07d205ea01bc59b0d1a1234402893111d622d442a8c9f194e153c2224035802202d41ce810f006a00dc01d816900d70bcc4a6403b80220e7401b896d006a25bc3d185d103e2114405a839512aa37c403584310872257c3aa89e30ed217ac49a878711c21bb431289730a3200ea035c39d12aa02d43c587f30bd63a746ed4037802200d41ce80b5072a25546f8810f1d5e177403e803702d225340358783010e0914226406b87e606e201bc011016a0e541ce89551be217744b986471d5e01f4042803512de1e8c2e881f108a21bfc00a810f00d610c44af875513c61da42f5892b126e24c449a878710c6266444288b511c21b442308ba50c4a0bbc28c8077017e021c2268b1d006e32941268387093a19c405e873313b1021e2d782a480ef1d543b48931116a24ac431855d0aae1cfc14b406b802202d41ca839d12aa37c4757803512de1e8c2e884510d261e2c2bb857b0bd624046b1896911ba12345944035816a0e541ce89551be21e9c056807d0a7a00d401d897304d616ca01dc58f0a8615941ca86670e9212b401b8969093e1a0c2468ac115e6048444884c0806f0d1c03e844d00aa167434d82491bad00d64aa80ad068e1e9c6f8803512da1824749808718ce00dc06e8103070e25344a88b1d03c603142ef82a712d200cc2cd848d011604a201ac7a700ed005e45e8d8880230044091861b0022005c00a810f1d4225d44b689530a86163c45c894d006a00ec035843112be1d544028937110a13e4179406b8fe6255427c887d13421d9c3aa822312bd00ee4a6801712da186c00a801312b63bdc11580e90e9a257c0588f23091e294c22e820d00d20c5421e8836806b00444a9801712da150c750858f117225d40838e9d12e6191c3408dc90cba125401a803b12be10c4326403b802a1d542298805136e24dc1aa8353110a13e40024035820e27fc4b48dc9046e1a04323865d002e25b42a1858f1172253430d80150026110c087895b1dee08ac074895f022a3c8c12e8a5303aa0ed429c833900d20b62008c011002e25ac00a810f12de15a40f885d1134a1e8c01d894d08be17fc3a887530eaa21ec43e887f110617ac4af898d14462ca43ff88e1153210c41f488ff174a031c24886ed19b20acc4c58973050e094419940118f4e005c087896d0a86163c0c4895b015a14f400886ed0f0e181c03580c5129a083401a867f0d2a0bcc254896908ca068433e848d007e170c126829d0986156a035c7a700221bb43c386070312256c056853d002e25b401a867f0d2e1a544aa84a912d2068433e821f007e093473888ba806b06244ad87a700221bb4056853d00fa0cbc39440118312256c056807f0f4e0044062894d006a319c01b4035802203144a680c712e6005c74e818912b602b429e808512da163c2a187a7002a043c2f58607006a1e14218895f0eaa01ac17981a101ce116c0ed811d022229c446288bf108631c448e829c81cf21ec43f88bd107a15bc089823c80d719fc342898912a900d605680c5129a083405f807d00fe25b42c785430c361bfc00980350dd213cc084806b0bca0e341ac81a8802325cc32380171d3a06244ad80ad00fe02144b6858f0a861e9c0738c670f1600dc218894d12be078c2ef825f0eaa2bc445888bb0d9226dc3e7881706a60042073c9730c8e005c74e818912b602b403e807f12da163c2a186ff0026181c07386d10dd21e142798109071a0e4c1ac83a3049a3bfc4aa81650d0a25343358d3d04bd039e00b896d12e617ac18e89690c0e191c74e818912b602b429e80850b1e150c3d380150f1210c44af87550916255434281a101ce33c45388bd1118a22fc0ed888510d626346388c6f1ca212e459e84fd0f8e1efc2e5875f108e229c6d8882481cf1a1400a81b108b6078c08b80e71176210c618823c81cf039c07186850eaa163c2a18b3d140a13f42e58495047a20e441d886311f231c43de8cc505720f0a11ecc2f053a095466241b181ce038c34287550c8e163c2a1887b10fa218c4cc898d18e2394412f8b3d198a172c12a88470cd5062600b896d0b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x85c4b74201840225ba101c20312dd1816302896e8bc7178c4b746358c6a25ba10ac21512dd168e2d1896e8b4316844b745a78b4e25ba31bc63712dd18e631c896e8c6318c44b7453d8a7a25ba29cc53912dd14de29b896e8c5718ac4b7460b8c1625ba317c62f12dd1836306896e8c0f181c4b746098c1225ba314c62912dd14ce299896e8bcb17944b7475d8f4e25ba104c20912dd18b6316896e8e671eb44b746338c6625ba391c7ab12dd083e107896e8e43129c22544e9881a13a233ec3e30cf91c6629785dc8e2f0ebc5ec46bf867e0ebc3d486be82773b14133813b14191c3645b8735131e0b32381c48d0ac21cec16646fd866e0fb44ce46f983860e3237bc4a71a391bce1d586ef81ea2902376c05111111b9e34d8db885cb2ab417246e5848209942458d8c8dc3099408e46d58012002c06d8b068da709941564249869a0922363c21117691afe4e4847d042228ea2b6cdd10a2e2a0c2b646b784221412357c3a50d622cbc1c646ab886e1e22110c22100091aa61cb84f88d4b0e6c4b3469f8bbe2f9412f41ff83fe2a0a34ec4a7057110ee21b8786814f1e243c38723014e074c5298303087210ea34cca1707991a5e59784828d2b0ecc2388391141514962928a588d270eac13582ac860311fc18081c315211a2e2c78b248cfb0d6415281ff15c10b3e00582c5032e2fca0c9c3eb0a121444037816d03262b8474182eb130a0b0c16780828cf717d460286208cf30eb424246778bd61dfa33acaf70ed5078e39c873f15e105262e8879f0d1a123436181490e6e1cec0f1466787c2257a01bc667006d0bbe33382ee885f199c2174115822a25ca088c11112e506ce33381b2855b0ab44b9411d823a25ca339ce8712e51126224897289d313a44b94283850625ca2c8c59112e519c65c889728cd3365c4b9464d93d625ca313ccc912e517ee3338e9c8bbb3a444b945d59d3e25ca2e3ce8f12e516ce7588972826f04dc4b945ab8cce38aa2c2c58512e516766f989728b07296c4b945778cce38722b8c9cd12e515be6d989728adb22744b94569970e25ca2abcd8f12e5146e6c589728a2f36044b9450f97be25ca282cccb12e513f664c8972898731744b944bf925e25ca25ccb4d12e512ce58d8972895b289c4b9426f84de25ca139c27312e509a6134897284cb09944b9427184e225ca253c4a712e512ae377897289371bdc4b944938de625ca247c6e712e509ae135897289171a5c4b944898d3225ca232c6670d3d118e34a897284f7199c13d42798cce09e213bc66704ed116e33386f888a719f44b944518cee25ca227c67512e5112e33c8972887b19cc4b944378dda25ca20bc6670959103e33386fc880f199c34e44058cce12aa201c3ef0351052624685970f3e174468f81490ab50ff61f08a06876b172c21642bb8f7e0aea0f7c1ef0c490aee43783de817302e415d439391da20121c2c52706430c84386403b926a23bc01d43758ba2289209fcec5027e28321b3c5a516550d66242847f067a285a02ec75300b90d1e23f848503230d2450b412f9b0a04bc161819105cd0cce3a985c70ec90c9e2098bb280430084054431d8eb627c218dc6e5121617bc2fa8b9d113e175431281ef0f91075e07281d702550bee2e98a1e85eb12543df41f5890a11fc2128a0a810f22d40fa4037871a04145ba8a0b08f6085c5be8a9b158e05ec11384ed010e00dc17542f3819e2cea177c3a5001603d45e5838c85b323ac16642d5878226f43b342d1920a0af2166c6c30d1a1972071c56f0ada038c416429f83de00e43128095053d0ab602b869905590aee2df8adc805300a4287849a857303dc2c142ab884e02ea152c48508fa084450b4297893e13d2147c6bf1a9239944f7892305750a1e09980b719a90a06703885684bb0c8414e425b8eb6316210dc64704ae086a12ac5df0eca24d406289ab0ac50946323848d0d222b3454f42498eaa26da021c795008508f61a68c291cb1088e34589408437229442f837c841b0f3416883d283fb05cc0cf408f94a6023c3c581cd079907d646f8018824717ec09141d181720f32021c5d10e8e1d3c2f8854303a203a43e58879082a104c0f788c5117e1f7c42f898d190a031c02141f190da0f7a0f1cadf0ec9076e3a886c10ec906e64c689a1171106ce1e5842f0f1106c629d8728834f107471141a18da6146a0c4c7a11a92117422f81d9124505a650b8e3e82cb0b2447182e6825f0fac6c282c31c99048e06285168243103c1df82f90eed047634b8e86822f098c78841158d2e2302088c2691d6504261fb8c5a820f0fcc63c406384263b1403140e787420e2a056c75512bd02363d183f71616268c52540118022005600989768023004400a839d016a0f7466d843105f5022e1188069010501de1338437072500de22686ce802b00441ea80150886043c1ee83d9129a257c791808b006e01dc1da89e502de336405e8435021501de4b6858f0a86256c4a68f23032e043c1228367086610d4529810b00d20ce449382eb05920f240d380bd033e170c288800d03fa027c36780310b56121c24c89010ab6127424988b0806f110c00883d507ba25341ec895f0116256c7918015021e159403b8955076a08dc4f2803702de33640fa8ecf04360f44529896f08a203742e18447010a07c43d1808d12ea254c18f868f08c6) (q (ReplayFast.packedGroup 6 0xce4153824d04d6225447a898d0bbe156a19cc0f912c2004c4bb83ab1d92290a03bc95500ee015c2b280f912c2004c4bb82e51112084c02885a9106501de4aa824512aa03e44b0801312ee1bcc44482e501ea01dc0fc894d04260eac2e980570a86257c1eb856512c609ac2fd8a2b015611344ba87a50c8e21343aa80c91bde26fc1a9800485cb045c07c8961002625dc1d582e501ea222402880cf029d045e07c8961002625dc1d586ed022d0b960068393001a091c02580f912c2004c4bb83ab1112293419c8bd9006a0f9c172439381f22584009897711120eac19c80671bd6284c26a8034822f002c131811687230e942d18f1687130e9478a4331874a3b2400a41578ba6162c2a181eb0f460dd40a38b01153a24d400d80c30bda2384606898a828f1e8c63e837481af1cf439a83c081770ef439c83c280af25b407e80570b4a02ec202826b198d02ee4b680bb0756035c4e08267019e0e2206bc96d01fa0eac50d800d12da03f42c3804b017617ac4b680570b120cc41c883ab01fa286c0098977148210e44af8eb5129a1d5454e405781ae25b41d5805701fa3c5c0a38a1b1066003206bc96d0756035c78b4057817625b407e83ab02ae015c0288aa704ce09ac22a8082866302ec4b680fd0756168c553826704d60e4c5078083066211560e9840516dd0e4e028821302ad02ee05d896c85cb0b9424c439181f225821c4c3ab1e2e168c07e8455017a380c0e585bf09b629040be42e589de143403682e4870f1a0432387a10d861d541c9865c806b035c01a4117911223ec5c08117001900d603380348657168c37c42a386563b5a0fac42f0f1d04fe0258de681f309f407c86af12a104ee32386831bf903e609f83ab027607d407c814f04c63ba209fc1f5027604fc1d5805105461a5a198c0570b4e055a07cc1f504ce04fc07c41f5827e04ec0fa83ab107e282c233839081f303e41c38a97010504ee198813a827f04fc1c4826304ce3ba476283ab0d8e2a2c0a9438987561a541538051165e28d20a1c73312e904fe1d5814300ae04fc34a82a6827f050c02b813f0756099c131838901ea03e409c800d0106383426b806700610e2613183ab1dd2053a0a1c3ab02862cbc2388051054e098c1c38ee90d61050e0a183ab157a16a20a1c6690756168c391873312d225b44bb8975093e1d3c34386d910aa050c126866f01ba0e320a1c3ab0d2a0e240a182a690ab1e4433483ab07ea2cbc2388ad700a23662427c5bb0c2906e62ef81b8909b257c4b68755160119a61d5826b0cd2213415380510a0921363578ca4908f1e4c4bb483f87560a9c09d80510d2d08061098201010514063c3878b0872294c1888500840b084c29c8642819b0fac0668cd914a610cc21a820514f520de132872086630cc4762482f905e18821f4c5c307d120d64fb882f8126187a2f4c3a7068a17a4399847c8bd31ccc2f446d587da1a9c12283ad0daa098c50d813501f23c42416c4130eed20ae34c8175010508a64d081db11d2206436484eb1142262c42488230452093c17bc2bf05ee0de2412c0c9092a0c8c0a048238f7e319411c834f049e1fa240cc1db18321d9439a865d028212444c54813942e1202408c23b175102c605886a884bb00e412e480b965e2ce470a48078e6632ca380c5190e023482401c53919ad018e1b380fd00c6283a357c0cf01ea1aba22ac0f5019a3adc22a808287d30fa458f47ff99ca35043e2831707fe11723fbc7890a7a10e23fac6e918ce18343d641c587420f845f88dd3038a2a0a3f9c60708751fc621d85170c291fb63dc86248fc7080c30586428faf18fc28486428bd32cbc10b81f48a17142c2f443a3848a0e8c135848b06760aa23e9c3d9069a0fdc27cc39715b613e23e6c203042e2b8451d847c8f970bac171809914611ef606a8ab68f6b3c9c17344ed89da13c436747b3894e2cca3d7c5a10c7517262e487b88cfb0ebc33e435988360f9c1d0835908fa071457047ad865e1c9a3d5c203042e020a106ca43086a1e3c0e6820c820f082c08343a981fa0ea410a81570c2f014c5978abc89b716fc30b40238a6e118c2d084a70636136c32284e31662008a18dc733042e080c18d47a7842e0d2424042778a8616342ae422f845e09da3cec217165d1e6e420837d12ba251a336c73d06e219b23ccc53909b91e160cb8c3b08f61094597806905c20b1c36784ed0a221e123cbc47f090a1094570478582fe06923bec6090b4615f20d0c60311a6234444688cd094206823bcc539042e190a120c3a30482098c45188fb165e282c02a82a689b7129c2d084da8aeb03742ba47738742311a37cc60916dd13fe30487868637020c54184ab0e510b563ca831a8007000c27f428f8f420a3a0c4c3dd031108f61cd823c80870464021421b8e96086a077c74b01dd00ee361803a835f1d5416a41218eb60482093c431024d06b60d781ac864f1d1c19343b38e8e29b209dc3b3027507160e286f88d8f0ecc363469d8b4a1a7212dc74704b50c763a3831c83eb0e9c0fa42fd8f260bf2031c07f00c51dc63a189768c37186c3d745a98c3616a22d7c61b0b5d086630d82188bcf186c2f3475f8c361ed22a0c61b0a81185e30d86168c2b186c30a46438c8625ba31ec63d12dd1906320896e8c7f18fc4b7463b8c7625ba322c64512dd084e109896e842f) (ReplayFast.packedGroup 6 0x24f44c6801312c225d43a787330f2225a42ec80ed12da12b406485890ac503b63a385f10ace03b441a8e96844b253429f8ece82d715e44bb801312c21a3c4ba874f0e661e4434889690e8e0a2433f8257049e094c126895f069a1034112816b0b8616fc32886c10d92146c44f88a704b620344258945127a0af442f886b10520f1c53180b318e9146e1a687470bde0c7449e854510510896206874716160f6c4958863127208920b5c01312c20fb44af87330f220cfc12b824d129a1c844b68c8d1292116406a82070f7a113c28d89e505be068c255816b011516fe3a7801312c21e443998765125624e43d8877712da1b442538450891f123c279459f81d2163c6558b3c8b0b0f8c10785e302e6069403486988af728244e28bc88af3095c33f824d0d1e19cc4ba422384ae1a3c1cd881104ba191c07086c31832197457a87b706321b6c45482230e0e1c243cf8c1e87571a3c1d54183830626ba2bbc58b103d149610086428a430d342068a6e8a1f294c3c744f98a7218f2274ce49105e1f7a26dc75b081a259c4e5877e89af17443b244d58e8e105460d89911a9d0b66246874f0f261b0c68f87650e760b64498449f8d22166c246898d11d2394424f44c9807e1a442cd848d112e1314449898d11d23944133449f84ce156a166c749093e22f44cc8cbb122d046e2468543131a23a410f855b02360b3406380c10bb63192233c6e90fee119a25cc03f0d1a166c5bf85250989120e49f89310e8e10343c98b510eca17ac2e1863e88d316342a1848d0ab61c3468f44678d961fd222ac87b10fa26544d08ddc885b0fac0fc80690fd50ff63ef823b0f750f0e2ec83c285e31e8427c86a90e720bc443e43fb88720e2a1ebc43305860f9c1e543c383d627a21ccc4e309ca127425384871772191c1cc43bd8d1e10cc3c486d109360eae479897a874f1bc4394830386061e220d3c3e3034d0cce2e8898d11d226845d2833310310e8e453821d0f8d0e4e721893c871f191c246849114e507ce0ef81f30fbd0d9e2e2855a854f1ba41538c6686cb054c70f8154867313243504325806e256a180c75b09d10b962f580dd0b090b6e22383ca81cb077420a80e485a316fc0e6861481cb03941d985f5037d08961a6825b024229bc356822505a10aee0e684da855f076c3b286c9114d047e2f98d3f0fbe1d4408f42a78f12074c30a42a3886e1e3a135c7510ea62282133c73b0a8e098e2cf824a84b30d3c15d40958e0e025438242418bd618f211fc4a1177108b601484e483eb3ab41b341b78e6611fc0db847c83930c0423e41c38386020a0dbc2031505025604a832483431d7425c412784e2118c39040ff891220da07cc75d0d55028e5d78cbd1929015e2a1858b0be2143a023c3f5081a199c23d403792aa09140518955047e011c07f897704c6093402b8035129203e44b6803712be0a8c1f685e9048e25d207cc3ed12ee1d3c2f48b0712ea254c423869f08ad011e07f897712aa08fc13180a3074e00d4023896d048a12c41ea82a312be106c708404781fe25dc01b895f12aa028c02b8771047e098c1268035129209143ca83a7101601f415185d1152624ac49c8047001a0d941fa8241162e25d42f58259080a380a023c2a30f2a1744549893511c224c445a892b1272266443185990eb602140238e0d054e19fc05f845716e234b417d873f0e7630440908ed90cd500de4aa80a3074e202c11f826701f2015c01a841b07c23404116847b12a2026401b40ff92aa08fc131826701460e9c07c8057006a25243b7842704d603fc0db81c90aca08b41b28951008e383433f81f50f221ea43c089750342257c1f08d01024e0ff20d0c2a303420dd2151c3d507b6115c58341f5884e1bf20e4c0ff00fa0a8a07fc0a312aa109c07c83a7047e099c1358c47006a25240418eaf038607244b6848308f60ff43c883d507de257c4a6875501fd06de0518955084e06dc3d486fc836f01f4051805712aa109c07c83a7047e099c135876f04c600d44a481f50546159411683650aee2544706867f036e0f545838e4f08ae0f6c4af41b78ba225d43cf83a70342254c3b641a18ba216643cf892b126e24c449a8999102e22d447082a7017e115c57c842d03ca34b4648873107f6175c0db81a0854f24c445a8937102e166457f894d018a07945fc42a3814625541d38c47006a2f4c353426b8e461eac24142479b7e0bf2120c3f5084e2f144bb423f92aa09140518955074e03e401a82a7047e1a9c1d38ba1003e036c4e08bd4847f028c4aa80f9006a00241d382a70552090402d809f012e002c1d383ed0daa33fc175871d0f09045e19b895481f3255419b80a3806a01da02bc03500ae01de4a4801112c1015e02b8955006a09ac03b8b2f01cd01de37f8077091225a419b83a704d6252403f8b81071e0e2c21380f913820034526823f1012027c04b80a3046a1bec229857b0af2045c16d8b350d9e186c288863c822f1bfc4d882eb129a0f5423489530a42190a07cc3a704d62f543534077866e0e9c1358e19055e27041c58b2f00aa12a4225405792aa0e8c4ba403592aa0eac08b8077001a091c02b80f9006a25d207cc33b0dcd00d608b800d048e015c34983ab01f22584009897711122f6401a83d507ce121c1c3895e80af25a4123804b05ca0eac15181f9129a015c2a1858d091a))) (q (q (ReplayFast.packedGroup 6 0x8c5f3896d0a861bd44ad8007069a10341cd816b16120a3c144c4a30c960a22147c58f0a86043c3cd8b0910ae263414746f58742201a182c74f0da21d1c188830508f6011c1ea8777147a1d9a379c3e307951bb63bd80cf01ee2cfc15d80bc8c0b168430286428dd71dac54389668dd30e843998bf10f3a06da225c69112d10d9607b8364830b0fc419f8185135a2cba16dc44b0e420fd416d46e787c20a9236dca01066e2ab4170420987d608240a541bd877e0f0415e816103791b56346897707ea03e2363c6ff0e661a3458146b78e561c9c23284aa8d6318143d7438b84ca08d20e1c38b071a09cc0e146af8c162a3a356c7ab0c721baa34bc491092a23e2181c6f106061c9a34ac5e30bca13ca155c2ab0d271a344bb42ab80fe0aac3148a5319851a36009896085571bd428741678e9e0d342068c570eb2059c40682ae80c70aac031468b817e0354562894c8c2f020c13683fa8abf1d7432144eb9af623744ed41a18a6e0682200c7f312ed0a3e39d86530abd06f6275884880c7185c0314095837a02520c4c87f12623ae4732828f08020622133cc491c1d08ee474898d0ba216142ad823b04cd083e107894c8d0f1ccc3d580ec8cdf106c70d85ab07950a9639982a5036d19b629e87ac8cd3021428744e58e4608542724667817e15641b482371ca90bce1d282f283270f7c0b2c873114d034e4a4895f040e065c0a580d30cc60034037819f02e6064c27986cb02c9198e0b78ced033e01a40398a1711ae13ca0a5c19701a62c7c0a546518d8620144768e768c7b1adc48d41f183e2306a296c08d12b5140e474898d1ca2159c12544038c8a190430285ac8127024c2964347841e100a152ca17042e0d1a090c18f011214ac0908ad884d7140c71b826a83230f840c841ff8d9212442ed8d7d0cc506460ff8191054907fe23f81ff054907ce3aa87a3097606bc62a81f2845b08b405444e3810618342808642837f18340df420580a608142718609082d07763df81dd0f890a9e27882a68c47151c061855c810f021c59e438f892a0e3a30ec1eb0bb2269c52546018afe026c17445e9863e1802166c5430c8e12341668c808447088c1be45c5893a2dfa2dfc7930d861a7a25cc48d0971167e2bf895e848f09fc1234593954a24ec06e8b9b0cd916162e8898d11d22d847254579869a0fdc73e88448adb13541bb456781822c3a293cc7f0ed5149670b8dc48123149c38580910c45146e3ab8c4a89cb0ebc63b4329842a0ebc403407b80f60ca2225c4a7089615a412686d110a11156597847c882b0d344db43e98a6e118c18d43c78f462ffa1bac7a306e90ece3ae860908750dee231856886e726844c68491164e20021b0c3dd0bb2292c3d18454862714ec02984e4837f14dc29241ad927226542fa841518e60ecc0d681be85831ea42b6428b81d2354c30e42899aa6222a076c33f07c61202015c8b301d2163c096401987ea1034333847c800f006434789750af225dc00989610d2225a414582890cfe095c126827d005603b41608949000e0d82160c3af19663b14255844e800f001c4bb895f0eb610341a6801312c20fb419f874706d6043c5728859127e0b0422886d10efe17ac2f88537063612043208b5d1a32016426f42c18e8e12740b540ed8af2095c33f828905161a3c4ba869112d20064015824d13ca25dc4af840d069a004c4b0874701da003411a8721058225b4225849d02d625241d78ec5196505ae2a180e915ca163c52f40ed92be0d341f6871712920d840748ae510ba230c225849d0d1502ce590800c805725dc00989610cfa25242ce833f005614dc39586cd09e616144a680230bbe03142cf896c805725dc126801312c219f41b940198d1e25d42bc89770026258419f869112d21d1c14582890cfe095c12687910e6605ac2ce83e3062600ac4a680ed016616c42f7801909e6011c23d8b51142e24f40368545131a241c5e6894881db25dc00989610e660cfc239897700262584076837386e62522059c2890af225dc347897500262584399824d04ae19fc3a3869112d205ac015894d06260f8c3a78791067e0a2c1298019008e11ec2df8a170d821b24059808517623b7a00cc79112ee004c4b083af12920794390896d0b2603a46b3801886e7010c1b0c72112d908962bf83e313ca0bac1718225001a0b0c1b4807100ce11bc279808302ee2952112c9e50afe0bac012800c8057004c4b083e30b3a0cfc0cb822506c200bc279817306e6003403782eb0056067a1b9c3e319b2107c20e8f2314f500be1f18073005e034476d402f867e0f8c5588073032e0034017802b19ba064c0cf43618026258418983e30b3a1aec36685bf09e60fd4720422587c60cfc11243138ba21cca112c12f1b0a11cc3888312816724f44d0857912ee004c4b0816b07c60edc34789750e9e1ccc3c8833f0e8e093c35d86510cb21b0436488a710e602cc41483511316003c2bf800d044a25341ef853f025e0fa45494225927a26342ec836081db0f8c1d7822508f502ce2bc89770d1e1a440b586510cb2004c4b089750d821b2405988cd128a217c399833f0e8e0a2439f837b183603b44a483af008e08960d38ec481db25143e782890b32391a059c93d0e9e1d1c12b824f04a603741b98371105202cc4c5800f01da25340cb8225001903b606e894311c2) (ReplayFast.packedGroup 6 0x5f400b84f1155a255a045c74d069a214a040c87f0b4e17443d187690ea2352c3b6801312ee00bc4af89fb0b1212bc3618e3712a6229c4668877115601e44a689ad1d960fac529895b154239045b68d4319ca350418b826080f3237c43f81eb13b618942f9852b00f235043e88397083100be1ec8374805b14442f34017802a1f942e3808b0b4e16944fd85890bbe00bc00a87e5086e00b4257867f04fa132c08387a912c2048405380170a1e02044af4121802a1ea44b081eb0f22150c2ef84370dfe19fc04283410e4a1aec3b68cb7126e24c44998935110a22d4470855b0aba188c4ed897909ee03242f987b90a561d4445688a90f7e1f7432582b7062e209c17f8460820f10dc39485dd062a1aec08383490f1225841fa81eb0f46299a083c517074e020a045c02f0fca00b400a867f04fa022c08384a70d3a1384026800c820f00b43f2867f04fa0054017808b0626041c00b843b002a1f9421b867f04fa00b4017808b0626041c00b850f12be1bfc3b78b030f522584040c0f1074a189a00bc96d086e1bfc3b785eb02421e4458187a90b1618544b08a9d01020cc44ed872d04ea236c00b845082431fc40d0860d065d041e2ef8015086e19fc16089610ad225b405387f30a2e1aac21d87a303d6162c22483f50bd62a842ff40a792da005421b86ff0ede19fc581858b014e0a8c2878439020b257c078c95b15420232053c1eb0f22177c2f582d10f0618444ed89e30106236c3968755117a257c68b83d3093a0c1c228408b886e1bfc257876f090e0b044b0808b020a16c40538791160603c42b4896c81e307ac2ef85430b16156c5948147116a23744af893113b618944dd876d0bd61d4427d80f0814f25842ef84370fe63afc053843b0f4625b435d85eb0b1613aa082c2c112c2121c21b81810a1613cc2ab84bf12da131c08282a70d561ca45088644820b150c2ef86ff0ede2c0c2c581470b3a257a078c6690f71022e1608961090e3ba421b86ff0ede14bc2868497001a1c64392869d0f222c0c18a896d020a349407a8388805f00543f2867f0ce609bc0178961075e1ea47628c76805f005433f87e50ce609bc0c0802f0f221e8c3f985370b4e08042ee80f10c8900be3f28015086e130c550802d0cfe15a44b6867304de256c01786bb0cb2022c18a832f020a1b1c2d381be820b177c2c581eb16522782045c1a10afe02344af402f802a10dc2618aa10bbe19fc2b4896d12b608743b689371262221445a802f062a0a440d0858b0ffe343c31182f4805f110c1e186d508b900b600a83d507ba258435f87e4802b19fc4bb801508962584347868512ea00b44a4802f129a022c3c886c70ba61d3c082895f0c7a041c090896d0a8617c42c580571162236c0c141218b3a0cfc34e837b0e220892083c95b0e8e1d3c2578769096224ac4b6877b127215c2082c68f12ea022c3638791005e253401689490d0a112c257897707b62c2c258892b12da1dec4ca89391a56256c003831d05ca0e02045c01512c200b44a483af005e253434789750d0a112c4bb80d312be0f6c04584a712da12c41f4880681a70ebc0c8408b802a25843478975005a25241d78cb3002a2584342868f12ea00b44a483af0cfe3b141f6833508fa12ac1868450805f00544b083f1005e257c016894904fa1a3c4ba8685002a258422589770cfe022c3c886c7030a256c22c89e50b221a7424e857b12d9022e0168949002a2584103868f12ea0cfc1d78484805f00b400a89610d1e25d41db83e501a500b634789750d0a00544b0844b01160f84016859d005e05cc0828698805f0cfc76184f3025e00ba082c1810a7e065c1f0820b020e2d6c331856a805b09f433f8977002a112c342868f12ea022c016895b0736001c4b0894d020a0484147896d02461ccc1f480ec851f1a3c4ba8685002a258422584a7051e008e3998022851f25dc00a868f12ea022c33f844b0d0a00b44ad839b0e9e253406284af0b3217440f2879502621b0436482558cb2392c45d88b50f9e237c60e85c905f504c60f28599018a095472184870ffa23740988de305f504864a680c50e8e0fd450b846f08d614ec39587290d761b44090896d004616642e8874f0f2a0e4c3bb412181d20ddc1b78856820b25344ad83e1021e0a94091896d094e0484147841d02090a3e1f082a5020a01fc0408335043211ea090cbc70b220da2082c2750e4100b64b083e107421ba420d8a371c3617443ca827304e204844a681e5018a021c4b684a7020a3a8c29d80491da200b426f412192c2106c1d083e11a022974541408b8d1e25d4342801512c2112c25789770cfe257c14785d105aa256c1d08121129a0fbc2a78bf10bea0fd4212842308e2022c4b687b1127a250c4c688c311c2323a045c3ef0742153c5f885570ad21c4404545f587420cfc23d454f9b0a082c21181c282431e542cc875b16162bbc65a81e507b6031449589370e7e1cc432c849113c6218c49c88171bea17d409042d58d1e0a3c2e8859912be1a144bb80070736210442b885d10b226344d088e1127e059c2b186590f2a36820b3c9a1131a2194206834d0e8e16643ad80c5018e030432988290a9e1e5458b8c0104b6076c0b382f905a91bd63ca82ae8ca71cec32586490ca61f1c5e0855a851f25dc4af875b0d1e25d4342801512c2112c257873307d2)) (q (ReplayFast.packedGroup 6 0x1e542bb861f105e24f44d083731042076c3dc40f5917a270c46d893f0aed02062b286ec807b3ba400b895b12d202044b083ed06521afc19f86a70e2e0da44bb8955001a08dc3a3844b0f2a1d3c24685d10b2e2d543fc889311ba24f436086c90cf615dc4b680f7017a0aec2c3849d16fe00f4019814f03aa3b1460982ed13dd02064b48ee9002e256c221801312ee02044aa8bc3089603d420280f9129a0f7407e895f07ce0da42ef823702760944473899913ba2ee44b684b70efa2c643d1873717fd03f6009897712b60d341fb80f1052e00d207cc01312ee005c4ad8a39046e279409d80cd11ce2e4c4af40f5802625dc00b80f5129a28e44f280cd012e257c3d183d90eaa2ffa07ac01312ee0f7405383e706d2177c246823701921e8c5ff85970e6a1cdc67940c98b3a10dc363808f0fe614d427940a792be03c404bc01312ee1b1c22180288103004c4bb8ee9002e256c25e8245067625341b483e712be018c08e8115091609a42548a2d027e0144006808301ee184c05e81cb0545018e2ef801312ee25a4202868300a61b1c3be812112d9014e34186470e961d5424685df07ba1e8c0f583750b2e37dc64f8a69125624d436086c910c6266447088a714ae3644700815d0f9100d63be896c805303e41d985171a1607b200bc0a712be005c06a8ee9012e25342ef80bf074a00d4031802901ea0ca44bb801512ea254c3c982fd125624c449c88b511d61c0c36289690b4e0ea44b68be717fa013409b850507ea02145a8851b16c9013617e893111d62b8c1238dc88053018c053895f0eaa005c06a8ee90486025c4a685df006a09f41d2868d12c225dc1988617010a01fc109804d010231ac3b587911d421aec29e832f0e5611942d3805303ea241c20b80290f31020601a8685074a3ba430b821300fe03544a6821d017e24ac4988999116a23ac4128081049a032425785a700a607d466f841710061582064c969080a09dc195896c810302fc1d28aa7198e25b420b81350272150c10f8561100625a2026c7550bbe087405f803504e204dc026823507ea25d4750895305661a3c18f8805197e24ac4988863116a23ac1df80bb104a1b141aa816102ba1b5a031c0a712be1d5400b80d51dd2025c05f83a500c619c407e813312da2c0425887910f4625dc63b896080c7005c06a809701020e9406480f512ee1dc4258806312d903d61f683a51d921dcc2138ae1026611ea064c0350d0a005c06a8ee9012e020425780a712be1d544a685df043a02fc1d2868d12c225dc19887a303d60dd430b8b01125624dc498808512da266440b88b511d62a9c412824d0fb2337c2488560814f08cc218841b0d25025e4a6803504fa0e941ea83dd07b625844af866f0c79020600b89690d1622d449888b7131e22ec40b814912ea00d422580d5129a177c774821d017e0e9452289771d92185c1978085009a191c4ff81410d761b242bf895f161600bc3ec879112c2075463b404d8ce209c407e81ec802f013401a83a501021a344b089770662189c04b83d507e60f9c4a6895f0bbe1d5405380170186112c4b4848d0b1a329c35d86c312a62c0c21b866c8187169c08040178a861d542ef868d12ee258401a858b0f460dd458081eb153a051c5ff8937126224d406180c90bd617b42488969110a23ac4708c65002e189204bc0810d1a25dc4b083a506d2279407a80bd12961bbc1c4815b07ea257c3aa83d9014e025c4b485a706ea24ac498886301ae041a04bc08112c21a344bb83a506d22794377895f0eaa0f640538565009a03d41c485890c4e01fc01a84af091a1a442d4821305e6025c050812f194e170c2ef815783522532097c9770d761b0c4a982311606119a040c04d074a00d428283ed067a08441b4847b090a246c11b89e5084e257c07a80bd05e600543aa83890066014c04b858912d202044b683910ba22d5415d88930b8a161a040c9690b121e442b285430b520ca4319834712ea3b8c4a6404d806a09f41d2804d07da0da417789e4809b00d4342827d074a1a344b0897705de279451c8369129a0f541f385df12be1d54053804d12621dac3b483750d76254c3c8812112d2020429b81010606138a090c58d0599029e1d2803512da3c5c1c883c70ef5013645a83a5006a09f417789e5147225342ef8543009a25a4246858d0ab501362b284170e9223dc47583a5006a09f4346897705de279451c894d0bbe0da41f383d512c20cc43428647020e029c08080830c2e0fec006824d19c201343358b030d860c7c380879115d10406029821302b1029e01a86850aca17ec1d28107095e257c3aa88eb138622d42a181410ba2162c429855b014e0d4c1aa8491071228e41b487bf01ba25341ea83ed14e225842f985ed0f4607ac0178157126e1b044428817020232da083c4af12be1d542b288eb116a16242d385430ba2022c57c855b12b602fc00d8035074a12440538a3906d225341ea83ed018612c44b089770f4607ac0178a9d125624dc49a85eb0be617b4442881711c2189400b85fb0d0a214c60187bf020304043e880890776062a080c10107f21f1200bc96103d61e8c1d28035095e005c313808502020fd43c582a30ebd040622f8461063e0a3408087b8814f00d413e83a5048627941b180f505de258c05e894b04e6072c0418ead05e63ad46d48099129a) (ReplayFast.packedGroup 6 0xb3c19b84ed0afd00260048ee9002a25d400b895b00160f541b48bd912a608dc12289e512aa00f44af875507b60f644a689610052012c02886a10b2212a42d1836480a313944bb820706d21a7406185a702a62d1408680830346067c182869505ae396a025c68f0156043c0a485d109ae25a401d89310d3a26ac475896d0a9a30642a1858b0f6e032c2ae403d87aa0da44f2801512ea00d4014801a806b1a344b0897707ba03e200dc36913ca08dc00a895312ea19f40d3882b1d8a01f419e847b14f610844a689770c36177c3a780c30eca382c4b4400b80123ba400a8975002e256c00583ed0d4e1c5c1b48955001a254c11b80290036257c33e81a710563b1419e847b084225dc30d874f0186253c4b4402987da1e443cf88470f9a31da00dc75501561a3c3288805129e1cbc39d864b0c9224ac498896910c622f4475869d0a9a19944b687c70d2e223c251801b02b616d42ba80bc80370d3406b83c508122e62005c0091dd200544ba801712b61a344b089771d42254c00d8955097a0914141894d12be177c1a683f7001606bc006815b017a03dc079896d0222290c041846900a225a424482b0803700544b08ea10d1a25dc4ba801712b62b2c18f868f1546257c1f38369046e279405580cd129a177c0c485e9107a23ac0ec81e7053215344c8400b802e256c1fb8755001e005475080091dd225d4635892b126e218c4428a57077e1aa40af8955001625a4110894e8017012c244813f062a290c2308d9303d6169a004c2431472253400a800b12be0f6c3aa801712b60d344ba89530bbe1dac495893710c6221400483ed12c201ac01e83bf12aa0acc1c54009848628e44a680150016257c1ed87550bbe254c3b5893111d622d449b888512ea005c4ad8369017e1c0c4b4800912c200f436989548013090c1b480bf003628e44a680150016257c1ed87550bbe254c3b58931116a25d4475870312d224ac4318009002e256c014879f160225b43bd84a7095a15f409980fb08f612146d28783088100a651c821509ca11ec4bb8b5d0a420acc50c401b848628e44a680150016257c1ed87550bbe254c3b58931116a25d4475870312d224cc4658937110a24ac4318995043a005c4ad8315003608d4126826512aa1a3c2a680290b4e00f44b084e512ee211c01a8cc0807b01ac3544035862a005c4ad8ae109ca1abc4bb896d0702148435e86dd01d62e62014c96907b61d543cf80f1160225844b6877b15c203ec256401b848628e44a680150016257c1ed87550bbe254c3b58933119624c4475892b10c6005c4ad834d043a25d415982c7155a14841df83c5055a25dc1fb815f12aa2584347854d09ca1efc3cf8a7d0815002e121800900160f9c16280b304de0b3c1e8817709da18040414015802e256c00d82431472253401e80bf005225841f683290d7e0cfc4bb87470f2a1d3c00a86e512aa00d44af80d30afe1c7438886bb087a135c495893100ae22d44b6868b094e25a201ac74f0f2a0f6c58584b117fe24ac4b6877b12d224e42318570802b0fb435f89770e9e0ca43ca801712b61d1c19f85df04860874323803512d2037c4aa801504ae014c4af834d07b62c2c4df892b12622664475814119bd014e16281a704f208d201ac5df157e22dc45a898f126227fc58586bb0b3d00a600d82431472253401e85df017e005c4ad801307ba25dc014895501be0cec3708969080a02044af834d0eaa014c01a848d0b1a2462040c3e7058a15fc59183d10d7601840ad89ff031a205c478406b87ea0fdc4af83e716f500a600989770036090c51c894d07ba110c01e80bf0016005c13e8acb00520f9c1628bf307a20f2c0bb83f51b4a08d4197827905c20324030861c8053110c565801312ee256c4af834d07ee1d5429686c70052018e03580ee807b006c1218a39129a005c4ad836907da0f9c346896112be25dc1a683f700c625545e180a700f200f4035c4f50a86127401a4063802e256c06f80630dc100f64af875512c2256c1fb834d159603bc053401b802e3ba401e80df12aa02043468961178625dc00d80c300d625b408286c712b60d8c0478101012d041600b8ee9007a01ac4b6808101be2f0c4b0895512b628e41b4894d07ce029c080c95f069a0fdc3aa854301dd01ae01e801b0a6e3ba406185a70d8e020434689770c1214042af401b81021a344bb8961007a037c4aa8ee9002e01e41b4801b13ca25b44fd80f702a60ae40aa806b017a070475684d3099a3b0c19786f10e4901e61f983e7020a253200dc01712b61d34040868d12ee00f406f8bc312c225542578ee90dfe0da411b89e50156162c3d185d10a8603f439c87350eaa1d4c3a8895f019a25341ee810104d638dc45388cd109621dc455807910b222d42ad855d00361efc12782f70fdd04060f58937126224d444288b511c20a541cf87ec81fb150c2e887a301561d3407e892b126e24c449a8995117a221445a88e112fa156c2ae801b092215e44af80cd129a0f740f58a9d052a25e45258c6507fe047a07ec7a3005e26ec4af80f9819a2532040c03d01be25542578ee90dfe005c4ad83ed06521afc19f871706d225dc00a800d046e1d1c05587950e9e1744040896d0b1617c42a180f514e2037405e815b01f2236c46e899512720db42dc898d0b0a2f24114801b0ab903e62a185f10e9e)))) (q (q (q (ReplayFast.packedGroup 6 0x4060b8894c81fb05bc4a640fb8ede186a07cc76f088103de3b7840e81e71dbc30c40f18f1e25da075c78712ed037e3c5897681af1e244bb40d58f1a25da067c60d12ed033639189768197124c4bb40c9886625da061c43512ed02d62158976816710a44bb40b18c1e25da057c61312ed02b624d8976815710844bb40a7884e25da052c6f112ed028621b8976813b1ea44bb409b8cf613a204bc74d0515023e3aa8482811b1d1c0d640118022206a040c58d023501e6209896480e31d0c26d406d8bb60dca035c74d02d5018e3a785be80af163c6fc402f8ba600ba029c54506cd01162cc82fa80170914005403d94221f2a01ac0b512c100c61d080e703920e32017c0c503ca063a016cce70ecd00a63048976803b13bc27885e6802f1ccc3d3400b87da0cdc1704009803a00241d7868d12ee002c4af83e7005e25d476180171606023c3038341042614f42af8641029a16f405482dd07a1005e00e802f12ea3b0c016800b12be0f9c35d8009075e1a344bb896113fa0e5400b895b00521c4453c83f50866294c1b0894d0a7e01a40fc81fc80531e8c02b808f00621b444bd88f511d226844ff876d12d20f74014403180fa01fc53c8ebf0f0e0fd44278361085a2532017c00913fa00b4342800b12be0ebc346897707ce007435d896107620e5400b895b0dfe0c7c3d084ed080e0eac368802f02921d7c1eb896903661e1c1fa843514a618541b08ead0b4a0e644a685310bce10b2017c00b12be0f9c00489fd005a1a1401e83af0d1a25dc00e86ff09da0b3c77489610f421aec00b895b063e0eac36883b1080e015c1ca802f006229541e5878f05860b74306862f0c1201ac4b68ead08d225a2018c9610f421a143a586bb0d1a25dc1fa843314a61e0c1788201006a0f74006894d00de0114104819f00c600c428886330c6e215c47a8499045a164c731402f8dfe06cc27f8a5312da11a44b485a70a720812016c01d00120ebc346802d00a200f4017405192ee25d458187f31d8500be0168009075e1a344bb800b12be015c1f3801d0d7625841d889fd072a005c4ad86ff063e1a3c3d084ed059e3ba4017894d07ba06243b685e911d624dc49981e703b230642a688851196117475c870707ea1f7c3688a550f1e1eec0558226805f1a344bb80cd0412003434a806f0d662db41558a5304ea01142ea844f067200c2016c009075e1a344bb800b12be0f9c00e86bb12c227f41ca801712b61e8c017803507ba253429f8197001a01bc028897509da1d7c18f83bd03f200b40a54051886e3b0c53c8173086607e40cf402f92c21e8c02b86bb0d1a25dc3b689371262221445a88eb00a21d4c3a8805312ea00bc4b485971951014e3d1831f0d1e351c28e8d4280a3015c35d89610f461db449b88850d1a25dc5ff8969005e25d43af831f0d1e1aa45f18cbe805f10dc7618a7907ea294c5258029935a2532005c01d0d7600241d7868d12ee25844fe8395002e256c1db834d07ee002c1ec8755005225d476185b1012e01e4017808d0f460144495894d154612ec0d789e5132a218c06a831703aa077c0ad83bf03e6067c15980af00de0ddc528800c803b00241d7868d12ee25844fe8395002e256c00e83e700f2257c0058029012e25d200ec00906ba0072028c7a317fe25a434e896d0b1603f2005c6ff0015012e4ba807d12ee2c0c29e87ad0e56119421b403d86ba002200ec009075e1a344bb8961076227f400e804b007a0b0c02882eb00a60d0405089750d1e254c0528ea100d9014e529805314a901b67748057062a0b0c00483af0d1a25dc4b083b1072a005c031887d00da2954035834100a501ae02b8063121e1a344bb89750e0e1b44035878880db0fd41e4845d033e06d202bc5d100ad01ae4b08ea112ea1a344bb875f00ae018c48787070da21e3c3168609021a0542031c8e913421db469d8035090e00c400640578b86177c104894c80a70d2c041808f039a1c6c3c74051802e00241d883af0d1a25dc01e844705920b0c0258ee913fa256c0288a5500a6020c0ba8177001a01c4279405380ce01b40bc891480a31a344bb803d05a60b244b0839507ea294c3e583c900ce01a404e806d001a253427980bd006a03740a280f712da1d3402881ed12ea3a84058405192ee0d841788b030c0e190a01ec3cb05d200f4171404b858a2dec2bf82e9007b026c529401d80120ebc346897712c227f41ca801712b6257c00e80298212215c4d083f7069a1d540178062803b00241d7868d12ee25844fe8395002e007421b895b12be0fdc1a6809707b21d5401787a317fe24ac4b4899506f612cc4b6824d0e9a0de200ec009075e258400b895b12be27f41ca897500170c7c4a98ea11545002600b895b002a25d4004801b00160f541f983ed07ce25344b0895f07ee0d343e987550d860e1c6f78805035e0074495815f10c616dc002401b92ea3a8401489608017002400a8975002e256c00580cf06d2254c11b82451b9a255447388f111d6095c4cc884312623714344897712c2139400d80ad09ad002e5ec801712b600243a5801512ea27940068a3906d208744a680bf12a6177c3408647007a1db44958931133222d447586c51b921c0c32e801d14e609244af82c5059e2dec005823507a213c40bb84ed1b4a116c21f857f041a09e201ec3dd07b625844af800b80a6) (ReplayFast.packedGroup 6 0x14dc395872708c61b44052897b0f5623f4240885f165900ae0b4833f019a053c025851902e61adc3d5848080531d541ed80c5021e177c06680570ed625b44988029116a23ac015897500a2168429b87790c8618ec0b9815080a325a40a68ca8805725b401480cd0e0600ac4b4401187da033405580c90f56025a007c16907da0334007815312b5003e0bc816907da083c066816b12be0d343aa8011005201440078975067e12040b9853d00960054320405180520334015c5a10ef205cc06f400f92aa05e40b480cd02d6257c1a68755002200a4107896900a2037c37f8169019a05ac1f6820f07ea02d40b98ae100d205d40078157026603441ad817f09da0baa007c0850b361a3c361810f0b8618c4015849f0152215c02f800f18710146321863f0a32170c264401192aa0e6c0b483ed041e03344b680e90a86086c008808112ea014419f804b02e100461f6820f019a12bc00883f5012f120457080cf01bd00461cd854301d2086c2c78ae516122174008864b1186025a0b5c0ab02d50206347896d0b1e043c4b485ad007e123404088bf112621e426285eb02ed05f636880f082f7118c2274179801225220bbc5190c8505562258969091a0c8c330414b9342052c3b640679dee03240338082828323a44c6873b0a8e0504131414b934223a469d876503b612443a987550325012604e814b0091028e2cc80a2804301a40ab8135021a03f42f38513004205520b8c173090103563cb879d01a9044e0b6816f1322044c2b6416f932201e414e416d975e2be45c781f11a1101e603c807a82d70fb4064806715c2020c088848082b3118c16d4153814e00c2085c797023a0444570845481d7145403a40d588fa11fc19687aa8187085c67e40678186019a064c0c91c45019e1f381050799009e17382e3004e01d2024c1730091008603385110a12008417540498142027406b403587da0cf43cb847b01f6029a015c72f0e62123467a40159d860054346802b021500562dd86c7002a03aa015c733006a0054015804902e225540af895b1d861aec2e185bb0b7a047c06a8a550e9e05620a8c7330c5605b43d5404982be170c35d801502e201244aa86e70e6600ac194833f02de05d4059874f1292256c4af86a507b60a02024c3f508da012405580490e6614dc1d783a1006a144436584f3023e18144a4895b12da257c1ed822a809314dc39980490c0a3b0a085c329029a00ac35d85c3129225a44ff848d11de26ac2b180c5021500ae365851109e605ac0a88329029a170c01a848b0cfe16ec08f802b019612744a4895512d2161c062849f007e037460a414d9cea2522065c94912aa25a424f848d007e15ca015c329019600ac0a940cb8e661444065840109e5032e0b5815109161c7c39980150a2213c40658b4b01ae05341c1817482d71ccc00a853708c605da0a8c151075e05ac39980150b860cfc3948519029d0546399801502a205de19f872882a31ccc0a8416b8e6600541d683450e52054631c8cb2802b1acc28884f30e2200540b483af075a1c4c38780350b8616ec08f894912aa03140a880a10636012432186050b1225a401f844b093e12343fe88930982318c0964151802a05a41d6871112aa0e844ad811f0b7a16ec38980350d76170c0a885890c8611d423687ab014a0c2c3a783cf02b3257c1ed86ea82a3047c388801502d20ebc4a480c5075a25541d0895b0b7a16ec38987150d6600d435d85c302d603dc188830b02a211d41e7895f07b6259c0ac885682d7095c3a58949018a02943d5864302d618144b680e904be22c44ca893b06fa0fd466781e282d7095c3a58969080a16b401f80df0b0e02ac06e895f069a33ea0b4c00900ed05664c689a10ce9005600a815902de01da0acc311014a1a341f681b6806b05641ca870f0e2a05a412282a9061e05ac1ca800902de00d20acc00902d605a41ca80350e660d1440387ab0c721ca40ac830d0df905d61078cb082e702d4059808282e31a6c29b873313f100d601a894882df1eac403416d814a03520b5c16904fa00da0b4c009129225541ce839b12c2256c0afc3ed0dd1056634d86a7161a2802024c73302b20f8401584f1059638fc0b487ab083e14f407980490c8505661d7810b02a71aec4af83db02a5042e288811f1d81034e4b6858f1291005e03f807d01f2005a024c3af0b5a18c431a85110e660f8401584f10d6638fc0b481bb169611ac083872909b202a2015c51107c20a941ca873301a6071427985bb0b7a047c5ab83d10d3211ac236841f0a7a190c08585ad0056055402482dd015100ae05e82dd017e02a4019896d12b62524015825e82ab0b14006415392da25243a7805682a30fb4240414f92d225542648948829b028404e814d067e2da20a6c0a1013a111c07585bb09e61b2c35c414b88c606c2099c0690265051e2f580dd0b0505160348156812b1b644958933133224e4465897f17d60254555413f8b2a2c4a09dc0fd19d9032e06580eb08a600a425441398302086206dc18101b501d60c08074826f06040bd4135833e2532099c1a5129904be0d1894c824317944a6411f8bc6253208ec1fb129901a6034894c823706744a6406f80de253206cc0d9129904560cd894c8223082c4a640d181a22532039c073129904360b9894c821306544a6410783322532082c16d1299)) (q (ReplayFast.packedGroup 6 0xfb4374895b00aa22c412f896d0bbe03144078c9311ce0d34206833f02861d6c29083c10566058417180270f8608dc29988d502aa1c9c2fe80230da201c202ac34d000210343a3875b132a218c5578841049e06f2027c3db0bbe00043ad801312c205e44aa824507da0c9419b803d0ed6012c4958969132a218c4208521049a0acc500800b05c6013c02a80ea807b000400989610d761b0c0a1803c810709cc255817a80f70e540008dc5050a2b8a039c001049a1494132406780e6000419e847b07ea146c5a8808517fa0f6c3a78067037a17e41aa83fd15f901ce1ed85e10b9a019e0008bfd010a0cf423d83f50a3633e4453815d10960af405d405f8a6e1c9c39586d112f6118a02ecc49042e070a01ec245066e0eb41f686fd007a121202cc7bb0f82222c11f83568093324c03d81e1061100ee1be837706a2135200cc9550002004c4b083370f2a1d3c0048325006e2524021896d00921bfc3618149007603ec26b89691256129c49c83ed0d4e0eb405f8485003239ec1438ace809300040048949064a010c4b685990e8e17440098961066e1e543a789750092122c1f686a7048a0eb43728d8d143a115c134801f03ca036c05b80590b5e2c342c080471c09016622684d1038e074c23d4049800200244a48325008625b401b801312c2012425784050b5e3474353404992ea00244a485990ba200dc19280010026258419b87950e9e25a434d83ed0d4e09141d68d8d143a02fc1a1827b009e002c17186bb1d861b3426b8e4300ea24c449e81150212046c45a80470b8100ee32380010f2a1d3c3618681012a135a01ac58f0a8600045728c9b00d62c2442b85f7094619244c68c0f1115008624485a1094e1bdc39083690542141a00ec75b082900465f483a2801f24e44ca831d028e298a002c36b02b1000e2e8814a800300140bc816907da003c000879f000617640f2801112b6029c1d0838d003a0da411b89e50076040c4d5825f12d9007605383a1071a0374347879f0d8602fc2cc83330ffa237448781290256358414985eb02fa1c1a008c00f02f2000c000800502d20e6c0f2868f0f3e1b0c37f80c50b32052409180a3066625a44b687fd11ba04ac4d785d701ba17ac02e895f01561bcc078842f0b05000e00086ff000a05e40b483ed001e004400e800312b6029c1d080e704e609c422b836913ca36ec088803480070fb4001895f0a7e0082001c4430d1e1e7c36185d10296237464a8857029225a42cc839b003a1bfc13e810f07da1d541a684d7126222d44758ba50a9a30643df840b18722b94684872f12da39ec2ad8e77094e02fc243823706d211dc23c800300d201cc03780590a82137c26e804901060bb40568af50a5215ba024c1ab015e264440e84ce803b09f41f68443003a01244ad83a101ce16ac379895f0eaa1a3c3cf86c30ba2166426b814b126223d44758c87183237241c782371dd639ea024c2570736191c347879f0d860fb422185d10296215c47a883b10220974024805f12be0086010806680bf0e6c3cf86c30eaa0d3402f84d68093095c1cd874b06fe115c29f821d12be33bc11e401d87da110c1fa80ab014e05cc239847112be00744ad4011800200140bc81690886003c0b5895f0022012202fc2570e9624ac49b89311266265442188eb1196088a024c7550d1e1e7c36185d10b32135c0a5893111ba243c45a88eb0a9a306406b80df0da217ac383831901210046008895b02d6257c02f83ed08860fd40b9846b08da0076042806900070d343aa868f0f3e1b0c2e884d7029624ac498885710c623ac2a68d09187239ec39780bf12ae205409a4001803a00140bc816912ea0274008895b0736028419f810f07da003c55c812312d225b4024800108fa12040018ec3013e04e404c835d05d5027e0e380de800702c406f400184ae1d2c1cd8123157216641fa80ab12be0f6c3aa834d154a03bc27a80b310ae216c2a284a1000208e447489a11192222c0ff8003119900764ba8169013a0cfc1f6800f003a120408e81110106029406b401d813a05ac05a833f07da05cc23680690172007404f81350b7a3b0a05cc35f016902ce1cd8257154a03bc42b885b012e39444648cde813f05cc2368144803b05cc059846d00d208c400e8156800b05e40b483ed001e25541d683370d4e027c05f8791013a17442cc897512a6390c46e8c95000a07942e7805d12be02ac3798a5503a202e41648225148e13b409b405d8ba2166472188dd1a5a0f6c3aa8b0b196a017402b8937092a205c649802f0c061f540324005829225a42e880bf12aa20c422b895f043a1d543b28c971cf624c424a85430a8e23ac4b680051b9a03fa04bc48d0475017e1f6805f067a025c57040b9822e11ea05ac3ed013a0cfc02f40a182d2112c342804880a30fb419e8ae1065a041441580510269008619e81110041027e1228337075a0fb437e8485015605cc01e8099013e002c35a86da8093028419f804881232e9404881dd0c41025e0b9811d08fd017e23e8485022205ca028c06f001900ae2a5896c805301a409980b902ad003e014800f005605a2025c0c50bbe166c24685268053003c0b480cd02e60eb4014402b819a1bf2014c3ed018500461f68152801f003c4aa8179021e177c0b480cd07da054c4ad839b0022257c1a680290d761b0c4a9833f0056) (ReplayFast.packedGroup 6 0x2524000801312c2083c1f6815f074225d44a9801b0d1e008445888e7121a199c013801512d212342cd8d9c804f1a3c00086d91b9a1c1c18a827f08f60fd429240218002004c4b0815f0742006c4ba85c312be252449c8027002a25a42cd8020804f24e44cc8001178a37141fa824d01cd00561d0820f07da009c3268014804f0e8410783ed00ba1684597802909f10086000801312c2057c4ba868f0742006c4a985cb0b8609f44a4874f041e0fb44b486a1091a00fc0138c87112624c45bf82fd093a00843b18bc512da0fd4624402187420fb42d9801588ae055c0978069165e099a007c001002e004c4b08015001e003610783ed0a7e0034090811f09e60b2409d86f313ca11bc1b4400f92be0d34000801312c20054399895302861e444a4874f00421a3c641802b12d200d44b6800f0ff622c4473890d125630642a687651882172c02085530a92155463487c3131623540708a6310ae21643f0893f02c617f418e40418002004c4b0801502861534347873312a630643c8834d0e9e2b244a48017008203042ac824a80831d1c5d58c3f171e07dc42c893f082100ae000834d0e9e2b24641840d0e8e166c16c85cb004e215c4498c2915ca12e2013c59b091a1a3c024402192be0d34000840d0026258400a81430f220dac4a4874f002e083c1f68955066e1a9c1d6824501b2115c23d8da500e603e450082a900fa073c0e9805b099e1224010896c802b00040098961002e083c1f680150a7e0034090811f09e60b24167813b19da01444f2810705c100360ab812f00de03f408682cf001900564a480010026258400b820f12be10341a680410096005476180270a6e1904302802a804f257c020804b1d86005401380010026258400b820f029a100c28c804c8097257c01380010026258419f804b0a6e017c39588fd08c6217c4b3404b8002004c4b08017041e0fb419f8481004e09f41b5814d009a1464393872b00961194090811f091d012e00084030c82012c0e980f2809b25244b4803f091a112c13e814f098a176c44d88930f9e140a025c0010026258419f86410d6e182c07c4041804e2524000874f12ea254c3c98c83008212bc01a896d001e012c49589b2806b0d34000840d0a8600d403582891611012e4ba8041004e1a3c000879312a60d3420687471292004c4b08017041e003c2d088e7121a1914047854d0a3221641908c3880830d3400080270e9e1e4c5648c830d1e09f43a389490026258400b820f12d21a84040848d0b36159416c85cb008212e4614885700932634474814108890106000879319060c0444840278002004c4b08017041e0fb44aa83370cf100862a184e6802f008400b895b004700040098961083625242ef874f07c60d640af83a10f22050c4a98e1b0d3e09344b68d0d00b900864a480c50042005c000801312c2008c01380410e66005476180490a6e1ac4069896d04be03a445888bb117a1f3c43c812b0bd607543204049804e005c01089490046010476180150002004c4b08733018a09f42ef814f029a112c4b480cb0a3212d424f84030ffa35e2020c949018a00043a385df0e9e004c4b083e312ea1e4c031876512da24ac4988939116a23ac38189690b42012c0dd8a550d9e107428887ab0091009e00b80211292008c06280010e8e177c3a7801312c201043c881430d3e1d944b6892b126e24c44cc8939102e22d447589d70e06009c4b485a1094e012c52a80490c5215f2025c0011332275c1b589d3095901261fa8a1716a214e41204041802e00844a480230002004c4b083e300820cfc024853700be1c9c39588f50cfe118c47486470cbe08dc17182c3059203da024c0010026258419f8949018a008413e85df002e053c0a6844b12d2032c28c84b5091a127c39586b70ac6215c3fe84650d0e22dc60e81d7027e0fd44c78a590cba094c7354041818a00043a385df0e9e004c4b083e312ea1e4c031876512da24ac49b8931133224e440b88b511d6275c38189690b42009c02087b3169614243eb87e30bd62b845a78b50808316841f1863f0c8a182c29c8ae11025009e000801312c20f8c0ea82030f562b8420e82c314aa0b9c0ad8061030d008e06280010e8e177c3a7801312c21aec361895302860cfc373802312d214dc02f872711fa23d447b86d1102e263449f825f12da1684013804101da190c1fa867680830cfc1f187ab08da1ab41618b570a2613ca013c0010026258436181430e9e0f8c31d86450bd607543d5846d0eea0b0c1e787610081008e000801312c2254c19f86c302861b2435d827d095e166c01f84c9093e14643fe88930e562aec09f8b7f08ca024c44384a48043005c00fc36b0bbe00043a7801312c20f8c4aa8949066e03141d681a70dce00f400d87ab12ea1a7c3b2804712da24ac4988939116a23ac5558703004225a200bc95f07b6177c02780010eb6004c4b0817907da005c02b876b009625b449589690b42003c4ad815f074225d406a804d09fa01744f2847308e22cbc1b4853901b6007c5c1400f932a05e4000801312c21a9401189750f26003a00bc179018a0004009896107da257c1ed85df009e1aec36186c10d92254c0a1833f0dd2005c4ad874700aa1fec4078839004e219c42c88f7155e298c420805f0092001c127814d1862307457a402782f20f6c000801312c2))) (q (q (ReplayFast.packedGroup 6 0x3c22580070d0a008c014800b001225242cc895b001a0e6c13e80150dfe003c0118685000e112c000804312da17443ca874f0026007c42b885d131a26844708024801f00341cd80010e8e002c2cc85d10f2a004c00d800f0042025c01f84c90a46215c3fe883b00550056006800912920e6c0008747001616642e887950e9e25d44a9868f0666135c42b87fd11ba24f44958931002a19ec64a832711d6031c06087c518321efa013c3ed001600244a48599001a174400087950e9e03ec19f80270022000c1ca811912da00cc05f8457006a090c01c808500d20bac35d8333192e23d446e848d127a00da01ccb2f1c2a09b40734033867e0fb4005836913ca27045be8103061a106c5978473017a01a40ab81010bce3b0c277823080230fb40048949001a09f400580010f2a1d3c2258685074200cc22b83690022279449e8943131a268446188e1191e135c4b686bb007900ce093864c80230e84006868508960fb41b4804113ca3b0c16f8083020236ec08881348007002c00080fb067e00244a48599001a17443ca8003128a24f44a18843131a26840368e51118623845d281db191e25b400880328007002c00080fb001225242cc800d0ba21e540098039131a2684001849f00da39445d281db0d7625a40208011817e004422b404187420cfc1f6800b001225242cc800d04fa174400087950e9e0da44f2803d12da1d142f880f50f622b4c538403d867e0fb44e08b7d061a08bc20d8b2f06f6155c03487b48073002c00080fb07420cfc1f680091292166400685d10f2a1d3c47a87fd1076224c46e857712da00cc05f8457175e00d401b84af007e2dfc2d78d65025900de4b686ff001600044b481270c8e1d0c33d87e70dbe1b8c74b4035801600043ca874f0d92124464b403387420fb40058369046e27944e08b7d020609345978473017a0a6c03481010066055c05485090bcd009e005800101f61bfc00489490b3200342e887950026256c3a3839b004e1a4404b803f0992148c42b87fd107624f4015cc4d0ace01e4618816e804f002c00080fb0dfe00244a4895b008625b4006839b0b3209f42e8879512d2003c00386850046009c014c01f10ae263472186590ac5009e0058009129216644ad800d0736000407d86ff001e008c342800712d2010c4b6827d0f2a007c68d802680470034003800b0ba200043ca874f0026251449e885f131a268403688410045009e00680091292002c00080fb0dfe256c0078685000e25a4021896d0736166413e85d10f2a1d3c009801f10ae26344d0802580da059c011c4d703b60f7c32c887100a61f0a00fc0010e8e0fb44208005800a257a007c00d0736002c2cc80010026006c010800f11b6239446e89950f9e007a010c00d0736002c2cc80010026251449e87cf10be007e4c68e5102d9003e00d800f0d921b04006839b0002002c02187470b3217443ca874f002619ec00f898d134239445d28c8517d21bd439f88cd1142262c439888b10460f7c25083b9056a096c27a889e803f0e6c00087470016215c3fe8baf1d2e2abc20983df0eb2059200dc00f001a0e6c0008747001616643ca874f0026031c060801b11b6239446e88e1132a24e43e7884301ca263411d81130caa196c2a880391c8e1d041b8829a80370304063800f001a0e6c0008747001616642e887950e9e004c00c8945127a24fc42f88430476195432d8551053e214c5c782588033030406380010e8e002c2cc800d0ba21e543a780130cf600643258239069e005c41488e91681006606080c70d921b0400585990ba200043ca874f1aa6262c2f7809a802f20ec42b839b00021d1c005829f00f204f2007c00d073600043a3800b0b3217443ca874f00260ccc26b88570ffa20ec46e893d126219ec45a8ba5002a031c00781130a3e07ba00ac00b00021e543a784d7126222d4006839b0b32004c64b849502d9003e006800b00021e543a784d7126223ac60c85990ba222d45d28333127a1d1c46e867b125620ec3fe88570736004c063824b02261f042a8829f10e2195c00e83de801b0064005c009001e0e54000801312c21d3c006832512aa00dc19b83ed007a1a9c12280bf002a007c2ef895f07b61dac495893710c6205c29082b300160b8c0308515004a063c03a81d500fe01f407c847a802b00344aa8009001e00dc12280010026258435383ed066e0c943a78395041e20c40ba80d908ae011c23d895f0f22050c0398da514020aa407c807d039e074c02d84d1091225b43238bc50a86022c49f400d80021d3c0048949001e0e5400989610736256c1f6815f003603544ba89530d1e00342ef80c500461a7c3b2895f12da24ac49b893107b6218c4cc8939102e22d4475807b104a3064362805d165e11cc04280670fb21cc40928aee801b003c00489490736256c000801312c200340108014801f0024000801312c2005c007895b004e00360068358804f003c4ad8325002e00a400ac95f129200043a7801312c2083c1f6815f074225d44a980d500361a3c3b2814b126222fc48788b511d6009c0158969002a048408f86330c5213cc35180350b1e25b4253857c806b22d4475802b12d21a3c60c854d00022e9464387c70922229c1da8545017e0da411b89e51cee13f4397896d0bee038a015c59b195100a6007895b064a005c010c5c312be) (ReplayFast.packedGroup 4 0xabc632865b0e7e262c425824f0fd20afc17c882c801f0034005839b157200043a380c5006a07942cc87950026215c3fe883b11ba30740eb812b0c9e011403c80e1170a14ac14c8ef31159001e00580010f2a1d3c4a9801b09ad000e00580091292166400685d100021e543a783ed001e12c45ff876912da24ac49a89991272238400380170022000c1ca810b006602fc22b80350072021401b4003800e005c00883ed0006005200bc00707da002c00080fb0029001e00585d100021d3c3ca800f0ed224ac49c8995001a2ffc4b484b112da0fb4004894904fa256c1cd801b000a001c342801e800b1bfc00585d100021d3c3ca8769126e24ac2cc893511c200341cd808d0e8e24c445a8ba50f9e24e44ca89a1002600145b88baf0ac61cfc24a8c39002e104c26a823915e9001637f800b0ba200043a787950ed224dc4958599126a2384006839b011a1d1c49888b5174a23ac49c8999132a26845ff84b104fa004c0638019002e329c60c86570aa200b400e80590009006e0058937125600244a48599000224d4470800d073617443ca808d0e8e24c445a8ba51266232c475899512ea254c34783270a9a0e1460c899115ea00ea007c3ed004e003c00ac3a10215003e005800912921664006827d0ba200043ca895b00860e6c4b680150dfe)) (q (ReplayFast.packedGroup 3 0x4e44f2822501321aec38882e1192e16ac246837b12d1001e0048949001600043ca8003018a174400280350b3200343a7897501f6254c3478e7b06661cc42a288dd127a0fb433d81e9006234d45f740058012252400580010f2a000c06285d103ca021c4b6800d12b60e6c55c896907da001c37f8011002600141ed800e802700340058ab9018a00d40f285990ba200043ca874f0cfe1a1425381310d820952008c00d00162ae406280350b3217440008795128a24f44a187cf131a26844708c1d17d2076c3dc8044801f00043a380c5006a002c2cc800d0ba21e543a7800f131a2684728823b0666188c5e68be903b6) (ReplayFast.packedGroup 2 0x480770012003400585d100021e543a789490b32000c0628035000e1bfc0028bff0ed206e449b893111ba205c45a8045005e158c044852b115e1f6c24a8064800b001c19f80050012252400580010f2a000c06285d103ca021c4b6800d04fa1d3c1ea83db12be0e841ac841b1c3611ec5ba8b7d16d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264135 : (runProg 6 (evenMask 217) (s2264135,get4 s2264135 0) p2264135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h60 h90 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u86 := (R (R (R Z4014 u22 22) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2264135 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3436,(R u1 Z6 1),(R u1 Z6 1)⟩,Z791,Z1559,(R Z2407 u39 39)⟩,⟨⟨(R u71 Z330 71),Z3617,(R u71 Z330 71),(R u71 Z330 71)⟩,Z972,Z1656,(R u50 Z2648 50)⟩,⟨⟨Z532,Z3803,Z532,Z532⟩,(R u71 Z1161 71),(R u37 Z1912 37),Z2862⟩,⟨Z652,Z1367,(R (R Z2219 u105 105) u123 123),Z3245⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3477,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z817 1),Z1583,Z2458⟩,⟨⟨(R u71 Z366 71),Z3665,(R u71 Z366 71),(R u71 Z366 71)⟩,Z999,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,Z1201,Z2028,Z2906⟩,⟨Z700,(R u90 Z1421 90),Z2254,(R u62 Z3279 62)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3514,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u90 Z892 90),Z1605,Z2485⟩,⟨⟨(R u42 Z444 42),Z3719,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u86 Z1050 86),Z1842,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z580,Z3884,Z580,Z580⟩,(R u86 Z1224 86),(R Z2061 u103 103),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u71 Z733 71),Z1470,(R (R Z2325 u105 105) u125 125),Z3323⟩⟩,⟨⟨⟨Z247,Z3586,Z247,Z247⟩,(R Z943 u3 3),Z1630,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z496,Z3762,Z496,Z496⟩,(R u86 Z1123 86),Z1868,Z2821⟩,⟨⟨Z609,(R (R Z4076 u60 60) u124 124),Z609,Z609⟩,(R u90 Z1331 90),(R (R u42 Z2142 42) u58 58),(R u62 Z3173 62)⟩,⟨Z769,(R u90 Z1527 90),(R u62 Z2349 62),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1564,Z2414⟩,⟨⟨(R u7 Z338 7),Z3642,(R u7 Z338 7),(R u7 Z338 7)⟩,Z979,(R u42 Z1723 42),Z2654⟩,⟨⟨(R Z541 u67 67),Z3824,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1169 71),(R u101 Z1933 101),Z2882⟩,⟨Z675,(R Z1388 u89 89),Z2223,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3486,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z828 1),Z1588,Z2464⟩,⟨⟨Z386,Z3689,Z386,Z386⟩,Z1018,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2710 37)⟩,⟨⟨Z568,Z3868,Z568,Z568⟩,(R Z1206 u22 22),(R Z2033 u39 39),Z2910⟩,⟨Z704,Z1426,(R (R Z2270 u106 106) u124 124),Z3299⟩⟩,⟨⟨⟨Z180,Z3524,Z180,Z180⟩,(R u90 Z904 90),Z1609,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u42 Z458 42),Z3733,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u86 Z1058 86),Z1847,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z588,(R (R Z3957 u60 60) u124 124),Z588,Z588⟩,Z1228,(R u42 Z2118 42),(R u57 Z3013 57)⟩,⟨(R u71 Z742 71),Z1487,Z2333,Z3328⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3595,(R u86 Z287 86),(R u86 Z287 86)⟩,Z950,Z1636,Z2615⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,(R u86 Z1127 86),(R u37 Z1885 37),Z2834⟩,⟨⟨(R Z625 u5 5),(R (R Z4111 u60 60) u124 124),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u90 (R Z1335 u89 89) 90),Z2183,(R u62 (R Z3181 u58 58) 62)⟩,⟨Z773,(R u90 Z1532 90),(R (R Z2380 u106 106) u126 126),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3452,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,Z1569,Z2424⟩,⟨⟨(R u7 Z342 7),Z3652,(R u7 Z342 7),(R u7 Z342 7)⟩,Z983,(R u50 (R u42 Z1729 42) 50),(R u50 Z2663 50)⟩,⟨⟨Z547,Z3828,Z547,Z547⟩,(R u71 Z1175 71),(R u101 Z1939 101),Z2887⟩,⟨Z680,(R Z1392 u123 123),Z2228,Z3264⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,(R u65 Z843 65),Z1592,Z2472⟩,⟨⟨(R u1 Z401 1),Z3707,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1022,Z1819,Z2722⟩,⟨⟨Z572,Z3876,Z572,Z572⟩,Z1213,Z2050,(R u57 Z2921 57)⟩,⟨(R u7 Z714 7),(R u90 Z1434 90),Z2276,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z184,Z3550,Z184,Z184⟩,Z921,Z1613,(R u50 Z2542 50)⟩,⟨⟨(R u90 Z472 90),Z3752,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u86 Z1104 86),Z1853,Z2806⟩,⟨⟨Z594,Z3994,Z594,Z594⟩,(R u57 Z1251 57),(R u42 Z2126 42),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z749 71),(R (R Z1498 u89 89) u125 125),(R u62 (R u42 Z2341 42) 62),Z3351⟩⟩,⟨⟨⟨(R u86 Z292 86),Z3602,(R u86 Z292 86),(R u86 Z292 86)⟩,Z958,Z1641,Z2620⟩,⟨⟨(R Z519 u3 3),Z3783,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u7 Z1135 7),(R u101 Z1901 101),Z2841⟩,⟨⟨Z632,Z4158,Z632,Z632⟩,Z1355,Z2194,Z3230⟩,⟨Z777,(R u86 Z1540 86),Z2388,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3467,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,Z1579,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z362 71),Z3658,(R u71 Z362 71),(R u71 Z362 71)⟩,Z992,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2683⟩,⟨⟨Z552,Z3833,Z552,Z552⟩,Z1189,Z2011,Z2893⟩,⟨Z687,Z1400,(R u42 Z2236 42),Z3272⟩⟩,⟨⟨⟨Z158,Z3508,Z158,Z158⟩,(R u50 Z868 50),Z1598,Z2476⟩,⟨⟨(R u65 Z418 65),Z3713,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1038,Z1828,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,(R u86 Z1220 86),Z2055,(R u57 Z2925 57)⟩,⟨(R u7 Z722 7),Z1449,Z2299,Z3318⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3575,(R Z188 u67 67),(R Z188 u67 67)⟩,Z932,Z1620,(R u50 Z2553 50)⟩,⟨⟨(R u90 Z483 90),Z3757,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u86 Z1109 86),Z1864,Z2811⟩,⟨⟨Z598,Z4034,Z598,Z598⟩,(R u122 (R u90 Z1327 90) 122),(R u42 Z2135 42),(R u57 Z3117 57)⟩,⟨Z761,(R u62 Z1504 62),(R u62 Z2345 62),Z3375⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3613,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z968 u67 67),Z1651,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z525,Z3789,Z525,Z525⟩,(R u7 Z1145 7),(R u37 Z1907 37),(R Z2855 u103 103)⟩,⟨Z644,Z1363,Z2205,Z3234⟩,⟨Z785,Z1555,Z2398,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,Z794,Z1560,(R Z2408 u39 39)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3618,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z973,Z1657,(R u50 Z2650 50)⟩,⟨⟨Z535,Z3806,Z535,Z535⟩,(R u71 Z1163 71),(R u37 Z1913 37),Z2869⟩,⟨Z664,Z1372,(R (R Z2220 u105 105) u123 123),Z3247⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3479,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z821 1),Z1584,Z2459⟩,⟨⟨(R u71 Z367 71),Z3666,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1002,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2700⟩,⟨⟨Z564,Z3854,Z564,Z564⟩,Z1202,Z2029,Z2907⟩,⟨Z701,(R u90 Z1422 90),Z2256,(R u62 Z3280 62)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3515,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u90 (R u86 Z895 86) 90),Z1606,Z2486⟩,⟨⟨(R u42 Z447 42),Z3722,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u86 Z1051 86),Z1843,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z581,Z3885,Z581,Z581⟩,Z1225,(R u57 (R u42 Z2067 42) 57),(R u57 Z3010 57)⟩,⟨(R u71 Z736 71),Z1471,Z2329,Z3324⟩⟩,⟨⟨⟨Z265,Z3589,Z265,Z265⟩,Z945,Z1631,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z497,Z3763,Z497,Z497⟩,(R u86 Z1124 86),Z1869,Z2824⟩,⟨⟨Z611,Z4078,Z611,Z611⟩,(R u122 (R u90 Z1332 90) 122),(R (R u42 Z2143 42) u58 58),(R u62 Z3178 62)⟩,⟨Z770,(R u86 Z1528 86),Z2359,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1565,Z2415⟩,⟨⟨(R u7 Z339 7),Z3644,(R u7 Z339 7),(R u7 Z339 7)⟩,Z980,(R u50 Z1724 50),Z2657⟩,⟨⟨(R Z544 u67 67),Z3825,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u71 Z1171 71),(R u101 Z1936 101),Z2884⟩,⟨Z676,(R (R Z1389 u89 89) u123 123),(R u42 Z2224 42),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z830 1),Z1589,Z2465⟩,⟨⟨Z387,Z3690,Z387,Z387⟩,Z1019,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2712 37)⟩,⟨⟨Z569,Z3873,Z569,Z569⟩,(R u86 Z1209 86),(R Z2034 u39 39),Z2911⟩,⟨Z705,Z1428,(R (R Z2272 u106 106) u124 124),Z3300⟩⟩,⟨⟨⟨Z181,Z3525,Z181,Z181⟩,(R u90 (R u86 Z907 86) 90),Z1610,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z461 u26 26),Z3735,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1064,Z1849,(R u86 Z2783 86)⟩,⟨⟨Z591,Z3963,Z591,Z591⟩,Z1233,(R u42 Z2121 42),(R u57 Z3014 57)⟩,⟨(R u71 Z745 71),(R (R Z1495 u89 89) u125 125),(R u62 (R u42 Z2335 42) 62),Z3333⟩⟩,⟨⟨⟨Z288,Z3596,Z288,Z288⟩,Z952,Z1637,Z2616⟩,⟨⟨Z509,Z3778,Z509,Z509⟩,(R u86 Z1128 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2836⟩,⟨⟨Z626,Z4140,Z626,Z626⟩,Z1341,Z2188,(R u62 (R Z3183 u58 58) 62)⟩,⟨Z774,(R u86 Z1534 86),Z2382,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,Z802,Z1571,Z2427⟩,⟨⟨(R u7 Z343 7),Z3653,(R u7 Z343 7),(R u7 Z343 7)⟩,Z987,(R u42 Z1730 42),Z2666⟩,⟨⟨Z548,Z3829,Z548,Z548⟩,Z1177,(R u101 Z1940 101),Z2888⟩,⟨Z682,(R (R Z1393 u89 89) u123 123),Z2230,(R u62 Z3266 62)⟩⟩,⟨⟨⟨Z141,Z3503,Z141,Z141⟩,(R u65 Z849 65),Z1594,Z2473⟩,⟨⟨(R u1 Z402 1),Z3708,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1023,Z1824,(R u101 Z2729 101)⟩,⟨⟨Z573,Z3877,Z573,Z573⟩,Z1215,Z2051,(R u57 Z2922 57)⟩,⟨(R u7 Z716 7),Z1437,(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z185,Z3559,Z185,Z185⟩,Z922,Z1616,(R u50 Z2544 50)⟩,⟨⟨Z477,Z3753,Z477,Z477⟩,(R u86 Z1105 86),Z1854,Z2807⟩,⟨⟨Z595,Z3995,Z595,Z595⟩,(R u57 Z1253 57),(R u42 Z2128 42),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z751 71),(R (R Z1499 u89 89) u125 125),(R u42 Z2342 42),Z3353⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3604,(R u86 Z293 86),(R u86 Z293 86)⟩,Z961,Z1642,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z520,Z3784,Z520,Z520⟩,(R u7 Z1137 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2843⟩,⟨⟨Z635,(R (R Z4159 u60 60) u124 124),Z635,Z635⟩,Z1358,Z2195,Z3231⟩,⟨Z778,(R u90 (R u86 Z1543 86) 90),Z2389,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3469,(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,Z1580,Z2435⟩,⟨⟨(R u71 Z363 71),Z3660,(R u71 Z363 71),(R u71 Z363 71)⟩,Z994,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2692⟩,⟨⟨Z553,Z3835,Z553,Z553⟩,Z1191,Z2023,Z2894⟩,⟨Z689,Z1402,(R u42 Z2238 42),Z3273⟩⟩,⟨⟨⟨Z159,Z3509,Z159,Z159⟩,(R u50 Z880 50),Z1600,Z2482⟩,⟨⟨(R u65 Z424 65),Z3715,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1044 u5 5) u22 22),Z1830,Z2753⟩,⟨⟨Z577,Z3881,Z577,Z577⟩,(R u86 Z1221 86),Z2056,(R u57 Z2926 57)⟩,⟨(R u7 Z723 7),Z1459,(R u101 Z2304 101),Z3319⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3577,(R Z189 u67 67),(R Z189 u67 67)⟩,Z935,Z1627,(R u50 Z2560 50)⟩,⟨⟨(R Z488 u106 106),Z3758,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u86 Z1111 86),Z1865,Z2813⟩,⟨⟨Z599,(R (R Z4047 u60 60) u124 124),Z599,Z599⟩,(R u90 Z1328 90),(R (R u42 Z2138 42) u58 58),(R u57 Z3118 57)⟩,⟨Z764,(R u62 Z1510 62),(R u62 (R u42 Z2346 42) 62),Z3380⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3614,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z969 u67 67),Z1653,(R Z2645 u123 123)⟩,⟨⟨Z526,Z3791,Z526,Z526⟩,(R u7 Z1146 7),(R u37 Z1908 37),(R Z2856 u103 103)⟩,⟨(R Z647 u69 69),Z1364,Z2214,Z3235⟩,⟨Z787,Z1556,Z2401,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3439,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1562,Z2409⟩,⟨⟨Z334,Z3619,Z334,Z334⟩,Z975,Z1658,(R u50 Z2651 50)⟩,⟨⟨Z538,Z3820,Z538,Z538⟩,(R u71 Z1165 71),(R u37 Z1915 37),Z2880⟩,⟨Z668,Z1373,(R Z2221 u123 123),Z3257⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3481,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z823 1),Z1585,Z2461⟩,⟨⟨(R u71 Z368 71),Z3668,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1004,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2703 37)⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,(R Z1203 u22 22),Z2030,Z2908⟩,⟨Z702,(R u90 Z1423 90),Z2258,Z3284⟩⟩,⟨⟨⟨Z178,Z3519,Z178,Z178⟩,(R u90 (R u86 Z901 86) 90),Z1607,Z2487⟩,⟨⟨(R u42 Z453 42),Z3724,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u86 Z1054 86),Z1844,(R u50 Z2765 50)⟩,⟨⟨Z582,Z3886,Z582,Z582⟩,Z1226,(R u57 (R u42 Z2070 42) 57),(R u57 Z3011 57)⟩,⟨(R u71 Z739 71),Z1472,(R u42 Z2330 42),Z3325⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3591,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z947,Z1632,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z499,Z3764,Z499,Z499⟩,(R u86 Z1125 86),Z1870,(R Z2829 u39 39)⟩,⟨⟨(R Z620 u5 5),Z4106,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u122 (R u90 Z1333 90) 122),Z2170,(R u62 (R Z3179 u58 58) 62)⟩,⟨Z771,Z1529,Z2370,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3449,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z799,Z1566,Z2418⟩,⟨⟨(R u7 Z340 7),Z3645,(R u7 Z340 7),(R u7 Z340 7)⟩,Z981,(R u50 (R u42 Z1726 42) 50),(R u50 Z2659 50)⟩,⟨⟨(R Z545 u67 67),Z3826,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1172 71),(R u101 Z1937 101),Z2885⟩,⟨Z677,(R (R Z1390 u89 89) u123 123),(R u42 Z2225 42),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,Z833,Z1590,Z2467⟩,⟨⟨(R u1 Z389 1),Z3691,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1020,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u37 Z2716 37)⟩,⟨⟨Z570,Z3874,Z570,Z570⟩,(R u86 Z1210 86),(R Z2035 u39 39),(R u57 Z2919 57)⟩,⟨(R u7 Z710 7),(R u90 Z1431 90),(R (R Z2273 u106 106) u124 124),Z3310⟩⟩,⟨⟨⟨Z182,Z3545,Z182,Z182⟩,Z917,Z1611,(R u57 Z2499 57)⟩,⟨⟨Z467,Z3739,Z467,Z467⟩,(R Z1075 u69 69),Z1851,(R u86 Z2795 86)⟩,⟨⟨Z592,(R (R Z3977 u60 60) u124 124),Z592,Z592⟩,(R u57 Z1248 57),(R u42 Z2122 42),(R u57 Z3015 57)⟩,⟨(R u71 Z746 71),(R (R Z1496 u89 89) u125 125),(R u62 Z2339 62),Z3337⟩⟩,⟨⟨⟨(R u86 Z289 86),Z3599,(R u86 Z289 86),(R u86 Z289 86)⟩,Z954,Z1638,Z2618⟩,⟨⟨Z512,Z3780,Z512,Z512⟩,Z1129,(R u101 Z1891 101),Z2837⟩,⟨⟨Z628,(R (R Z4144 u60 60) u124 124),Z628,Z628⟩,Z1347,Z2191,(R u62 (R Z3184 u58 58) 62)⟩,⟨Z775,(R u90 (R u86 Z1537 86) 90),Z2383,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,Z1572,(R Z2430 u103 103)⟩,⟨⟨(R u7 Z344 7),Z3654,(R u7 Z344 7),(R u7 Z344 7)⟩,Z988,(R u50 (R u42 Z1732 42) 50),Z2679⟩,⟨⟨Z549,Z3830,Z549,Z549⟩,Z1182,(R u101 Z1941 101),Z2889⟩,⟨Z683,Z1394,Z2232,(R u62 Z3267 62)⟩⟩,⟨⟨⟨Z155,Z3505,Z155,Z155⟩,(R (R Z859 u89 89) u113 113),Z1595,Z2474⟩,⟨⟨Z410,Z3710,Z410,Z410⟩,Z1034,Z1825,(R u101 Z2736 101)⟩,⟨⟨Z574,Z3878,Z574,Z574⟩,Z1217,Z2053,(R u57 Z2923 57)⟩,⟨(R u7 Z719 7),(R Z1445 u124 124),(R u37 Z2291 37),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z186,Z3572,Z186,Z186⟩,Z924,Z1617,(R u50 Z2547 50)⟩,⟨⟨(R u90 Z478 90),Z3754,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u86 Z1107 86),Z1856,Z2808⟩,⟨⟨Z596,(R (R Z3996 u60 60) u124 124),Z596,Z596⟩,(R u57 Z1254 57),(R u42 Z2130 42),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z758,Z1500,(R u62 Z2343 62),Z3372⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3610,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z964 u67 67),Z1644,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z522,Z3786,Z522,Z522⟩,(R u7 Z1139 7),Z1905,Z2847⟩,⟨⟨Z637,(R (R Z4162 u60 60) u124 124),Z637,Z637⟩,Z1360,Z2196,Z3232⟩,⟨Z780,Z1553,Z2392,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3471,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,Z1581,Z2442⟩,⟨⟨(R u71 Z364 71),Z3661,(R u71 Z364 71),(R u71 Z364 71)⟩,Z995,Z1765,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z557,Z3837,Z557,Z557⟩,Z1199,Z2025,Z2896⟩,⟨Z696,Z1411,Z2241,Z3274⟩⟩,⟨⟨⟨Z160,Z3510,Z160,Z160⟩,(R (R Z885 u22 22) u26 26),Z1603,Z2483⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3716,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1046 u5 5) u22 22),Z1836,(R u50 Z2754 50)⟩,⟨⟨Z578,Z3882,Z578,Z578⟩,(R u86 Z1222 86),Z2057,(R u57 Z2927 57)⟩,⟨(R u7 Z725 7),Z1468,(R u101 Z2311 101),Z3321⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3578,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z938 u3 3),Z1628,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z493,Z3759,Z493,Z493⟩,(R u86 Z1112 86),Z1866,Z2815⟩,⟨⟨Z602,Z4057,Z602,Z602⟩,(R u122 (R u90 Z1329 90) 122),(R (R u42 Z2140 42) u58 58),(R u57 Z3123 57)⟩,⟨Z765,(R u62 Z1516 62),(R u42 Z2347 42),Z3382⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3615,(R u71 Z320 71),(R u71 Z320 71)⟩,Z970,Z1654,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z529,Z3792,Z529,Z529⟩,(R u7 Z1148 7),(R u37 Z1910 37),(R Z2858 u103 103)⟩,⟨(R Z649 u69 69),Z1365,(R (R Z2217 u105 105) u123 123),Z3236⟩,⟨Z788,Z1557,(R Z2404 u39 39),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1563,Z2411⟩,⟨⟨(R u7 Z337 7),Z3620,(R u7 Z337 7),(R u7 Z337 7)⟩,Z976,Z1712,Z2653⟩,⟨⟨(R Z540 u67 67),Z3823,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1167 71),(R u101 Z1932 101),Z2881⟩,⟨Z674,Z1384,(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3483,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z827 1),Z1586,Z2462⟩,⟨⟨(R u71 Z370 71),Z3670,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1017,Z1799,(R u37 Z2706 37)⟩,⟨⟨Z567,Z3866,Z567,Z567⟩,(R Z1205 u22 22),Z2031,Z2909⟩,⟨Z703,Z1425,Z2267,Z3298⟩⟩,⟨⟨⟨Z179,Z3521,Z179,Z179⟩,(R u86 Z902 86),Z1608,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u42 Z455 42),Z3727,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u86 Z1056 86),Z1845,(R u62 Z2767 62)⟩,⟨⟨Z583,Z3944,Z583,Z583⟩,Z1227,(R u57 (R u42 Z2074 42) 57),(R u57 Z3012 57)⟩,⟨(R u71 Z740 71),Z1473,(R u62 Z2332 62),Z3327⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3593,(R u86 Z285 86),(R u86 Z285 86)⟩,Z948,Z1634,Z2594⟩,⟨⟨Z500,Z3775,Z500,Z500⟩,(R u86 Z1126 86),(R u37 Z1876 37),Z2833⟩,⟨⟨(R Z621 u5 5),Z4110,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u122 (R u90 Z1334 90) 122),Z2174,(R u62 (R Z3180 u58 58) 62)⟩,⟨Z772,(R u90 (R u86 Z1531 86) 90),(R (R Z2376 u106 106) u126 126),Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3451,Z35,Z35⟩,Z800,Z1568,Z2420⟩,⟨⟨(R u7 Z341 7),Z3651,(R u7 Z341 7),(R u7 Z341 7)⟩,Z982,(R u50 Z1728 50),(R u50 Z2660 50)⟩,⟨⟨Z546,Z3827,Z546,Z546⟩,(R u71 Z1174 71),(R u101 Z1938 101),Z2886⟩,⟨Z678,(R (R Z1391 u89 89) u123 123),(R u42 Z2227 42),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z840 65),Z1591,Z2471⟩,⟨⟨(R u1 Z398 1),Z3696,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1021,Z1818,(R u37 Z2719 37)⟩,⟨⟨Z571,Z3875,Z571,Z571⟩,(R u86 Z1212 86),Z2049,(R u57 Z2920 57)⟩,⟨(R u7 Z713 7),(R u90 Z1432 90),(R (R Z2275 u106 106) u124 124),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z183,Z3546,Z183,Z183⟩,Z919,Z1612,(R u57 Z2503 57)⟩,⟨⟨(R u90 Z469 90),Z3750,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u86 Z1103 86),Z1852,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z593,Z3982,Z593,Z593⟩,(R u57 Z1250 57),(R u42 Z2124 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z748 71),(R Z1497 u125 125),(R u42 Z2340 42),Z3339⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3601,(R u86 Z290 86),(R u86 Z290 86)⟩,Z956,Z1639,Z2619⟩,⟨⟨(R Z515 u3 3),Z3782,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1132 7),(R u101 Z1892 101),Z2839⟩,⟨⟨Z631,(R (R Z4150 u60 60) u124 124),Z631,Z631⟩,Z1353,Z2193,Z3211⟩,⟨Z776,(R u90 Z1538 90),Z2385,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3458,(R u1 Z42 1),(R u1 Z42 1)⟩,Z804,Z1577,(R Z2432 u103 103)⟩,⟨⟨(R u71 Z361 71),Z3656,(R u71 Z361 71),(R u71 Z361 71)⟩,Z989,Z1751,Z2680⟩,⟨⟨Z551,Z3832,Z551,Z551⟩,Z1187,Z1957,Z2890⟩,⟨Z685,Z1399,(R u42 Z2234 42),(R u62 Z3268 62)⟩⟩,⟨⟨⟨Z156,Z3506,Z156,Z156⟩,Z864,Z1597,Z2475⟩,⟨⟨(R u65 Z415 65),Z3712,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1036,Z1827,(R u101 Z2742 101)⟩,⟨⟨Z575,Z3879,Z575,Z575⟩,(R u86 Z1219 86),Z2054,(R u57 Z2924 57)⟩,⟨(R u7 Z720 7),Z1447,(R u37 Z2294 37),Z3317⟩⟩,⟨⟨⟨Z187,Z3574,Z187,Z187⟩,Z926,Z1618,(R u50 Z2551 50)⟩,⟨⟨(R u90 Z480 90),Z3756,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u86 Z1108 86),Z1858,Z2810⟩,⟨⟨Z597,Z3998,Z597,Z597⟩,(R Z1256 u26 26),(R u42 Z2132 42),(R u57 Z3116 57)⟩,⟨Z759,Z1503,Z2344,Z3373⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3612,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z966 u67 67),Z1650,(R Z2643 u113 113)⟩,⟨⟨Z523,Z3787,Z523,Z523⟩,(R u7 Z1143 7),(R u37 Z1906 37),Z2850⟩,⟨⟨Z641,(R (R Z4166 u60 60) u124 124),Z641,Z641⟩,Z1362,Z2203,Z3233⟩,⟨Z782,Z1554,Z2394,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3475,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z814 1),Z1582,Z2456⟩,⟨⟨(R u71 Z365 71),Z3663,(R u71 Z365 71),(R u71 Z365 71)⟩,Z996,Z1773,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z558,Z3840,Z558,Z558⟩,Z1200,Z2026,Z2898⟩,⟨Z699,(R (R Z1418 u26 26) u60 60),(R Z2248 u60 60),(R u62 Z3278 62)⟩⟩,⟨⟨⟨Z161,Z3512,Z161,Z161⟩,(R u86 Z891 86),Z1604,Z2484⟩,⟨⟨Z440,Z3718,Z440,Z440⟩,(R (R Z1047 u5 5) u22 22),Z1837,(R u62 Z2755 62)⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,(R u86 Z1223 86),(R Z2059 u103 103),(R u57 Z2928 57)⟩,⟨Z728,Z1469,(R u101 Z2317 101),Z3322⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3579,(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z940 u3 3),Z1629,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z494,Z3760,Z494,Z494⟩,(R u86 Z1121 86),Z1867,Z2817⟩,⟨⟨Z605,(R (R Z4062 u60 60) u124 124),Z605,Z605⟩,(R u122 (R u90 Z1330 90) 122),(R (R u42 Z2141 42) u58 58),(R u62 Z3172 62)⟩,⟨Z768,(R (R Z1521 u22 22) u26 26),(R u62 (R u42 Z2348 42) 62),Z3384⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3616,(R u71 Z321 71),(R u71 Z321 71)⟩,Z971,Z1655,Z2647⟩,⟨⟨Z531,Z3801,Z531,Z531⟩,(R u7 Z1149 7),(R u37 Z1911 37),Z2859⟩,⟨(R Z651 u69 69),Z1366,(R Z2218 u105 105),Z3237⟩,⟨Z790,Z1558,(R Z2406 u39 39),Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264135 ok2264135)
