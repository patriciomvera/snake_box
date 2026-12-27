import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452267) (lf 6913024035) (lf 11275395112)) (node (lf 10805715085) (lf 101717107974297) (lf 1941677) (lf 14228488236)) (node (lf 10805829787) (lf 7121298999747529801888) (lf 8523800631) (lf 1753288)) (node (lf 100616656707747) (lf 15906513101) (lf 3211535) (lf 100616656707747))) (node (node (lf 4630814725) (lf 12953460905) (lf 9003074083391570215076) (lf 1736839)) (node (lf 1220629) (lf 9224218816401005428890) (lf 9372022478413690945710) (lf 126455917625396)) (node (lf 2885984291) (lf 1459208065340948484) (lf 17114816731) (lf 17047388286)) (node (lf 10920940892388331913224) (lf 941365585509941392) (lf 3522861) (lf 10920940892388331913224))) (node (node (lf 1368199) (lf 12148170899) (lf 9076870068535266164902) (lf 1638552)) (node (lf 1252017190627065862) (lf 12685058221) (lf 974899) (lf 13087752250)) (node (lf 29140078370853) (lf 7896134315035445444742) (lf 1126034063100707004) (lf 29140078370853)) (node (lf 102816082665643) (lf 1098999269653250196) (lf 3211591) (lf 102816082665643))) (node (node (lf 112161729912964) (lf 9002857884217955877012) (lf 15638012073) (lf 11274936360)) (node (lf 720660063086346376) (lf 105015911309487) (lf 2056371) (lf 15302393956)) (node (lf 125905424130181) (lf 745551) (lf 1056895) (lf 125905424130181)) (node (lf 103915460010125) (lf 1810525) (lf 3342703) (lf 103915460010125)))) (node (node (node (lf 1597573) (lf 1450033) (lf 15772475619) (lf 12214255623)) (node (lf 11879587985) (lf 106115288703145) (lf 130307497500845) (lf 139649520484396)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 17114783927) (lf 1736783)) (node (lf 127005875314855) (lf 14832738445) (lf 3277079) (lf 127005875314855))) (node (node (lf 13221568645) (lf 1466419) (lf 108203214782563847118798886) (lf 15301927012)) (node (lf 99516071190675) (lf 4094124085) (lf 16040960177) (lf 12214362166)) (node (lf 11476967587) (lf 125908377215173) (lf 16846266589) (lf 126459138850916)) (node (lf 97318121808009) (lf 14698586323) (lf 3506485) (lf 97318121808009))) (node (node (lf 92919001325701) (lf 12550824099) (lf 57731273498665) (lf 1753240)) (node (lf 100615985504407) (lf 34638576148511) (lf 13651140118577370775602) (lf 14228602938)) (node (lf 55528088969221) (lf 128106595147973) (lf 115457138711704186634747966) (lf 55528088969221)) (node (lf 129204361715875) (lf 1108007568553951382) (lf 3318163) (lf 129204361715875))) (node (node (lf 9961593105864873607174) (lf 11437512784544503578662) (lf 16040943787) (lf 125355600674856)) (node (lf 828750302635262088) (lf 140200551866527) (lf 9224480056518695862450) (lf 1638595)) (node (lf 125906229436549) (lf 1794253) (lf 2105537) (lf 125906229436549)) (node (lf 8707709974640019669132) (lf 1826911) (lf 3375481) (lf 8707709974640019669132)))) (node (node (node (lf 1597587) (lf 11879702697) (lf 13134568226422340206660) (lf 1572871)) (node (lf 1543675923) (lf 864792845495992488) (lf 13503584176538449985582) (lf 12080144436)) (node (lf 14966579351) (lf 581699) (lf 206716776923240) (lf 15301640271)) (node (lf 127005875364007) (lf 909391) (lf 3359011) (lf 127005875364007))) (node (node (lf 13221666949) (lf 3557187603) (lf 128108608413863) (lf 11275534376)) (node (lf 117108257235077) (lf 106115557187757) (lf 15906709713) (lf 13893025846)) (node (lf 12013854883) (lf 125907840311429) (lf 17248788669) (lf 12013854883)) (node (lf 8560081976655523119240) (lf 14698569875) (lf 3424567) (lf 8560081976655523119240))) (node (node (lf 110512261177481) (lf 1387141674136125476) (lf 128108608659657) (lf 94569274638376)) (node (lf 118209782210711) (lf 106115691405487) (lf 2007251) (lf 139650460008506)) (node (lf 99517145063587) (lf 128106595131529) (lf 140203773386943) (lf 99517145063587)) (node (lf 1053937981860438178) (lf 6376087635) (lf 3539301) (lf 1053937981860438178))) (node (node (lf 1302663) (lf 105015642742935) (lf 15906726117) (lf 100067101294636)) (node (lf 6107389979) (lf 9371810785588483047582) (lf 16443547861) (lf 1753155)) (node (lf 8412526037914533249156) (lf 1794243) (lf 3293443) (lf 8412526037914533249156)) (node (lf 7449468971) (lf 1004422578034032798) (lf 3539321) (lf 7449468971)))) (node (node (node (lf 1409359877) (lf 11879686313) (lf 9003074085041039229124) (lf 1638535)) (node (lf 10134659219) (lf 7010609527555859234970) (lf 16040911023) (lf 13893009460)) (node (lf 106113677861009) (lf 1630403) (lf 2056427) (lf 17047347326)) (node (lf 1384489) (lf 1958095) (lf 3408169) (lf 1384489))) (node (node (lf 319495) (lf 3959840803) (lf 9076870068535266394310) (lf 12483493946)) (node (lf 954862087250813074) (lf 12685107373) (lf 1153052362329948336) (lf 126456051843126)) (node (lf 8338730055520019054755) (lf 8412670172895966150788) (lf 1153058959936815324) (lf 8338730055520019054755)) (node (lf 1400875) (lf 990909030104334484) (lf 3350935) (lf 1400875))) (node (node (lf 1155085) (lf 6936804533563976614036) (lf 128108608430249) (lf 12886278184)) (node (lf 88520954929289) (lf 106115691372703) (lf 2023635) (lf 1572943)) (node (lf 125906229436579) (lf 1044945627757707400) (lf 9445881521099197104318) (lf 125906229436579)) (node (lf 1417261) (lf 14832853147) (lf 3539303) (lf 1417261))) (node (node (lf 927837191354318982) (lf 9076626847213796245654) (lf 130307900350637) (lf 13087637548)) (node (lf 10478164998020239933460) (lf 106115557171377) (lf 1040503) (lf 17047249022)) (node (lf 30239724216359) (lf 1679437) (lf 3547567) (lf 30239724216359)) (node (lf 12819243183) (lf 1056801) (lf 3359103) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 15504023779) (lf 11543085063)) (node (lf 14026940557) (lf 106115288719529) (lf 15906480301) (lf 14362705964)) (node (lf 10805829783) (lf 9445602264933595545776) (lf 7986798647) (lf 15302459492)) (node (lf 127004935774371) (lf 14832738501) (lf 3244303) (lf 127004935774371))) (node (node (lf 9463472261) (lf 11879653521) (lf 9003074085041038983332) (lf 1753095)) (node (lf 3556941843) (lf 9224227823600260169882) (lf 16040960233) (lf 139650057355316)) (node (lf 2886000675) (lf 117111747322053) (lf 17114816699) (lf 15302574180)) (node (lf 101716168335525) (lf 1728595) (lf 3375413) (lf 101716168335525))) (node (node (lf 1630343) (lf 12550856883) (lf 9076870067985174806694) (lf 1245263)) (node (lf 87421443301523) (lf 864795044787683500) (lf 1007715) (lf 13423296570)) (node (lf 55528357437477) (lf 8486430125394151096454) (lf 1153055660864929980) (lf 55528357437477)) (node (lf 102815948431523) (lf 122609976533143) (lf 3342663) (lf 102815948431523))) (node (node (lf 647185) (lf 9002857885867424645268) (lf 1049465172316979368) (lf 13892911144)) (node (lf 828750302635278484) (lf 105015911309471) (lf 1859795) (lf 15436611686)) (node (lf 99517413499013) (lf 876623) (lf 2105599) (lf 99517413499013)) (node (lf 130304812884133) (lf 14832853205) (lf 3482023) (lf 130304812884133)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 15504007331) (lf 12214919222)) (node (lf 14027202705) (lf 106115288703129) (lf 15906480301) (lf 100067638165556)) (node (lf 12819095707) (lf 9445602263833815416992) (lf 16577781975) (lf 1736911)) (node (lf 100617059360931) (lf 8707854109071898083468) (lf 3326231) (lf 100617059360931))) (node (node (lf 10000375941) (lf 3691421747) (lf 108203214755541699262988326) (lf 15436144742)) (node (lf 117108257235091) (lf 4094124077) (lf 16040927441) (lf 13087719478)) (node (lf 12013838499) (lf 117111478853765) (lf 16846266557) (lf 139653278580836)) (node (lf 128105521160357) (lf 14295916691) (lf 3522869) (lf 128105521160357))) (node (node (lf 110511187370117) (lf 12550824083) (lf 7047274537) (lf 15302066276)) (node (lf 118208171548823) (lf 69823216705591) (lf 2023669) (lf 14362820666)) (node (lf 55528894341157) (lf 110514274869385) (lf 115457138711704186634616894) (lf 55528894341157)) (node (lf 129205167055019) (lf 1108003719927611542) (lf 3375461) (lf 129205167055019))) (node (node (lf 1187975) (lf 11437512784544503578646) (lf 9224444023324234498218) (lf 126455112319016)) (node (lf 1269787) (lf 140200551833775) (lf 2007269) (lf 1597519)) (node (lf 6641602578041397330052) (lf 1925325) (lf 3162371) (lf 6641602578041397330052)) (node (lf 8707709976289488437388) (lf 140202699612375) (lf 3408249) (lf 8707709976289488437388)))) (node (node (node (lf 1597603) (lf 12953460911) (lf 13134568226422340206628) (lf 1572999)) (node (lf 1812111379) (lf 833265998702641304) (lf 16040943847) (lf 13087703092)) (node (lf 14966841503) (lf 680003) (lf 2056315) (lf 15302516836)) (node (lf 6715398561535624495238) (lf 1712335) (lf 3211559) (lf 6715398561535624495238))) (node (node (lf 13221798021) (lf 3959873587) (lf 131407143526599) (lf 11543969836)) (node (lf 117110136316053) (lf 12953559227) (lf 1153052362330144976) (lf 14228570166)) (node (lf 15235080355) (lf 125908377182341) (lf 16443613373) (lf 15235080355)) (node (lf 8560118005452542083208) (lf 121510330785989) (lf 3473719) (lf 8560118005452542083208))) (node (node (lf 110512261243017) (lf 1387141674136125460) (lf 128108608659625) (lf 98967321215016)) (node (lf 6715326495144419672198) (lf 106115691405471) (lf 2007219) (lf 1572931)) (node (lf 125905424130211) (lf 1044949476249747652) (lf 9445881521099734106334) (lf 125905424130211)) (node (lf 1053944579064430763) (lf 14967087323) (lf 3359079) (lf 1053944579064430763))) (node (node (lf 1433735) (lf 7010591510958326464662) (lf 1941739) (lf 102266124582956)) (node (lf 102815008776339) (lf 106115691421881) (lf 16443547829) (lf 1753283)) (node (lf 8412526040113556504708) (lf 1925315) (lf 3326211) (lf 8412526040113556504708)) (node (lf 7449468967) (lf 1144036915530023070) (lf 3187075) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 106114751766673) (lf 9003074085041039229092) (lf 1105999)) (node (lf 10403094675) (lf 9224227824150620029098) (lf 17114718383) (lf 14228553780)) (node (lf 88521290481808) (lf 1728707) (lf 2056411) (lf 1753300)) (node (lf 10920940892388331929636) (lf 14027432137) (lf 3457321) (lf 10920940892388331929636))) (node (node (lf 581639) (lf 12282405043) (lf 9076870068535266394278) (lf 1573016)) (node (lf 954862087049461892) (lf 106115557138605) (lf 1153052362061512880) (lf 139650191573046)) (node (lf 1351717) (lf 1630279) (lf 1153058959936815292) (lf 1351717)) (node (lf 32438747504683) (lf 1098999269653364884) (lf 3547567) (lf 32438747504683))) (node (node (lf 3020038157) (lf 9002857885867424759972) (lf 15638241481) (lf 11274838056)) (node (lf 101715631349911) (lf 140200686117047) (lf 2023603) (lf 1695936)) (node (lf 95119098552453) (lf 1044949476249747592) (lf 9445881518900173848766) (lf 95119098552453)) (node (lf 90673421238059478307602444) (lf 14967070931) (lf 3211631) (lf 90673421238059478307602444))) (node (node (lf 1187857) (lf 9076653869361651826838) (lf 15906726061) (lf 13423181868)) (node (lf 10478164998020239933452) (lf 106115557171361) (lf 974951) (lf 1638479)) (node (lf 56628540153895) (lf 7315497029) (lf 3211529) (lf 56628540153895)) (node (lf 16040468655) (lf 1859683) (lf 3383707) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 15772459235) (lf 11543830572)) (node (lf 10805715081) (lf 106115288719513) (lf 15906676941) (lf 125355869110316)) (node (lf 12819112095) (lf 9445602264933595545760) (lf 17114783975) (lf 15436677222)) (node (lf 100617059377319) (lf 15906480325) (lf 3293455) (lf 100617059377319))) (node (node (lf 10000343173) (lf 12953460881) (lf 1892455) (lf 1753223)) (node (lf 3556941829) (lf 1548349) (lf 17248936173) (lf 102266795671606)) (node (lf 87650737709102135901454371) (lf 125907840344261) (lf 16846250171) (lf 15436791910)) (node (lf 92919941079177) (lf 1522266157645053970) (lf 3391797) (lf 92919941079177))) (node (node (lf 1122313) (lf 12282388643) (lf 1908841) (lf 1695896)) (node (lf 100615582834835) (lf 1564735) (lf 1007667) (lf 12482895930)) (node (lf 29139809902597) (lf 8486466157489704943750) (lf 2089087) (lf 29139809902597)) (node (lf 129204227498147) (lf 1108007568553951430) (lf 3195211) (lf 129204227498147))) (node (node (lf 647199) (lf 1499191) (lf 7449960491) (lf 14228455464)) (node (lf 828746454143238280) (lf 140200551866551) (lf 1859763) (lf 17047224446)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 17249067201) (lf 125906229502117)) (node (lf 8707709976289488486564) (lf 14832804045) (lf 3359091) (lf 8707709976289488486564)))) (node (node (node (lf 1335431) (lf 106114751783085) (lf 15772442787) (lf 12482723847)) (node (lf 7674638256168252833928) (lf 101716973658265) (lf 1957999) (lf 102266661453876)) (node (lf 14966579355) (lf 1597507) (lf 16577781943) (lf 1753167)) (node (lf 127005338427555) (lf 647239) (lf 3490077) (lf 127005338427555))) (node (node (lf 11074117765) (lf 3959857203) (lf 108203214782563847118569510) (lf 17046683655)) (node (lf 117110136283283) (lf 4094074925) (lf 16040730801) (lf 13423263798)) (node (lf 15235063971) (lf 125907571875973) (lf 16846135485) (lf 139653412798566)) (node (lf 6789194545579406164104) (lf 14698602707) (lf 3359031) (lf 6789194545579406164104))) (node (node (lf 92919001391241) (lf 6863008549520194945170) (lf 7047258153) (lf 15436284006)) (node (lf 118209782161559) (lf 69823216705583) (lf 2056437) (lf 125356808634426)) (node (lf 55528894275589) (lf 128107132035271) (lf 141304358985951) (lf 55528894275589)) (node (lf 129205167022243) (lf 1108007568553853078) (lf 3391845) (lf 129205167022243))) (node (node (lf 1302673) (lf 11437512780695877238806) (lf 1941613) (lf 139649252048936)) (node (lf 3959676955) (lf 140200551833759) (lf 2007253) (lf 1736771)) (node (lf 8412526040113757855906) (lf 1794255) (lf 3195139) (lf 8412526040113757855906)) (node (lf 4228259887) (lf 122610245099679) (lf 3449251) (lf 4228259887)))) (node (node (node (lf 873787397950718084) (lf 106114751766697) (lf 13134550210374361710628) (lf 1105987)) (node (lf 1812127763) (lf 94905178124558541550665770) (lf 17114718443) (lf 13423247412)) (node (lf 1318945) (lf 811075) (lf 8523833403) (lf 15436734566)) (node (lf 8486285992611741450374) (lf 1695943) (lf 3326247) (lf 8486285992611741450374))) (node (node (lf 73735) (lf 3691405347) (lf 135805726941383) (lf 12080840756)) (node (lf 117110136283269) (lf 103916399665325) (lf 1153052362330144944) (lf 14362787894)) (node (lf 12013887651) (lf 7822338331541218279556) (lf 16443482301) (lf 12013887651)) (node (lf 8560118009301034123400) (lf 121510330671253) (lf 3522871) (lf 8560118009301034123400))) (node (node (lf 6198790635083801870468) (lf 1387137825643986964) (lf 15638257865) (lf 100066832859176)) (node (lf 84122774184073) (lf 140200686117051) (lf 2056439) (lf 1597632)) (node (lf 99517413499043) (lf 936859236700815496) (lf 9445881521099734106302) (lf 99517413499043)) (node (lf 1053944578930204834) (lf 14832853203) (lf 3408231) (lf 1053944578930204834))) (node (node (lf 1433759) (lf 9076653869361651925158) (lf 15906726061) (lf 12886310956)) (node (lf 120407194820755) (lf 106115691421873) (lf 16443416757) (lf 15302418532)) (node (lf 8412526040113757855876) (lf 1925339) (lf 3482023) (lf 8412526040113757855876)) (node (lf 11879702699) (lf 1144036915261587614) (lf 3219847) (lf 11879702699)))) (node (node (node (lf 2483200005) (lf 12953460909) (lf 8707908163813707907236) (lf 1695879)) (node (lf 12013707411) (lf 9224227824150620029082) (lf 140203773485287) (lf 14362771508)) (node (lf 105563922088080) (lf 1859779) (lf 2056379) (lf 15302557796)) (node (lf 10920940888539839889416) (lf 14027432081) (lf 3522857) (lf 10920940888539839889416))) (node (node (lf 1122439) (lf 12550840499) (lf 8781695141208057757862) (lf 1245251)) (node (lf 954862087250813060) (lf 12953559221) (lf 1153051262549885104) (lf 12886425658)) (node (lf 29139809902627) (lf 1468216364241534982) (lf 1153058959936684220) (lf 29139809902627)) (node (lf 32438613270563) (lf 1098995421161226388) (lf 3178821) (lf 32438613270563))) (node (node (lf 3020005381) (lf 9002857885867424759956) (lf 15638241449) (lf 13087604776)) (node (lf 101715094446217) (lf 140200686117039) (lf 2056419) (lf 1736896)) (node (lf 99517145063557) (lf 1044949476249731208) (lf 9408965512754617893054) (lf 99517145063557)) (node (lf 103915728511147) (lf 14967070875) (lf 3285391) (lf 103915728511147))) (node (node (lf 3288473609) (lf 9076653868811560468630) (lf 1941733) (lf 11543371820)) (node (lf 10478164998020239884300) (lf 106115557105825) (lf 974903) (lf 1695944)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 3227913) (lf 88858040197222780681601030)) (node (lf 11745452199) (lf 6913040483) (lf 3441023) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 8781505959783715651750) (lf 15369789603) (lf 12080701492)) (node (lf 14026940553) (lf 101717107875993) (lf 15906676909) (lf 126455380754476)) (node (lf 14966595743) (lf 9445602264933595480224) (lf 17114783959) (lf 17047289982)) (node (lf 127005338443943) (lf 15906611405) (lf 3178773) (lf 127005338443943))) (node (node (lf 11074084997) (lf 7084346957107568115856) (lf 108203214782563847118798918) (lf 15301640199)) (node (lf 1243022085866012676) (lf 33539064504365) (lf 16040960209) (lf 12886392886)) (node (lf 11208532131) (lf 112713432342661) (lf 17249034429) (lf 17047404670)) (node (lf 97318121824393) (lf 14430150867) (lf 3473717) (lf 97318121824393))) (node (node (lf 1188959098322862084) (lf 12282388627) (lf 7047274597) (lf 1736856)) (node (lf 118207768879251) (lf 34638576148527) (lf 811059) (lf 13893058618)) (node (lf 55528894308389) (lf 114912455614661) (lf 115457138711704186634747998) (lf 55528894308389)) (node (lf 129205167038635) (lf 999917328870719638) (lf 3342675) (lf 129205167038635))) (node (node (lf 647215) (lf 11437260579116744491030) (lf 16040960235) (lf 14362673192)) (node (lf 828750302635278472) (lf 140200551866543) (lf 1728691) (lf 1638467)) (node (lf 125905692565637) (lf 1679555) (lf 17249067201) (lf 125905692565637)) (node (lf 8707709976289488486540) (lf 121510666338508) (lf 3252619) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 1876069) (lf 12483354682)) (node (lf 1204243) (lf 106115288604825) (lf 13503516619794991923246) (lf 12886376500)) (node (lf 12819095703) (lf 565315) (lf 16577650871) (lf 1753295)) (node (lf 127005875298467) (lf 778319) (lf 3522845) (lf 127005875298467))) (node (node (lf 11074183301) (lf 3557187619) (lf 131407277777095) (lf 17046757502)) (node (lf 99516071190661) (lf 106115557187765) (lf 17248919785) (lf 12214460470)) (node (lf 11476983971) (lf 125908377247941) (lf 17248919741) (lf 11476983971)) (node (lf 8560118009301034123428) (lf 14430134419) (lf 3408183) (lf 8560118009301034123428))) (node (node (lf 110511187435657) (lf 1482805) (lf 15638257893) (lf 17046896766)) (node (lf 118209782145171) (lf 106115691405495) (lf 2007267) (lf 126456320278586)) (node (lf 95119098552483) (lf 128106595147913) (lf 140204578693311) (lf 95119098552483)) (node (lf 837765199746654370) (lf 9076798001593970114710) (lf 3457381) (lf 837765199746654370))) (node (node (lf 1433745) (lf 11437512784544503480342) (lf 59930565189677) (lf 98967589650476)) (node (lf 3959644179) (lf 7084410014100092207262) (lf 2007221) (lf 1736899)) (node (lf 8412490009117514285188) (lf 1925327) (lf 3260675) (lf 8412490009117514285188)) (node (lf 7449485359) (lf 140202699579551) (lf 3473785) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 13134568226422339960868) (lf 1597575)) (node (lf 5570224147) (lf 94905178124558541550665754) (lf 17114718439) (lf 12080242740)) (node (lf 106113677910169) (lf 1614019) (lf 2089211) (lf 17046683727)) (node (lf 8486322024707295297670) (lf 1827023) (lf 3375401) (lf 8486322024707295297670))) (node (node (lf 188423) (lf 3691405331) (lf 131407143297191) (lf 12215058486)) (node (lf 810731505810817156) (lf 12685107381) (lf 1071986469257216176) (lf 125356540198966)) (node (lf 15235113123) (lf 8412634141899923931268) (lf 15906611389) (lf 15235113123)) (node (lf 8560118009301034107016) (lf 1098999269653364932) (lf 3359035) (lf 8560118009301034107016))) (node (node (lf 7379454313395251101828) (lf 1387141674136010772) (lf 15638257833) (lf 102265856147496)) (node (lf 101715094462613) (lf 106115691372719) (lf 2023651) (lf 1638592)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 9445881521099733975230) (lf 125905692565667)) (node (lf 1053944579064422562) (lf 16846135515) (lf 3457383) (lf 1053944579064422562))) (node (node (lf 1695903) (lf 9076653869361651925142) (lf 15906726117) (lf 11543273516)) (node (lf 119857371898002) (lf 106115691421857) (lf 2023543) (lf 15436636262)) (node (lf 1368103) (lf 1053962173398220994) (lf 3514795) (lf 1368103)) (node (lf 11879702695) (lf 1056861) (lf 3416479) (lf 11879702695)))) (node (node (node (lf 4630683653) (lf 106114751733905) (lf 9003056068993060733092) (lf 1736711)) (node (lf 7748434236364146507923) (lf 9224227824150619963546) (lf 140203773452463) (lf 125356405981236)) (node (lf 2617548835) (lf 1613893) (lf 17114816747) (lf 15436775526)) (node (lf 10920940892388331929608) (lf 14027399313) (lf 3309867) (lf 10920940892388331929608))) (node (node (lf 1237127) (lf 12148170915) (lf 9076843046387410583718) (lf 1597592)) (node (lf 1237015) (lf 12953559213) (lf 974947) (lf 12482797626)) (node (lf 55528894275619) (lf 127008023060679) (lf 1153058959399813308) (lf 55528894275619)) (node (lf 10994736874783114616866) (lf 9003002017000365523092) (lf 3195205) (lf 10994736874783114616866))) (node (node (lf 112159850864772) (lf 9002839869819446395028) (lf 128108474212521) (lf 13423149096)) (node (lf 6789122479188201341064) (lf 140200686117023) (lf 2056403) (lf 1753280)) (node (lf 125906229469349) (lf 647245) (lf 2105473) (lf 125906229469349)) (node (lf 103915460059301) (lf 9224371956933029675162) (lf 3309935) (lf 103915460059301))) (node (node (lf 9731940489) (lf 106115288719541) (lf 1941709) (lf 13892943916)) (node (lf 4228112407) (lf 141300197695649) (lf 8523800679) (lf 1736904)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 3326217) (lf 88859811084653856798556166)) (node (lf 12819226795) (lf 7181475939) (lf 1245319) (lf 12819226795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x52397c329076d 0x6240da437386e6 0x14841bb473188ae 0x17dc2d247338a3e) (w 0x17aa39ac5eb0b4b 0x49c0cb47378bee 0x14ea39cc1b5036e 0x1bc177473b857a)) (q (w 0xf941bb473d80da 0x8ac129473f87c6 0x1d0e2f185ce8e83 0x17d42c047458b4e) (w 0x1d1e00080690ada 0x3e402e80ef01da 0x3c0b7405d81fa 0x17ec2d64749800a))) (q (q (w 0x174e2fd85d28b5b 0x5ec20984290b96 0x1d2e28183fd0286 0x75a3a6c5ad0bd1) (w 0x75e0f581e70252 0x9423a7c22d04a5 0x1340da4751828e 0x13439c47538446)) (q (w 0xa3c16f822100f2 0x1d560a582508e73 0x9b23abc14104a1 0x1d662818429098e) (w 0x1d6e11081170611 0x1ce2264c5e50991 0xeac1dd45e585b6 0xe9c1e247398156)))) (q (q (q (w 0x16ae2bc85aa8ebb 0x16c23afc17b0851 0xf222d8c5fd0bda 0x147427445ed874e) (w 0x17e62fd85f88bfb 0x9722dac5790b69 0xf2a3b0c241015a 0x145c29d4763874e)) (q (w 0x1d9e18f83bc8ecb 0xd942c085f50b89 0xb2c2a5458180d2 0x1dae08680f68ed3) (w 0x19623b6c2210975 0x3923b7c28b051a 0x116c34f47718166 0x1b0430780148ee7))) (q (q (w 0x1dde05580148eeb 0x1de6310870b00f1 0x392377c6ef0029 0x121c29d477b8156) (w 0x1dc436e477d89d6 0x86411086748ee3 0x1e06054825c8eff 0xaf412e47838482)) (q (w 0xcfc21f478589de 0x1e2628383c88f0f 0xef2094c12902dd 0x13c427184070eee) (w 0xd641be833882df 0x120429d477786b6 0x1e3611f825a8f17 0x5ca3c7c15104b5))))) (q (q (q (q (w 0x1e460db81b5024e 0x1e22fbc5f70b99 0x1cdc2e64793841e 0x15e62bc858e8b9b) (w 0x163e1c9839506b5 0x1cde10781850369 0x1e23cac2d704e5 0x1e660fc8797820a)) (q (w 0x1e6e0c0824504e5 0xb5c3cec4db04f5 0x1e23cac1850f2a 0x1d1420a479f85a6) (w 0xd623d1c2550f43 0x543d2c3170632 0xb6c28485548f4f 0xff422384148f53))) (q (q (w 0x1eb611582548f57 0x1ebe0c0824504f1 0x1ec62788329083d 0xf2a3d9c3ab0779) (w 0x17ba3dac33f0a16 0x173c28885ef8aea 0x1ede24b85548b9f 0x96a3dcc5170a71)) (q (w 0x1ef627787bb8582 0xe161c283830a71 0x1eea3dfc47d0835 0x9823ddc4ef02aa) (w 0x14423e0c2c102aa 0x141c1e547c38e6a 0x7fc03c47c5874e 0x1f2616782768f8f)))) (q (q (q (w 0x1f2e0da8127036d 0x1f3616e82df00f1 0xdda3e7c5cf0f55 0x1f4e28c87d18a36) (w 0xa7415081050f8d 0x1f2433a47c78202 0xb443cf47c98ce2 0x1f5616586e48f3f)) (q (w 0x1e23ebc47d0dc1 0x16323ecc2e705d2 0xb8414d45778aee 0x163619f83ce85c3) (w 0x10623edc5650ec9 0x80c0da47dd8652 0xb860e082e08fbf 0x14fe29f84cd0a85))) (q (q (w 0x150e28082cb04d5 0x10543a2c74504a1 0x1304262854a8fc3 0x1f9628a82948fc7) (w 0x1f9e08683dd07e5 0xcfc3da84e3087d 0x11cc23f87d08fd3 0x104a3e8c53f0a7a)) (q (w 0x7ec03c47eb87fa 0xe7c03c41fb8112 0x89410980788fdb 0x1fc619183b68fdf) (w 0x1fc23dbc5170f6d 0xcac1ac473f8e7e 0x2c41de47f38096 0x1fde20284188feb)))))) (q (q (q (q (q (w 0x84403c47f988e2 0x1fee0a9841a8423 0x1e23fec3a9076d 0x102421c47ff8192) (w 0x11cc25948018926 0x584199841e9007 0x114420f480589e2 0x14f2403c4030652)) (q (w 0xaf43ed4809857a 0x20361d483be9017 0xc22407c08900f1 0x204608c821f051e) (w 0x5d2409c3d901ed 0xa720b6c16d000e 0x20320bac243059e 0x1cd4128480d87c6))) (q (q (w 0x14ec1c187d2902b 0x42407b47d18fa2 0x11240bd819a902f 0xdc01c826c9033) (w 0x96426982629037 0x140c0bd826884b3 0xcfc228843e84c7 0x9e240ec4030a16)) (q (w 0x8b43ab481f819a 0xae40e381e89043 0x2086153882083d3 0x1fc626f84cd0fe1) (w 0x5e60bc82c704d1 0x1cfa163c1770855 0x1f4c28c84df099a 0x1cfe28b86f90e32)))) (q (q (q (w 0x6b23e9c4610979 0x88425e482381b2 0x209e27d872c904b 0x1662414c0cd04ed) (w 0x13f435d482b8bee 0x33e0678278905b 0x982417c44f0835 0x116c20c483182ca)) (q (w 0x9d2419c485064a 0x15d42cd48358312 0x166e2f7859a8aeb 0x1c822f7c47f0831) (w 0x97239fc5170e7e 0x20e615e88378166 0x1cfe28b873f0e0d 0x1e241dc37d0979))) (q (q (w 0x1eb210dc21b041a 0x13441e0483d828e 0x139c1de43b98772 0x1e5a1e0c4f504be) (w 0x1e5e13c82770406 0xeea41fc3e307bd 0xaa41294841874e 0x211626c83b69087)) (q (w 0x1502423c22b04d9 0x20ac209484988da 0x20ae1fe84491032 0xad611e82b504c1) (w 0x962425c3a70779 0x854181484d8512 0xf341d683f2909f 0xa0c3ca48518796))))) (q (q (q (q (w 0x214e23f85388f2b 0x13a242ac4d50996 0x15f242bc5050816 0x14c0da457d8bce) (w 0x17cc2b580008bcf 0x88c02881b48ad7 0x61c24c843a8be7 0x106a42cc4cb099e)) (q (w 0x74242dc4eb02c2 0xfa41e4485d88d2 0x1b04399485f817e 0x183c03c46c18a46) (w 0x108c267841c8e67 0xe641c984ba883b 0x156c26a85588847 0x156e06680e68ab3))) (q (q (w 0xbae17582ed00f1 0x1c123c9c21f0f25 0xd4a430c65f0896 0x1d5a431c3170632) (w 0x50433448658456 0xb1413148678296 0x1ac433187150ab2 0x1e2434c399072e)) (q (w 0xd4a435c2d905ae 0x209a436c38306fe 0xf4c1e2482789f2 0x119c1bb486f87aa) (w 0x21c625d84bd070e 0x21ce24a84750971 0x21d622a84970975 0xce243bc2c5060d)))) (q (q (q (w 0x218c4384339862e 0x21c627e86b490c7 0xf661eb83d90539 0x1a1243cc22b04c5) (w 0x13e4416487b828e 0xa7c2708298905b 0x142c19f83cc8533 0xf1c26c83cc853f)) (q (w 0x159c24b84b4878f 0x21f62658442879b 0x13a243fc2d50ab1 0x111c37041318262) (w 0xdfc1c384b89103 0x14940e3829a9107 0x1cca442c2430a4b 0x3341e347338d8e))) (q (q (w 0xe1c1c481e6910f 0xf5c1e985569113 0x222e270855687af 0x34628780d104ed) (w 0x99428780cd0f91 0x1f261218675050a 0x123c2e285f50bb5 0x70c14d436586ca)) (q (w 0x13262fd84c88b8b 0x1e622edc4c70825 0x17ec2db47998112 0x15b62b680008b6f) (w 0x2236285833f0871 0xc22214c3fd0851 0x1f9a447c2db0ace 0x80442e47e7872e))))))) (q (q (q (q (q (q (w 0xd0e18c834290bb 0xd02250c3990941 0xc641a243418632 0xfd61cb83f4868b) (w 0xcda1f8c39707e1 0xe5c1f94337862e 0x65e020819687e7 0x6520c9c0410325)) (q (w 0xfc06941958082 0xe861c983a081a7 0x15a02ac03d00a9 0xc5c19a4057807a) (w 0x1d8627a8760866b 0x20323ddc23f0f75 0x13c4403480d89da 0x7ee1cc81fa900f))) (q (q (w 0x30242cc45710b1 0xec19e40c1806e 0xd601a8046867b 0x123a023c30f0641) (w 0xe4424843218722 0xe9618983a4891f 0x5f20bfc03902fd 0xa0c39b417d8072)) (q (w 0x150e11985428923 0xb8239bc23f0f81 0x111c3f542e18486 0x7a623d81e88f83) (w 0x17ca3f5c3a9107d 0xa3c3ad45f388c2 0x1fa628587e88eb7 0x1dda3a5c4490e95)))) (q (q (q (w 0xc740b747778f4a 0x1de03b87c682df 0xd923d2c3170fa1 0x108c43143658722) (w 0x176155805c8847 0x22b9c5730001 0x15c4000456f8ade 0x15c62c180688003)) (q (w 0x492034c58500d1 0x171c1d241258b22 0x4962fd8124874b 0x16822c1c5e30bad) (w 0x16ec2ce45858b76 0x16762fa85be8b23 0x15ba2b6c5f50ad9 0x1724000456f8bba))) (q (q (w 0x1a62e480688003 0x162a2bfc5b90afd 0x16e42ca458b8b72 0x15ce2dc85728b2b) (w 0x5218ec31d0029 0xd9c00a4317862e 0xc6e18d801486cf 0x52186c30d0029)) (q (w 0xdc400a43198632 0x1686375801486e3 0x522dcc6e90029 0x197400a45bb8cf2) (w 0x171e37c80148b7f 0x522e4c6f50029 0x1bcc00a45d78dee 0x178e34980148bbb))))) (q (q (q (q (w 0x522fac6d50029 0x18fc00a45fb8d56 0x460088376802b 0xdda004c00906ed) (w 0x185c1bb40138026 0xe34188833c86ef 0xd0e1ca8342867b 0xd121a0c3950681)) (q (w 0x18541864345872a 0xc660218318861b 0xdda2d0c61b0b41 0x13bc39b43778c3a) (w 0x185e28d87ea8c2b 0x16ea2dcc6190b71 0x18042df45bb8c0a 0x171e31785c68b7f))) (q (q (w 0x175a2e4c6290b91 0x18942ee45d78c56 0x186e31086ee8bbb 0x17d22f1c6070bc5) (w 0x182c2fd45f58c26 0x562ff80148bf7 0x179203bc07100ed 0x442fa45e585ba)) (q (w 0x1b6c0e181c70c3b 0x188636d81c70012 0x110231fc0110c35 0x9a221ec43d09ae) (w 0x8ac135465d8456 0x134c27383be8cf3 0x133426f83bc8d27 0x30c079809e8d57)))) (q (q (q (w 0x1082061c24b0756 0x148c14d40f389e2 0x1ba6278872e8dab 0x1bae027839f0119) (w 0x1bbe278840509d1 0xf1c1e4850b0685 0x1bd62d285ae8de7 0x1bde115867904a6)) (q (w 0x149612585250021 0x143414d81c30329 0x90c139827709aa 0x85414783008df3) (w 0x86c06486f88e5f 0xa143978301041a 0x9a2158c2cf0562 0x6ec3a346f98a02))) (q (q (w 0x18fe009863e8377 0x1cbe00980110ee9 0x14fc28c851b0916 0x4400a47378a7a) (w 0x138c1e247478026 0x4400985ba8f8f 0x146c24580088fa3 0x1fae29e853f0a32)) (q (w 0x6000859f037d 0x1fac39b41bf88ca 0x8fc0aa825a8b3f 0x167e363859e8e6f) (w 0x187241fc5b10a91 0x11ec36d87eb0026 0x14f428d853f0916 0x4400485f48c3b)))))) (q (q (q (q (q (w 0x242f147eb8026 0x146c431c0130022 0x14fc29e847308fe 0x442e448918d32) (w 0x1f4600487d09127 0x76a44ac67f08fe 0x49202dc20b00b6 0x14fa092c1bd0802)) (q (w 0x100615f81db8902 0x225e085811307bd 0x10aa397c0090e5d 0x140c0bd844907fa) (w 0x226e10181949133 0x4c00480110bf5 0x50c209489d8d62 0x218e34c8862913f))) (q (q (w 0x104a450c48508ee 0x169a451c3fd0892 0x50443d48a58b06 0x1fae36d87ea90f7) (w 0xc2c18282d90435 0x18fe004863e8437 0x229e19284510831 0x16fa10dc2bf0435)) (q (w 0x16fe00480130022 0x16fa454c16304b1 0xc5426445bf8cc6 0x13ac2a043138626) (w 0x158c37248ab890e 0xc7427448ad8ad2 0x9fc12e48af8636 0x8cc35448b18476)))) (q (q (q (w 0x146c3a343138626 0x1af23a3c6450a32 0x187433a48b38ad2 0x146428d88628c3b) (w 0x22de23e8684916b 0x224a45cc47d0d3d 0x1c4c23f80130012 0x22ee23f87ea9127)) (q (w 0x1faa449c47d1125 0x1af245ec5190a36 0x11f429c48bf857a 0x243a348c189d6) (w 0x1d1e28d85190c8a 0x231629e88c388fe 0x1b7231fc70b0c7d 0x116c19a470b857a))) (q (q (w 0x23262038420918f 0x20222c6c50b0b19 0x146c2df480989de 0x202429f847f08e6) (w 0x206c30448cb857a 0x233e1198262919b 0x1434205818f0875 0x8cc0bc48d188aa)) (q (w 0xffe1ff889e82f3 0x109a469c2050325 0x138c1de48d5891a 0xca420f88d7899e) (w 0x16742bd48d989e2 0x15ee00d8035008e 0x8d611a82370ad9 0x16761228247062d))))) (q (q (q (q (w 0x236e28780cd0ec5 0x1ffa1ffc46f07fd 0x21ac13a82770322 0xa9418347ff850a) (w 0x16941348251058a 0x6742cb85990b5a 0x166601883368b2f 0x98c21685830b65)) (q (w 0x1f0c12948dd82f6 0x846111821084a7 0x3022e2c2490b89 0x9a42b780ff0b12) (w 0x11743df456f84da 0x1efe1f2872e8b13 0x1bca46fc4e70775 0x10fa470c0bf07d2))) (q (q (w 0x59c1b948e38806 0x137420c48e582ae 0x239e23e853b0f4a 0x1efe36383e30f7d) (w 0x23a629d853f0a32 0x1efa475c51b0a79 0x23b6474859f08f6 0x2e605c80050179)) (q (w 0x11fc3df88eb0e5d 0x2f636388e908e6 0x14f22cfc59f0ce5 0x1d42397c51b07c6) (w 0x51c45147518456 0x23a619587f49147 0x392475c3e30775 0x23be05883bd0052)))) (q (q (q (w 0xf1a478c40909d1 0xe9c1db48f3817e 0x139c08980d091eb 0x21461e383cb10a2) (w 0xf14088809901a5 0x63c13e48f78796 0x9da47cc2450a1a 0x222e08181071116)) (q (w 0xef22edc5db04a1 0x20fc32e44d989b2 0x10fc21c8177091a 0xcec1e5483f8a02) (w 0x174c136842b017e 0xc7c1db48fb8b5a 0x23fe115825091fb 0x240627d844b0a21))) (q (q (w 0x14142a981130aa9 0x13c43ee4903892e 0x241619f88da8fbb 0x7ea483c4eb0a75) (w 0x142418283031116 0x13b4476488b85b6 0x21d448187ec91db 0x242627588e68fdb)) (q (w 0x159c36087cd0aa9 0x13b405e46c18a0a 0x16262758588817b 0x242e24984090875) (w 0x243624984091119 0x100c487c4eb0831 0x1052489c44f1223 0xd6a48ac251098e)))))))) (q (q (q (q (q (q (q (w 0x2054288491780a6 0x131c2268147102b 0x14143db4919897e 0x1e8412b491b8ac6) (w 0xeec1db80a1063e 0x3a408180e48f43 0x1b2c48286a4923b 0x2c43ba491f89fa)) (q (w 0x334072877b0f36 0x15523bac053050e 0x11a3cdc49f05ba 0x19ca023c56b0b7a) (w 0x16f615282ad11da 0x294117837b008d 0x94420984150146 0x22cc2de891904ae))) (q (q (w 0x17ac2d585f70d92 0x51c30686bf0be2 0x247c36440a5889a 0x29428889010d9e) (w 0xb743f640a5889a 0x240c28287b70fde 0xdec2bd460d8a2e 0x16bc2fb84130f56)) (q (w 0x8ac0bd82630b2e 0x1ec11281190d4a 0x183c16287cd05b6 0x13ec0a3844d0d8e) (w 0x12543df407b87fa 0xe9c28387a10aaa 0x1b2436584ed0b7a 0x15ee28b8147089a)))) (q (q (q (w 0x15ea2cbc4950f51 0x183436783fd00f6 0x2942af85610da2 0x1ee35e86c70c1e) (w 0x1b0a052c50d0ffd 0x16f203dc65700f6 0x1ec31c457b8ad2 0x16f6282879a80f7)) (q (w 0x125c1c0839f0d81 0xf362b383cd10ea 0x1cc409d88ff0d49 0x8841478053036e) (w 0x39c08c886a8d83 0x1b2c02980cd0eea 0x1b1c30786c30d92 0x9ec081811a8eeb))) (q (q (w 0x17cc029886b0612 0xa0c0c4850d0e62 0x1d6c03c479b8442 0x16b432e82c51022) (w 0x6d42d18177030e 0x18e414780530d82 0x15a4110879b0d4a 0x111422386c30d9e)) (q (w 0x1ec35e86c70c1e 0xafc2b488ec8d83 0x9440a586730d92 0x14442f885ab0456) (w 0x1a92360c6bd0d82 0x1ec14786c10eea 0x32413d46c18d7a 0x87c107886b00f2))))) (q (q (q (q (w 0x1b0431c427b851e 0x159416d87b68d83 0x13e436786a50da2 0x1b0427b84fb09fa) (w 0x15ec35e46c18d7a 0x6b22bdc6c90d82 0x126c39946c182ee 0x20443ad85070aaa)) (q (w 0x1b2c23083cd0bca 0x1b4411086c30c72 0x15ec2af85610e7e 0x1b1c30786bd00f6) (w 0xddc12688ae80f7 0x19521e6c0110012 0x26c1ef457b8282 0x4c1e6409b8762))) (q (q (w 0x9041458780879b 0x13cc0ac878c8c1f 0x1e0624387da8eeb 0x142c22c833f0881) (w 0x406080880e8883 0x9ca3b6c5690ed9 0xc6421f42738f3a 0x1e36201816102a6)) (q (w 0x5c2067c247019d 0xc623cdc005001e 0xa419c479d848a 0x38c01280e68053) (w 0x102424984428f6f 0x14ec26e84208f7f 0x1fb6275847d0f4a 0x6da3ffc051036d)))) (q (q (q (w 0x119c250480f80a6 0xc2408385569167 0x154a476c0790f9a 0x155247fc399072e) (w 0x248616e891f8936 0x6d2491c2cf0605 0xf9a492c03d0082 0x8fc3c7492786ea)) (q (w 0x6d4028886a8f1f 0x6d2492c92504ea 0x9e2494c1af004e 0xcda495c03f0082) (w 0xcde1de83bb0706 0x24b60a8815d0635 0x15542a9811307e1 0x249e1b58926925f))) (q (q (w 0xf12427c2bf109d 0x26418e493189ce 0x24ce1db83bb0062 0x34643580d100f1) (w 0x3421a0c0430681 0x114c47140d189ca 0xca422f87f691c7 0x62422c89248fef)) (q (w 0x11643c384e509ae 0x83c06847878312 0xcfc3c3843f043e 0x34622c850d0312) (w 0x238a3c3c21f0ffd 0xd523ffc1890a1a 0x442e349258786 0x14ea49ac7190026)))))) (q (q (q (q (q (w 0xca41de493788f6 0x24ee04280569273 0x24f6057815d04bd 0x239a0e0c1c10535) (w 0x2449a48e7857a 0x10c1a149358e32 0xd1602183448687 0x1f42061c0ab0185)) (q (w 0x15a420047d18cfe 0x22de24088b68803 0x2432489c47d1225 0x143c067490d88aa) (w 0x1de0368076819f 0x229a44ac4811129 0x100c41748a78806 0x24862b38920905f))) (q (q (w 0x4923fbc4f10fed 0x15a446541258472 0x1e36229878c9197 0x18323cbc92b0f2d) (w 0xc3c023460d8ac6 0x24ce2718932808f 0x2372068c28301a1 0x23fc47648dd8a06)) (q (w 0xe541cc843c91db 0x24ce2678932927f 0x250627683e30a71 0xca446b49438e7e) (w 0x235c20c49458fba 0x124c235494789e2 0x10aa4a4c1c708ea 0x140c0bd883d114a)))) (q (q (q (w 0x16d42e8494b87fa 0x252e224894a929b 0x170a4a7c28504ed 0x64a2bfc0350afe) (w 0x137420587a90b7a 0x16f6282843d0872 0x106a4a8c4731139 0xe0c463495388e2)) (q (w 0x1f32463c4210836 0x25561858305044a 0x72e16881cb0535 0x14fa034c0690bbd) (w 0x1d0c3e045df88e6 0x12ec1c084b492af 0x256619986928703 0x227236ac2d50da9))) (q (q (w 0x14e244ec3e307ca 0x1be24adc4d309c2 0xe1c29e46f98596 0x122400943878a76) (w 0x217c2a5447988f2 0x217e2fb88a28913 0x2576332844d0e39 0x99e13784c104cd)) (q (w 0x9be14484ef0f1d 0x1d160a387451145 0x21fe1cb839910fd 0xe4c1cc876d0db5) (w 0x173e2e787c08edb 0x1db63b684610df9 0x1c62451c4550df9 0x15a436d495f8ac2))))) (q (q (q (q (w 0x145c2b188fe92c3 0x255e4ab85a691ff 0x198a2e7c4470b9d 0x244136476d8eda) (w 0x259616d855892c7 0x1c3a4b3c1470339 0x16f44af470f910e 0x157c0cc83950732)) (q (w 0x1142c786fc910f 0x1f042e885910342 0x19fc0a188870e2a 0x157c25d8209043a) (w 0x113423683930732 0x13ec2e741a18e26 0x1442443c7130b1f 0x5dc27c819b0b36))) (q (q (w 0xe642de893f0e32 0x50c2268199072a 0x1c522cdc7130cfe 0x19fc0a1859b110e) (w 0xe6425d8209043a 0x684389846d0726 0x1db423e86db0ad2 0xe5c1cc89648343)) (q (w 0x21a411986c68b37 0x1f02363c6b110fe 0x141438a86c7129a 0x228c38a46c791fe) (w 0x50c2b085cf10d3 0x1ac4363871909fa 0x1b1e38981430332 0x13e40a185610b9d)))) (q (q (q (w 0x1b1c434859b0e32 0x11b41b6836f112a 0x1c4c0d084af0eda 0x1c3a0d0c47d0db6) (w 0x14ea1b6c395072e 0x15a425c436f8996 0xdb61b68644895f 0x50c389845b0df9)) (q (w 0x19fc10484450336 0x8cc37c459b843a 0x17c42c8859a8b9f 0x13f422285610a22) (w 0xbd426587da8b37 0x12e41cb855911fe 0xe4c0d083990ad2 0x137426a8442872f))) (q (q (w 0x1a62322c3950732 0x19fe15282bd0ea2 0x19fc29d84cf10f9 0x16ac22787130c8a) (w 0x5dc0bd85f10e2a 0x1c642b0859b0a22 0xe642b484b9072e 0x11140d083950726)) (q (w 0xdb435884fd0db6 0x198c11084ae86db 0xe4c1cc86db06da 0x1f1c221436d8342) (w 0xd42be8570872b 0xe5e2878828806b 0x12be11d828104b9 0x6841b689610965))))))) (q (q (q (q (q (q (w 0x95a0d0c3990726 0x4bc0c9436d8282 0xe6605782588727 0x5a42b8c3ab0635) (w 0xa2c41b457d82b2 0x191627988308b37 0x1502331c15d0731 0x90c13c467f8572)) (q (w 0x28418f87a28d33 0x12fc26083b70776 0x1b1e42484108d63 0x1b6e043808b0369) (w 0xedc1dd83850b31 0xedc01883ba8b33 0x149400488ae8df3 0x1e237ec1a1110a))) (q (q (w 0x6842f240798342 0x1c3e0d0879e8bcb 0x1fba389c1a10f49 0x6843cb47158342) (w 0x1db60d087cc8e33 0xbaa3cbc1a10fb1 0x6843cc42eb8342 0x1e7e0d0886a8f33)) (q (w 0x4a158c1a10561 0x68429240138342 0x460d080108a4b 0x86a004c1a10011) (w 0x684108421b8342 0x2960d080a48423 0x18323d1c1a11211 0x684428460d8342)))) (q (q (q (w 0xf360d083cc8f4b 0x9ea3e3c1a10fd9 0x684080427b8342 0x1f360d089548203) (w 0x239a23cc1a108f1 0x6843c947d98342 0x3460d080d08f27 0x10820d0c3a70dd1)) (q (w 0x1942374c4e30766 0x1d8a3edc86710f6 0xf943f547ed817e 0x20a624b843a8fdf) (w 0x20c601f804104e5 0xf2a41bc88b0f51 0x1b92424c03f0086 0xe6c259485189f2))) (q (q (w 0x158c460486988fe 0x21ee23988ba90d7 0x16e243ec4fb0dc5 0xcac1dc487f8026) (w 0x8941cf8422910f 0x125c22a85bc8847 0x10522dec567067e 0xca448945cd8b9a)) (q (w 0x228e16d891a9117 0x242eb48bb90e2 0x1ea2473c0110026 0xc5a47fc567092e) (w 0xddc484c0110026 0x2536199832f127f 0x1c0a4aac00902d5 0x4c2ee495f889a))))) (q (q (q (q (w 0x1e724b0c0090022 0xebc274479d848e 0x25a61f1893492cb 0x1e74471496b87ca) (w 0x158c29e48e38312 0x201447184e892db 0x1e72471c4530806 0x13940c4843f1252)) (q (w 0x25be27d87249253 0x1af24b8c4770841 0x145c41b49738552 0xbc0d648378aca) (w 0x1243db80e50f32 0x1ede02780788f33 0x12fe25f84c10fc1 0x10fa260c6ef1299))) (q (q (w 0x22c25a418f831e 0x1cc23f0c4b30117 0xae429d49758422 0x4400985c892ef) (w 0x4400a49798012 0x14841f5855292f7 0x46408b807892fb 0x2606055831892ff)) (q (w 0x59e199816701e5 0x157629083eb0ab9 0x1e24c1c2250979 0xf5c4a6498587de) (w 0x261e27883bd0776 0x21d213dc18904f5 0xccc3fa4875873e 0xa1c0c482728feb)))) (q (q (q (w 0x1e9419f87069313 0x20b406684f7050a 0x214427c864f0e4e 0x1fd627887f490a3) (w 0x153c4c388f91301 0x1e74274851f0a9a 0x100c06688db0792 0x1b741d387f509e2)) (q (w 0x13f427b86df0d4e 0x1bf22a6c63b10a2 0xb9412187c90b8a 0x25cc1f583e5055a) (w 0x13b442483c90d62 0x1a9c06684f7074e 0xa9428b86df09fa 0x113431d88510dba))) (q (q (w 0x153e2a686e1028e 0x2ac18c879d10ad 0x236c27683bd0162 0xc7c36e8517074e) (w 0x18ec428854f097e 0x113427e86a70dbe 0x12fe2a686e1028e 0x153628f85210025)) (q (w 0x153e42888bb097d 0x1ac6004801312f5 0x1bf642888a3097d 0x1ab23bec2bf0ef9) (w 0x13f42a786fd0b7a 0x12fe25f819910a2 0x18ea2a7c3e50d61 0x16f6428851711fe)))))) (q (q (q (q (q (w 0x196237ec91b10a1 0x23bc18c47c9897e 0x25d242bc0cd11b6 0x9142fa80030092) (w 0xa1c0c480cf04f2 0x33437e82ed0f92 0x16f442884f70dbe 0xbb6428851711fe)) (q (w 0xe044be89510969 0x115c2b189030422 0x16f63058517092e 0x204437ec9850aad) (w 0x21c42de86548f93 0x214427e84f705da 0x12fe43e82ed897e 0x138413989210329))) (q (q (w 0xb6c4a78285048a 0x33425f84f7104e 0x13f435c864d12de 0x1f222dec4fb05da) (w 0x13842de87950aca 0xb6c142894f1062 0x33441384f7097e 0x13ec27e86b90c9a)) (q (w 0x63a176c2ed12de 0x1464478418f8816 0x12bc054861a897f 0x12be3de816302aa) (w 0x20ba27bc51d0a75 0x244c23e83350066 0x15ae2b58586866b 0xcd22c3c4810a81)))) (q (q (q (w 0x17d219ac9130706 0x17d22dec0a9015e 0x23223dec15902d2 0x116c20d4827890e) (w 0x11fc431483188fa 0x1ede01e87b690a3 0x9da438c51d12ed 0x21f612186991136)) (q (w 0x226e0a8815d0c35 0x13a2451c4f11271 0x38245dc51d09da 0xf4c1a583f3020e) (w 0xd0c1e483bb077a 0x23c62878763074e 0x23c2023c37b008d 0x109427686df019a))) (q (q (w 0xa9412b437b8dba 0x4dc37082a1028e 0xf2445d87e7080e 0x1474122850f074e) (w 0x24042f885ab0dbe 0x1d3a09bc0a10ac2 0x4dc3a7c6bd12e6 0x35c05880ab0bea)) (q (w 0x17c42d5837b0142 0x196436e85611202 0x1c6209bc2810d1e 0x33407280e3010a) (w 0x12c3ce437b8a1e 0x22bc09988ba8fcf 0x3341d386991256 0x147427682430a1e))))) (q (q (q (q (w 0x23e61bd86de91e3 0xdec07287e70685 0x1f9e28780cd0f4a 0x56419487b30be9) (w 0x1b7a47fc4f502d2 0x1f9e09b84250fce 0x1edc3b888f10175 0x3c003818b05c6)) (q (w 0x90c34c887d04ee 0x62e066850f084a 0x24042f885ab0e9d 0xb8e05085610d1e) (w 0x62c17180b30db9 0x143c06687a50686 0x1f9c32c8137084a 0x241436b41378dbe))) (q (q (w 0x4dc37186dd0dbe 0x62e1f187ee826f 0xd6a171c0cd0f49 0x1dec42b4699873e) (w 0x1a623a7c0cd074e 0x117c1ac477188c2 0xc623d2c0530652 0x33c4c487af0f32)) (q (w 0x143414380cd05c6 0x1d3c36e40cf8312 0x143c06680530f5e 0x13b436e474f850e) (w 0x143c17183430e9e 0x2c42fa42e3850e 0x4dc17186de8e9f 0xb8c06786de85c7)))) (q (q (q (w 0xc62067c1370c26 0xef209bc77b0162 0xfc0a8892d062e 0x13d4072825f127a) (w 0x15c419b42e38166 0x13d412f815102be 0x14c024803d0166 0x1e6627588268ae3)) (q (w 0xef21a7c34f0685 0x1b923f3c3370066 0x1ef413040cf819e 0x8f42fe47bd89e6) (w 0xfec09d84148bfb 0x1fbe11e85fd04c2 0xe52413c4db1261 0x1f8c2a483e9091a))) (q (q (w 0x99c1358177098a 0x173a1cac0bf0a16 0x5ec21444c582f6 0x1d6419d88f28853) (w 0x1f8e0bd844b085a 0x152a42bc4730c7d 0x16c628a85cf0b62 0x3da43ec0af1151)) (q (w 0x1134288410b8216 0x23c61f1894c9153 0xe563da833f0729 0x102c45dc2491175) (w 0x246e11f831691e7 0x42e14d810b0541 0x1b5a3a6c74d10f1 0xfec4a4492b8652))))))))) (q (q (q (q (q (q (q (q (w 0x17dc43c84150dc6 0x14442f485eb0b5a 0x24ac370844d028e 0xc7c15689730cea) (w 0x1f0c3a8492d8a32 0x1b5c19486e1089a 0xf943f5892d0f87 0x13b41dd83bd07c6)) (q (w 0xf8c085492d874e 0x147412485870386 0xa9415689730cea 0x21e4371410b89da) (w 0x2fc2d686d70f6a 0x42c3a086f70b46 0x28405580b10bea 0x33c35383a7125a))) (q (q (w 0xa6440b88ee8b0f 0x171429286210bea 0x1f0c15282ad0cea 0xeec1de83e307ca) (w 0x23ca2e2c51d09da 0x17ac48086e30a16 0x17d408587410b4a 0x171405080ab0162)) (q (w 0x161c16282cb0d7a 0x1584353824f0522 0x1b741d380cf0cb2 0x31c1f986f28b0f) (w 0x184c47f87bd0186 0x30e11e80b3074e 0xe542e2c7ab0dc5 0x16b42fc85f70def)))) (q (q (q (w 0x113428885e90bd6 0xcc06186e1066e 0x1a9c11e82610276 0x2cc1de831f019e) (w 0x142c3714337874e 0xf8c15b83368f7b 0x13b41d380b30776 0x1b8c14f86f2866f)) (q (w 0x152c13180bf07d2 0x1af428a82330a86 0x17a42d685f9066e 0x24ac370844d0a22) (w 0x33c2b086130d4e 0x13b41d380b3077a 0x1f0e470854a866f 0xcc06181c70251))) (q (q (w 0xadc11e82610536 0xcdc16282cb0d7a 0xf8c1f287eb0a32 0x1a3c05983bb077a) (w 0x33c35383a70b0e 0x1b7c36e84ed0cb2 0x4a620688ba8187 0x16b42fc84890cf1)) (q (w 0xcde055874e84c3 0x1bca244c74d1201 0xebc06380e500a6 0x17ea2c3c28d0152) (w 0x17d23a6c15b029e 0x198e3c787830cc6 0x1e0c30d889b0731 0x4721ccc28d0f1e))))) (q (q (q (q (w 0x1d3e074891d0112 0x1bc03682f10a49 0x15c4063891a85e3 0x3a4071803d0092) (w 0xfca292c28d0166 0x2c2c3478f820e 0xa342b882e28b0f 0xd0c21881b685c7)) (q (w 0x574474874f035a 0xf24424831701b2 0xb8c26d823f104e 0xf8c292878f0b0e) (w 0x13b41d383bd0776 0x17d2171c28d0166 0x53c0ad805f05e2 0x11ec10c81e503ce))) (q (q (w 0xab44b986750c42 0x1bda0adc7eb054a 0x169c2d685f90e86 0x86611582510b46) (w 0x7a40f2821700bd 0x71e23d82b9038e 0x25c1e885730749 0x17e426486790a96)) (q (w 0xff428885e90b5a 0x20fa04bc22b088e 0x1b8c285833f0812 0x1af428a8461012e) (w 0x4fc0a58675038e 0x1b4c10c813b029a 0x102421f40978c22 0x1eac371850b067e)))) (q (q (q (w 0x6ac12885a70e86 0x1b8a0d1c13b0346 0x169c3a187ab121a 0x71c33a814b04a2) (w 0x25c16586bd0346 0x1b5c47483290dc2 0xf8c1f287eb02b6 0x30c1de83bb063e)) (q (w 0x1b741d384ed0456 0x68e06786a70ac2 0x1b843eb84070ff5 0x14443718445088e) (w 0x169436b85eb0f6a 0x35c2fa810b0e82 0x68c05080ab0162 0x1b741d384ed0186))) (q (q (w 0x68e06786a70ac2 0x1af40e682490545 0x25c2fa82c50596 0x247437080c701ee) (w 0x14c474832901ca 0x1fac0ad85190dae 0xeec18f83e307ca 0x33c35380c3077a)) (q (w 0x158436e83a709da 0x54c37040978346 0x5dc37181b3088e 0x3de222865d072a) (w 0x1b8445d84470f79 0x56e1d38153025a 0x4cc37187b11101 0x1af40ad81b30306)))))) (q (q (q (q (q (w 0x144422280f70596 0x16b42fc85eb00a6 0x1d042d185a50dae 0x2ac05885f50216) (w 0x15840d180970142 0xe9c06786a70186 0xea447540978dba 0x25c36f40cf89da)) (q (w 0xb8c36f40978d1e 0x25e06186dd012e 0x30e202847710b5 0x97a07bc40512e1) (w 0x5ba085c2410152 0x1f744a281338162 0x201c2be83bc82b7 0x5a412c41a38652))) (q (q (w 0x23a42e341ab815e 0x974273823f0fce 0x6ce059878304b2 0x150204bc0970dc9) (w 0xcd446041cd8916 0x5440ae8014842f 0x14f428e859e8433 0xb8e12085ba8547)) (q (w 0xe24441820103ad 0x143441a41d79112 0xff4224889e8403 0xb1e19d82c685e3) (w 0x3a219ac46d0f81 0xe1419c4389809a 0xa54091817e872b 0x44004887e8247)))) (q (q (q (w 0xe9624287d082ff 0x207a1e8c48110e1 0x7f41c944318a1e 0x9be15e826e8727) (w 0x63a292c40f116d 0x141c4be418f8a1a 0x1576283855c8a97 0x197207bc4eb01ed)) (q (w 0xfc499457185da 0x15f615f87808ae7 0x25b22c3c4d10dd1 0x13bc2fe459f8a2e) (w 0x188627588308bfb 0x1f32028c0510ee1 0x13ac3ec465d8ace 0x1ba626d89288cf3))) (q (q (w 0x10a213dc50d04f5 0xa3433144298892 0x1bde28688e28cc7 0x16c20d1c4f10345) (w 0xdac0e345b18596 0x16662768598838f 0x1f220d9c4f50365 0x13bc3f7474f8a0e)) (q (w 0x98617682608ee3 0x1e622bec4eb0af9 0x15a433c478182ae 0x10a628184288cf3) (w 0x16c237bc4f10ded 0x140c3f145b18a02 0x1dc615b87708f1f 0xae0f4802b038d))))) (q (q (q (q (w 0x8cc28a81230b9d 0x13ac277869e8247 0x2400988ae83d3 0x1afc28a83128f33) (w 0xc842ca85e08627 0x15240f984650246 0x16dc2fc85cf0fca 0x52091c2330b5a)) (q (w 0x21e2190c0b5015a 0x25422cac7510dea 0x25341db45e188fe 0x1ef601983168d7f) (w 0x113c4178419031e 0x2c4443418f8806 0x118410887ca8f93 0x19fe28e867e8423))) (q (q (w 0x117c3d8813311b1 0x10144a941338652 0x14543e185428f9b 0x218a3e1c5f90b5a) (w 0xb040ed47d987c6 0x146428d86be83b7 0x9446c46bf89be 0xd4c0438055004e)) (q (w 0x24fa013c32906b2 0x1f8e37c83b70646 0x1f9e18f833b06a9 0x1a723f7c8c30a7d) (w 0x14ea3fdc6a1067e 0x6f43f2481788fa 0x188c2c041bd8472 0xf743b542398de2)))) (q (q (q (w 0x8e638682388b03 0x1dae1bb80110f31 0x1e661c389510a75 0xe1c29d84670ed5) (w 0xf5e2aa853d07ae 0xe161c284851221 0x1a92233c4731125 0x1f4a40fc22b045a)) (q (w 0x1e5c48f47d3873e 0x13bc350482780f2 0xeb41f583c89063 0x20fe2b1878a906b) (w 0x11aa424c4731129 0x145c435485b892a 0x21c60a981ae90d7 0x185a2f7c94d0bdd))) (q (q (w 0x1254431487f87d6 0xe44034848e9103 0x8ec13f827480d3 0x220e4bf8096891f) (w 0xc622e2c5c50dc1 0x221e403815902d2 0x175e2eb84470b91 0x5a60b481590635)) (q (w 0x1b8433a81430cb1 0x225604b863a9113 0x2cc31d489b8a8a 0x230e28e853c915f) (w 0x1f7246cc45b0dad 0xbc309816f08fa 0x1b5c31d832911b2 0x17d4055863a91b3))))))) (q (q (q (q (q (q (w 0x20a6282882891c3 0x11b42af873f0a75 0x238e22387c10a22 0x238c37184571051) (w 0x1d0c2f580970a8a 0xab412b85a70b4a 0x49c0a7812d0cea 0x28409d80ab0bea)) (q (w 0x236437082ed005e 0x238e31d88af0d1e 0x5b4372873f107d 0x23ae45788d911c6) (w 0x1a3c1768097016d 0x7c42a448ff8a8a 0x23aa0f8c2cd052a 0xbc471879b11fe))) (q (q (w 0xb3627688af11b2 0x22ea470c02f11c1 0x25c36f83a70a0e 0x3c17680b70586) (w 0x53c166802f0d1e 0x53e45788e1025a 0x144242dc85b0fd5 0x222c36b48e18ac2)) (q (w 0xbb444d48e38dc6 0xf9442d489b8d1e 0x77c39f89430f72 0x1134288855f025a) (w 0x95c2d285eb05da 0x284152868f0cb2 0x5c40f1889b0dca 0x53c46c86e102da)))) (q (q (q (w 0xbc45782cd09da 0x111c3e7412d8276 0x52c1538250829f 0x15a43e3416d845a) (w 0x77e1f1854e82e3 0x7020f1c2b309ed 0x70626684d305a2 0x12ea153c1df0a79)) (q (w 0xad444442cd873e 0xa7215ac6bd0276 0x1e5c4138557021a 0xb4622d87a2821b) (w 0x4418b831b076d 0x13de1bb80130012 0x153e271840d0fc5 0x1e9440281530631))) (q (q (w 0x24223e3c13308be 0x9423e7c32b0646 0x132c4224827903e 0x24408f81be908b) (w 0x150c2e787e50a92 0x47e0f8801d0596 0x119409080930001 0x743f282970a92)) (q (w 0x3fc060400183e2 0xc2a049c26d04d2 0x3bc0dd40c18232 0x145414b87e501da) (w 0xc0c08c870e81db 0x159c40b40ef8616 0xebc06383ca8243 0x115c37482008377))))) (q (q (q (q (w 0xf141f58096837f 0x3920f8c2ed075a 0x33446d87af026e 0x4de02982870a1e) (w 0x2322100c5690a75 0x12942ab43af88f2 0x120c47383eb0aba 0x105a232c50708ea)) (q (w 0x1e4a23ac46d063e 0x11e6185830505b2 0xe1c1f1847311cd 0x141c2aa44838a76) (w 0x8fc3de83bc894b 0x2cc12c825d09ce 0x1934307862b0e3e 0x157615e824f1062))) (q (q (w 0x15762ae828b0c99 0x1f72374c5150ed1 0x158c3dc476988b6 0x9ae162826a8fcb) (w 0x5c22aec55d0dc5 0x15a43714831857e 0xca423e815a90b7 0x1c7c382845b0c56)) (q (w 0x21c20adc7290c9a 0xacc49141818302 0x78401681728e53 0x21c62b4830883c3) (w 0x14c230849112fe 0x18ac37182830442 0x15a4185489b8e0a 0x1e1c375821103c2)))) (q (q (q (w 0x220c026870508c2 0xb6c3cf82d705b2 0x1a84176862b1136 0x8840ad840f0aba) (w 0x1f4a0f0c6e30506 0x1bc23084bb1166 0x7843264211873e 0x48e165812283c3)) (q (w 0x144409d8445035d 0x48c2d185e904a2 0x1db4101872d0a2a 0xc2c367811912fe) (w 0xbb431580ef0606 0x1574350822b0332 0x23a43c84123851e 0x1c1427683a700a6))) (q (q (w 0x1444222871f0e4a 0x1a1c0b685a50bd6 0x48c15982bf0d9e 0x103c176864d051e) (w 0x216c371822102b6 0x78435c855d0d42 0x126c25287248247 0x18ac2f2830912fe)) (q (w 0x48c2b0873f0e5a 0x1b8c110885b051e 0x48c23087048247 0x141c3b686fc8247) (w 0x48e091864c835f 0xab40f0c3e31091 0x1474276853d0a76 0x1bf6152855d0d42)))))) (q (q (q (q (q (w 0x1a823c3c28f01dd 0x226e091855d0552 0x132c0e0810d0941 0x249c3e984b509a6) (w 0x1bf420084810a76 0x1b3c15686870a3a 0xa9438284611136 0x18ac110885b0246)) (q (w 0x48e371855d0d42 0x148c26984cb0219 0x1c7c241853c821b 0x11940f541c18a46) (w 0xfc4007879b03a2 0x20423483dd0b02 0x1dc49085550aae 0x132c08686d5053a))) (q (q (w 0x148c2ae862b09a6 0x1b8c0e082d5060e 0x206091815b081e 0x16ac38f86fd0ea1) (w 0x11342b085110be2 0x1b8c17682850d72 0x1a840ad81230cd6 0x19320e8c64d0aba)) (q (w 0x20439681d101de 0x1932040c6e30c56 0xb4c109830512fe 0x7ae371862b0e2a) (w 0x744396810d0381 0x18ac040822503d6 0x20637182b30dc6 0xf943e7887300c1)))) (q (q (q (w 0x28443f83bb077a 0x16407d80fd01d6 0x25fc112839f0dd6 0x13b449081af11d2) (w 0x1cb439f8507074e 0x158439287050e3e 0x14441fc83f70c9a 0x16942bb85eb089a)) (q (w 0x8b415482510b52 0xbb431580810d9e 0x48c33581470dc6 0x15a42ae86a102b6) (w 0x15943d440598dc6 0x14c14781b68103 0x3f615f893681f7 0x25fa000c5150001))) (q (q (w 0xafc28e82b105c2 0x47e28a811e821b 0x145c16d85650aad 0x160414e41238a12) (w 0x16020adc00f0492 0x217414d82990496 0x148c2aa855702b6 0xc1410f870e82b7)) (q (w 0x70614782b301de 0xdda0e8c2ed04a5 0x2c30d41eb87ca 0x189210fc00d0006) (w 0x87c02185ff11b6 0x15a43c5421f8c16 0x175a125c4d50996 0x18643f483590652))))) (q (q (q (q (w 0x144422287790c4a 0x34001803f0016 0x1ac0218041007a 0x87c27e807300e2) (w 0xacc1fe86c684a7 0x1ccc18f86290bae 0xf8c37488f50342 0xfcc02c862f012e)) (q (w 0x1ed426a850707d2 0x18641d38763078e 0xfc00580150c4a 0x1ac021800d0006) (w 0x87c27e807300e2 0x17ac2fb85e90bf2 0x2c30d825309da 0x742035c00d0006))) (q (q (w 0x125c22140718456 0x94e2b28808812f 0xf423082210361 0x117425e403d8082) (w 0x11c425941b18442 0xfec28280968533 0x1043a284130c56 0x10610f822b0086)) (q (w 0x11b43dc84ed0c35 0x1d0c0a5844d0082 0x3415687550b4e 0x100430280030016) (w 0x181c115886b0c52 0x1ac2af85171012 0xf430c4041843e 0x10040b980410c02)))) (q (q (q (w 0x34035855f1012 0x17d443585170006 0xf600680030016 0x1ac01e85610c5d) (w 0x1061f181ea807b 0x186a04bc4ef1015 0x2c001803d0082 0x1d8c4974041801a)) (q (w 0x78c0e7846b09ae 0x13b4239849501fa 0x158449386130b8e 0x34001803f0016) (w 0x1ac2af80730086 0xe020851906ea 0xf2005c4ef0e75 0x52c4ab40038006))) (q (q (w 0x162006c22b0eaa 0x1cc402c403d889e 0x1062128342807f 0x162021c4250689) (w 0x102402c406b8806 0x5ce21a805880e7 0x1620f5c49700b1 0x10fc02c421f8872)) (q (w 0xb8621d8058853b 0x1621a1c43d00b1 0x10940cb43458886 0x6562128194832f) (w 0x1621bbc45500b1 0x143402c43dd88a2 0x102621284628807 0x16221ac45900b1)))))))) (q (q (q (q (q (q (q (w 0x115c02c443988a6 0x10f621285e48877 0x16221fc50b00b1 0x10bc02c44438a0a) (w 0x6260c48058885f 0x162205c40b00b1 0x124c02c44338866 0x114624e8058889f)) (q (w 0x162229c49f00b1 0xcfc02c44558932 0x60e0c18058867f 0x16221bc43700b1) (w 0x64402c4187830e 0x6360c680588323 0x16222bc7b500b1 0x1fa402c4459903a))) (q (q (w 0x1196403805888c7 0x162234c42510c1 0x234402c447190b2 0x124e45380588907) (w 0x162052c0a500b1 0x240c02c44978c1a 0x127648980588933 0x16224fc82f00b1)) (q (w 0x243402c44a19216 0x142e48880588a0b 0x162286c88d00b1 0x1efc02c455d8f1a) (w 0x110622080588b03 0x1622c6c58d00b1 0xa7c02c40d181a2 0x175e37b8058853f)))) (q (q (q (w 0x1622f2c97500b1 0x222c02c45ff90ea 0x9ee13d80588c03 0x16225fc4bf00b1) (w 0x10941a74605920a 0x85e10b8058869f 0x162303c8f300b1 0x1ffc02c41a38346)) (q (w 0x63e0c780588c17 0x162306c80100b1 0x20a402c4385870a 0x171621285c48c27) (w 0x16230cc88700b1 0x10941084059837e 0x126c16e8558837f 0xdb6156836c8423))) (q (q (w 0x64a076c2ab01d9 0xc03c442583ee 0x10f6001843c80f3 0x1c3a0b7c00302dd) (w 0xc38a46258006 0x7ee00181fa8c53 0x1e5a315c0030ed9 0xc175462f8006)) (q (w 0x1936001879e85d7 0x1bca158c0030561 0xc1b3466b8006 0xc6e001831a86cf) (w 0x1e9a1b9c00306e5 0xc1b846878006 0xc76001831c86e3 0x86a18bc003062d))))) (q (q (q (q (w 0xc052421b8006 0x1a8600188e4814b 0x125a2cec0030b39 0xc47644978006) (w 0x40600181008d73 0x1e4a32ec0030cb9 0xc06846c78006 0x1b3e001874e81a3)) (q (w 0x25fa2f2c0030bc9 0xc13d46d58006 0x1b8e001883684f7 0x63a0d1c0030345) (w 0xc099418f8006 0x1bce00187c28267 0x1f1a077c00301dd 0xc3de46f78006))) (q (q (w 0x1c1600187ce8dfb 0x220a0b4c00302d1 0xc0d7470f8006 0x1c560018786835f) (w 0x702086c0030219 0xc23c41c18006 0x11e627a859a8007 0x166e1d3843f09d1)) (q (w 0x1c7e276828b1071 0x259c0f6807d0069 0x9b443c80ff1032 0xd60bd822b05da) (w 0x7dc081808900f1 0x2cc420407d860a 0x7de064807883db 0x1ee2392c0c904e5)))) (q (q (q (w 0x1932396c4eb08ee 0xa14182830b044a 0x1cce142888e8e63 0x193239dc64d0611) (w 0x1c523a7c059009a 0xb5c36a476d8566 0xc1a3bcc7310606 0x34e069810f0206)) (q (w 0x18bc0fc82eb05dd 0x154c25a87e10226 0xaa412841038aaa 0x10446d41f9845a) (w 0x9142744137826e 0x214a175c40b0806 0x14c418442ef8ad2 0x6f4076462f8602))) (q (q (w 0x11cc22784b481db 0x6f621d85690442 0x11aa3c3c4770fed 0x1e2e28c8073089e) (w 0x5d4182820f0201 0x14741598729059e 0x23f420b41018506 0xb3e0f5855282eb)) (q (w 0x6ea20bc47d093d 0xa2c3234729867e 0x1e4e08b86288f1b 0x1bf41de47798ef2) (w 0x1e6e03584e88f2f 0xef22f3c28f0bcd 0x10c34383a70156 0x4cc3d2815302c2)))))) (q (q (q (q (q (w 0x4ce19484f100a6 0x5861c1837f06b9 0x8842f9864d00b1 0x29202cc1890506) (w 0x464315435d8232 0xe222f9c65d0606 0x116c3d843898232 0x56e2b3815a8f3f)) (q (w 0x203a3d2c06b0ed1 0x8140cb47a788c2 0x10fc19f88f68f6b 0x1dc26d85568f73) (w 0x24840d74077820e 0x1f4c19a85fe8f7b 0xfe3a7803e866b 0x1b540c288230f29))) (q (q (w 0x17ce2b385f28e9f 0x21f203bc52300ed 0x132c26c47bf8516 0x8ec15d825c89b3) (w 0x5ba3e1c4f504fe 0x251c012816f8652 0xca43b48359004e 0xd1c1de402588b6)) (q (w 0x1f3e17688948f8f 0xe1c29e847b12d1 0xe341c8842688f7 0x116c0b787dc8fd3) (w 0xb2c0f186c48fef 0x141c38b47ff8abe 0x9b405f87ff0ec6 0x1abc11588dd02f6)))) (q (q (q (w 0x1fd43fb804111b6 0xe441c682ed074e 0x1c3427886d90896 0x112c17685110e12) (w 0x16d42f4864308fa 0x112c3f485d90ba6 0x4cc37d438d85da 0x4ce22e86430e12)) (q (w 0x19823ffc2210bcd 0x1d52099c38d0266 0xafc41f438d855a 0x1abc115838d0cfa) (w 0x1b540d782250e66 0x190c38685071242 0x17642d5873f09da 0x111c3f487170e12))) (q (q (w 0x157c17681330e22 0x17a428886d90ac2 0x1c4422387e90ba6 0x1da2099c2ed0266) (w 0xff438883fb08fa 0x4ce37d87090266 0x6be3a888a50851 0x19f621f833f0539)) (q (w 0x4cc37d80590db1 0x5dc2f386428e67 0x88438b85610b62 0x1bec21a838f092e) (w 0x1abe39986af0266 0xacc2b482210e29 0x1abc36286430e2b 0x125c38b46af8db2))))) (q (q (q (q (w 0x1682399c6d90ac2 0x168600980110012 0x1fa627584850925 0x200637d81330c01) (w 0xa9423689190825 0x15a4403c53d0a72 0x14442f585f7028e 0xbb43578661089a)) (q (w 0x145c2a387169017 0xe3e1c783910a26 0x202c1f283e30b41 0x14442f485f9071e) (w 0xbb44008711089a 0xe3e27686af0cc2 0x14341d3860711a5 0x1c3421f86050cfa))) (q (q (w 0x16ac0fc86c50c86 0x11340a385110be2 0x198437d813305da 0x11dc3ee43918d5e) (w 0x16841c887108b43 0x1bec099838f00e6 0xe3e37d813306ee 0x201a1c8c5630f9d)) (q (w 0x14442f585f7028e 0x1b62303c2ed089a 0x4cc3998709071e 0x113c40141338df6) (w 0xe462b48390871f 0x842330c06f0e1d 0xa0c00142118ace 0x1abe28086e88007)))) (q (q (q (w 0x1da1c4c28f0711 0x11843ff407785d2 0x1b16142877885d3 0xfa0adc2d502b5) (w 0xa3c3a7403f851e 0x17be1b485ee8dd3 0x3b2379c5010de5 0x140408f40ed8556)) (q (w 0xef409586fc823f 0xa2c30783a704b2 0x8e438480b30e3e 0x19c03280630c86) (w 0x13bc1b1836106be 0x18e0998697057a 0x22032c4730a75 0x19e1ad835906fa))) (q (q (w 0x2132031c0630db1 0xf12057c15d015e 0x21bc382412b867e 0x4ce21f833f0a0a) (w 0x1cc211cc15f0215 0x15a429f435f8d8a 0x25521b1c47d06c3 0x121424386438026)) (q (w 0x1374275890f083e 0x1902243c51b0a32 0x146c4a6848708b6 0x14b435f44878a32) (w 0xb2c244452d89d6 0xf942b0889d0b7e 0x14b41b180bd06be 0x1cfc28e8391090e))))))) (q (q (q (q (q (q (w 0x1afa1b1c5190a36 0xd8a243c4eb0a52 0xbc2dc83dd08be 0x2534127848701e6) (w 0xf7626e85190a36 0x13ac00883e50d7d 0xf2244c5190a36 0x12241ee815306c6)) (q (w 0x2534127848701e6 0xef426e85190a36 0x146c4a684df09d6 0x11f448741538a32) (w 0x1464207889286c7 0xf941df43dd8a36 0x146426f802f0012 0x54c36b44878a36))) (q (q (w 0x3cc0ac81538d2a 0x137428c851b129a 0x54a0acc3dd08b6 0x441f283bf015a) (w 0x121c22d81590b72 0x137427583dd01e6 0x146428d894d09be 0x146c4a684dd06c6)) (q (w 0x224c21040f38a32 0x1384385825a82a7 0x5643c686dc82b3 0x1b720acc4eb01e6) (w 0xf76418836381e6 0xd9a243c17106c5 0x3ac0dc8139013e 0x2fc14b829502ee)))) (q (q (q (w 0x16b42a182cb0b9e 0xa1407140eb8b6e 0x9c431483088373 0x4e403781d2852b) (w 0xc5c074829500ae 0xa140dc80c9018a 0x238202bc4e109ba 0x15c35980eb0bd2)) (q (w 0x144c26f84e109ba 0x1b24050844509f2 0x9d410284b880af 0x14442f480eb0d66) (w 0xbec17e86d50ac2 0x138426e805705ee 0x13e428984d509be 0x1b24050844506fa))) (q (q (w 0x147424385270c8e 0xd8c079873f0a32 0x108419883250836 0xf7427584dd090a) (w 0x1b2202bc4dd0b12 0x147402b80eb845a 0x15840e8405781e6 0x1cfc28e805701d6)) (q (w 0x121420d844501e6 0x54a02bc4dd09d6 0x440098009062e 0x1374275840f00ae) (w 0x5c202bc51b0a32 0x15e1b18057054a 0x228421083250d29 0x146443184eb09ba))))) (q (q (q (q (w 0x15e0ac80570a36 0x19e4079845b0dfd 0x4e6079866481d7 0xd820a9c45d0831) (w 0x11f426e890f0706 0x54a0acc13908ba 0x4400985bf0dfa 0x146c28c84dd09d6)) (q (w 0x243a0a9c47d00ae 0x137422e82211076 0x54c0ac852708fa 0x14007816a82a7) (w 0x4e60a98138801f 0x1bfa0a9c1270329 0x11f4275849301e6 0x4c37e849c82b3))) (q (q (w 0x146c28c81590022 0xb5c0a9415980ae 0x54e1428279129e 0x3ae07980eb0d35) (w 0x17c42d581f90d95 0x14742b0844b0a22 0x13fc09c80570276 0x334075873f02b2)) (q (w 0x15c26a84e102a6 0x15e0ac81390332 0x16b435984c50d91 0x158422585110bd2) (w 0x4e4079851d00ae 0x191c39f815909fe 0x18c02e405781e6 0xd6031803480bb)))) (q (q (q (w 0xd8a031c06301d9 0x3f444e405780ae 0x13b428b85650a7a 0x3b628b825281d7) (w 0x4aa079c2bd1099 0xb3a095c43f074e 0x113c14c41398886 0x8ec20184e882a7)) (q (w 0x5c6239896a82b3 0x6e603c81c908d5 0x205a0e4c1ff00f1 0x74e27982bd00ae) (w 0x1a6c36a887710f1 0x158439080970936 0x17642da82bf0c8e 0x10a42e985e90a22))) (q (q (w 0x1c7422584fb091a 0x94e1f385de812f 0xaf41cc42758566 0x11fc42b427989de) (w 0xa6602b88c0852b 0x21ba167c4ef07a1 0x186a192c43f067e 0xa0425743318c1e)) (q (w 0xd8611d82c109de 0xb3c0eb821d0db9 0x14fc28c851b0c7e 0xb0424084ef0a76) (w 0x72608281c8859f 0x1d921b1c4fd0a21 0x22408d43678582 0xdf613c86dc8113)))))) (q (q (q (q (q (w 0xaf42f943998c8e 0xf7636e828b0c52 0x1b7414582bd0cb9 0xf7403a86dd0daa) (w 0x13140f186c887bb 0x17a423685ad09de 0xd7c35983630b1e 0xb3c3408143057a)) (q (w 0x1b742b0871d088e 0x10641ee87208833 0xdf6323837d0cca 0x4e429d83d30529) (w 0xdf438585170b3e 0x5c031413989de 0xb2c155861b00b6 0x17f427486c9047e))) (q (q (w 0x5e277861f0dda 0x131c00b843f0e35 0x16142fb889f07f6 0x17c42f583d50b6e) (w 0x1acc23682950bd2 0x183c29d81430a22 0x2024332895d06be 0x158436e8279057a)) (q (w 0x1a0409c872109f2 0x13bc1be871d059e 0x3c41b240178c8e 0xa5c2a4817907fe) (w 0x16b42db85f90bee 0x17a42f582cb0466 0xd7c15585110d66 0x9e415e866512ba)))) (q (q (q (w 0x158431f86dd06f2 0x146428d86c909f2 0x5c289851d0e7e 0xb3c34086ed0c8e) (w 0x74c00bc37d0e3a 0x6ac30d405b8dba 0xa2c3ba84f30f06 0xb14252871a80c7)) (q (w 0x1c840d78595091a 0x3c602d869b0d66 0xb5410e80970aa9 0x14ec26586dd02b6) (w 0xaa43644097854a 0x16c34d86b3012e 0x1c84207873f01e2 0xa3411c409788da))) (q (q (w 0x7c12b40f189e6 0x198438c401f8042 0x1442010c55b019a 0x117c3d84139905a) (w 0x6ae176884682b7 0x1e0c43e87370b8d 0x1cfc23d853a8473 0xa84169881284f3)) (q (w 0x1b5407442958536 0xa6e1208964852f 0xf42150c6c104d9 0x15a414c42cf8722) (w 0x18ec137863085a7 0xd9605980b5002a 0x1ed21bcc05301d1 0xadc45f43dd8f96))))) (q (q (q (q (w 0x10662b481d2856f 0x18d432987150d1d 0x117e23981de8837 0x191c2b481e31186) (w 0xa24318447b8566 0x802243c76f0c76 0xf6423344899172 0xf6615988c303c6)) (q (w 0x19f2107c20f0da9 0x14e2249c40b0306 0x764161447588ea 0xc6e1d5831a8587) (w 0x6b4374804d0e75 0x9ec01f41ad850e 0xc6018859c807f 0x38a13dc3d307e1))) (q (q (w 0x1b54143838903ee 0x12be10786e883ef 0x324138881100f1 0x1b1c17a8724898b) (w 0x12bc0018287035a 0x15a426241ad8ad2 0x1cea0c2c1ad030a 0x15a4143804d034e)) (q (w 0x61407381ad095e 0x9ca0c2c287095e 0xa1c0d2804d0c9a 0x1b5406f41a5830a) (w 0x1c020d3c2870f2a 0x6b601f804111b6 0x9ce06280ab034d 0x6b623081ad0dfd)))) (q (q (q (w 0x9cc01f81370bb9 0x4de16c8724807f 0xa1c09387cb0d8e 0x15a44084273830a) (w 0x1b1c03c81b504e2 0xfc01781a70192 0x9cc2488185050e 0x61401781f6807f)) (q (w 0x39a0d3c1ad0922 0xfc0d3861b018a 0x6b424886d504e6 0x1934438403f850e) (w 0x6140d480d9009a 0xfe143803f034a 0xfc36f404d8dae 0xa1c02480e4818b))) (q (q (w 0x91c1bd4049819a 0x1ebc01f80490bea 0x126143850f019a 0x12401f80ab0db9) (w 0x2c436e40d9818a 0xfc02480d90bea 0xa1c28780cd0f5e 0x112c3094049818a)) (q (w 0x4241ef40c5888a 0x80c08987b681b3 0x1e741cb84310042 0xe9c02088ef0792) (w 0x8606688db0a1e 0x16620c2c3e30ff9 0x6961f1851b0752 0x69e20787db0069)))))))))) (q (q (q (q (q (w 0xe920d4c11304f5 0x5ec0d541ad88ee 0x1d7408883f283ef 0x1e6a138c33f08ae) (w 0x101c0ad427389d6 0xa1e21a849282b7 0x167c1d2c1e10a75 0x7c02343c98ac6)) (q (w 0x24542ed822f0462 0x7cc0be401f84a2 0x164c19e84270856 0x14e2023c56d0b82) (w 0x13b442487d107ca 0x5f41f5868282fb 0x145c09187a9092a 0x165a091c6750ace))) (q (q (w 0x1a020f9c5670a3e 0xacc1eb41238246 0x9c2117c4ed0aca 0x1fe43e84231874e) (w 0x116c19483e507c6 0x2382138c4ed0532 0x19cc0fc85a50bd6 0x1134319835f0566)) (q (w 0x19d417686510fb6 0x1a2433d82710d0a 0x48e34083910246 0x19d4091803f0c65) (w 0x101e38f86328247 0x19bc33a86810476 0x1f418141238246 0x109e2b4867480fb)))) (q (q (q (w 0x22c2139c05704e5 0x16ea218c2bd09de 0x15c48344918132 0x112c3af44af8a4a) (w 0x8240cf44c589fa 0x8de11b8962833f 0x6600c801d0339 0x7608c82250119)) (q (w 0x237a046c3910531 0x8fc171451389a6 0x2cc146837885c7 0x149e21f826086f3) (w 0x1a0a294c3751091 0x19c43a080a11082 0x2382296c4ed0246 0x1526091867109fa))) (q (q (w 0x15242f885ab0a59 0x31c12485ba8a5b 0x1e407282b30396 0xe240298673123a) (w 0x9443ed811f051e 0x17e42d588e90652 0x18cc1de85ad0b6e 0xe9c2f485f10142)) (q (w 0x1464341851100e2 0xf8c1f287d10ac2 0x19dc301867b0a5a 0x19c4115867509fa) (w 0x8c208fc4ed0246 0x15a413841cb887e 0x8c633a84470d0a 0x6b41f181a10d05))))) (q (q (w 0x115a0d6c3290a16 0xc9406786f90922 0x1a0c1d381cb0926 0x6b4342844d0ca2) (w 0x111427685450462 0x18ca08fc11f0cf6 0x19d43bf846101f6 0x1b1c05f82a081f7)) (q (w 0xa3c029891d01ca 0x18cc128813b0fb6 0x17c405085ad0b56 0x13f428880710bd2) (w 0x19ec09186710456 0x111c24b41ad8cea 0x1a2433a8685035a 0xd6c67b023e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,285875019632780511079526689818599990122230186462322694),(1,9445602263833748250784),(4,128657491853445),(5,1153058959399592117),(6,32644797613770723289374765),(7,810742502202318995),(8,128657491853459),(9,128657491853475),(10,89070643593348),(11,140752790913205),(12,10920940888539839766533),(14,7674714813513627435144),(15,881506399096678746057485877254),(16,5152336219054317499281418027450471),(18,8707894644217055068328),(19,70126147105811485945036952),(20,1026937276964839561),(21,8670811982892906086549),(24,108314177724565),(26,421999318527433381537154792334583675273220),(30,15638241382),(31,106115154387097),(32,13423403111),(33,14362927207),(35,3991994021096221501338927721808620754936315908),(36,12282306713),(38,109963445084313),(40,110514207531153),(42,756688309946753156),(43,2056421),(44,905329640255856742),(45,17181606069),(46,386576056282922745696885156351488821428230),(49,8449563654995467215001),(50,1153058959936807100),(51,70730720718601240926290053),(52,38085258972452033805811718),(53,15369789542),(56,4722834890219932000276),(57,15772442726),(59,9445881487010913591455),(60,11678236816),(61,102261359853621),(62,77378373754336014710923415),(64,1148555359906439351),(68,97317584879768),(69,9445804952208547651729),(70,15369732149),(73,93702007941293739505664018),(75,633889379897736632408233254953),(77,9224371956933029175443),(82,7121267469050499432550),(87,7121289988698977542277),(92,116560313385109),(94,1153038615213195322),(96,77378373745326615895941265),(97,1058473471150203013),(98,1148542160934346793),(103,14698586260),(104,7933005281335363051622),(105,633883637721706630220229042322),(108,75566055071195379098968215),(117,77076880182706104547254326),(118,140202498072757),(119,77378373745328265700442265),(120,1031423831812808851),(121,869294245227561108),(123,129207985799332),(125,905318094444199980),(126,9445858999802323804333),(128,1153027620029784233),(129,633902378359595186579071369408),(133,9002839869818506780819),(134,869297544702042265),(143,7859087664359192043564),(144,9408965511654502047932),(145,12282331180),(146,124825391170226766032961571),(148,9076856547289614213283),(149,999917329072070758),(150,117110874611861),(152,75566940623001156505100451),(153,8154429271610985324646),(155,7121271975399778410649),(156,1693493110082895976),(167,4722897964257302315044),(169,9445791439210440949862),(172,75566866754951270469378150),(173,8449568162991865888931),(176,1044956623343788168),(179,8707894651364685750405),(180,1031440325292630162),(182,1387164214527172653),(183,8449631219985866236036),(184,1144044612312801406),(185,135805726679142),(186,7221142000137945274094679464124452),(188,11437512782895236112425),(190,77380476881335295824724012),(191,128657491853512),(192,70126146975197199670255779),(193,92919941062758),(194,134155117174980),(195,96218610196582),(196,100616656707686),(197,128657693253824),(198,96218475946086),(199,73753182891128349166551142),(200,100617059360870),(201,819750800968704162),(202,783718705347706983),(203,819750800901554279),(207,10921269685947455553544),(208,1031445275377049801),(209,8449568162992671064166),(210,1153046863630999752),(211,3457018428676490589790543453562974070143762436),(212,122610379309247),(213,1396146124611698710),(214,68916630805698771906109484),(215,33249260523578037876727849),(216,9445795941159391469737),(217,628942456587850966809145712766),(220,619041959436878880844551536784),(221,1108003719121936531),(222,129205569658982),(223,77380624306646005100716135),(224,9445602263283052839065),(227,8670811982892906086532),(228,105014837387408),(229,9371927892375014809702),(230,9224471036123892121773),(232,4722834890219797757972),(233,140752857866421),(235,5192881236963685159697925245632685),(237,140752253788333),(239,128657693253784),(240,130306960695340),(241,1153055660864708795),(244,16442490932),(245,17114718310),(246,9003002018100078354585),(248,74357018548586763449999413),(249,140203504705719),(251,11437445226701668032534),(252,169328750534692),(253,131403519107230),(256,1126034063100485820),(263,869292046204280985),(264,140202632290479),(267,77380476926377339345502310),(268,815244452360814738),(269,9445602261634725028000),(271,9076870068534930620518),(279,631424986976027311623326097586),(280,7859218293490417721388),(282,14499438109751106387972),(283,11437512780695071793171),(284,628947291368774205592053162110),(293,135802639581357),(297,9445791431512718672060),(300,846777897163456660),(304,68626385287536470470765123845776400437),(305,11437445230550093021225),(307,1396149973036613654),(309,11437841578103627202582),(311,106115020169379),(312,9445764407165436919852),(313,1108011416508842086),(314,77379923406952191361556667),(316,77380624500321131318059134),(317,122610379309214),(323,968384432145981542),(330,619036819915513837709581172882),(331,7121271970451103580296),(332,17181745372),(333,75566940623001156840759443),(334,9076843043636752203878),(335,999917328266346598),(337,9445831965007264825388),(339,77380476926380088191582360),(344,7121285486199130292377),(346,604183655027348576219662073893),(347,12685058106),(353,864795044787683373),(355,108206203411816663474823266),(358,9445804950007443751057),(359,134152969363509),(360,140752857931964),(361,15369732289),(368,9076870068534930358374),(369,815249950388551724),(372,905329639316308121),(373,9224471030624857383014),(374,974901),(375,1126034062026842305),(376,13134568225872583958569),(390,89070240825411),(393,15237848374478862467139),(395,108312768168068),(396,109412279795844),(397,117112149655684),(398,124805442584708),(400,959366237305110677),(402,995415928602173542),(408,604178819360995138195539828868),(410,7221171721276546169902663818059812),(411,959372284619071637),(412,1026937276964839556),(414,2670663),(415,118210990497894),(416,14362935495),(417,1071984267951915110),(418,9076870065234516426854),(423,128106460422247),(430,7121267469051036377190),(431,1153027620096893081),(432,954863738464608409),(433,206716776808503),(434,959366236432646184),(435,9445881517800527667373),(438,1387137825308483604),(439,1153058960138141884),(440,120407396073604),(441,129203489095812),(443,15638012006),(444,7859218298442515480729),(445,7932928714643803938964),(446,1153046863160975463),(448,1153052362061488304),(450,77380476926378989753835622),(451,1153058959936561340),(454,1387164214124494893),(455,1153050712794071142),(456,2105397),(457,100067035119783),(458,77380476926376789589663876),(459,7932955736791659724953),(460,14228562089),(464,114912656949392),(466,77380476926372941366001708),(471,73752924587170621149184163),(476,120960574849172),(480,7859195782094451409044),(483,122060220711062),(484,9408965511653428265004),(486,5071211541165355067697820354396340),(488,140753864450221),(491,633902378359595189874518884530),(492,77380255335743431680344164),(494,4848070355068280757613172922318951),(504,122610177982622),(505,139652943790238),(506,139652943757470),(511,13134563722822712401961),(512,14765531309),(513,16577388646),(515,7859182269646100594732),(516,1049464070926041191),(517,15235047526),(523,134155787862118),(524,15369511093),(525,102816417218600),(526,1062977070777794724),(529,77379812740001846319915153),(530,819752450236145826),(531,17248387116),(532,13208364209366676987945),(535,131407277514854),(536,106115154485396),(537,131406874861670),(538,128106594902118),(539,131404995551334),(540,128108473950310),(541,15637749862),(542,77077581158982553905078375),(543,16577650790),(544,8781618563517892575334),(545,17114783846),(551,16040943718),(552,140203773485158),(553,140203772993638),(554,16040452198),(555,968389382095683686),(556,1031442525658071142),(559,130306960695448),(561,8560257634633176498278),(562,1031441426146426982),(563,15906586724),(564,109962437927015),(568,134701919838310),(570,7221171719766975513548490386743332),(572,7859182273494592667801),(573,134153372131480),(577,1071967224515027046),(579,12416622632),(580,75566866606320387936256052),(583,9076667383459068944550),(587,140201223004262),(588,1153061709117907046),(590,15369535590),(591,1099008066819752038),(592,1108014716520022118),(594,9445881521099197046974),(599,140752857825324),(607,9076897091780888379494),(608,619044377030187124733630783666),(610,13208364209366475661353),(612,15237560108916392214578),(620,135803981824148),(635,9003065071243976417484),(642,129207046316134),(646,8781695138458540515430),(649,120960574709908),(658,15906676780),(659,68625756520434573859910061693241581621),(660,15906725932),(671,140753327849660),(673,1396185707433091094),(677,1153061708313092311),(678,140204578537635),(679,73752850809213622878281891),(684,1153061708313116862),(686,74357387276285060783947878),(693,10219793473103403728900),(695,51509978324423430732668009649052631044),(696,1396149973036736550),(697,1022438075987673239),(698,3481897),(699,3514653),(700,3547421),(701,6715371477258046119973),(702,140203102052525),(703,179771224956932),(704,1108014714238320742),(705,3481959),(707,8707894648615906992292),(709,3350807),(710,8191322758109136601190),(712,3547433),(714,31133566376635756515336233),(716,77380476854314797572440264),(717,75566866754954021261688934),(718,108314177724548),(719,140204108906684),(720,8671014675666288943305),(722,3416373),(725,3547445),(726,3383607),(728,4722938491703327645734),(730,3547447),(731,3383611),(734,864790645130338453),(735,1053962173263708200),(738,13135108706756270260260),(739,1144003375592931454),(740,1026909785281298532),(742,13909313461470162878500),(743,1396185707433091110),(745,3383655),(747,75566313294082264026914918),(749,881506399244266231986502672420),(750,117658617004164),(751,140753260740796),(752,130306759114806),(753,810737003167514676),(754,6789226070776260657254),(755,70125113998057619821215897),(758,1108007568553975958),(759,73753109117679898526916813),(763,3416421),(764,3383679),(765,819744202422255670),(767,9445881494157000843366),(768,125908377215078),(770,7933059328928937877606),(771,633900866980842585335576043561),(773,1031433178601300070),(774,1108014716520284262),(775,9002880406064584663187),(778,99517413482644),(779,122060489269402),(780,69218862391245859177250918),(781,116559105376388),(782,9445831965007534325804),(784,125909249630372),(786,106115691405456),(788,12953460894),(789,140200686117008),(791,8154330179773658431648),(799,128657491919052),(801,70730204146705235658997925),(802,8449455562006669402260),(806,106115691372688),(814,1148524020469530784),(817,9002875902464957423769),(821,999917328870736022),(830,8560307181928007909478),(831,1099008066215960749),(835,8560194562796574277764),(841,990909029164671124),(844,1044945627757289608),(848,1058471818124632210),(853,138003005079700),(855,14093889002891697938487),(856,128657491853464),(860,5192928283521803565765178365952144),(871,5192928283520659867635906774376601),(874,106114550341785),(877,8560230603689764896913),(881,1148524020469530807),(885,7416383839136856023180),(887,75566940582470409327886514),(889,8377167544001017402536512350281783),(890,2548021),(891,69219342060636069860417682),(894,108312969625746),(898,1053962173867958469),(905,1153055660864741564),(906,106115422822553),(911,959372835650158745),(916,9076766468696171503718),(918,1153061708111847644),(919,1153055659724021948),(922,3088693),(923,9002857885867424719011),(924,1098999269652897939),(926,864796144299327633),(927,2056318),(928,1387141674270367764),(929,3481957),(930,32644797613770723155132457),(931,16845996184),(932,1026915284316102803),(933,33249445000048514215288873),(934,6715394058485618589750),(936,11363649245956488470569),(937,8560118005452541993105),(938,11363649245956354228269),(939,11363464594523139973161),(940,886458763938104537794700689430),(941,9445602264932320272537),(942,1108007568553976006),(944,959370087072440467),(945,1108003720128938134),(947,1098995421160833093),(948,1062975421309165769),(949,75566940623005555088785586),(950,9445602263283522674841),(951,101716973527080),(952,7221146948874828505304974265983044),(953,1049449226176331828),(955,70126110207819738898301060),(957,7859141721854412218504),(958,1153058958929830061),(959,11879653420),(960,125907236135075),(962,869295895300423828),(963,1058471820809281705),(964,1148539965200285846),(965,129758144053350),(967,886458768070675113715790438441),(968,4706083584322330994628697533776004),(969,106114751668377),(971,73752334255314422256009362),(972,77380476926371290420789302),(974,109413689352324),(975,1031448573777617060),(976,40545916528978666669538833646580310052),(977,140753059487932),(978,1062975420436652134),(979,7416419876731041906841),(981,1603338098971279396),(982,1387138925356941332),(985,1098995420221309075),(987,905319193217540233),(988,64987511342120867013501030),(989,101167217877155),(990,77380661420849020255346832),(991,7121289988699245977733),(992,1603340847884836900),(993,7859182270745813557396),(994,1148536116775272598),(995,73752334255338614129483924),(996,990909029500002437),(997,8560118009301034098824),(998,1099007517265797284),(1001,9445795925764081000593),(1002,1144019862696714295),(1003,15906373732),(1004,8634071639125399076916),(1007,70124745022643749386526856),(1008,1153052362330144913),(1009,73753109063630654812078281),(1010,140204109037788),(1011,936859232539041861),(1012,125907840344166),(1013,128657491853504),(1014,1108003720128938007),(1015,1153059508081623192),(1016,1130524467044917449),(1017,8560248627436069265541),(1018,1031441426750316677),(1019,8707894644217054699652),(1020,1099007517265797316),(1021,905332938588864564),(1026,8560320698775009304709),(1028,1153058958325850293),(1030,120410819035284),(1034,38689980127676879197323300),(1035,1153058959936757948),(1036,89464311135655545251635236),(1037,1396180759362289671),(1039,102266795630643),(1040,1387141124380270633),(1042,9445795942808658911401),(1043,11364032118995359801380),(1045,32644797613767974040444964),(1049,1099004218328064201),(1050,1148553159608295574),(1054,11363649243207575085076),(1055,1148555360309051565),(1056,1098999269787607188),(1057,1387141124380311572),(1058,135804451725508),(1060,15906586668),(1061,1098996520874180756),(1063,9445602264933327020201),(1064,1067481769178464308),(1066,140754066047181),(1070,131403183644834),(1071,15385071002865149321257),(1073,1053962173263806516),(1074,11363464595622852927529),(1075,1026913077574344741),(1076,1153052362061488329),(1077,17114636508),(1078,1044956623343788230),(1079,1108007019066613958),(1084,11437445230550093045801),(1085,15906586816),(1088,9408915957763271983156),(1090,8670825501939333521581),(1092,1026926279700840485),(1096,9445831965007265824820),(1099,9224362949183414984863),(1100,13208332683067693391913),(1102,1053963823135244342),(1103,107598382910851810972770345),(1105,1031441426750709908),(1108,1693423836555157545),(1109,1126025815689494701),(1110,2105470),(1111,117110874742933),(1114,138002400968756),(1115,15905620012),(1116,130304208306228),(1117,9076816014892967878819),(1118,16845996224),(1121,1153055659790926011),(1122,9445831974355262210200),(1123,604186074244249558057103949956),(1125,990898033041670184),(1126,1396215947962236935),(1127,11437445230550361497641),(1130,108207678930658481849253958),(1131,124808865546388),(1133,968391031162069145),(1137,125908377141350),(1140,9002970490153102155909),(1144,1053968221718880453),(1146,1098999269787607236),(1148,7084378487253164564628),(1149,562187348275498763073344709732034985476134),(1152,206716776800297),(1159,1062977070778040516),(1163,8560226109437932544153),(1166,828749752879448200),(1168,1148555360443310255),(1170,67405547480326508163293320),(1178,1144042962843959422),(1181,900812295256481924),(1184,1153058959399805141),(1185,1153051261677510782),(1189,31133566412661804620914708),(1191,74356059205296692592320662),(1196,8449599694786998206597),(1197,140753327849651),(1199,125357748199465),(1200,128657491935436),(1203,89464348029142592689324040),(1205,1144042963045359742),(1212,1053967671761666148),(1217,9445795942808658911377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b433a856504e1 0x6b633d811f0d12 0x3ea124c55f04e1 0x17442d582510276) (w 0x19441db831f0822 0x212429b87450752 0x48c338822b08da 0x8c427685170792)) (q (w 0x1a1433a849707fa 0x1a2433d81ad0492 0x118425a40fb823e 0x129434142318efe) (w 0x8c43288595058a 0x3ec4a1817d092a 0x19d40918671092e 0x6b412486850abe))) (q (q (w 0x47c34485170cf6 0x129413d855881f7 0xef208fc07505ba 0x48e27a832b016a) (w 0xa2c059804f052d 0x139c09182e2809f 0x5f619281ca8247 0x6b633782bd0ce9)) (q (w 0x19d40d684790c65 0x19ec07d866f0246 0xe9446140fb8d02 0x147421380fb054a) (w 0x101c33741ad89da 0x19d40d686730552 0x7840f141ad81f6 0x19bc15486731186)))) (q (q (q (w 0x19d427681ad0246 0x3ee21380fb054a 0x1a02091c20f0381 0x18ba07dc67b01f6) (w 0x22bc34741ad858a 0x210436f41c18722 0x70629881c109da 0x3920f0c3a70dbd)) (q (w 0xe82072c0e31276 0xe3c227808b8116 0x92620787d6841f 0x10740c5812d077d) (w 0x924278845b0ff2 0x4b636b81e10652 0x7ac25a86290205 0x1a32081c4990886))) (q (q (w 0x15a408041e18836 0x92615f80fa8203 0x21740e781fd05c1 0xa5e1f282ee84e3) (w 0x3ea150c47310a1 0xf9c39642e3843a 0x3ea177c36b06ea 0x15c10b421b8436)) (q (w 0xe262f48362842f 0xe0c0b0842f06a9 0x346068864082c3 0x21c0cbc7cb032d) (w 0xe961d086db00de 0xc72203c50311f5 0x4418c431d8816 0x3ea20dc0130012))))) (q (q (q (q (w 0xd041a1441d82ae 0x109e250844f087e 0x10be29d84cb0941 0x11344af833f0e45) (w 0x85e47882168923 0x32c025869900f1 0x118c20584550b92 0x10fc33e83430376)) (q (w 0x257c32587230922 0xa62231c44d088a 0x85e24e84eb042e 0x1a7c0f4823d07b1) (w 0xf943f244938ad2 0x11f425e449789da 0x194a24cc69f0ee6 0x9a4131817705d2))) (q (q (w 0xcec46a426989fa 0x1a74283875d0aa6 0x9a42d985830d36 0x8cc1fe84470a2e) (w 0x1a3434585ff09fa 0x18ac16a82db044a 0xe7c24c82c50d1e 0x226224cc62b044a)) (q (w 0xff432984110fce 0x11b4222877308c2 0x12642a884b90976 0x16bc2d985f70b06) (w 0xb7416287b704d2 0xb6c345823305be 0x8941cf82d50d1a 0x56a134c6350c56)))) (q (q (q (w 0xeac18d83410aba 0x22ac07d415b874e 0x76e0ed80fa8933 0x1fc2250c7bb01f5) (w 0x140e28c874703be 0x3ea285c4f50b35 0xddc286416582ca 0x40c23f86b08a1b)) (q (w 0x152c28b83770a0a 0x18ea081c1eb0ac6 0x193c0f585170102 0xd9a040c4f909f6) (w 0xaf43f7436789de 0x13b40c2452d9012 0x17940df8640830b 0xc32682d9010a))) (q (q (w 0x1b8c11083910606 0xd92001c63b0506 0xa0c0cc84310ec2 0x2140018634810b) (w 0x30c00a40038c76 0x117414c818103be 0x18d414182210722 0x5631d8003057a)) (q (w 0xeac37781df0119 0x18d402b8015048e 0x5631d8003057a 0x1444324844701a1) (w 0xcd435c40858102 0x193c39f89210c82 0x8841c880850ac2 0x169c2d287430bd6)))))) (q (q (q (q (q (w 0x54325814b02da 0xaf415f863501f6 0x40431c82830006 0x1fe40ef40038c76) (w 0x5627685690532 0x21618d824709d1 0x100429d851903bd 0x18ec15f85690902)) (q (w 0x13b410040c389da 0x193a068c1df0a32 0x17ac288856103e6 0x18d431c81f90b4a) (w 0x113404082bd0566 0x11cc06840818c62 0x50c31d81df0102 0x30c07d80030c62))) (q (q (w 0x18ec2b488c48103 0x193a061c08109da 0x1d142b086490206 0x18d431c822d0c0e) (w 0xaf4159852b0a5e 0x18ec23680c3054a 0xc318864109da 0x140c29c40038102)) (q (w 0x20400184ed0ad2 0x52001c6410c76 0xc325832908b6 0xe323863b0c82) (w 0xa9a00ac2c101f5 0x1002040c2bf01fa 0xafc2b4821d03ae 0x140c32040c38916)))) (q (q (q (w 0x86407940d18c8e 0xa2413787610642 0x9842d140f3857a 0xb2c11985150eaa) (w 0x14b422f853a8203 0x15a40808635057a 0x34427683a70556 0x158400186370c92)) (q (w 0x3cc31841018c8e 0x13b42b4808081e7 0x34408080fb0c8e 0x20241f186468203) (w 0x11cc358410381a2 0x34427783870a76 0x40a0b6c569057a 0x29a081c16d0ad2))) (q (q (w 0x29e00c82370ad6 0x18ea0b6c2370add 0x77c3f141818206 0x20d42768555092a) (w 0x1cfc3278507074e 0x158432486470c82 0xb1422583630abe 0x8ac13680bf04c6)) (q (w 0x18ea0dfc4fd02f6 0xb2c07d864f0afa 0x77e11582631042 0xc1418180770111) (w 0x1e3a03bc2b30aca 0x19242b0854707d2 0xa4c31d80770c9e 0x13f416282650332))))) (q (q (q (q (w 0x130c2fc822b04c6 0x192c0ef8639098a 0x16ac2f485d30852 0x60431a81bf0be2) (w 0x190422d802680ef 0x10b4325833b0c8e 0x1dc2d985830852 0x5ec225819909fa)) (q (w 0x1de0e9812c804f 0x141c3b188a30081 0x1dc02d4089874e 0x45c0fd811e80ef) (w 0xa2c18283030daa 0x145c2b282bd01da 0x47e193839481db 0xa9415f875701f5))) (q (q (w 0x9ec265859e8303 0x1b5408b82111242 0x1140cf41bf8a2e 0x1442022c0df0602) (w 0x112c27e85ad0bd2 0x1b5c14580e481bf 0xe9c3fa80b31146 0x1b7415e806281cb)) (q (w 0x112c1c4406381ca 0xf040b483bc81cb 0x67e278828b0166 0x1a743d6813b0f3d) (w 0x1c6c3808329033e 0xfec21487230dbe 0x23c1b185f10b56 0x170c2c580930122)))) (q (q (q (w 0x13f4013842d067a 0x174c3ac84c5098e 0x37c0bd844b01ca 0xf8c1d780fa833f) (w 0x684194813b0282 0x1a8c38385c70f5a 0xe9c3b187f50a0e 0xd8c2f885ab09e2)) (q (w 0x5042be80fa83a7 0x74c34d87210f5a 0x17c42d580bf0676 0x24c048808f06c6) (w 0x10b419e85c30b16 0x112c3ac84c7004e 0x1e3c1f4854702f6 0x13f42fc80df033e))) (q (q (w 0x3942e984c50986 0x1b743e286e4811f 0x664031808e83a7 0xfa42a381d3004e) (w 0x131426185f90f1e 0x37c3ac80bf033e 0x3942e9842d0676 0x18e27e844b02f6)) (q (w 0x18c38e87c50e55 0x67c3c783e90a8e 0x1d64261833b017e 0x17e42628429085a) (w 0x13f406f80e50ba6 0x24a031c17b0896 0x16d4115883d046e 0x1c7c2ec86a30b56))))))) (q (q (q (q (q (q (w 0x141c2c5872b0852 0xf2c0e985c309b6 0xe9c0bd833b067a 0x6600c8034811f) (w 0x5ec4a58035828e 0xa2c15e81b281bf 0x1b9431680df0d46 0xd9c07d40e58e56)) (q (w 0x1eac208814308da 0x13d405983bd063e 0x1a3a0cfc3fd0896 0x37a0d9c61101be) (w 0x37e132822b119a 0xa842aa84971101 0x6cc06f82690e7e 0x10422584fd033e))) (q (q (w 0x1bac15f806081bf 0x125c29d88e90232 0x13b439f87bd0c52 0x10406f86e108ce) (w 0x1e241f783eb0796 0x16442fb80e50a0e 0x10b42ec85d50b6a 0x5ec22584fd011e)) (q (w 0x18c2b0855f004e 0x124c366408f874e 0x1c7c34640df8dc2 0x67e28b8507045e) (w 0x1a3c27a82b707ad 0xb142838517033e 0x6ac07282290466 0x16d42c8826d04ce)))) (q (q (q (w 0x3960bd842d0bb2 0x5240ce801b0f55 0x175406f85910bee 0x8cc11a82c50bb2) (w 0x9b413387590356 0x37e0bd844b09fa 0x1a7c23381810e25 0x20c02783eb124a)) (q (w 0x1d7408c86eb00fe 0x1cfc3de89210c52 0x1b84395850709da 0x131421484c70e06) (w 0x16bc2d985a50b06 0xcec19e85c101be 0x32c072803b0622 0x112c27e808f017e))) (q (q (w 0x18c2b0855f004e 0x25c42f85d480ff 0x1c741be869b0852 0x15842af826500fe) (w 0x15c090407f80c6 0x1b74390818109d6 0x15c0c088168107 0x1f5c3fb408f89e2)) (q (w 0xe9c3fa808f0dae 0x8ac20785ab0106 0x1b5c3eb87688107 0xf6436840df881e) (w 0x3e426d85070552 0xb1404880950796 0x9b443c8093017e 0x168c2d485ad0aee))))) (q (q (q (q (w 0x103c0bd84fd011e 0x37c1d384f10456 0x20cc4378642811f 0x15f443584eb05de) (w 0x1bfc39086210a0e 0x170c2c5808f0dba 0x10b41fd833b067a 0x93c04185d9098a)) (q (w 0x5ec225819909fa 0xfdc1fc855f004e 0x20e03f80630ac2 0x1fda047c05b0d35) (w 0x1fd403b86951172 0x103c041808f074e 0x18c2af802700fe 0xaf40df865c80ff))) (q (q (w 0x1d2c39140838516 0x14ec16883c908da 0x11f4012409189da 0x24415281af0e46) (w 0x1c9c39f80830d3a 0x10c36f871b0e02 0x18c2af856100fe 0x20f2012c0270332)) (q (w 0x16ac2da85910032 0x5ec21481470bb2 0x138c474816e8033 0x5140b6402789e2) (w 0x10e11582510e82 0x8ac021813d04a1 0x18e10580688087 0x16b40bd85cf0c9d)))) (q (q (q (w 0x129432440698bd2 0x9424685170aca 0x17a42d68263058a 0x1a631d80690466) (w 0x1fe18883150855 0xf8410580a700b9 0x4ec1df819b024a 0x11412c86fd022a)) (q (w 0x183c273823f01f6 0x1c7c15e82390166 0x23340bc86a30516 0x9b405f82c504ca) (w 0x98c3ea85d300fe 0x173c39084ed0466 0x10a022c17b0b5a 0x16ac02280438552))) (q (q (w 0x23342f885910af2 0x1fc11982650b5a 0x112c0bd85e90ba6 0x10a022c06909fa) (w 0x99446685f10b56 0x174c03f82330b5a 0x13f4225817b0bd2 0x1594252869c8087)) (q (w 0xb14012848d01da 0x17a411985ad04c6 0x176022851700d2 0x22b41ff80770dc1) (w 0x1de012844b00c6 0x66c44480890dbd 0x112c0cc80b300ee 0x1b7407d80bf02f6)))))) (q (q (q (q (q (w 0x17ac2fb805d0d1e 0x233413685cf02f2 0x16b413182c904ca 0x10c27e817b0466) (w 0x17c42c88069008a 0xb0441f405d8bd2 0x11428b868f09de 0xe1c3ec853c80ef)) (q (w 0xafc34d84ed01fa 0x17403b80ed0aca 0x98c16280430a2e 0x1a411985e90b5a) (w 0x112c27e8511008a 0x1a9c02486588087 0x17618b83bc808b 0x1a1a034c2bf01d5))) (q (q (w 0x14c21a82870fe6 0x1de21f8729067e 0xa74102839f00f1 0x10fc19f835b043e) (w 0x1ab41d384570196 0x1fe31b86b50d66 0xe9c45d81f90d49 0x2262f885ab0107)) (q (w 0x1ca418e837700fd 0x18dc35a86ad087e 0x24627688e880ff 0xd44229817d0771) (w 0x1edc0c6867d068a 0x17ec18e807f01aa 0x115c39480cb0122 0x1ab431b833f087e)))) (q (q (q (w 0x1fe35986b5074e 0x1d8c06a84ed0779 0x1acc35a83a70c6e 0x1ab41a8807f069e) (w 0x7c152824a8127 0x17c42d58609028e 0xeba04ac5eb0bee 0x3ec04a86b702ae)) (q (w 0x17c42d5836d0d4e 0x15841e3890107a6 0x136435d80a101aa 0x18dc04984cb0a0e) (w 0xd3c22586b30d6a 0x24e356835100fe 0x29e05584d90375 0x21141dc80d50ec5))) (q (q (w 0xd4405385fb0126 0x1acc35a8637069e 0x23d2049c07f0d5a 0x29e35986b509da) (w 0x157c1cf87bd0d4d 0x1a9440f82a903a2 0x4c2a6840d1176 0x29c437837f07e6)) (q (w 0x112c1d386ad0142 0x1d8c065875d00fe 0x35635a86370d66 0x12ac25881b90025) (w 0x1aac437837f073e 0xd5406a88d70772 0x1acc3b180cb0d5a 0x1c1206ac6b50c6e))))) (q (q (q (q (w 0x1aec04183eb081a 0x53c2e885610b56 0x1adc1fe8147082a 0x1d7406a831f0652) (w 0x1ab435986b505da 0x153a041c07f0896 0x1acc267840d113a 0x227405340d58d5a)) (q (w 0x22435940a78d66 0x1ef4030801c8113 0x1a9c35d873f00d2 0x224288855f0ac2) (w 0xbb406a80a706d6 0x112c35986b50c6e 0x1adc0c2814700fe 0x20c1a683490d66))) (q (q (w 0x1ab422d86ad0126 0x1adc0a3814e803b 0x1a6176831f0652 0x3ec04a87810d6d) (w 0x1364050836d0d4e 0x24042f885ab00d2 0x7428386bb0ac2 0x112c35686b30d6a)) (q (w 0x1c4c1de401d80fe 0xbec27680cf0bc2 0x3843bd829105fe 0x742fd80c70156) (w 0xe9c31b824f0126 0x760cc86b30d6a 0x9c0d085a11139 0x1a9c0e182948107)))) (q (q (q (w 0xa94352822901f6 0x7e412a836d0bf6 0x16ac05080ab04ae 0x240403485f1077a) (w 0x141c21187bc8113 0x157c2b086bb0d4e 0x22741f185190112 0x51c276807f074e)) (q (w 0x1ab400e80830d6e 0x22631b86b50d66 0xab4154855f0545 0x23d43d08069054a) (w 0x1adc1fe81470112 0x112c00e84ed0106 0x1ad41d386ad0c6e 0x1b3a00ec07f0d66))) (q (q (w 0x1184283843d1242 0x158435d873f0d4e 0x207c42140698abe 0x1044236867f0d4a) (w 0x52c2d585f701f6 0x14440a785f10bd6 0xc7c050844707fa 0x68447a88410d6e)) (q (w 0x11a041c4ed05da 0x207c15481d10146 0x53407d81c70d4a 0x182409d814b027e) (w 0x174c1fe86550d52 0xbb422385110bd2 0x2ac3a6802a808f 0x1a9415683bd01f6)))))))) (q (q (q (q (q (q (q (w 0x53c0fc801f063e 0x17ac2d585f7008e 0x1adc22385110be2 0x1a4041889d0f0e) (w 0x1ab431b82ed09da 0x1acc35a83a70c12 0x24400e865500fe 0x1ad435986ad074e)) (q (w 0xd441e401d8c6e 0x17c42c885ab02f6 0xbb42f485ad1036 0x48c3b6402b8456) (w 0x11e02b877c806b 0x3ea034c3a70a4d 0x58c07d407f8576 0x2260aa80fa8107))) (q (q (w 0x3ea048c2b901f5 0x79407d40938902 0x28e0ec81d4812b 0x73a053c1e701f5) (w 0x76411340c783b2 0x37e0ec816a81ab 0x3ea070c21501f5 0x76403040e5838a)) (q (w 0x3ae10680fa80c3 0x1e42076c1dd01f5 0x185407d40f983b2 0x48644280fa822b) (w 0x3ea091c1d910b9 0x100407d41258562 0x4fe35080fa827b 0x3ea0a2c84f01f5)))) (q (q (q (w 0xf4407d41498c8a 0x5560ec8888829b 0x3ea0abc1d90e91 0x43407d41638496) (w 0x3f607e80fa821b 0x3a0b5c73701f5 0x764321400f83b2 0x5be3df80fa82db)) (q (w 0x3ea0bcc7c301f5 0x9e407d417d859e 0x59e0b380fa8303 0x3ea0cdc36101f5) (w 0x75c07d419f839a 0x69e0ec81a6835f 0x3ea0d9c1d904e1 0x30c07d40818102))) (q (q (w 0x11e02380fa8187 0x1bf207dc1570215 0x146407e410b8112 0x55e059832081fb) (w 0x20e04180890635 0x1082044c5290315 0x1f320b2c1650a4a 0x39423541b988ba)) (q (w 0x8b43a240e5881a 0x65e0cb81b4837f 0x1d1200cc4490031 0x23c359822b012e) (w 0xc143c980ee812f 0x3bc1128624836b 0x522077c2af036a 0x189a056c241015a))))) (q (q (q (q (w 0x53201dc03b1132 0x1c7c080414989da 0x2f41f287eb12f2 0x135427084af03b6) (w 0x14ec28c851b0e7e 0x6d6049801509de 0x13bc25085bd04b9 0x6d400b41c3802a)) (q (w 0xd7200bc015095e 0xc0a092c1250486 0x86c36a82d701d6 0x87a075c2850492) (w 0x1ca434341b5863a 0x71621a8053050e 0x13a0e3c3a708ad 0x1184166404f80de))) (q (q (w 0x1ec0a381f8839b 0x19639f8064839f 0x5e277814d002d 0x1a4c2b4806512d5) (w 0x2cc11f82590dfa 0x193c145860f08f2 0x1b9415e84ef0e42 0x13b4010860480cb)) (q (w 0xbb439087270e0e 0x1a8c32786e5050a 0x56a010c6bb00ca 0x1ac20185d7100a) (w 0x53630584390312 0x6020adc0770e0d 0x13b412481898ad2 0x111c0ad872683a3)))) (q (q (q (w 0x56e01082650272 0x8ac3aa81d10dc9 0x16ac01080650d46 0x6220adc15b0be2) (w 0x62615286e509da 0x1a8c0ad82ad02b6 0x5c429e415b80ca 0x5c639f84ed0a76)) (q (w 0x11841d388e901f1 0x103c383872700a6 0x1b94110828f09da 0x1b940b8824900ca) (w 0x56e390815b0abe 0x1c8409d81b912d5 0x13ac010822b04a2 0xe443d182a5011a))) (q (q (w 0x5c622e80650d46 0x8142b886d50359 0x179c1d041ad82ee 0x6b4110828f0ea6) (w 0x8840d884b506fe 0x117423e8391051e 0x5c42d285af0dca 0x1a8c0ad872b011a)) (q (w 0x7120adc02100ca 0x2ac3d94171887e 0x6b627883290dee 0x1da423b84851269) (w 0x1c1c1948027030a 0x60412486e48373 0x16942f581390abe 0x1a8c13281890ea2)))))) (q (q (q (q (q (w 0x1134276802100ca 0x56c33681b90e56 0x14e423681748303 0x6c4b3417589da) (w 0x14140d3817b0f56 0x1c9c1d3817512d6 0x17ac09c855f0e0e 0x1cfc2d685750e86)) (q (w 0x1d442d185a70b4a 0x51c2268181055a 0x99431681b90e56 0x19b401080650d46) (w 0x1262010c72102b6 0x84327406580ae 0x384124830a8043 0x5c40f8806681c3))) (q (q (w 0x1184282843f067e 0xaf432c406780a6 0xd6c08f80288273 0xe9c451411f86a6) (w 0x5c633e866682b7 0x5d617685010d15 0xdea04bc0970cc9 0xe4c2c04181850a)) (q (w 0x231a0c4c4730f16 0x112c33440df81be 0x28c10341a7888e 0x6e622a84b48147) (w 0xef20e2c2cb0de5 0x1722041c10b0106 0x1fcc28d831d0262 0xe9c27681cb0e52)))) (q (q (q (w 0x111438e864b08c6 0x1c8c21f84910e06 0xd0a085c44b089a 0x84c0fe84b7068e) (w 0x74620c810a8397 0x37c09384590d39 0x105c14c8047065a 0x7a42b4849d08fa)) (q (w 0x1c6a0e9c06b0d2a 0xcb406f812708b2 0x13ac20b808d008e 0x1bfc2b4849d08fa) (w 0x1ac226819903a6 0x1b740e8844b0216 0x113c0458152811b 0x127423e8217065e))) (q (q (w 0x23447186010ad2 0x22e222844b0216 0x173a046c39308d5 0x260a06fc7510dea) (w 0x80c1a1410b873e 0x84c181812788aa 0x3be14580ee82a7 0x74625384a306a5)) (q (w 0x18220e9c2bd04b1 0xde01b80390356 0xe6278836b0bdd 0x8ec247807d04ed) (w 0xf940cf407d84fe 0x9c0d6419f89da 0x1b7c005869c804f 0x6b6239878a8357))))) (q (q (q (q (w 0x5ba0eac4eb082d 0x10fc394416f80fe 0x4de142813683af 0x7b20b1c24902c5) (w 0x88c3e941d989ea 0x77620285a083b7 0x30a045c0c50115 0x88c0e640c386d6)) (q (w 0x5962758164818b 0x53a0e6c4ed052d 0x13ac1c2414f89f6 0x5861bf816083bf) (w 0x202031c1ef00c5 0xdac0d7408189da 0x7962918020835f 0x820f3c5090041))) (q (q (w 0x147c01041ed8a0e 0x7c6290802083df 0x820f9c4430041 0xb9401042018aca) (w 0x7ae0f580208407 0x82103c4950041 0xb6c010420d8936 0x85616a80208423)) (q (w 0x8210cc3ef0041 0xb74010421b87d6 0x88e16f8020843b 0x82113c2e70041) (w 0x1564010422f88a2 0x8de2aa8020846b 0x8211cc5570041 0x15141fa40218aa6)))) (q (q (q (w 0x9562a283f28497 0x212c36f425d8222 0x1874044853a84c3 0x44406782548113) (w 0xe9c0e3812b0f72 0x99e101823684c7 0x12d407681f501a9 0xddc36b40d58fc2)) (q (w 0x6b4227853b01aa 0xf8c0c588bd10f6 0x13b41c8819907ca 0x8b440a40d58dba) (w 0x147439f86bd0ac2 0x86c36f40ed85da 0x21ec0f981eb0042 0x3b430385390ac2))) (q (q (w 0xa64370844d028e 0xe4436e84ed01aa 0x16ac2fb801e81ab 0x5c200fc5f10bd6) (w 0xb32045c4450116 0x4d406340ed86ee 0x5c621d8824826b 0x13b41f184751019)) (q (w 0xf40ef820e83eb 0x77e02b821708fa 0x1c02107c5690e06 0x168c28a82cb00d2) (w 0xfc413807b0d5a 0x197c2b08641006a 0xab42b4820f0296 0x78c03d40358dfe))))))) (q (q (q (q (q (q (w 0x13b42b485db08da 0xacc1af847a80d3 0x219403486cd0d6e 0x17ac2d585f71042) (w 0x257c0a085110be2 0x1bfc27682ad006a 0x1584176856903be 0x30c1f1817e806b)) (q (w 0xd40a4813d01fa 0xd62b486ff09da 0x30e01a82bd0d29 0xf8c45a82a10a75) (w 0x83e276889107ca 0x14fc28c83e502fd 0xd4061820f0016 0x5fa01ac5690dfe))) (q (q (w 0x1cbc01a847f08e6 0x15a437f84ed0186 0x30e276872e806b 0x14f438284df076d) (w 0x85e06184ed0bbe 0x4062b4835f0201 0x17740e3807701a5 0x81408081930442)) (q (w 0x24009829d043e 0x2f44bc841b0022 0x137426a851d0a32 0xf9406182d106ee) (w 0x2f62b48035042e 0x34e0e3825d0255 0x2f429d847312c2 0x13b4061821707ca)))) (q (q (q (w 0x186c05ec0350ad2 0x12cc21b83528203 0xe3c004847f064e 0xb8a095c3770ad2) (w 0x9d425a81fd018e 0x242278473035a 0xddc2b4812b0736 0x1464239842e8257)) (q (w 0x15a41af800283fb 0x191c0258160840b 0x11fc29f84b3017a 0xd41cd83770ad2) (w 0x40409581fd0012 0x2f401a856906ee 0x40619f871a8097 0xd4c095c0bd006a))) (q (q (w 0x4c1cd847f0e26 0x15a41bb84cd0a32 0x21b429f4161806a 0x15a4227801308fe) (w 0x4a10bc03506ee 0x4bc26581ad070e 0x15a410b8343043e 0x584205803506ee)) (q (w 0x6b44348012842f 0x9761bb812f086e 0x16942f5808b0a21 0x1fec156886704a2) (w 0x1aca0bac1750ac2 0x8140ba87fb0456 0x12f400584cb05c6 0xe6c23f838702e2))))) (q (q (q (q (w 0x85c12e81fd0026 0xb441bb840b02c2 0x58605e80350ad2 0x1464239836f0c19) (w 0x133c265829c83fb 0x137426a829c842f 0xd7c0c982170a76 0x11541c1835700aa)) (q (w 0x21a4085853f02e2 0x7f4008839b08fe 0x58402580050256 0x1601a83770ad2) (w 0xc0c18386d50525 0xd0c253811e8097 0x2f401a82d106ee 0x142b4851b0a76))) (q (q (w 0x15a43ad8646823f 0xc2c14786468257 0x8842b4812b020a 0x4140288078820b) (w 0x47c05e8035030e 0x416205813080a3 0x46c06d84570e35 0x1d40a98127060e)) (q (w 0xddc0c9842500de 0x81401a8569017a 0xf5408f8051020a 0x1428d85690a7a) (w 0xd4c014835a80a3 0x1be05e86468053 0x2f418584ad0051 0x141b4856905a2)))) (q (q (q (w 0x87c22a806f0daa 0xd41bb8051099e 0x43c2c6871a81b7 0xf4c01484ad0096) (w 0x744085853f00f2 0xa3c0c980070672 0x1154102806f01b6 0x13442778217043e)) (q (w 0xb441bb8051099e 0xda405e80350ad2 0x2f438d4005800a 0x16002843f0097) (w 0xd4002833f0095 0x21bc43683e6800b 0x1c6c1bb843f067e 0x1674052404b806a))) (q (q (w 0x31c097834280a3 0x6b41c781cb0f8e 0x1c141da83b3089e 0xacc01a83770ad2) (w 0x1429a85370492 0x1c2037c04b07c6 0xa942b087fb0116 0x22e01a8005057a)) (q (w 0x284045801d0d15 0x4bc1a182e109b2 0x6f422781ad0906 0xaf41bb840b0026) (w 0x12c1f183e5000a 0x2582037c06f006a 0xacc03780c7035a 0x34c1f280050492)))))) (q (q (q (q (q (w 0x12e01a804b07c6 0x14dc02582130371 0x1401a83770ad2 0x137c28d87e28097) (w 0xd5a037c4ed0a72 0x8e193838b0046 0x6ec06580bb01c5 0x1c6c011835b00aa)) (q (w 0x1e415e88550202 0x12f417e82f908aa 0x113c085817100de 0xd41bb80050096) (w 0x40401440238ad2 0x15a403780230053 0x12c169803506ee 0x11fc0144023889e))) (q (q (w 0xddc02582d30046 0x1c1264029806a 0xeec274809d016e 0x10dc21983a905d2) (w 0x164227841b02e6 0x1641318648800f 0x1c48b8059806a 0xaf4159803506ee)) (q (w 0x14cc295847f0096 0x1e01480050046 0x10dc34e881f02e9 0x37406b835b038e) (w 0xc7403c88970612 0x1ce437583a900a2 0x18427b80cf030a 0xddc2b487c90daa)))) (q (q (q (w 0xaf412482b3006a 0x1154227804b05a6 0x14299852b08fe 0x1c01480230952) (w 0x5cc21b827c80a3 0x154184835b0526 0x92c0368897020e 0x26c04c809d038e)) (q (w 0x6141d4832b016e 0x1c02884f7019e 0x14ac29984a90052 0xddc2b4802308fe) (w 0x12c00282bd006a 0x146c27b4007889e 0x1c6a011c4ed0a72 0xa605c80bb03ae))) (q (q (w 0x1c6c06583ed053d 0x152028c0230c7e 0x14e410b87770306 0x14431f851b06e2) (w 0x115403c82d30046 0x1c1cf839b094e 0xd41bb804b089e 0x44404f40518ad2)) (q (w 0x3d428d83b107be 0x8c01480510022 0xe6c2278005057a 0x115401a839f00f2) (w 0x15a400384a712b6 0x44406c40298096 0x132c1e7871a80a3 0x14e4268805109da))))) (q (q (q (q (w 0x2428d84a70ad2 0x1e41cd844f0052 0x115401a8007073e 0xfb438d40558096) (w 0x146c29c84ed00aa 0xe6c22780290012 0x115401a839f00f2 0x12c2b48007094e)) (q (w 0xd1c0c2871a8053 0xe6c014833f0836 0x1e01a844f000e 0x199a014c3ed0b19) (w 0x7439186cb01be 0x253c32440558d3a 0x154201821f09ca 0x1415e82b3054a))) (q (q (w 0xd0c0bb804b05a6 0xa4003803506ee 0xd428d804b112e 0x15a43ad805880c3) (w 0x39c17c84ba80b3 0x1b540c2834b068e 0xd1c0c2406f8ad2 0x18403786488117)) (q (w 0x225c014871b00b2 0x12c002803506ee 0xa603a851b000e 0xea402cc3ad0e35) (w 0x185c02c40298052 0xa4088810900a2 0x28a014c51b0096 0x1460c8848305ae)))) (q (q (q (w 0x1ec30385b10ca9 0x1662b0871d011e 0x5dc02c83e90789 0x10fc19f83ad0686) (w 0x16628d83770e36 0x1640c384410e35 0x71c2b9850c80b3 0x5dc0c3818d00aa)) (q (w 0x14402c808b0686 0x3b425d853300f2 0xdd40148629096a 0xa9401a83770ad2) (w 0x1415e82490566 0xa6003804b05a6 0x44009843f0bb9 0x11cc29983cd0012))) (q (q (w 0x8c31f40518a56 0x14e4276871a8047 0x14401185190a0a 0x1cc0d981ac8047) (w 0x106c00881b480a3 0x100c24180510012 0x21a4014802306ee 0x92415e804b000e)) (q (w 0xd41bb80050566 0x203432340058ad2 0x6dc019802f01d2 0xd0c082819301f2) (w 0xf341ed821b0682 0x12ec2398533010e 0x85401084b50702 0x1e407681df0422))))))))) (q (q (q (q (q (q (q (q (w 0x9241118629043a 0x8dc17b82f3057a 0x7cc2b4873f03d6 0x166438d4007800a) (w 0xf6c10d873f0ad2 0x3b40ef802107a6 0x88c314821d00f2 0x15a439f81eb046e)) (q (w 0x12e2011c00503e6 0x191a014c47f073a 0x12e41e1808701ce 0xa431f84730312) (w 0x6b409a84be805f 0xbc27683a7079a 0x1c21d802307e2 0x92415e82f305ee))) (q (q (w 0xa410882150042 0x88c314821d00f2 0x7ac0f9873f046e 0xf32003c569000a) (w 0x13b4061853b08e6 0xa400382530047 0x844314821d00f2 0x7ac11b8223042a)) (q (w 0x140f985690e7e 0xd1421d8192805f 0x44009831d043e 0xbc004c0090836) (w 0x87403c80290422 0x1cfc11b82230c52 0x15a400281eb03e6 0x4410d871a8023)))) (q (q (q (w 0x84410a80210046 0x18a410e80790052 0x7cc39f82370446 0x1c2b4800503d6) (w 0xf4c2398008800f 0xa400388090016 0x874108862900f2 0x7ac11b80210446)) (q (w 0x15a400281f30e7e 0x7bc20d821e800f 0x260f984dd03e2 0x460f382110471) (w 0x8e279806b02b1 0xa6111821d00f1 0x82017c1e704cd 0x25c38e403583da))) (q (q (w 0x14606a86588097 0x202ac32501a5 0x62fc85b70596 0xbb40e787351151) (w 0x894100830880b3 0x7bc046834480c3 0x8da037c1f3045e 0x7fc11b408783d6)) (q (w 0x138426d80c70246 0x4fa045c23f047a 0x101420e8167010a 0xccc2ce84c0810b) (w 0x79c11b408d8766 0xe7c25c40978422 0x26e01482f50133 0x27611b81ed0d39))))) (q (q (q (q (w 0x14ec10386950136 0x14641f384ed0ad2 0xdd41b5868f08e6 0x253c16c8254813f) (w 0x334474879d0bda 0x6ac1d3850f11b6 0x10c34585190c6a 0x78c346809f0ac2)) (q (w 0xf9c27684730ad2 0xdd41b5868f000e 0xb402f409f8d2a 0x5a016c0a7012a) (w 0x5442e4405f915a 0x79c03e409582ba 0x940f5407d8422 0x23a438140a3891a))) (q (q (w 0x93c0f4871d0c96 0x90411f85c909ce 0x254054864a814b 0x7a4144878504b6) (w 0x29437082bd049e 0xaf41af864a812b 0x192a052c6e10ad2 0x1adc02186cd01de)) (q (w 0x1c04a8669014a 0x30204ac6e10ad2 0xf8c38e40a58c52 0x14ec4048467014f) (w 0x15a404a85610e7e 0x1b8415e824f03d2 0x5e2b48016812b 0x14e2054c4ed0e39)))) (q (q (q (w 0x29e28d80a9014e 0x1c0a054c51b1281 0x14e426f83b70646 0x13b4053897907ca) (w 0x81c25a40a78e3a 0x2e61ee84b4816f 0x1184474805301f1 0x1c8c1d387030177)) (q (w 0x29c07e828f0442 0x192c04a871d09da 0x3060d38006817b 0x7b404dc09b046d) (w 0x14442b08723040e 0x169438185eb0182 0x1b3405e86691042 0x13b40f180fd0a76))) (q (q (w 0xbb405385190e3a 0x22dc053c0950d3e 0x1c740618466817b 0x86c01a40c7814e) (w 0x158423380a30e46 0x17ac28880a70a56 0xacc36688210b4a 0x1a7c17680bd018e)) (q (w 0xd633480c1012a 0x119c008821b0e45 0x144401a86b70ac2 0x1b3441085a50bd6) (w 0x30406382b30a56 0x2f433480a705da 0x8da008c0950d3e 0x2ec0d24035842a)))))) (q (q (q (q (q (w 0xe9c05e84670442 0xa3c391871d09da 0x25405380110c96 0x482008c6e10ad2) (w 0x9ac11b40958406 0xbe0f2802e814f 0x1be039833f00dd 0x8da041c4f50105)) (q (w 0x2ee0f981ef045e 0x4dc0ca8245129d 0x1ec34640bd8192 0xff40f984e88183) (w 0x13b404440c787f6 0x32639f88ad0113 0x123436f81ed046d 0x94162855f0197))) (q (q (w 0x24406a859500b2 0x1b7439f80c9054a 0x31c20940c98d1e 0x17ac3f585f70752) (w 0x16428880950486 0x1cfc0cf80890abe 0x13b40a382ed089a 0x3540df86bc818f)) (q (w 0x31e06382a50122 0x157c0c5809500b1 0x13b439f80890a82 0xe9c19b83bc8113) (w 0x1b7c10380e5063e 0x14e43a1818b0b8a 0x1640e7855f0b4e 0x224152809101aa)))) (q (q (q (w 0x32435380c708da 0x1a3c0a386dd09da 0x70a044c0110e7e 0x222048c23b0502) (w 0x32a044c63b00be 0x165401282c5115a 0x9f204ac2ad0e7e 0x33446d8203058e)) (q (w 0x8b42e986df0d7a 0x227c3a285cb0452 0x3541fe82ed089a 0x81c01740c783ce) (w 0x14ec29c82c30316 0x1a9c063846d115a 0x35436e84ed012a 0xbe39f868f055a))) (q (q (w 0xadc16288cf00dd 0x76429d82370316 0x1b7c36b887b03da 0x1cfc2e585ad019e) (w 0x28c45680b309de 0x142c13d406f8d4e 0x1cc010808b0226 0x1cfc0f981ad0176)) (q (w 0x171418f826080e7 0x21ec29c818b00e6 0x22b4051806f03ea 0x44226873f0d4e) (w 0x1b7405984ef02aa 0x8ec14088f880df 0x1b74059806f00e7 0x4431d8089005e))))) (q (q (q (q (w 0x1be04f8862805f 0x21a001c1e70005 0x6a4010408783e6 0x21ea044c1eb010e) (w 0x22e276853b0186 0x1bc2017c02f0cb1 0x198a04ac6e700ee 0xfc205dc4ef002a)) (q (w 0x1cf411b823503da 0x8c425c83a100da 0x14e41f2818b040e 0x1b7427681490152) (w 0x24c3bf873f04ca 0x18ec0cc8045115a 0x134356406d805e 0x31e3ef8196809b))) (q (q (w 0x8e2064c1db0239 0x3402240cb8432 0x7e00f8510819b 0x98409480ab06e5) (w 0xb0c474831f0316 0x7b41d385c50a72 0x1b7c3a184ed0116 0x8ac1c685a70dba)) (q (w 0x11b4456873f0296 0x1b434782ad019a 0x114008802f0332 0x14f2045c02f0332) (w 0x1e411384710586 0x31401080890226 0x7cc0f58067010e 0x1b439f88ad0116)))) (q (q (q (w 0x322010c68f005e 0xde4067891d10f6 0x6643b780530166 0x22b401086dd00db) (w 0xc5a010c63b005e 0x8436b402f847e 0x3e401983588043 0x10ac19d82bd00a6)) (q (w 0x13ec3e085cb0ba6 0x83425a846d088e 0x65c0bb813b0606 0x118417487a7018e) (w 0xfc1fe82210402 0x440108053051e 0x206407f80628067 0x16b42ba846f03ee))) (q (q (w 0x16542d185a70e8a 0x52c11587510032 0x18405e80788033 0xa1410881e70daa) (w 0x83439f809680c3 0x81c04d406380c2 0x7340f6853b0b7e 0x12c33384ed0152)) (q (w 0x1954006846d0e7e 0x80432982ad0022 0xcc10080630042 0x174c01d40878042) (w 0x443a880190b46 0x30200cc2ad003a 0xe9c15984070466 0x1a6c34e820f03da))))))) (q (q (q (q (q (q (w 0x111c1fe84130b96 0x18a404c403b8402 0x274044c2230052 0x80439f803b08da) (w 0x1a2c0bd80a30286 0xee00880210032 0x18a045c20d00c1 0x21c01d80638402)) (q (w 0xa201dc0210066 0x1992043c223014a 0xe1c23985bf07c6 0x1cfc27788cb0016) (w 0x84100803b0272 0x13c01440338066 0x20ac104805b0606 0x2c23682bd0516))) (q (q (w 0x7ea005c2010e7e 0xc141818235022e 0x8043cc83d3010e 0xaf403e800b0e7e) (w 0x80439f84ef1012 0x4401981430516 0x29a005c03b0042 0x1d8c0bf80bf040e)) (q (w 0x16b405481cd03da 0x168c23686ff0e02 0xab41158827001a 0x13401f87150296) (w 0x13ec020865f0d2a 0x44005873f0402 0x18c00c40338042 0xcc34a81990042)))) (q (q (q (w 0x1e4c182400b8016 0x80415e80870606 0x2e010800b0516 0x2a423080b70d61) (w 0x191c2368641039a 0xc1108637001a 0xab439f82010c62 0x84008800b0c6a)) (q (w 0x2c0018018801b 0xe005800d0c6a 0xc00581030041 0x7c41cb83f08007) (w 0xfc359400b89c2 0x1c010400d8cca 0x79401a40038006 0xce04484088033))) (q (q (w 0x3840a281190051 0x199401ac28f0402 0x30201dc0210006 0x12c0b182a90032) (w 0x8410080030022 0x1c3598025091a 0xc01a820101d6 0x8da00cc03b0042)) (q (w 0xb8c0b184b50066 0x804012848d0126 0x1c00180210e7e 0xd401d80190d16) (w 0xc010820101d6 0x24c29d40198c8e 0x80439f824909da 0x6600c80030042))))) (q (q (q (q (w 0xe00c800300bd 0x8d200cc20d0969 0x22c03a80970016 0x1134015400b80c2) (w 0x2ac05885e28043 0x1b7c03386d6804b 0x1a4323402b8cb2 0x111c226802a8067)) (q (w 0x13e4308801f0022 0xab4008814b0ac2 0x111c002402b8006 0x7a01ac0030022) (w 0x28400e81810c46 0x14442f885ab04ae 0x16ac3aa82290456 0x13e401a85110be2))) (q (q (w 0xc2b080110296 0xca00ec02b055a 0x17ac2d585f703f2 0x1c22385110be2) (w 0x158427c801d0c76 0xc15680110296 0xe8c174866a803b 0x2fc264817707d2)) (q (w 0x150c11985cf0d5e 0xff40cc81e10a2a 0x14442f485f90b5a 0x1c22384f90ac2) (w 0xc34e80110d1e 0x6c2bf401f803a 0x6e0ce833d0416 0x5ec44c8819029e)))) (q (q (q (w 0x174c00f86530286 0x14442f885910bd2 0x1c22384f90ac2 0x4400e80030d1e) (w 0x27c1f28012803f 0x2a41de83b7004a 0x1a6c34e84ed074e 0xbc40a7846d063e)) (q (w 0x1a2c01f86530286 0x17ac2fb8569003e 0x111c27c85610a22 0x74001868f000e) (w 0x4e00e86350022 0x1b436b401d857a 0x13bc31d86630382 0x17200fc0130732))) (q (q (w 0x2bc3b081570636 0x66415e826f01e6 0x6641cc8487003e 0x1d9a00fc01309de) (w 0x4436f814f074e 0x1a9a012c0030ac2 0x2cc012402b80e6 0x71435e40338026)) (q (w 0xef418f81330ee2 0xe9c0ec843f0bee 0xd8c36f85e90bd6 0x113405980030ac2) (w 0xcc01580358022 0x18ec0aa86590166 0x7c00984ef0dba 0x8fc3cb81d28057)))))) (q (q (q (q (q (w 0x199c38f80b3074e 0xce14584ef0cca 0x164444c801b1031 0x53c2f485f10ba6) (w 0x111c0a1817b06c6 0x18c407d80328037 0x1584008801b090e 0x1e6200dc4ef0006)) (q (w 0x30c1af871f09c2 0x741278569011e 0x1200ec01309de 0x40c00e80030036) (w 0x16009801f0056 0xd8a009c56900b5 0x724016401b889a 0x6bc0a280e10232))) (q (q (w 0x7609e85690e2a 0x7200fc0bb0d1d 0xb8c14782490126 0x1b743328647003b) (w 0xc447a402b800a 0x5e2016c4d30a26 0x20c12c40318166 0x1fc059828b0c1e)) (q (w 0x25431e403389ea 0x15a4107403b8dda 0x5c002804b8492 0x13631d8017800a) (w 0x13436e80130d35 0x3441c880808027 0x191c31d8013000a 0x1400f86588027)))) (q (q (q (w 0x10c15a8024803f 0x13d400f8199006a 0x5c34786a70166 0x5e00980030ac2) (w 0xaa40fc800100e1 0x16ac2f4822b000a 0x13e42b085110be2 0x5f403d40018006)) (q (w 0x17a42d680370002 0x1400384470a22 0xc2b084f90022 0x195200fc01709da) (w 0x4c002801f003a 0x164276817c803b 0x15840088005003a 0x5f200ec0170006))) (q (q (w 0x14200fc4ed000a 0x422386d700ee 0x1b7c00f86bd0552 0x5c00e86110d4e) (w 0x12a000c0130022 0x3aa00bc0050062 0x4c00280170722 0x1404840178002)) (q (w 0x7c02c8044803b 0x99400185610022 0x4c000801d0d1e 0x12841984001802e) (w 0x1fc145816f09de 0x5e36e80050d36 0x400ec0070db9 0x1444010802a803f))))) (q (q (q (q (w 0x4400b801f088e 0x4c001856109f2 0x66c34d40178002 0x43402c401f800a) (w 0x5c359800d003e 0x4400980010dba 0x60018561000a 0x51c2e6400d8076)) (q (w 0xc4a009c44d0036 0x111c28885e90e2a 0x1a44009865b001a 0x14354863d0066) (w 0xc2b084f90022 0x1bb43698315061e 0x5ac186400d8002 0x5e427a8761016a))) (q (q (w 0x492009c07f04fe 0x196c0a38059029e 0x4c348863d007e 0xc3c36986ed001a) (w 0xc00885610002 0xe2078001800a 0x13a41a083ab0c31 0xe4004821f0b36)) (q (w 0x1ac278803d03d6 0x97a002c00103e6 0x57c078841f005e 0x13c421c8805051a) (w 0x2600080b300d6 0x90411f87f50631 0x7ac002821f09ce 0x40f9806b007a)))) (q (q (q (w 0x405981a2800b 0x462788000801b 0x2009c3290001 0x11f4000401789d6) (w 0x7e22e80008037 0x2010c4050001 0xc45c402588b6 0xbe24e80008057)) (q (w 0x2018c1a10001 0x1fd400040338b0e 0xde07b8000806b 0x201dc1690001) (w 0x127c0004045831e 0x13648780008097 0x201ec03d0001 0x1ac000404f88ca))) (q (q (w 0x16e0ea800080b3 0x202fc7e90001 0x774000406185a2 0xe001848880cf) (w 0x2034c4190001 0x4b4000405780ae 0x1b63d2800080d7 0x2038c2730001)) (q (w 0x59c000406580ca 0x11e023800080e7 0x203ac1650001 0x9c000407782b6) (w 0x1ee0a68000804f 0x203ec0ad0001 0x2564000407f8362 0xe601c80008103)))))))) (q (q (q (q (q (w 0x2041c0850001 0x8c000408585a6 0x21e0ef80008047 0xc2000c08d0001) (w 0x1ee403b403180aa 0x1563248641074e 0x150418b83b50229 0x15c008801500fa)) (q (w 0x24c03980750126 0x1ce1008046802b 0x16a03ac8ad010d 0x15c01183ab0076) (w 0x154003868f0047 0x404180368077 0x19404983e30316 0x4402882a5055a))) (q (q (w 0x1c02b807b0806 0x11201bc0550076 0xda007c04b001e 0xe44043403b8092) (w 0x1b4024c68f008b 0x1c02c80150126 0x19c0c2816c802b 0x4c1bb804f00be)) (q (w 0x1c024404b802a 0x8fc02e40318062 0xd401880b30536 0x16421f83a70b36) (w 0xc602b80370022 0x1a7401b80270089 0x1a7415680510062 0xc60188007002a)))) (q (q (q (w 0xd60d68393084d 0x15c00881c10a81 0xf8c01a87ea808b 0xf40438039008a) (w 0x2400680590036 0x260038031006e 0x3601b80270095 0x1d2013c0b10101)) (q (w 0xdc0028009001a 0x9c1b840058012 0xf8c1758071048e 0x15c01b80110752) (w 0xb42cd40098806 0x3a013c01100b2 0x9c1a0800710f6 0xec00a80570022))) (q (q (w 0x1e00680050012 0x15c0038001005d 0x8c00280090806 0x1daa000c01d000a) (w 0x1626e84e50042 0x1a2c32980430d19 0x135c00240078002 0x18a400c8078800b)) (q (w 0x208439a89008013 0x36000869b0d92 0x42c01480cb0011 0x13405480048013) (w 0x5c2b4801b039a 0x16009802500ae 0x11a007c56900c1 0x1432340118ad2))))) (q (q (q (q (w 0x6c01280088027 0x260f6820100ae 0x14c11080b905d1 0x9400d8569051e) (w 0x3433240158002 0x15a400d81e3002a 0x562b08011002e 0x1400a80090e35)) (q (w 0xacc00740098026 0x15840088665001a 0xfc0318005007e 0x1a400080130012) (w 0x1902004c695000b 0xacc001400d800a 0x15c00b8561000e 0x7341d2807e8007))) (q (q (w 0xac00f85690442 0xa3c0008057000a 0xe92001c69b0006 0x21411084bd06fe) (w 0x1400f85690036 0x712003c28f0002 0x15ec33386570066 0x207c41387570276)) (q (w 0x15a400d808503c6 0x17c42d58011055a 0x11a42b085110bd2 0x1c00b84ff000a) (w 0xe000800d0006 0x1b242b4801b03c5 0x1acc33285610086 0x5c00680070006)))) (q (q (q (w 0x2a403740038002 0xac2b48085039a 0x7e2007c65300ae 0x17c40a086c30b56) (w 0x6c48080eb03c6 0x5c002865f0ad2 0x3c2b08001007e 0x1bfc001800d007e)) (q (w 0x8040054003800a 0x2e1088285007e 0x16b40f687ed03ed 0x1d5c2d186ff0e02) (w 0x1cc00080410cbe 0x15c29d82a5000a 0x5c00d81e3103e 0x1400486ad0402))) (q (w 0x2c00680070006 0x1a40008003001a 0x1b72001c06b0003 0x30002) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h32 h44 h48 h56 h58 h60 h120 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1171 71),(R u57 Z2503 57),Z3900⟩,⟨(R u71 Z362 71),Z1423,(R u126 (R u120 Z2794 120) 126),(R Z4008 u42 42)⟩,⟨(R u71 Z733 71),Z1653,(R u57 Z3012 57),(R (R Z4106 u36 36) u43 43)⟩,⟨Z945,(R u101 Z1934 101),Z3384,Z945⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1226 120),Z2592,(R Z3922 u42 42)⟩,⟨Z440,Z1498,Z2858,Z4029⟩,⟨(R u1 Z817 1),(R (R Z1734 u36 36) u42 42),(R u121 Z3143 121),(R Z4139 u42 42)⟩,⟨(R Z996 u28 28),(R Z2059 u112 112),Z3534,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1271 121),Z2645,(R (R Z3948 u12 12) u36 36)⟩,⟨(R (R Z515 u12 12) u43 43),(R u126 Z1544 126),(R u57 Z2922 57),Z4052⟩,⟨Z875,Z1813,(R u126 Z3209 126),Z875⟩,⟨Z1051,(R Z2169 u108 108),Z3644,Z1051⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1339,(R u120 Z2692 120),Z3988⟩,⟨(R Z594 u108 108),Z1590,(R u121 Z2941 121),(R Z4073 u32 32)⟩,⟨Z906,(R u37 Z1879 37),(R u60 (R u48 Z3270 48) 60),Z906⟩,⟨Z1119,Z2329,Z3825,Z1119⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R u121 Z2525 121),Z3905⟩,⟨(R u71 Z368 71),Z1431,Z2798,Z4016⟩,⟨(R u71 Z742 71),Z1657,(R u121 Z3038 121),(R Z4114 u42 42)⟩,⟨Z952,(R u101 Z1940 101),Z3427,Z952⟩⟩,⟨⟨(R u65 Z65 65),Z1235,Z2616,Z3928⟩,⟨Z469,(R u14 Z1506 14),(R u120 Z2889 120),Z4036⟩,⟨(R u65 Z843 65),Z1752,(R u126 Z3192 126),Z4153⟩,⟨Z1008,(R u121 Z2096 121),Z3569,Z1008⟩⟩,⟨⟨Z181,(R u121 Z1279 121),Z2651,(R (R Z3952 u12 12) u43 43)⟩,⟨Z525,Z1565,(R (R u57 Z2929 57) u58 58),(R Z4056 u42 42)⟩,⟨Z880,Z1847,Z3233,Z880⟩,⟨Z1062,(R Z2219 u108 108),Z3756,Z1062⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1363 u28 28),(R u101 Z2742 101),Z3993⟩,⟨(R Z598 u108 108),Z1595,(R u121 Z2945 121),(R Z4080 u36 36)⟩,⟨Z910,(R u101 Z1891 101),(R u126 (R u120 Z3305 120) 126),Z910⟩,⟨Z1127,Z2382,Z3858,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1215 120),(R Z2562 u58 58),(R Z3909 u32 32)⟩,⟨(R u1 Z389 1),(R Z1442 u124 124),(R Z2830 u56 56),Z4020⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),(R u60 (R (R Z3074 u28 28) u58 58) 60),Z4120⟩,⟨Z961,(R u37 (R u7 Z1974 7) 37),Z3477,Z961⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2630,(R Z3940 u12 12)⟩,⟨Z481,Z1528,(R u120 Z2897 120),Z4040⟩,⟨(R u65 Z851 65),Z1757,(R u126 Z3200 126),(R u65 Z851 65)⟩,⟨Z1019,(R u121 Z2109 121),Z3575,Z1019⟩⟩,⟨⟨Z186,(R (R Z1310 u28 28) u58 58),Z2676,Z3980⟩,⟨Z538,Z1581,(R u121 Z2933 121),Z4064⟩,⟨Z892,Z1860,Z3257,Z892⟩,⟨(R Z1072 u69 69),(R u37 Z2287 37),Z3783,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z327 71),Z1384,(R u120 Z2780 120),Z4000⟩,⟨(R u14 Z609 14),Z1604,(R u121 Z2980 121),(R Z4087 u43 43)⟩,⟨Z914,(R u101 Z1898 101),Z3325,Z914⟩,⟨(R u7 Z1145 7),(R Z2430 u112 112),Z3864,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1221 120),Z2588,(R Z3916 u36 36)⟩,⟨(R u65 Z415 65),Z1494,(R u120 Z2839 120),Z4024⟩,⟨Z801,(R u101 (R u65 Z1698 65) 101),(R u126 (R u121 Z3136 121) 126),Z4131⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),Z3509,Z970⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1253 57),Z2641,(R Z3944 u12 12)⟩,⟨(R Z489 u78 78),(R u126 Z1535 126),(R u120 Z2909 120),Z4045⟩,⟨Z859,Z1763,(R u126 Z3205 126),Z859⟩,⟨Z1023,(R Z2165 u108 108),Z3613,Z1023⟩⟩,⟨⟨Z247,Z1335,Z2683,(R Z3984 u32 32)⟩,⟨Z577,Z1585,(R u121 Z2937 121),(R Z4068 u32 32)⟩,⟨Z899,(R Z1868 u108 108),Z3261,Z899⟩,⟨Z1076,(R u101 Z2311 101),Z3792,Z1076⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1391,Z2786,Z4004⟩,⟨(R u14 Z675 14),Z1643,(R u60 (R u57 Z3000 57) 60),Z4102⟩,⟨Z922,Z1905,Z3339,Z922⟩,⟨(R u71 Z1163 71),(R u48 (R u44 Z2454 44) 48),Z3880,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1172 71),(R u121 Z2516 121),Z3901⟩,⟨(R u71 Z364 71),Z1425,(R u120 Z2795 120),(R Z4009 u43 43)⟩,⟨(R u71 Z736 71),Z1654,(R u57 Z3014 57),(R Z4108 u36 36)⟩,⟨Z947,(R u101 Z1936 101),Z3385,Z947⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1227 120),Z2593,(R Z3923 u43 43)⟩,⟨(R u14 Z446 14),Z1499,(R u120 Z2886 120),Z4033⟩,⟨(R u1 Z823 1),Z1749,(R u121 Z3144 121),(R Z4141 u43 43)⟩,⟨Z998,Z2064,Z3563,Z998⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1274 121),Z2646,(R Z3949 u12 12)⟩,⟨Z520,(R Z1547 u78 78),(R u57 Z2923 57),(R Z4053 u36 36)⟩,⟨Z877,Z1814,(R u126 Z3210 126),Z877⟩,⟨Z1054,Z2214,Z3651,Z1054⟩⟩,⟨⟨(R u7 Z306 7),Z1340,(R Z2697 u124 124),Z3989⟩,⟨(R Z595 u108 108),Z1591,(R u121 Z2942 121),(R Z4074 u32 32)⟩,⟨Z907,(R u37 Z1880 37),(R u126 (R u120 Z3292 120) 126),Z907⟩,⟨Z1120,(R u126 Z2361 126),Z3830,Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R u121 Z2529 121),Z3906⟩,⟨(R u71 Z370 71),Z1432,(R u126 Z2799 126),Z4017⟩,⟨(R u71 Z745 71),Z1658,(R u121 Z3039 121),(R Z4115 u42 42)⟩,⟨Z954,Z1957,Z3430,Z954⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1239 57),Z2618,Z3930⟩,⟨Z470,(R u14 Z1508 14),(R u120 Z2891 120),Z4037⟩,⟨(R u65 Z845 65),Z1753,(R u126 Z3193 126),Z4157⟩,⟨Z1011,(R u121 Z2100 121),Z3570,Z1011⟩⟩,⟨⟨Z182,(R u121 Z1280 121),(R u60 Z2656 60),(R Z3954 u12 12)⟩,⟨Z526,Z1566,(R u121 Z2930 121),(R Z4057 u43 43)⟩,⟨Z882,Z1848,Z3234,Z882⟩,⟨Z1064,(R Z2220 u108 108),Z3775,Z1064⟩⟩,⟨⟨(R u71 Z319 71),(R Z1364 u28 28),Z2748,Z3994⟩,⟨Z599,Z1597,(R u126 (R u121 Z2977 121) 126),Z4083⟩,⟨Z911,(R u101 Z1892 101),Z3317,Z911⟩,⟨Z1128,Z2420,Z3859,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1217 120),(R Z2563 u58 58),(R Z3910 u32 32)⟩,⟨(R u1 Z392 1),(R Z1444 u124 124),(R u120 Z2833 120),Z4021⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z3105,Z4121⟩,⟨Z964,(R u101 (R u71 Z1988 71) 101),Z3500,Z964⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2632,(R Z3941 u12 12)⟩,⟨Z482,(R u126 Z1530 126),(R u120 Z2906 120),(R Z4041 u42 42)⟩,⟨(R u65 Z853 65),Z1758,(R u126 Z3202 126),(R u65 Z853 65)⟩,⟨Z1020,Z2148,Z3577,Z1020⟩⟩,⟨⟨Z187,(R (R Z1311 u28 28) u58 58),Z2677,Z3981⟩,⟨Z540,Z1582,(R u121 Z2934 121),(R Z4065 u32 32)⟩,⟨Z894,(R Z1865 u108 108),Z3258,Z894⟩,⟨(R Z1073 u69 69),(R u101 Z2304 101),Z3784,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z328 71),Z1388,(R u126 (R u120 Z2781 120) 126),Z4001⟩,⟨Z637,Z1633,(R u121 Z2981 121),(R Z4088 u43 43)⟩,⟨Z915,(R u101 Z1899 101),Z3327,Z915⟩,⟨(R u7 Z1148 7),(R Z2432 u112 112),Z3866,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1222,Z2589,Z3919⟩,⟨(R u65 Z418 65),Z1495,(R u120 Z2841 120),(R Z4025 u42 42)⟩,⟨(R (R Z806 u78 78) u112 112),(R u101 (R u65 Z1703 65) 101),(R u126 (R u121 Z3137 121) 126),(R (R Z4132 u42 42) u43 43)⟩,⟨(R Z992 u28 28),(R u120 Z2049 120),Z3512,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1265 121),Z2642,(R (R Z3945 u12 12) u32 32)⟩,⟨(R Z491 u78 78),Z1537,(R u120 Z2910 120),Z4049⟩,⟨Z864,Z1765,(R u126 Z3206 126),Z864⟩,⟨Z1025,(R Z2166 u108 108),Z3620,Z1025⟩⟩,⟨⟨(R u14 Z261 14),Z1336,(R u120 Z2685 120),Z3985⟩,⟨Z578,Z1586,(R u121 Z2938 121),(R Z4069 u32 32)⟩,⟨Z902,(R Z1869 u108 108),Z3262,Z902⟩,⟨Z1102,(R u101 Z2313 101),Z3820,Z1102⟩⟩,⟨⟨Z334,Z1392,(R u126 Z2788 126),(R Z4005 u36 36)⟩,⟨(R u14 Z676 14),Z1644,(R u60 (R u57 Z3001 57) 60),(R Z4103 u36 36)⟩,⟨Z926,(R u37 Z1911 37),Z3352,Z926⟩,⟨(R u71 Z1165 71),Z2488,Z3881,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1174 71),(R u121 Z2519 121),Z3902⟩,⟨(R u71 Z365 71),Z1426,(R u126 Z2796 126),Z4011⟩,⟨(R u71 Z739 71),Z1655,(R u121 Z3036 121),(R Z4109 u36 36)⟩,⟨Z948,(R u101 Z1937 101),Z3388,Z948⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1228 120),Z2594,(R Z3924 u43 43)⟩,⟨(R u14 Z457 14),Z1500,(R u120 Z2887 120),Z4034⟩,⟨Z833,Z1750,(R u121 Z3149 121),(R Z4142 u43 43)⟩,⟨Z999,(R (R Z2086 u42 42) u43 43),Z3564,Z999⟩⟩,⟨⟨Z141,(R u121 Z1276 121),Z2647,(R Z3950 u12 12)⟩,⟨Z522,Z1553,(R u57 Z2925 57),Z4054⟩,⟨Z878,Z1817,Z3211,Z878⟩,⟨Z1056,(R Z2217 u108 108),Z3663,Z1056⟩⟩,⟨⟨(R u7 Z315 7),Z1341,(R u37 Z2716 37),(R Z3990 u42 42)⟩,⟨(R Z596 u108 108),Z1592,(R u121 Z2943 121),(R Z4078 u32 32)⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),(R u126 Z3294 126),Z908⟩,⟨Z1124,(R u126 Z2372 126),Z3833,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1210,(R u121 Z2532 121),Z3907⟩,⟨Z386,Z1434,Z2806,Z4018⟩,⟨(R u71 Z746 71),Z1659,(R u121 Z3040 121),(R Z4116 u43 43)⟩,⟨Z956,(R u37 (R u7 Z1971 7) 37),Z3456,Z956⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1242 57),Z2619,Z3937⟩,⟨Z476,(R u14 Z1517 14),(R u120 Z2895 120),(R Z4038 u36 36)⟩,⟨(R u65 Z847 65),Z1754,(R u126 Z3194 126),Z4161⟩,⟨Z1017,(R u121 Z2102 121),Z3572,Z1017⟩⟩,⟨⟨Z184,Z1282,(R u60 Z2662 60),(R Z3955 u12 12)⟩,⟨Z529,Z1568,(R u121 Z2931 121),Z4059⟩,⟨Z884,Z1850,Z3240,Z884⟩,⟨Z1067,(R Z2221 u108 108),Z3776,Z1067⟩⟩,⟨⟨(R u71 Z320 71),(R Z1365 u28 28),Z2753,Z3998⟩,⟨(R u14 Z602 14),Z1598,(R u126 (R u121 Z2978 121) 126),(R Z4085 u42 42)⟩,⟨Z912,(R u101 Z1895 101),Z3319,Z912⟩,⟨(R u7 Z1137 7),Z2421,Z3861,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1219,(R Z2565 u58 58),Z3913⟩,⟨(R u1 Z398 1),Z1469,(R u120 Z2834 120),(R Z4022 u36 36)⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),Z4123⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),Z3506,Z966⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1250 57),Z2637,(R Z3942 u12 12)⟩,⟨Z486,Z1531,(R u120 Z2907 120),(R Z4042 u43 43)⟩,⟨(R u65 Z854 65),Z1760,(R u126 Z3203 126),(R u65 Z854 65)⟩,⟨Z1021,Z2161,Z3579,Z1021⟩⟩,⟨⟨Z188,(R (R Z1312 u28 28) u58 58),(R u120 Z2679 120),Z3982⟩,⟨Z574,Z1583,(R u121 Z2935 121),(R Z4066 u32 32)⟩,⟨Z895,(R Z1866 u108 108),Z3259,Z895⟩,⟨(R Z1074 u69 69),(R u101 Z2307 101),Z3786,(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),Z1389,(R u120 Z2783 120),(R Z4002 u32 32)⟩,⟨Z638,Z1634,(R u121 Z2982 121),Z4092⟩,⟨Z916,(R u101 Z1901 101),Z3335,Z916⟩,⟨(R u71 Z1158 71),(R Z2433 u112 112),Z3868,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1223 120),Z2590,Z3920⟩,⟨(R u65 Z421 65),Z1496,Z2843,(R Z4026 u43 43)⟩,⟨(R (R Z808 u78 78) u112 112),(R u101 (R u65 Z1704 65) 101),(R u126 (R u121 Z3138 121) 126),(R Z4134 u42 42)⟩,⟨(R Z994 u28 28),(R u120 Z2053 120),Z3515,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1268 121),Z2643,(R Z3946 u12 12)⟩,⟨(R Z492 u78 78),(R u126 Z1539 126),(R u120 Z2911 120),(R Z4050 u32 32)⟩,⟨Z866,(R (R Z1787 u36 36) u43 43),(R u126 Z3207 126),Z866⟩,⟨Z1028,(R Z2167 u108 108),Z3632,Z1028⟩⟩,⟨⟨(R u14 Z264 14),Z1337,(R u120 Z2686 120),Z3986⟩,⟨Z586,Z1588,(R u121 Z2939 121),(R (R Z4070 u32 32) u42 42)⟩,⟨Z904,(R Z1870 u108 108),Z3263,Z904⟩,⟨Z1104,(R u101 Z2317 101),Z3823,Z1104⟩⟩,⟨⟨(R u7 Z340 7),Z1393,(R u126 (R u120 Z2790 120) 126),Z4006⟩,⟨(R u14 Z678 14),Z1646,(R u60 (R u57 Z3003 57) 60),(R Z4104 u36 36)⟩,⟨Z938,(R u101 Z1932 101),Z3353,Z938⟩,⟨(R u71 Z1167 71),(R u57 Z2490 57),Z3883,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1177,(R u121 Z2523 121),Z3904⟩,⟨(R u71 Z367 71),Z1428,(R u126 Z2797 126),Z4012⟩,⟨(R u71 Z740 71),Z1656,(R u121 Z3037 121),(R Z4113 u36 36)⟩,⟨Z950,(R u101 Z1939 101),Z3412,Z950⟩⟩,⟨⟨(R u65 Z64 65),Z1229,Z2615,Z3927⟩,⟨(R (R Z464 u12 12) u42 42),Z1505,(R u120 Z2888 120),(R Z4035 u32 32)⟩,⟨(R u65 Z840 65),Z1751,(R u126 Z3188 126),(R Z4146 u43 43)⟩,⟨Z1002,(R u121 Z2093 121),Z3568,Z1002⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u121 Z1277 121),(R u60 Z2649 60),(R (R Z3951 u12 12) u42 42)⟩,⟨Z523,Z1564,(R u57 Z2927 57),Z4055⟩,⟨Z879,Z1845,Z3232,Z879⟩,⟨Z1058,(R Z2218 u108 108),Z3706,Z1058⟩⟩,⟨⟨(R u7 Z316 7),(R Z1362 u28 28),(R u101 Z2729 101),(R Z3991 u43 43)⟩,⟨(R Z597 u108 108),Z1594,(R u121 Z2944 121),(R Z4079 u36 36)⟩,⟨Z909,(R u101 Z1890 101),(R u120 Z3299 120),Z909⟩,⟨Z1126,(R (R Z2377 u78 78) u112 112),Z3854,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2541,Z3908⟩,⟨Z387,Z1437,(R Z2829 u56 56),(R Z4019 u32 32)⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u121 Z3041 121),(R Z4117 u43 43)⟩,⟨Z958,(R u37 (R u7 Z1973 7) 37),Z3458,Z958⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1244 57),Z2626,Z3938⟩,⟨Z480,Z1527,(R u120 Z2896 120),Z4039⟩,⟨(R u65 Z849 65),Z1755,(R u126 Z3199 126),(R u65 Z849 65)⟩,⟨Z1018,(R u121 Z2106 121),Z3574,Z1018⟩⟩,⟨⟨Z185,Z1288,(R u120 Z2674 120),(R Z3959 u12 12)⟩,⟨Z535,Z1580,(R u121 Z2932 121),Z4060⟩,⟨Z891,Z1854,Z3253,Z891⟩,⟨(R Z1070 u69 69),Z2222,Z3780,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1366 u28 28),Z2760,Z3999⟩,⟨(R u14 Z605 14),Z1600,(R u126 (R u121 Z2979 121) 126),(R Z4086 u42 42)⟩,⟨Z913,(R u101 Z1896 101),Z3323,Z913⟩,⟨(R u7 Z1139 7),Z2427,Z3862,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z35,Z1220,(R Z2567 u58 58),Z3914⟩,⟨(R u1 Z402 1),Z1470,(R u120 Z2837 120),Z4023⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),(R u126 (R u121 Z3132 121) 126),Z4130⟩,⟨Z969,(R u101 (R u71 Z1999 71) 101),Z3508,Z969⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1251 57),Z2639,(R Z3943 u12 12)⟩,⟨(R Z487 u78 78),(R u126 Z1533 126),(R u120 Z2908 120),Z4044⟩,⟨(R u65 Z856 65),Z1761,(R u126 Z3204 126),(R u65 Z856 65)⟩,⟨Z1022,(R Z2164 u108 108),Z3589,Z1022⟩⟩,⟨⟨Z190,(R (R Z1314 u28 28) u58 58),(R u120 Z2680 120),Z3983⟩,⟨Z575,Z1584,(R u121 Z2936 121),(R (R Z4067 u32 32) u36 36)⟩,⟨Z897,Z1867,Z3260,Z897⟩,⟨(R Z1075 u69 69),(R u101 Z2310 101),Z3789,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z331 71),Z1390,(R u126 Z2784 126),Z4003⟩,⟨(R (R Z647 u69 69) u78 78),Z1635,Z2999,Z4094⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),Z3337,Z917⟩,⟨(R u71 Z1161 71),(R u48 (R u44 Z2447 44) 48),Z3875,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1225,Z2591,(R Z3921 u42 42)⟩,⟨Z436,Z1497,Z2850,Z4028⟩,⟨(R u1 Z814 1),Z1712,(R u121 Z3142 121),(R Z4135 u42 42)⟩,⟨(R Z995 u28 28),(R u120 Z2056 120),Z3524,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1270 121),Z2644,(R Z3947 u12 12)⟩,⟨Z493,(R u126 Z1541 126),(R u57 Z2920 57),Z4051⟩,⟨Z873,Z1799,(R u126 Z3208 126),Z873⟩,⟨(R Z1046 u5 5),Z2168,Z3633,(R Z1046 u5 5)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1338,Z2689,(R Z3987 u36 36)⟩,⟨Z593,Z1589,(R u121 Z2940 121),(R (R Z4071 u32 32) u43 43)⟩,⟨Z905,(R u37 Z1873 37),Z3264,Z905⟩,⟨Z1107,Z2325,Z3824,Z1107⟩⟩,⟨⟨(R u71 Z361 71),Z1421,(R u126 (R u120 Z2793 120) 126),Z4007⟩,⟨(R u7 Z722 7),Z1651,(R u57 Z3010 57),(R (R Z4105 u36 36) u42 42)⟩,⟨Z940,(R u101 Z1933 101),Z3359,Z940⟩,⟨(R u71 Z1169 71),(R u57 Z2493 57),(R Z3896 u12 12),(R u71 Z1169 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
