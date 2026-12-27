import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s2462735 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3473789) (lf 141839281831940) (lf 141839281831940)) (lf 16040452267) (lf 1008925627905638600) (lf 811091)) (node (node (lf 10805715081) (lf 138553498501216) (lf 10805715081) (lf 10805715081)) (lf 16980091053) (lf 1008928926708973726) (lf 69826975227967)) (node (lf 86322065875085) (lf 99135754527527676485861384) (lf 9076870068535266394310) (lf 3358995)) (node (lf 11611185285) (lf 14698586323) (lf 139104396091565) (lf 3342667))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 132503030833297) (lf 68725718605909) (lf 7852564565)) (node (lf 1946329107) (lf 139650795946142) (lf 8302034753247350751392) (lf 9408965512754617893054)) (node (lf 14966595743) (lf 1925325) (lf 7584161865) (lf 3440925)) (node (lf 1333122667527847944) (lf 102762974726246480931749908) (lf 62129856897071) (lf 3539287))) (node (node (node (lf 24740957921293) (lf 1736788) (lf 24740957921293) (lf 24740957921293)) (lf 1548453) (lf 123709890928845) (lf 2056315)) (node (lf 5838725143) (lf 55531042086981) (lf 1053968771944571042) (lf 17249067233)) (node (lf 6509830173) (lf 15906480325) (lf 16040960235) (lf 3457325)) (node (lf 1053944579064422562) (lf 103367511432038939215151126) (lf 1974385) (lf 3391845))) (node (node (node (lf 148437157003280) (lf 139651399532616) (lf 148437157003280) (lf 148437157003280)) (lf 4094124077) (lf 53332690034775) (lf 16846119099)) (node (lf 32437539397651) (lf 1630279) (lf 130307497435301) (lf 3350935)) (node (lf 11208532131) (lf 12396716473473078755344) (lf 68727060930605) (lf 3547567)) (node (lf 8707655931444491223180) (lf 6510288983) (lf 9445818464107210014896) (lf 3441009)))) (node (node (node (node (lf 10872832132) (lf 3383707) (lf 10872832132) (lf 10872832132)) (lf 1450033) (lf 14832853203) (lf 2023651)) (node (node (lf 14027071633) (lf 138553766936676) (lf 14027071633) (lf 14027071633)) (lf 1564735) (lf 106390194929471084095537232) (lf 115457138711704186634747966)) (node (lf 8117414155484147122316) (lf 119311039013063) (lf 9076870068535266164902) (lf 3227927)) (node (lf 1368103) (lf 14698569875) (lf 130307497500845) (lf 3260753))) (node (node (node (lf 7231862348606289805445) (lf 1409068) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 131953275011216) (lf 53332555767837) (lf 7986798679)) (node (lf 5704425477) (lf 8657559601) (lf 9445746396616225063072) (lf 8658083965)) (node (lf 12819095703) (lf 5436448837) (lf 16175145191) (lf 3227943)) (node (lf 32438613270563) (lf 117112149942421) (lf 69826438291503) (lf 3277151))) (node (node (node (lf 9887797121270329483268) (lf 1884262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1531963) (lf 123709890863261) (lf 8389615675)) (node (lf 14362591383) (lf 117111747322053) (lf 59930162274341) (lf 141304224686305)) (node (lf 6509830161) (lf 8707854109071898083468) (lf 16040943787) (lf 3211583)) (node (lf 90673421238059478307651620) (lf 122610110881991) (lf 111225898279995991999184944) (lf 3359079))) (node (node (node (lf 11678236816) (lf 126458065109076) (lf 11678236816) (lf 11678236816)) (lf 68723570860077) (lf 69825498701855) (lf 114852675792889672658419772)) (node (lf 102815008792731) (lf 179227241136199) (lf 1062975421309026468) (lf 3547567)) (node (lf 15235080355) (lf 123709085524113) (lf 68726792233005) (lf 3342663)) (node (lf 1433647) (lf 5973385289) (lf 9445818463007429755056) (lf 3539313)))) (node (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (lf 401453) (lf 14967070875) (lf 2056403)) (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 8523341871) (lf 106390194929469984315408416) (lf 141304358887647)) (node (lf 4228112411) (lf 8560262142083443769540) (lf 57731273498697) (lf 3424537)) (node (lf 11678310562) (lf 46734814781461) (lf 8855504637150434525356) (lf 3424597))) (node (node (node (lf 4899086345) (lf 123156845821996) (lf 4899086345) (lf 4899086345)) (lf 1532083) (lf 68725718556701) (lf 17114783975)) (node (lf 10537312389) (lf 1441222253663977504) (lf 6778806307) (lf 70926889525345)) (node (lf 2214846493) (lf 6241755205) (lf 132506789388489) (lf 3408169)) (node (lf 10994736881380318601250) (lf 990910679573217476) (lf 140203907735787) (lf 3375457))) (node (node (node (lf 95118293049477) (lf 138550948364346) (lf 95118293049477) (lf 95118293049477)) (lf 94905178124558541550600218) (lf 139103053717661) (lf 17114833147)) (node (lf 5972959241) (lf 117111478853765) (lf 107598678058756990325784612) (lf 3187075)) (node (lf 123156108132508) (lf 62128917192781) (lf 62129722712165) (lf 3326271)) (node (lf 97318390292645) (lf 9076770979996205891734) (lf 132507192107241) (lf 3506535))) (node (node (node (lf 2214731785) (lf 123159664394326) (lf 2214731785) (lf 2214731785)) (lf 8389107741) (lf 12913288357932669026334) (lf 141304224653533)) (node (lf 981871590655615122) (lf 15436792007) (lf 108203214782563847118798918) (lf 3162383)) (node (lf 3020202019) (lf 1080978823225868432) (lf 132507057873069) (lf 3457353)) (node (lf 4228243495) (lf 14564384981) (lf 958547) (lf 3252619)))) (node (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (lf 401425) (lf 1810525) (lf 1728691)) (node (lf 10403111059) (lf 11732696719070832476190) (lf 123710025212065) (lf 9445881521099734106302)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 7047274569) (lf 3195163)) (node (lf 3288653833) (lf 102762974726248130400632900) (lf 1957999) (lf 3408215))) (node (node (node (lf 13422952585) (lf 138550008840236) (lf 13422952585) (lf 13422952585)) (lf 12550824083) (lf 123709890977949) (lf 2105577)) (node (lf 954848892909928580) (lf 1613893) (lf 15369789603) (lf 17249067261)) (node (lf 270365) (lf 14027432133) (lf 1925227) (lf 3522857)) (node (lf 102816082649251) (lf 990910679573102740) (lf 140203773485231) (lf 3490145))) (node (node (node (lf 918828892453732493) (lf 125357748158536) (lf 918828892453732493) (lf 918828892453732493)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 17114816747)) (node (lf 1261056276323024904) (lf 125908377182341) (lf 128108474425541) (lf 3260675)) (node (lf 2617548835) (lf 62128917192721) (lf 68727060930661) (lf 3440961)) (node (lf 130304007577765) (lf 53332287348821) (lf 132507192074417) (lf 3285391))) (node (node (node (lf 5436219409) (lf 138552827412566) (lf 5436219409) (lf 5436219409)) (lf 103916399599773) (lf 140202833862871) (lf 1153060609606779068)) (node (lf 51131384569877) (lf 44535120437257) (lf 131407277777123) (lf 3293455)) (node (lf 6778298373) (lf 5704933395) (lf 139104396091621) (lf 3195211)) (node (lf 12819243183) (lf 123709622493385) (lf 974931) (lf 3375485))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 6376104027) (lf 679987)) (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (lf 16980091037) (lf 1144037465621479582) (lf 69826975096895)) (node (lf 121506572230805) (lf 114912455614661) (lf 9076870068535266394278) (lf 3195157)) (node (lf 15369347237) (lf 14295916691) (lf 132507057627309) (lf 3178833))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (lf 97318457409680) (lf 68725718605853) (lf 2023543)) (node (lf 5704425491) (lf 4228358193) (lf 9445746397716005191840) (lf 2105473)) (node (lf 10671579287) (lf 1925339) (lf 132506789404901) (lf 3522845)) (node (lf 1333122667527831560) (lf 102762974726248130400518164) (lf 69826572574767) (lf 3359067))) (node (node (node (lf 24740957888517) (lf 1753174) (lf 24740957888517) (lf 24740957888517)) (lf 1548437) (lf 139103322218709) (lf 8523849851)) (node (lf 1252047977422446610) (lf 55531042021381) (lf 1876069) (lf 141304358904033)) (node (lf 270353) (lf 13758931085) (lf 15906726115) (lf 3522861)) (node (lf 1417261) (lf 103367511405016791359471638) (lf 62129856946281) (lf 3424613))) (node (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 4094124061) (lf 69825498701915) (lf 2072701)) (node (lf 50031738724379) (lf 56630687899719) (lf 1062977070778040516) (lf 3449251)) (node (lf 11476967587) (lf 132506252353741) (lf 68726792429645) (lf 3178821)) (node (lf 8707709976289488486540) (lf 5973401673) (lf 8892402629997261095088) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (lf 401455) (lf 16846135515) (lf 2023635)) (node (node (lf 14027202705) (lf 139653278580836) (lf 14027202705) (lf 14027202705)) (lf 4228341807) (lf 106389051217826615441096736) (lf 115457138711704186634616894)) (node (lf 8117414157133615890572) (lf 128107132035271) (lf 9076870067985174806694) (lf 3277079)) (node (lf 6912532515) (lf 981902380739747986) (lf 139104127393965) (lf 3342673))) (node (node (node (lf 1122313) (lf 102266124582956) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 68725987057741) (lf 2089207)) (node (lf 10182981046450943836164) (lf 8657559585) (lf 1859683) (lf 70927023743073)) (node (lf 14966579351) (lf 6241787981) (lf 132506789404873) (lf 3309863)) (node (lf 58827831877675) (lf 121510599237829) (lf 13503584177088541573166) (lf 3293535))) (node (node (node (lf 9887797121271134789636) (lf 1966192) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 34638576115739) (lf 139103322218653) (lf 8523833451)) (node (lf 2214780949) (lf 125907840344261) (lf 107598678076773038304280644) (lf 17248952545)) (node (lf 123705863954589) (lf 1712209) (lf 15772442795) (lf 3244351)) (node (lf 90673421184014633310388236) (lf 9076798002144061571270) (lf 111225898279995991998988336) (lf 3408231))) (node (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 68723570860061) (lf 69825364451415) (lf 114852675792889672658288700)) (node (lf 102814874558611) (lf 127008023060679) (lf 1062977070777794724) (lf 3178765)) (node (lf 15235113123) (lf 132505178546321) (lf 110016382146554406048989228) (lf 3375433)) (node (lf 4228259887) (lf 6510288969) (lf 974965) (lf 3359091)))) (node (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (lf 3288702993) (lf 14698569883) (lf 2056371)) (node (node (lf 82814444134824463330082835) (lf 138554572243056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8523341855) (lf 123710025212121) (lf 141304358756543)) (node (lf 6375596059) (lf 7969930299079227113608) (lf 7047274597) (lf 3473689)) (node (lf 15436464295) (lf 51133264076821) (lf 9298240007368015970476) (lf 3473749))) (node (node (node (lf 598025) (lf 125355869110316) (lf 598025) (lf 598025)) (lf 1466531) (lf 68725718491165) (lf 17114783959)) (node (lf 117108525670533) (lf 11806492702015303843872) (lf 7181492323) (lf 8658067569)) (node (lf 2214846493) (lf 7315497029) (lf 15638241481) (lf 3424553)) (node (lf 102816082665643) (lf 990910679573217428) (lf 140203907735783) (lf 3408225))) (node (node (node (lf 112711552835717) (lf 116561655005256) (lf 112711552835717) (lf 112711552835717)) (lf 94905178124557991190806554) (lf 139103053652125) (lf 16980599019)) (node (lf 1261025489326342152) (lf 125907571875973) (lf 107598678076771388835266596) (lf 3195139)) (node (lf 123156108132496) (lf 62128917192777) (lf 68727060930667) (lf 3350935)) (node (lf 130304007577771) (lf 9076798002144061472918) (lf 141303419363565) (lf 3539303))) (node (node (node (lf 3288473609) (lf 125358687682646) (lf 3288473609) (lf 3288473609)) (lf 12685107373) (lf 12913288357382577635358) (lf 141304224522429)) (node (lf 981886983952621714) (lf 1646665) (lf 108203214782563847118798886) (lf 3211535)) (node (lf 6778298403) (lf 1728595) (lf 139104127639781) (lf 3490121)) (node (lf 7449468967) (lf 123709622509769) (lf 958515) (lf 3449251)))) (node (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 925745) (lf 53332555817045) (lf 1126035161941164210)) (node (lf 14161240211) (lf 140200551866543) (lf 123710025179345) (lf 9445881521099733975230)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 62129454227529) (lf 3326235)) (node (lf 3288637449) (lf 102762089264516544363790356) (lf 62129856929895) (lf 3424599))) (node (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (lf 1548467) (lf 139103053766869) (lf 2105561)) (node (lf 1237015) (lf 55530505183301) (lf 15772475619) (lf 141304359002353)) (node (lf 6509830173) (lf 14832771277) (lf 7449976939) (lf 3162411)) (node (lf 129205167022243) (lf 1761367) (lf 1080995317913796782) (lf 3514795))) (node (node (node (lf 918828892453707908) (lf 126457259802696) (lf 918828892453707908) (lf 918828892453707908)) (lf 9224218816401005428890) (lf 9298154428528259072156) (lf 17114816731)) (node (lf 1261056276323008520) (lf 954875284611965060) (lf 130307497681093) (lf 3285391)) (node (lf 2886000675) (lf 12396716473473078755400) (lf 62129722662989) (lf 3473729)) (node (lf 130303739076749) (lf 48934106603593) (lf 132507191877809) (lf 3309935))) (node (node (node (lf 82209907429036952849055752) (lf 139652339056726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 139100906021037) (lf 140202833862815) (lf 1139548160517701820)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877828) (lf 128108608643271) (lf 3326223)) (node (lf 11611185315) (lf 6107619411) (lf 132507057823949) (lf 3244363)) (node (lf 16040468655) (lf 15101272277) (lf 1007715) (lf 3391869))))) (node (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 104576584825608357357961242) (lf 111830139851395718072385586)) (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 139100905906333) (lf 1843297) (lf 69826438225983)) (node (lf 6936696433977169445004) (lf 119310502125765) (lf 8781695141208057757862) (lf 3277077)) (node (lf 15369281669) (lf 14698602707) (lf 139104127590605) (lf 3211601))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 131953275027628) (lf 53332555767885) (lf 8523800679)) (node (lf 1946329093) (lf 8657559613) (lf 9445746397716005126304) (lf 70927023841393)) (node (lf 12819095707) (lf 15705260236) (lf 15638257893) (lf 3359011)) (node (lf 1400875) (lf 119311307530437) (lf 69826438324327) (lf 3211615))) (node (node (node (lf 42334217805837) (lf 1835104) (lf 42334217805837) (lf 42334217805837)) (lf 1351829) (lf 123709890928797) (lf 8389615723)) (node (lf 118208171532435) (lf 11953868503918762827780) (lf 59930430971973) (lf 17249050865)) (node (lf 6509830161) (lf 15906611405) (lf 15906726059) (lf 3359035)) (node (lf 33538393350181) (lf 103367511432038939215052822) (lf 62129856946257) (lf 3457381))) (node (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 8389107771) (lf 69825498701911) (lf 68726792364093)) (node (lf 10404224882845128286226) (lf 179226167279687) (lf 1062977070778040484) (lf 3457285)) (node (lf 15235063971) (lf 132505178579089) (lf 68726792429613) (lf 3227973)) (node (lf 8707709974640019669132) (lf 53332287332425) (lf 9445818464107209818288) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (lf 7583703087) (lf 14832853147) (lf 2023603)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228341791) (lf 106390194929471084095537184) (lf 115457138711704186097745982)) (node (lf 2214846487) (lf 119311039013061) (lf 1908841) (lf 3375385)) (node (lf 6912598055) (lf 1744981) (lf 9298240007368016167116) (lf 3375445))) (node (node (node (lf 73733) (lf 109962706092076) (lf 73733) (lf 73733)) (lf 3959840803) (lf 68725987057693) (lf 2023655)) (node (lf 10537312403) (lf 1441185969645944864) (lf 6913040483) (lf 8658083953)) (node (lf 14966841503) (lf 7315529805) (lf 15638257865) (lf 3326247)) (node (lf 32438747488291) (lf 121510599237781) (lf 13503584176538450182190) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 2064508) (lf 95118293082253) (lf 95118293082253)) (lf 94905178124558541550665770) (lf 139103053717709) (lf 8523833435)) (node (lf 1543675913) (lf 112713432342661) (lf 107598678076773038304280612) (lf 1157564759124345056)) (node (lf 123705863938193) (lf 53331750395977) (lf 9224444023324234498218) (lf 3277119)) (node (lf 90673421238059478307651596) (lf 8191327264458147414166) (lf 111225898279995991730552880) (lf 3424615))) (node (node (node (lf 1140957193) (lf 138552693194836) (lf 1140957193) (lf 1140957193)) (lf 4094009373) (lf 69825364418591) (lf 114852675792889672121417788)) (node (lf 120409073885339) (lf 14362935495) (lf 1892455) (lf 3195149)) (node (lf 8338730055520019054755) (lf 132506252353681) (lf 132507057873125) (lf 3408201)) (node (lf 4228243499) (lf 123709622509781) (lf 1007733) (lf 3391859)))) (node (node (node (node (lf 78582687194285503361908741) (lf 102265050841116) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7583703085) (lf 16846119067) (lf 1859795)) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 69823216705583) (lf 123710025212113) (lf 140204578824383)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 62129454243913) (lf 3490073)) (node (lf 3288653861) (lf 51132995510293) (lf 9298226494919463764140) (lf 3539285))) (node (node (node (lf 9664798852) (lf 126455380754476) (lf 9664798852) (lf 9664798852)) (lf 1466515) (lf 123709890978005) (lf 16577781975)) (node (lf 14295474325) (lf 1441222253663879200) (lf 15504023779) (lf 8658067553)) (node (lf 270367) (lf 5167947789) (lf 16175145161) (lf 3457321)) (node (lf 102815948431523) (lf 972894631594852500) (lf 140203907735727) (lf 3440993))) (node (node (node (lf 112711552966797) (lf 117661166649416) (lf 112711552966797) (lf 112711552966797)) (lf 105016045559963) (lf 8265136760400524181660) (lf 16980599003)) (node (lf 1261056276323024916) (lf 125908377247941) (lf 107598678076773038304034852) (lf 3227907)) (node (lf 123156108116112) (lf 53331750363153) (lf 68726792478821) (lf 3375425)) (node (lf 130303739125925) (lf 9076798001593970114710) (lf 132507192107217) (lf 3309933))) (node (node (node (lf 5435957257) (lf 126458199326806) (lf 5435957257) (lf 5435957257)) (lf 12685107357) (lf 123710025195735) (lf 1153060609606910172)) (node (lf 1286173) (lf 44535120453701) (lf 108203214755541699262988326) (lf 3244303)) (node (lf 3020201989) (lf 5839167571) (lf 130307900350637) (lf 3539273)) (node (lf 7449600047) (lf 15101272279) (lf 1007735) (lf 3187075)))) (node (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 7583703057) (lf 68725987057755) (lf 8389566565)) (node (lf 7748434236364146507923) (lf 140200551866527) (lf 123710025179297) (lf 9445881521099197104318)) (node (lf 10805829783) (lf 181426532859980) (lf 7584161893) (lf 3375389)) (node (lf 1333122667527847972) (lf 102762974726248130400632852) (lf 69826572574827) (lf 3473751))) (node (node (node (lf 15944059559941) (lf 1523770) (lf 15944059559941) (lf 15944059559941)) (lf 1466533) (lf 121510733455517) (lf 1908953)) (node (lf 2080563219) (lf 55531042054213) (lf 15504007331) (lf 141304359002337)) (node (lf 2214830097) (lf 15906513101) (lf 7449960547) (lf 3309867)) (node (lf 837765199746654370) (lf 52232641372183) (lf 1144046262788374702) (lf 3539297))) (node (node (node (lf 253969) (lf 131954818023496) (lf 253969) (lf 253969)) (lf 9224227823600260169882) (lf 9298167940976408625308) (lf 17114816699)) (node (lf 1269787) (lf 1026932878649892996) (lf 130307766132933) (lf 3293443)) (node (lf 6644129827) (lf 12396644407632368042000) (lf 62129722662957) (lf 3506497)) (node (lf 6936768500368374268044) (lf 5973401685) (lf 141303419347153) (lf 3375473))) (node (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 139100906021021) (lf 140202699612375) (lf 1153060608667254972)) (node (lf 85837127663781805736230924) (lf 99135754527523827993837576) (lf 131407277777095) (lf 3457297)) (node (lf 125905692565667) (lf 5839151123) (lf 132507057823917) (lf 3260747)) (node (lf 11745452199) (lf 14564368585) (lf 1007699) (lf 3416479))))) (node (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 14967087323) (lf 2056439)) (node (node (lf 11879587985) (lf 131956697071716) (lf 11879587985) (lf 11879587985)) (lf 1135011022429847708) (lf 53332690051153) (lf 115457138711704186634747998)) (node (lf 8117414157133615939732) (lf 128106595147973) (lf 9076843046387410583718) (lf 3211543)) (node (lf 1026915284114751620) (lf 14430134419) (lf 139104127590573) (lf 3244369))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 131953275027600) (lf 68725987057749) (lf 8523800663)) (node (lf 5704491029) (lf 4228259873) (lf 9445746397715736690848) (lf 70927023841377)) (node (lf 14966579355) (lf 1679437) (lf 128108608659657) (lf 3211559)) (node (lf 25841543503907) (lf 121510330785941) (lf 69826438324271) (lf 3244383))) (node (node (node (lf 9887797112474236461060) (lf 1867876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 103366039732372) (lf 139103322218701) (lf 8389615707)) (node (lf 10604437650) (lf 11953940561512800755716) (lf 64328745918501) (lf 17249050849)) (node (lf 794657) (lf 14832738445) (lf 16040943843) (lf 3440955)) (node (lf 90671650296583557193433100) (lf 122610110882003) (lf 62129722695761) (lf 3539301))) (node (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (lf 33539064438813) (lf 53332690001951) (lf 114852675792889672658419804)) (node (lf 10404368998033204142098) (lf 179227241021511) (lf 1044961022799544484) (lf 3482023)) (node (lf 11476983971) (lf 132506252353737) (lf 59930162339885) (lf 3227975)) (node (lf 8707709976289488437388) (lf 6510288981) (lf 9445818464106941382832) (lf 3506545)))) (node (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (lf 7583703087) (lf 14967070931) (lf 2056419)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 8523341883) (lf 106390194929471083827036192) (lf 115457138711701987074490430)) (node (lf 4228128799) (lf 128107668906121) (lf 62129454243941) (lf 3408153)) (node (lf 1324114368627269666) (lf 51132995624981) (lf 9298240007368016167084) (lf 3391829))) (node (node (node (lf 139273) (lf 117659287601196) (lf 139273) (lf 139273)) (lf 3959840787) (lf 68725718556749) (lf 2023639)) (node (lf 14295408787) (lf 1441222253663977520) (lf 7181475939) (lf 8658083937)) (node (lf 1318945) (lf 5436448781) (lf 16175145189) (lf 3375401)) (node (lf 10994736874783114616866) (lf 121510330671253) (lf 132507192090855) (lf 3342687))) (node (node (node (lf 112711552868493) (lf 2080894) (lf 112711552868493) (lf 112711552868493)) (lf 94905178124558541550665754) (lf 121510330736797) (lf 8523833403)) (node (lf 2214764553) (lf 125908377215173) (lf 107598382910851810972958756) (lf 3162371)) (node (lf 88521290514576) (lf 62127843418185) (lf 1941613) (lf 3309887)) (node (lf 90673421238059478307602444) (lf 9076798002144061571222) (lf 111225898279994892218925104) (lf 3457383))) (node (node (node (lf 3288473613) (lf 139652204838996) (lf 3288473613) (lf 3288473613)) (lf 8389107757) (lf 12913153249393756520478) (lf 114852675792886373586534460)) (node (lf 120409073868947) (lf 15436677319) (lf 61029808136231) (lf 3326221)) (node (lf 1351717) (lf 1080987069898653896) (lf 139104396091627) (lf 3424585)) (node (lf 7449468971) (lf 119311441764553) (lf 958563) (lf 3506547)))) (node (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 7583703085) (lf 9224371956933029675162) (lf 1859763)) (node (lf 10403094675) (lf 69823216705567) (lf 141302345490653) (lf 9445881521099734106334)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 7584161895) (lf 3522841)) (node (lf 2617548809) (lf 64327672045589) (lf 9298240007367613317292) (lf 3359063))) (node (node (node (lf 13422895236) (lf 131952938975276) (lf 13422895236) (lf 13422895236)) (lf 12550824099) (lf 139103322218715) (lf 2105591)) (node (lf 14295408773) (lf 1441222253529661472) (lf 15772459235) (lf 8657969249)) (node (lf 6509830175) (lf 7315496973) (lf 1080992019110461640) (lf 3506473)) (node (lf 129205167038635) (lf 990909030104334484) (lf 140203773485287) (lf 3473761))) (node (node (node (lf 918828891648401540) (lf 123158724870216) (lf 918828891648401540) (lf 918828891648401540)) (lf 9224227824150620029098) (lf 9298167940976811344028) (lf 16980598971)) (node (lf 1261056275651919880) (lf 117111747289221) (lf 130307766132963) (lf 3252619)) (node (lf 1335331) (lf 62127843385361) (lf 68726792478765) (lf 3408193)) (node (lf 130303739125901) (lf 1777753) (lf 132507192074449) (lf 3211631))) (node (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (lf 16980091067) (lf 140202833862875) (lf 1153060609606910140)) (node (lf 33537319477269) (lf 57729796874311) (lf 108203214782563297027211302) (lf 3260687)) (node (lf 6778363941) (lf 6107603027) (lf 139104127639725) (lf 3162443)) (node (lf 11879702695) (lf 14564384969) (lf 974947) (lf 3219847)))) (node (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 132503030849709) (lf 53332555816989) (lf 8389566549)) (node (lf 1220629) (lf 105015844126878) (lf 9445746397716005191888) (lf 9445881518900173848766)) (node (lf 12819112095) (lf 1794253) (lf 7047258185) (lf 3391773)) (node (lf 1333122666856742920) (lf 102762974708232082422267924) (lf 69826572574823) (lf 3490135))) (node (node (node (lf 24740152582149) (lf 1638472) (lf 24740152582149) (lf 24740152582149)) (lf 1466517) (lf 139103053766813) (lf 140753999036632)) (node (lf 5838659603) (lf 55530236715013) (lf 15772442787) (lf 17249067249)) (node (lf 53328528777233) (lf 14832738501) (lf 7449960491) (lf 3391789)) (node (lf 1053937981860438178) (lf 103367511432038939215151174) (lf 1144045712696983726) (lf 3375461))) (node (node (node (lf 385041) (lf 138551887888456) (lf 385041) (lf 385041)) (lf 1548349) (lf 1826911) (lf 16846250171)) (node (lf 32437673631771) (lf 1026937276964839556) (lf 128108474179749) (lf 3326211)) (node (lf 87650737709102135901454371) (lf 12396716465226405969936) (lf 68727060930637) (lf 3522881)) (node (lf 8707709976289488486564) (lf 53332287348809) (lf 9445818464107210014928) (lf 3408241))) (node (node (node (lf 11879456909) (lf 131956428636256) (lf 11879456909) (lf 11879456909)) (lf 12684992669) (lf 140202699579551) (lf 2089087)) (node (lf 88521223397525) (lf 99135754527527676485877768) (lf 131407143526599) (lf 3490065)) (node (lf 15369281699) (lf 14430150867) (lf 139104396091597) (lf 3293515)) (node (lf 12819226795) (lf 15101272265) (lf 1007667) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123244bc2cf0761 0xc9244cc41f08c2 0xe8a44dc43f08a6 0x1a21cdc39b0be2) (w 0xc921d1c14d0296 0x96a44ec6590cb6 0x1924334489f81da 0x116e191845a9143)) (q (w 0x1dea451c4430ce9 0x418e86d50fe2 0x229e04f8246914b 0x22a60318065053d) (w 0x22ae21b84470649 0xc92456c7fd0f1d 0x1d7a457c43b089a 0x1e54156875f8dd2))) (q (q (w 0x22ce3f287c49163 0x1b5600086d70da9 0x18436987f70de5 0x38406f86d78002) (w 0x22d607e80fb0086 0x130245bc7f30eb1 0x1c0c348b982ca 0x176404648bb8006)) (q (w 0x1f2640487c8917b 0x1fea1b6c36d0949 0x23063ab88bf8ffa 0x1d5a461c2b10cd6) (w 0x230415848c58ffa 0x230e0a388c2918f 0x79c0f181630381 0x232e0a382b09193)))) (q (q (q (w 0x17a2466c57d09c9 0x60c27248cf8412 0x14bc46648d18afa 0x234e216848c919b) (w 0x1b8603086e10df5 0x2d412346fb8ed2 0x1fae3f5860491ab 0x1c3a46bc4310cd5)) (q (w 0xdfc1e548d98ffa 0x2376404875491b7 0x186a46fc1470569 0x1fcc3cd48e18702) (w 0x61400448e3901a 0x4e415b48e582fe 0x23a6232848c91cf 0x2660918099018d))) (q (q (w 0x201a091c6570c35 0x50424648eb9012 0x1fcc3e648ed8852 0x201e46e88068f9b) (w 0x201c34448dd856a 0x23c647587dc91df 0x1f7a479c5c90d0e 0xdfc1e848f5917e)) (q (w 0x1fec3fe87b291ef 0x1ee247cc48d0ff7 0x23ee3ae87b98f76 0x230415b48fd891a) (w 0x240622183b291ff 0x19f2481c4510cf1 0x14bc31f49058682 0x242622283b2920f))))) (q (q (q (q (w 0xe9630a83a509cd 0x1de2485c2b90769 0x18418e86f30fee 0x243e09380f0921b) (w 0x1ec2488c4b909cd 0x201c159491391d6 0x18b4292863e8567 0x17ac47782ae922b)) (q (w 0x1fcc3e148ef8bda 0x245e1c1809c8f87 0x19da462c8c50e3d 0x2bc48b49198b0e) (w 0x1cfe3fe873e9237 0xf3a38cc7f70e31 0xdd41cf491d8c66 0x248632988ae923f))) (q (q (w 0xeca371c6e30f69 0x160433b49238702 0x1f063fe87c0924b 0x173c26a89278fbe) (w 0x20043f287409253 0x1c8e37487228e83 0x24ae0fc811f00d1 0x24b63e287e50f25)) (q (w 0x2002497c2cf09cd 0x1d0433449318fca 0x18bc1784741839e 0x17f433549338c5a) (w 0x190c2b28668926b 0xbac31a83d0926f 0x24ee2d986989273 0x19d249ec6510ce9)))) (q (q (q (w 0x53a49fc341067e 0x48624f84a90242 0x3f238fc7fd0e3d 0x161c2724941918a) (w 0x5ec12349438306 0x138a4a3c281128b 0x7fc0344949896a 0x25360da81de9297)) (q (w 0x253e31586b90c7d 0xc924a8c8eb0ff1 0x255632989538caa 0x19e24abc5350c7d) (w 0x47c4a5495984fa 0x1a2a4a5c25904b6 0xa8412c495b88ca 0x11441bf83b292bb))) (q (q (w 0x25860da825a92bf 0x258e23c86330d35 0xa7403449658d7a 0x9bc41849678536) (w 0x98442849699102 0x25b635c867892d7 0xc724b7c27304b1 0x12e427247798ef2)) (q (w 0xddc21083a092e3 0x17fe2ff866a92e7 0x1ffc3c8c7f30f21 0x1a3c2fa868c92eb) (w 0x1a3e1ba83c08d1b 0x25de09384110905 0x14f629d853d0995 0x1c603980710569)))))) (q (q (q (q (q (w 0x5460a8806302a9 0x19e42b7857f12a5 0x80412b41558cfa 0x254e2a085bd040e) (w 0x1a824bcc6430cd1 0x173a4bdc2590822 0x1b4a4bec21d06b2 0x1194346497f8fee)) (q (w 0x1ddc18e49818b3e 0x1fd43b149838da2 0x24ea3bbc2c70eee 0x183c34c493b8ca2) (w 0x15b425b84e2930b 0x11d41c283ca930f 0x16bc25d850088eb 0x262e16a83249313))) (q (q (w 0x26361d886530caa 0x12d4167852709cd 0x264616a83b0931f 0x1d324c6c6111319) (w 0x18414c86f70fb2 0x1e0c019835c9327 0x1b4603086f10da2 0x1dc0ce81a303e2)) (q (w 0x25c20680f0932b 0x1e5e4048796932f 0x266622183fb0771 0x1ad40a388ff0cd1) (w 0x19dc19f89549337 0x187449b499d82aa 0x13342fd8668926f 0x268646082ae933f)))) (q (q (q (w 0x18d417585270a0d 0xd4c17f49a3896a 0x6dc0f249a58a42 0x22dc388427b84f6) (w 0x12dc4558674934f 0x1eec38a48ab8c1e 0xb241f783b08e2b 0x1540f349a98c22)) (q (w 0xc7436d877c9357 0x1df613082ae8db7 0x13a24d6c1750345 0x117c25249af85aa) (w 0x140410285bc9363 0xcc06d49b38a0e 0x18fa4dbc3e9136b 0x26ee1ff89b98a66))) (q (q (w 0xae41cd49bd8c0e 0x4ee09d89b4937f 0x247a4dac2bd0735 0xf944da49c1857a) (w 0x1344300839e936b 0x12b42ae84cc9387 0xf9c0a380d4938b 0xaf428d84d4938f)) (q (w 0x272e25684ca9393 0x1e3a4e6c7c10e61 0x1944427478f91b2 0x1cd43f2871291b3) (w 0x274609c82b0939f 0x27423bdc77b0639 0x10641cd49d184c6 0x27561a9849093a7))))) (q (q (q (q (w 0xad44ebc8b70edd 0x27661a981470602 0xad445bc8b70e65 0x12424eec1a313b7) (w 0x29c09d49df91f6 0x278e0c1824693c3 0x68a399c7f30e65 0xcec33e49e5916e)) (q (w 0x1fd437849e7867a 0x1cd24f4c0610f06 0x1540f246e78dce 0x27ae296863e8e6b) (w 0xbf2079c12701e5 0x12b427849ed8572 0x1bce379806093df 0x1c42374c6e90e2d))) (q (q (w 0x156433447118fe6 0x4ea4f8c61d0e2f 0xfac4ea413b87d6 0x1f1649887c493e7) (w 0x173a498c2e309e9 0x6824fac66911ea 0x25d41ce49f78312 0x272e15e89ca92eb)) (q (w 0x27da4fcc5fd0739 0x27ee18c85090056 0x27f630f84270739 0xaf41cf892d0995) (w 0x91a496c37507b6 0x28061da89ff8c32 0xee2501c35505fd 0xada502c44507f2)))) (q (q (q (w 0x91a503c0d9134e 0x17fa504c23104e6 0x1e0418e45ff8be6 0x282e216866a8f03) (w 0x1e6a506c7c90e5d 0x1daa371c48d0dc6 0x12f430d479b8f2e 0x16cc2804a0f8c62)) (q (w 0x1fc43b24a118c62 0x1fd436780008ecb 0x190c353868a8d9f 0x28563ff86669427) (w 0x285e1bd8461077d 0x16fa50cc549037d 0xf3a50dc4b5096e 0x115a50ec0bb08be))) (q (q (w 0x138a22bc45d063e 0xd4c2e7445d8a62 0x15942b08886943f 0x288e1ba83c29443) (w 0x289633585fd0731 0x1a7222dc32108b5 0xf2a34ec69f0c0e 0xc9234fc409080e)) (q (w 0x17a41a28a278a82 0xdd41ce4a298bce 0x18041c884d09457 0x14ac2d985e68723) (w 0x28be321868a945b 0x962518c04d0209 0x2842519c40b081a 0x1bda4c2c5b3130a))))))) (q (q (q (q (q (q (w 0x1ddc18e46f78fb2 0x18d417583d28eef 0x28de321866a946b 0xf361e6860b07a5) (w 0x1a621e9c5990b99 0xbd41df4a398b6e 0xe441cc42f58912 0x11b4235890c9477)) (q (w 0x28f62be84ea88d7 0x95a51fc5b10d31 0x19aa520c65f036e 0xd1c0f14a4392ea) (w 0x101c34d4a45868a 0xe2404e4a478816 0x292e32f82569493 0x1a2526c1b504ad))) (q (q (w 0x1faa10fc221043e 0x21c49547eb9012 0x1d1640487449257 0x1c1a369c6d30001) (w 0x1824bfc00112fe 0xbac28046f78dee 0x11e42514a4f8c6a 0x265e081899694a3)) (q (w 0x251a50cc2011431 0x187c4b949478466 0x9ee2bb827a92e7 0x25f24c0c6ab1301) (w 0x18844e4497d8d6e 0xe462f883909393 0x24b24bdc66112f5 0xf944f0492d8c42)))) (q (q (q (w 0x270e31089c293c3 0xbd2529c62b109d 0x99c45a42f587be 0x1b7e36f8000916b) (w 0x236cc6d90001 0x1b9400a40018dba 0x1b7637a8060802b 0x182372c6f100c1)) (q (w 0x1bfc03d40618df2 0x1ee37e807a8de3 0x57a049c7010125 0x1dfc18e415f8e4a) (w 0x10163d18404863b 0x181237ac7ed0c09 0x202404946058fde 0x57e404815e8127))) (q (q (w 0x1dc2202c8090809 0x1f943e746f98fca 0x1bfe3f287e28dfb 0x1ea00ac7e50029) (w 0x1eec3b9407b8fca 0x1c963dd879e8e03 0x1bd2378c7bb0de1 0x1fcc3b746f58ffa)) (q (w 0x1d0e3b087428edf 0x1cea39cc7610e71 0x1fd4372473b8fea 0x1bb63fb86ec8dcb) (w 0x1b4a381c7f70e05 0x1fdc3bc46d38fee 0x1d9e3f887668ec3 0x1ca2384c7f10e11))))) (q (q (q (q (w 0x1f643c447298fe2 0x1b663ec86d88ee3 0x23b9c7ad0f55 0x1eb403040018f5a) (w 0xc763d6831c80c3 0x1c6a377c7530ddd 0x1d4c396471b8ea6 0x1d463a987508e5b)) (q (w 0x265236fc7530dbd 0x3bc0044753821e 0x141430485088ef3 0x1de411c825a8a0b) (w 0xeda3bfc6610012 0x18441da47898c32 0x1e8e11b825a8f3f 0x1dfe20686610efe))) (q (q (w 0x108c21986450ef5 0x245a3d5c66f0cd2 0xc3c1da47ad8472 0x13a401486150072) (w 0x962014c2d909d6 0xeda01cc6610ef2 0xeda187c3450682 0xc3c52281e30686)) (q (w 0x8e411b800883c7 0x1eee25b861a8ef3 0xf341e7863505dd 0xc9432f82588f9f) (w 0x8e4519844f01d6 0x8e452083248fb3 0x6d452583248fc7 0x12a434984a08fcb)))) (q (q (q (w 0x1ebe37087ae8d27 0xeca3f6c5531219 0x5dc0d147ef8c22 0x1041aa86f08fe3) (w 0x1fce294863e8de3 0x20aa3fac62d0d8a 0xb6a3fbc26304da 0x12d427384e50682)) (q (w 0x98440a47fd8a4a 0x173a3fbc7f71022 0x18844e24809842e 0x2124425891782ee) (w 0x14342968535108e 0x21124cac63f1372 0x117c23289c58946 0x188c529864f0d16))) (q (q (w 0x10a44744623932a 0x1b1c35c8845109e 0x188c1478a5291d3 0x1bec1744a41932a) (w 0x291622f848c85d3 0x1b9436781ad0499 0xb1c34d87630512 0x188452988d9109e)) (q (w 0x119419785ed0be6 0x3f41cd839d08be 0x2fc0608491091a 0x210c214837511d2) (w 0x20fc1ff83f7108a 0x3540168033005e 0x22b438887b901b6 0x1d643ae87450e3e)))))) (q (q (q (q (q (w 0x4e415b87550eae 0x99c05383d70422 0xcc1f589a4835b 0x17ce2c5832484cf) (w 0x19f432988e98caa 0xbac18949a58cf2 0x1df6108877c8627 0x68a453c16f114d)) (q (w 0x148410d89c9139a 0xe5424849cd8066 0x14841a989b70602 0x51c52ac3e70066) (w 0x296631689ea94af 0x296e000873d035d 0x1c4a52ec6150a01 0x183c34b4a5f8df2))) (q (q (w 0x86c29089d894c3 0xfdc31f49d98066 0x2972532c52d14c7 0x1a461e683d10d22) (w 0xc9252ec3790739 0x29a641b8a678afe 0x84e1098041039d 0x29ae01985210345)) (q (w 0x29b6017814501b5 0x29be23184691219 0x140a538c5810cf9 0xfdc4dc4a738a5a) (w 0x29de3b787e094eb 0x29e6312859f0d11 0x1d824adc62712b5 0x201c53c4a7b8b3a)))) (q (q (q (w 0x193c1478a7d855e 0x153c2cc85c894ff 0x106c21287809503 0x2a1615e84d09507) (w 0x8542ae83531251 0x1a1c47183be9253 0x15040b084e491c7 0x140410285bd0322)) (q (w 0x268e17584b51346 0xc5c25582b909a1 0x68c0c4802b0a0e 0xd2c4fd4a87833a) (w 0x27ee2e485cf0b32 0x19ec30786531365 0x20a414089fb0a9e 0x188428e8a8702ee))) (q (q (w 0xfdc17589a3108e 0x27ee29686c50d72 0x27ec543c95b1085 0x29e452a8849107e) (w 0x1ccc3b786ff0f72 0x1d7447587c10e22 0x1d543ab87590eb6 0x51c327828f056a)) (q (w 0x1ae43638845109e 0x1c4452b49fb8436 0x1d743dc87590ede 0x295e3278a7894ab) (w 0x2a2625a852509c9 0x295a545c64f12b5 0x213c0a3828f11ba 0x27ec3168849108a))))) (q (q (q (q (w 0x237635c86c70436 0xf9c05384290739 0x2a363dc87e693f7 0x1c32493c9270b91) (w 0x271c1e08a8f8f2e 0x12324e3c37507ce 0x237441e4a918f72 0x299246ec6c51096)) (q (w 0x295415a4a658c5e 0x20fa52ac21b028e 0x21243e08a651392 0x1df40bb8a7f0eae) (w 0x1614414884704c2 0x236414783250b16 0x19e42a786530caa 0x20fa4e4c21b0cfa))) (q (q (w 0x1f043888995136e 0x29c15b87570eb2 0x20a440981ad0272 0x272412f82810506) (w 0x21124e4c21b0c5e 0x23ac545868b1362 0x279c414877d0eaa 0xc9414786270b16)) (q (w 0x1904329865511b2 0x20fa3bec67d0cf2 0x1f0438889b71482 0x1d543ab875911d6) (w 0x6b409c80a7056e 0xa0414188291026 0x2724421877d04be 0x4e440e477d8436)))) (q (q (q (w 0x15042dd49b1828e 0x279e0bb84cc9393 0x2906327828f12b5 0x1df646e877d1079) (w 0x294c421828f0c45 0x26dc41f89950c5e 0x1d6447587c10e22 0x29c15b87550eae)) (q (w 0x204c10881ad0272 0x97c14082831052 0x55641e884b02aa 0x6b638788ad1369) (w 0x1344311c7c10ed9 0x6b44f0499585fa 0xada0d6c0a70852 0x1df40aa4195832a))) (q (q (w 0xa4c36e415591ba 0x23ac346477d8522 0x166428048dd8eaa 0x2fc36a4a8b85c2) (w 0x2a561b185e89527 0x274254bc2830cf1 0x5544204a99851e 0x194c2b9867a82ab)) (q (w 0x23c647885c89537 0x19e0338063044d 0x67425581890a05 0x167c4794a9d899a) (w 0x149c27148f38a2e 0xb2c22e4a9f8596 0xa5e14b868a8597 0x11762ce85510b91)))))))) (q (q (q (q (q (q (q (w 0x2a862cf86250d0d 0x1732551c729031d 0x5544264aa5951a 0xa542d1868882ab) (w 0xd4453d42958c9e 0x1faa53dc5cf0b92 0x2a9e0b984b10722 0xa5e3278469052d)) (q (w 0x10124bfc97f0185 0x10161bb841b08c6 0xaba2c3c5870cf5 0xac2554c20b0516) (w 0x268a555c135051a 0xe7a4d1c6350a4e 0x672198c39d0662 0x17342e781f30992))) (q (q (w 0xa0c408420d841a 0xca41cd4aad8502 0x106c2464aaf8656 0x67400681a09563) (w 0x98c0a082b0801b 0x29ec1ac86f29567 0x5bc0ce4a7b8b9e 0x5640c74ab58312)) (q (w 0xbc0a180da956f 0x2aee0b984cc9573 0x129255ec5850649 0x15e433a4abf86c6) (w 0x27a64f4835c9583 0x2b0e2e485cf03e6 0x2b161bc80a3073d 0x154426487810dbe)))) (q (q (q (w 0x28c45245518ab6 0x7340ba80468ab7 0x63c0d04ac78392 0x140a565c02f1593) (w 0x5640d04ab5956a 0x5e40d141598346 0x12e40044acd805a 0x2b460a186dc959f)) (q (w 0x186a4d6c02d1359 0x12c455d4ad3870a 0x2b560c188289577 0x199a56bc2350011) (w 0x94a56cc42f0abe 0x220aec7eb02ba 0x2b6e05682538162 0x221c43e86c31115))) (q (q (w 0x208c13f883695bb 0x8640a182b695bf 0x169e2d3868895c3 0x15ae2b5831d0fa9) (w 0x22b416181791385 0xa4415747d58f82 0x12c436a4ae38416 0x196434b4ae58ef6)) (q (w 0x12bc2654ae78b62 0x192413588d695d3 0x8b425886f484d7 0x2bae05680088963) (w 0x43608681170919 0x2082576c4b511a1 0x8444cd4aeb95d6 0x2bc62ab890c95df))))) (q (q (q (q (w 0x2bce3ff87910731 0x9944cdc21b1335 0x23fc3354af58c92 0x192413281470436) (w 0x187c21388c295ef 0x27f61f389fc9187 0xc0457cc76f0ffd 0x187c21383530cce)) (q (w 0x156428e8033057a 0x109c57b4afb87ce 0x4c407d4af78c3e 0xf7451540df81be) (w 0x239e10d88e68263 0x28ae13f80ad048d 0x2bf631586c11375 0x204a48fc3dd123d))) (q (q (w 0x2c45754aff84a6 0xfd45284aeb9042 0x2bcc3354a518d82 0x2c0630f83770842) (w 0x2c0e0538139136d 0x1b2c1b383ff0951 0x2c1e25c88d0960b 0x147c26586010731)) (q (w 0x60c51e4b09857a 0xe7c3c780d69617 0x18bc1fa863e961b 0x2c461028190961f) (w 0x2c4e31685070a02 0x1b7a58ac56513cd 0xe443c08aa702f2 0x155430185f906f2)))) (q (q (q (w 0x2c2458083990ac6 0x1fe415e851f136a 0x19ac3ff87c30f22 0xe461f284270c3e) (w 0x23ac1df8a8b0d0d 0x2bd2545c6270f2e 0x1a1a553c61d0ab2 0x19a2343c62708ca)) (q (w 0x2c542b288b31002 0x12ac2cc84f095eb 0xae41a584e30bbe 0xb8c31482fd05fe) (w 0x1c443da4b098a32 0x1e6e3cd82fe962f 0x25e458cc8f50b91 0x132c31183009637))) (q (q (w 0x156457d82bd0bf6 0xd4c1f480330c3e 0x2bee47f866e8c47 0x199c32286470f01) (w 0x2c7e30a83b4963b 0x1b5a590c2cf09ce 0x5b236bc0c1017e 0xdf44524b238376)) (q (w 0x29406d437d86f6 0xcfc3f740a5805a 0xd8c2544b258f3e 0xecc01282dc8953) (w 0x4740634b278762 0x2cae0d688889653 0x1232172c6fb05c9 0x1c543dc80d5143a)))))) (q (q (q (q (q (w 0x13c40c682e48df7 0x1d9c3bd42e589e6 0x12437686f289e7 0x12607d80fd0222) (w 0x1be427885c505f5 0x247c3c687930f92 0xfa431482e3125a 0xbee15e8621095a)) (q (w 0xbba3c6c6af1195 0x1b2c31f85290a6a 0x8e407582589197 0x293611b8a4c943b) (w 0x2cb631783f111b5 0x29c218897504d5 0x1bfc3ad426b8c3e 0x2cbe09b82b092eb))) (q (q (w 0x2cc641e86491099 0xeca599c8d91581 0x1d7c3c64b358c32 0x27964f282b6966f) (w 0x2ce605d845f0f9d 0x29aa59dc003018d 0x1be43db4a6b8436 0x27661f589d88f6f)) (q (w 0x273e0d189cf01b1 0x19e259ec51f0066 0xab259fc4430d8e 0x1ae434c4b418eb2) (w 0x267430784e29687 0x186a4cec5790cee 0xf0a5a2c62b0ca2 0x1b1c5874b47951e)))) (q (q (q (w 0x12e40bf892e9693 0x2d361ff863e9697 0xf061e08a8f01a9 0x173415a8685091d) (w 0x1c4437f87590f6a 0xd4c29080db0e26 0x2a3e0a3821b0066 0x13aa5a7c9750b91)) (q (w 0x138a011c2d90046 0x22b43cc4b518a66 0x2d4e1ba839d077e 0x1a1a531c62f14c5) (w 0x1c9440683bf0bfa 0x1f3627887d10f9a 0x134417e819709e9 0x1e743e086f90dfa))) (q (q (w 0x22b41ce44f58f32 0x26964d2882a901b 0x27ae31683fd13d5 0x17325aac55d0b91) (w 0x1a5a5abc3530a42 0x23ec15a4b5988be 0x117c144848f16b7 0x13d25aec6970d32)) (q (w 0xb6a27ac511095a 0x201c46f4b5f804e 0x298e29a8a6296c3 0x17a42ef81fb0b7d) (w 0x16fe29784e30672 0x13c25b1c2110559 0x134a5b2c4ad0f92 0x10ec1d94b678c02))))) (q (q (q (q (w 0x2dae25d861a96d3 0xf325b6c60109e1 0x19344864b6f8176 0x2dce1bf83b096e3) (w 0x52410e8aa5091d 0xdd41df4aa586b2 0x2dc63258b7096eb 0x2dde15a89750b95)) (q (w 0x2de637286eb008d 0x2a245afcb5f09c5 0x29e42fd84f096f7 0x4ac04a80c696fb) (w 0x123a5bfc3d10796 0x5bc1234b8186a6 0x2e1613782ae9707 0x2d32488c52f1221))) (q (q (w 0x167c4f74b4d8a6a 0xbfa4f7c50f0c4a 0x27d25c3c51505c6 0x1eca5c4c5590a36) (w 0x269c06c480d901a 0x23ac5094b8b8562 0x23e647c866a9427 0x2e362d1859d1219)) (q (w 0x2e3e2a986450cd1 0x2e4614882931219 0x24324abc3fd12ad 0x1e62230c46708c2) (w 0x52415b4467917e 0x18b43f947998432 0x2e4e323866a8fe7 0x191c50b84670cd5)))) (q (q (q (w 0x2e5645f873088cf 0x2e5e31586bf0c7d 0x29e653c859f11e1 0x27fe05a89ff1211) (w 0x29dc1804b9984fe 0x2a43694a778b9e 0x2e7606b8b9b8146 0x1a225cfc6c10c7d)) (q (w 0x60c54448f191e2 0x2e8e05a89089743 0x120a5d2c6cb161d 0x4ac1d98ba7880e) (w 0x18bc59688f716fe 0x12325d4c37f07e2 0x642489c68b1226 0x142425e8bab8406))) (q (q (w 0x14262d989851422 0x256c06c86e9101d 0x101c514480f828e 0x2040418b05094e) (w 0xc4418c801b006a 0xc661ff86cb06ce 0x261631583ff173d 0x28461f384270919)) (q (w 0x125c1d94a29828e 0xbac348449796fe 0x2b5e1198ad68d23 0xe1c06381290d35) (w 0x11e41e583cd0c22 0x18ac2948508879b 0x188e3588622960b 0x11c25d6c12b018d))))))) (q (q (q (q (q (q (w 0x201c3c64baf8f4a 0x2ece2d2890c9763 0x109c35a893513f9 0x29e249ac8bf115a) (w 0x1ea42394bb58a1e 0x2e7e3158b9e88e7 0x2ede0a386b5056d 0x2ee632285570cd1)) (q (w 0x2eee1bf83f10765 0x16fe16d83210b7d 0x2ef634b812d0d31 0x1a5a5dfc5b30c62) (w 0x140a5e0c4790d86 0x7022d7c5af0976 0x7060f381dd0ae2 0x114e229857f0cf5))) (q (q (w 0x24ea291c52315d9 0xb1249dc6bb0c62 0x1242367c6cf0ec6 0x2e4a07bc0f701f2) (w 0x12bc57240f98846 0xe7c30084ca895f 0x19142aa866895cb 0x2e4e13f88d495db)) (q (w 0x2b4a5e1c9f90ccd 0x5b2569c65b0c66 0x36a5e2c1ff0406 0x29fa5e3c03307d6) (w 0x110c5934a7f8d5a 0x238a593c37f07da 0x11943e685fb0c02 0x1806171862707be)))) (q (q (q (w 0x270a3e6c23112dd 0x23e2471c8ad0f82 0x1adc449496f885a 0x196c34d4bc98d6a) (w 0xfb44804bcb88ee 0x2f1e0a38bc69203 0x21c25e6c6af12b5 0x12325e7c3e707ba)) (q (w 0x143c266480d901a 0xb7c18a4bd1895a 0x2f560ff81be97a7 0x2f5e1d980af0011) (w 0x22521a0c34105bd 0x290a5ecc8930d72 0x9bc49b4a438c3e 0x2f7654b881297b7))) (q (q (w 0x9625efc4190852 0x2f8632b823104ee 0x207a5f1c2891225 0x290a5f2c009015a) (w 0x2c6a5f3c0a70862 0x2ed25f4c61d0ab2 0x20325dac6430ab2 0x1a22406c1410852)) (q (w 0x2fae31282910b52 0x109c2e488f50ccd 0x15844bc48f58ab2 0x19bc2f6866c97db) (w 0x19be2a3861a8cdb 0x1fee24887fb0cd9 0xed41d9833f05b9 0x113c21e832497df))))) (q (q (q (q (w 0x1eb607587ac97e3 0x289645688bf1449 0x1fee21681410ff5 0x1a5a4e5c6211395) (w 0x16645ac4bf38792 0x126c04643c5878a 0xa0c22a449b893a 0xc8c2a086750cee)) (q (w 0x1a5c10385bb0642 0x181224ec6510d36 0x2c45f246058e4a 0x17f41df4725903e) (w 0x22925acc465179a 0x24c25f2c2bb057e 0x422498c511095a 0x12425fac27901d6))) (q (q (w 0x139a5fbc3550292 0x22fc3364bf98572 0x167c355860097f7 0x15045bd4bfd8a2a) (w 0x12d428089b30642 0x1f245b683c296f7 0x2f5412d4b6d8f2e 0x1c00183230072)) (q (w 0x120a01cc0ef0472 0x19f2077c12d081e 0x13325eac2850aee 0x116a5ffc4ad0a22) (w 0xda4253849f029a 0xad21b4c5bb05de 0x1104192445b8eb2 0x9dc33c4c01886a)))) (q (q (q (w 0x30162bb83249807 0x61c1234c078876 0x30264d380d4830f 0x96a605c6b10cd9) (w 0x27c4854c0d836e 0x1824299892e9217 0x297e52f80d8981f 0x16fe0c285bf09c5)) (q (w 0x29d2492c6c51249 0x15cc55e4a758c5e 0x17ce2bb85f29823 0x1abc5204a6994d2) (w 0xb2e2bd82ca9483 0x101254fc4b5153d 0x8d451544058c9a 0x2c8e11b8b229457))) (q (q (w 0x2d325cbc529172d 0x18cc5e04b4d8d96 0x272e28889ca9783 0xe2576c61d15d9) (w 0x187c56c40398cc2 0x2c063238b0095b3 0xc6258ac61d1629 0x1afc58243198a6a)) (q (w 0x28a635a8a28960b 0x1f925dac6a51769 0x4fc37847e5846e 0x1bc635b8a54827f) (w 0xbea52ac6b515ed 0x187c49a42fb8a2a 0x1a463188690926b 0x2a92284c6310a11)))))) (q (q (q (q (q (w 0x9c43fd4aa58d6e 0x289630f8a248ff7 0x2db257bc6a517d1 0x1adc4ec4b6d8c52) (w 0x1a963528b1a93b3 0x23ca57ac61d15e9 0x1ad446148f38c4a 0x2a3e35b8a8e9187)) (q (w 0x2f0a58dc61d1711 0x18845724b898c3e 0x2d663138b5895cb 0x832494c5211251) (w 0x1ac447a420d8a3a 0x1aae3558a7a91eb 0x8a2263c4c70aa1 0x165a112c22500ca))) (q (q (w 0xd7a114c58f0642 0xca437287830b3e 0x1dc36e876705ce 0x1a3c08a848d0912) (w 0x1ee417a895b03ea 0x1ffc3c883991006 0xdd43138465077e 0x23ac34383d90f2e)) (q (w 0x1a9c321866b0ff2 0x2c8a03bc4270c3e 0xdfc48042f5897e 0x163e49988ca8aa3) (w 0x188a2cbc6b50ff5 0xfac54746238a36 0x1d9e0bb89288d0f 0x23d23fdc62d16f5)))) (q (q (q (w 0x1941b448cb8c42 0x23d658f84e286d3 0x1342480ca530c7d 0x1e543e3839f114e) (w 0x2cec5f749298c42 0xdfc46d8b7f0256 0x256e4ed81a091b7 0xeca3f8c51f0fe1)) (q (w 0x1ccc5a049db97e2 0x158c20e890c94f7 0x190c57689790cd6 0x2c8e29a884a951f) (w 0x284e3c68a130ea9 0x1bde37b870b0185 0x2edc069806f0122 0x3f4591831b0056))) (q (q (w 0x1ba439189ef01f6 0x1fe440287c90ebe 0x1abc320861d0cd6 0x9c41f083d7028e) (w 0x2445a888468123 0xcec424809f1026 0xb8420c844f068a 0xb244d482eb164a)) (q (w 0x210c41f88411752 0xf5c1f083eb07ce 0xa4433f860f090a 0x197c33083250526) (w 0xa3c41e8657109a 0x109c4d488408123 0x144c27849a98832 0xb841758849095a))))) (q (q (q (q (w 0x1a0c34287c90796 0x19ac47c87f908be 0x1abc32086070c22 0xc944d48091028e) (w 0x213430e865f0cc2 0xfdc147883d0cae 0x212c2cf88ca93df 0xbac28685351092)) (q (w 0x54c04083cb0636 0x41419f833b0906 0x3ac5fa809d018a 0x28240c0817b0012) (w 0x184c2428b251082 0x19fc32086070c22 0x1541fb8657109a 0x20f432f8661064a))) (q (q (w 0x153c39a40c5851e 0x200c0da817b0cce 0x2c405686fb0012 0x204c41480c5013e) (w 0x97c151827104de 0x181c30883f713de 0x2440a386af0c82 0x197c33083251352)) (q (w 0x20f432b884d0c3a 0x29d2062c843051e 0x31442382cb0d9a 0x19fc30784851086) (w 0x195c32f8661064a 0x225a062c28f107a 0x1064213884107fa 0x17c4333433b8c22)))) (q (q (q (w 0x149c54f8a8b0a9e 0x23ac45f8aa11092 0xcec24687b10f66 0x181c30782cb1096) (w 0x198419286af0c82 0x20f432b884d0cbe 0x11940488147051e 0x13140d142cb818a)) (q (w 0x1a3c1cc80cd0992 0xeda066c3750262 0xb24227833b816a 0x204c33380cd1082) (w 0x1e5c39c88ad117e 0x1ef43d982a304e2 0x184424688f90f62 0x198419286af0c82))) (q (q (w 0x189c04881470cbe 0x211c30e80c508ca 0x20f432b884d0596 0xb2419d4091851e) (w 0x109c21688411026 0xc9430880910832 0x195c426865f0cc2 0xc92048c28f107a)) (q (w 0x114c21f80c58ade 0x151452540cd8cee 0x198407682588547 0xcee32f87a28597) (w 0x120e45688bf1711 0x1a6a262c4b7125d 0xcc41f45f18c1e 0x51401780d88d1f))))))))) (q (q (q (q (q (q (q (q (w 0x1bee0bf8246828b 0x178239ac017006d 0x1e223d1c5e7067a 0xaf43b3492f85b2) (w 0x236433c47678c42 0x167c49349a98896 0x2a6c55e867a924f 0x28c52e49ef8cae)) (q (w 0x1f5605487d49497 0x3b4330877912c1 0xc4501477984f2 0x222c35f88868063) (w 0x3410d85aa92c3 0x1bcc03086d30fb6 0x280e3608844801b 0x17d43344a5d909e))) (q (q (w 0x1b0441d4a9b8bd6 0x19dc1a28678953f 0x2af635c86511543 0x2c8e16880b30769) (w 0x2cee164844f0761 0x21725a0c55909a9 0x21625a8c8870a3e 0x2d465a8851d0a42)) (q (w 0x2dee11b8bc50541 0x2236289851d1119 0x22344428517110d 0x22360fc82a0910b) (w 0xc92543ca871089 0x5ec5c94b898b12 0x81c0ed854c9787 0x197c09282a1178a)))) (q (q (q (w 0xc944b384bf0676 0x9e411b8055009a 0x2fa60da80050ef2 0x2e22609c21b16ed) (w 0x86c43f4b898aea 0x2c6e1a98b1a982b 0x26be0be8589135d 0x5f60be8b8903c9)) (q (w 0x9e402a8be90fc9 0x2f0a5f4c0050ef2 0x2a8c3be4c17846e 0x30660bd81e49547) (w 0x3062189c3f70625 0x306e13c81b517d2 0x1de460d85f31099 0x5ec0ee4c1d800a))) (q (q (w 0x30863e184cc983f 0x29ca349c3ff0d25 0x14b418d4a738c5a 0x5f4423431b87fe) (w 0x143bc81b517d2 0x1d7c46f4c2384f2 0x2a1c5b08844984b 0x2b925b0c3130636)) (q (w 0x68439888ad0f82 0x309e01983e9057a 0x21044278b61107e 0x5b40858189013e) (w 0x12f40ec80870106 0x156410d86b30a3a 0x19041a2833d183e 0x18c1508a4d0fca))))) (q (q (q (q (w 0x3074611823700ca 0x2fa40be8c170682 0x1413c8779036a 0x5b40fb822683b3) (w 0x7640bd822783ba 0x2fa40da8279046e 0x188c42241d9897a 0x265c1898a51107e)) (q (w 0x1c5078a090716 0x197412b829d04b6 0x5ec4208237036a 0x21c041808b0c47) (w 0x3074611817b03ba 0x2fa40be8c170682 0x95c4b380050ef2 0x8dc0da82790cba))) (q (q (w 0x5e41618b4096c3 0x762161c51d0c3a 0x1f9414481d996c2 0x1de4192857104f2) (w 0x2f140c94b41800a 0x8dc5a0817b02da 0x9e40da87e5097e 0x2d060028779064a)) (q (w 0x2f240a3803312b5 0x2944189887f10ba 0x18c4331861b0716 0x256c1898b5092b7) (w 0x6244cb8a0f0716 0x824041808b1256 0x2f145048b7b0326 0x5ec0ee816d044e)))) (q (q (q (w 0x305c16f8237000e 0x1f94144865f097e 0xcec0748c1d02fa 0x6d40028779064a) (w 0x15c45a0827917d2 0xb7e0028779064a 0x3062189c559108d 0x9e40da8be905be)) (q (w 0x7de0fb819285bf 0x20fc21386931089 0x1f0445f89cb163a 0x1684006433b8c3a) (w 0xad42e481350b36 0xcec3ab87310fbe 0xa245da86b30dbe 0xcc2d089e8801b))) (q (q (w 0x6842e485cf026a 0x1cc43ef82b511be 0x20fa3f2c2890eae 0x27f44e588450d26) (w 0xde43f288ad0f82 0x34a006c6b3001a 0x2f409a82b5134e 0x210a1bcc6df0dc2)) (q (w 0x21141ae8a51125a 0x1d5c3ef88df0b9e 0x6341bc878b0676 0x12b4420800d032e) (w 0x21240bc86b30512 0x29ac09a8ac2801b 0x1f8415a819d11be 0x1f1c3e1875f0e72)))))) (q (q (q (q (q (w 0x211c30e800d099a 0xa242e088850d66 0x22344b3806b0956 0x95c12d809f01fe) (w 0x7dc0b6860f1412 0x19c2a78345067a 0x5ec0ee81e50412 0x5f411b81570b82)) (q (w 0x143bc81b517d2 0xc9c60e8c1704f2 0x160c425400d85be 0x9e40da8be91832) (w 0x2f42006c00d05be 0x7de2ac8197924e 0xcee35986a91129 0xde630f861d10cd))) (q (q (w 0x293418d80911089 0x309c144884f107e 0x212c28e81d90c46 0xd042a78c1d1082) (w 0x143bc817d182e 0x5b40c48209067a 0x160c11380870106 0x12f416f8c231836)) (q (w 0x6d45f481dd001a 0x282404f823704f2 0x230449b408382f6 0x2bea0b6c26f170a) (w 0x5f6137861f084e 0x7661ff83f505d9 0x89e363844b0cf1 0xf3216fc8c112f1)))) (q (q (q (w 0x2ec1ea43418c66 0x188e1088bb6879b 0x2bd2349c1831411 0x1f84355477984de) (w 0x25d42e646ab880a 0x1f960b381908b9b 0x22362e78a8d1701 0x249e1ba84651019)) (q (w 0x614496c3830011 0xacc52b495b82fe 0x27a613888e68567 0x2aa4fec32b1219) (w 0xaba36cc6d90e0a 0x14408447058436 0x157c3364a0f8162 0x295e17183be94a3))) (q (q (w 0x1a92546c3fd1641 0xb72561c2170ac2 0xae418a4af5804e 0x17362e682b4862b) (w 0x2c7643c8bbb10d9 0x123a5a0c7090185 0x204a195c48d0656 0x1b144114b6188a2)) (q (w 0x19ac34188c696f7 0x195c33d4bb591f2 0x2d3e2cc8b4e97a3 0x13325f4c52f1749) (w 0xfbc44b44cd8a3a 0x23de17088f6912f 0x215a2dec2010b79 0xeca60cc3e707d2))))) (q (q (q (q (w 0xc9260dc3b1004a 0xb5c1dc4c1d9466 0xdfc44b42d78166 0x282e35a8a0a912f) (w 0x19d25d6cbad0795 0x240a60fc3b909ba 0xf42142c651050a 0x210a46dc37f11b6)) (q (w 0x21241a08c238c52 0x144c42d4c27908a 0xf8c43a4c298a3e 0x308c424485b90b6) (w 0x30b632c83249857 0x30be0a386b7056d 0x1acc43f4c31842e 0x2244314887a9867))) (q (q (w 0x30d608a80d89123 0x15bc53484070d2d 0x170433b86790ba2 0x275635b89d4986f) (w 0x1c5a481c8d91205 0x1c5e2fa85eb0d66 0xee21b4c36900d1 0x2ec06c4c3985a2)) (q (w 0x16cc29585de9877 0x2f062d98bc08a57 0x186a16bc44f05ad 0x161449e4c3d8972) (w 0xfcc2534c3f888e 0x31061c3861a87e7 0x2cea621c43b0649 0x54a1f7c37f07de)))) (q (q (q (w 0x41c084811d00fa 0x196c4c584e680fb 0x2cee35d8678823b 0xc161d98305076d) (w 0x31164148577115d 0x142a623c57309d1 0x1a5a285c5b70976 0x2432624c6510d7a)) (q (w 0x189c43a45398a72 0x2a1243ac8910c4a 0x22462fb85eb0a3e 0x2a1642786271085) (w 0x312e42786251091 0x19a25abc21b16ad 0x23ec15b4b199632 0x1e7e4c5879e989b))) (q (q (w 0x22e2ef808b0bc1 0x20c22efc6511685 0x1b0443f4b43980a 0x14bc4804c4f8d7e) (w 0x196c23e869698a3 0x220c313887098a7 0x2254313887698ab 0x28e632c8a3898af)) (q (w 0x2262cc0eb0139 0x215262dc0af016e 0x218a62ec8610c4e 0x257a437c86f0c4e) (w 0x1a0c47c495f816a 0x17ac1f384271186 0x317e0a386b50bea 0x1abc2fa85eb1769))))))) (q (q (q (q (q (q (w 0x2acc4038a40976b 0x1fee29287fa900f 0x1232630c7c509a9 0x28ec4da4c63826e) (w 0x26d615e87c1115a 0x4ce099813d0db9 0x20ba3bec2190ef9 0x21e4004826f0302)) (q (w 0x504138896e9477 0x15e429884e492df 0x3ac518806898cb 0x24341a684889463) (w 0x200c09b81490f72 0x1abc51b88f908ce 0x13d209bc64308ca 0x29ba244c621057a))) (q (q (w 0x1abc3448beb0b4a 0x2ac62318ab094df 0xd7a40cc8af1031 0x14c41884c6785c6) (w 0x144c58a4531859e 0x22644864c69895a 0x1df415b48998656 0x4ce57181330562)) (q (w 0x20e2077c0ef04b1 0x104c1c5477d84e6 0x29fe10d8a7e98d7 0x23b258dc21b1635) (w 0x1fbc60f43d987b2 0x270631089c091db 0x307e5f780270769 0x20f262cc38718b1)))) (q (q (q (w 0x184404e4c6d851e 0x1ff2637c0eb143a 0x2c4c283800502c2 0x15dc4144005896a) (w 0x31c611881228ffb 0x2c42639c16f09a1 0x586283850102c2 0x3162588c2111709)) (q (w 0x14940024b858472 0x19941cc40058c5a 0xb7601082dc8ccb 0x28da62cc1810011) (w 0x187c463c271118e 0x31de297899c98eb 0x2d6e10d8b5b1701 0x12d44d1816118c9))) (q (q (w 0x149e17586350a4e 0x3ba632c0750921 0x28d449c89770c32 0x28d60c0824681df) (w 0x31da4a6c17b1299 0x33433c4c778d8a 0x226c33d40cd8d8a 0x195c13e81b703aa)) (q (w 0x3ac606832484fb 0xbb40024c0d8472 0x31e63628906800b 0x86c2cf88dd0569) (w 0xb942fd8a6e91bb 0xd641a887c911d6 0xad42e6875506a6 0x86c23284690d5e))))) (q (q (q (q (w 0x49407842e58b3e 0xf961f289d494df 0x1a34345864d1719 0x2e345b8868898f7) (w 0x26cc2b98a8896e3 0x149425a862d02c2 0x20e4132882a98fb 0x1abc21688c69057)) (q (w 0x1abc40348c78282 0x50413882b0900f 0x12f411b812298ff 0x8de492884a8247) (w 0x29be12b8a6f04b5 0x95c16b81b70649 0x18441c083830012 0xb5e60b82790c32))) (q (q (w 0x1352547c61d151d 0x2e9a267c4cf0bde 0xbbc59683d10256 0x18bc5dd83b5059e) (w 0x50413682b0982f 0xad403c84909903 0x11a463141498292 0x15741a9880898c7)) (q (w 0x2d9c1cc48098a36 0x1ffc5b3c7c30f22 0xa8e15183249907 0x212c4218bfd107d) (w 0xe045b44bfd9092 0x311e25b8c4696d3 0x167c3e488eb16f9 0x32164ad83b496fb)))) (q (q (q (w 0x263a643c2cf1402 0x2b3a642c2cf190a 0x14cc27584e505a6 0x12de25b84e485a7) (w 0x2dda567c4691719 0x2dc463d820f090e 0x1242107c6af171a 0x19e21a8c42506a2)) (q (w 0x121e20c842916f6 0xb925bbc7650589 0x36a172c8dd0a2e 0x10c463a4b7b805a) (w 0x1a24567868a98f7 0x256632b8958959f 0xb92493c6af124d 0x84402442e58d5e))) (q (q (w 0x2b8c5708011066a 0x3f41cd82b70562 0x1c4438f88ad0eb2 0xac2644c0a70e1e) (w 0x8443f84c8b91f6 0x1b9432585a6991b 0xd7c3c287830ec2 0xca41968b668b4f)) (q (w 0x26d628f89b496cf 0x6ac0d4855b01b5 0x73c0e4803f00da 0x11c0d381ca807f) (w 0x153c05486ef0dbe 0x292c33b839d0f02 0x17b432085fd0c96 0x12441ac8b71159e)))))) (q (q (q (q (q (w 0x1d54475821718c6 0x2ac43ab88ad0e7e 0x51c3ae87b906a2 0xfa036c6af07ce) (w 0x20f42a78acf04c2 0x2a5c4ac867d0c82 0x2ac41a8806d0832 0x23ac39f87110f72)) (q (w 0x1d543ab87590eba 0x51c1f386af056a 0x27e201fc21701ea 0x2b3c2d3406d8bda) (w 0x195c4d241a785f2 0x231407d41cb8cf2 0x204a17cc26d056e 0x96c13ec82904fa))) (q (q (w 0x195c0f482a1024a 0x8de11b88288543 0xa8411b835116e1 0x195c04f80a7048e) (w 0xa861f38ab10462 0xe6c0368aaf034d 0x95a0d3c3e701b6 0x29c150824704fa)) (q (w 0x8c432b81a7013e 0xa861f384911562 0x12441508359046d 0x22b438887b918c6) (w 0x1d5c3ac875d11d6 0xf9c35782b50eaa 0x8da150c657028e 0x156e32b839d8436)))) (q (q (q (w 0x23ac4568711034d 0x2ac43aa87570eb2 0xa82325c3e70922 0x22b403642a18ab6) (w 0x318c48987b30ab7 0x36a462c6af08d2 0xd4456749a5962e 0x27e6327891308c6)) (q (w 0x212c44d86c50cf9 0x194c5348b179026 0x324611b8c8f8caa 0x1ee432580a713f2) (w 0x11a43aa875d11d6 0x27e61f3864f1226 0x1abc649c21b0569 0x51c1ce82b4992b))) (q (q (w 0x2a6464a8c8f0d5e 0x32424fcc83d13f2 0x51c6494c8f8436 0xa844fc4c958d5e) (w 0xad2150c1470d5e 0xd6610e835913be 0x51c1ac80a71921 0x36a4efc6af07ce)) (q (w 0x1d7438887b918ca 0x26940a449f98eb2 0xa844ef89f900e2 0x1c60a383e70d5e) (w 0x20dc0ea889f0be5 0x22150c657090e 0x251c0ed818117ea 0x76e12388291026))))) (q (q (q (q (w 0x20f432b82310cf6 0x2b6a2f9c4290832 0x227e41488130106 0x227a4d2c3f701dd) (w 0x17ce41e85f30852 0x20c1238a2b04a5 0x94e24388370542 0x23ac14b829516e1)) (q (w 0x32443578c950eaa 0x10a4212841b0be6 0x27c0ed42a180e2 0x195c33d82310852) (w 0x1d643888a6d0832 0xf9c357821d056a 0x1b1433d8253028e 0x20f40e586570462))) (q (q (w 0x39c0ae41db8832 0x1dec36a871b045a 0x28c1c783971506 0x106c21284290152) (w 0x167453680e78e8a 0x1d6447587110d12 0x1abc10e82b50eaa 0x193c02e814707ce)) (q (w 0x864388845a82bb 0x324210ec14714da 0x10a415081db02ba 0x9f4123407180e2) (w 0x40c409415d8462 0x20a45268afe83b7 0x95c5f0815d012e 0x210a0aec2310cae)))) (q (q (q (w 0x18ec129c927079e 0x19dc04d86210c6e 0x60c0ea8009108e 0x20a404c81630302) (w 0x9f61188657048e 0x1154033834503cd 0x94a033ca33132e 0x211c19286210826)) (q (w 0x161c31b863b0b16 0x20f432b81cb0cf6 0x249403341cb9052 0x60400e81b70396) (w 0x25c05c88290132 0x57407a80a704fa 0x8c45f0825712ee 0xa24147883d0cae))) (q (q (w 0x210a038c3e700e2 0x12ec232816105d6 0x94e20c889b091a 0x210c28e8527108d) (w 0x12345c684650b92 0x1d6c37f835918c6 0x1abc15a875d0f72 0x239401c89ee84fb)) (q (w 0x211c28e8a9c8543 0x254c13e83970542 0x20fc129867b0a9e 0x1bc442486370c72) (w 0x70c40982e5007e 0x170411882470cae 0x1d6439987570f82 0x1d743dc83511562)))))))) (q (q (q (q (q (q (q (w 0xf9c0a38217056a 0x334409427d8d5e 0x195c13e838f9096 0x153c266884684fb) (w 0x19ec15085ed0bf6 0x2ac41a88253159e 0x1d7447587c10f72 0xad441f87550eae)) (q (w 0x87442486370c72 0xb9401f82110de2 0xf9c3578813071e 0x9f432b81c3028e) (w 0x192a01fc231048e 0x51c1f386af118a 0x210a129c75d0f72 0x2124060883f134a))) (q (q (w 0x51c172820f0de2 0x106433d854f0176 0x1d5447582530cae 0x1d743dc83511562) (w 0x1d6438880d50d5e 0x83e0a383e7013e 0x1abc10b82b5043a 0xfc04f814707ce)) (q (w 0x73a01fc657071e 0xd642488b790b8a 0x1cfc3aa80a901ce 0x1ee41a882170eae) (w 0x51c13082b10eba 0x8745c640e787ce 0xa541a8859d01ce 0x1d544758689052e)))) (q (q (q (w 0x1d743dc8ab10c9e 0x1abc1f382610562 0x299c58b40e7828e 0xe3c42586550ca6) (w 0xfc41e80e704fb 0x39e4fc8252807f 0x29c21482959902 0x51c1f386af007e)) (q (w 0x1efc3e186aa807f 0x1cbc20284ae852f 0x279c26a8a9d0582 0x2124316852d052e) (w 0x157428e883f032e 0x239442386210ece 0x58c10b8a1d1432 0x28c123827d1026))) (q (q (w 0x70c357809f0152 0x374118865704ae 0x293c1c542a197c2 0x18b429684ab18e2) (w 0x65c14b884913ce 0x20fc310855d0a3a 0x28644728687108e 0x204c0b18a1d01da)) (q (w 0x95c0e186af048e 0x2f8406e82310cae 0x65c4244297842e 0x211c28186210a3a) (w 0x3b44f786370c72 0x59c0b5854f12a6 0x2bfc5e886791026 0x85c14b809703b6))))) (q (q (q (q (w 0x95c5f086af0b82 0xa8413e82310cae 0x10a410882f882cf 0x2f8406e8167014e) (w 0xa3c1498291107a 0x1abc038803f0512 0x1abc14a403f828e 0x10a4053814707ce)) (q (w 0x65e141881280e3 0xf9c35780e713a1 0x10a4053828f028e 0x9dc41e819701cf) (w 0x1ebc237403f807e 0xa5660482b483b7 0x72201fc03f1089 0x9bc4614297834a))) (q (q (w 0x1ee451442a18c86 0x199c46588030d0a 0x190c35785590a3a 0x2852160c61f084e) (w 0xe3e30f856316ce 0x155415e8c830ccd 0x12441c7890d06be 0x187c21386431562)) (q (w 0x24321cbc6e10f16 0x3942b18555080a 0x22b445f8a4b0cce 0x1c641cb87b10f66) (w 0x109c32183e70de6 0x2d0406c445b8c3e 0x158c2aa80750ef6 0x1d65588491072e)))) (q (q (q (w 0x156456789510ccd 0x190c489846306b2 0x109c03a43598d5e 0x8740d3407587ce) (w 0x23ac0a383e70d5e 0x1c443ab88ad0eaa 0x2a45bd41a78eb2 0x20c56d8692890f)) (q (w 0x77c0d98a1a895f 0x77e2be88d10bc6 0x213226ac6211369 0x17c03a4587807e) (w 0x1c4405186670b4e 0x69c47588bf09aa 0x187c3aa87570eb2 0x244c232846908c6))) (q (q (w 0x190c0a38491071e 0x1d635783e7084e 0x5240d3c20b08b5 0x99463a807511be) (w 0x109c48984691186 0xf9c0a386af0c86 0x237c10c81a680eb 0x211c03a87bd0ebe)) (q (w 0x11a436685c1095e 0x99441e83e71226 0xa8441486431186 0x1abc2138c751026) (w 0x12bc4234149828e 0x20f42e08075034f 0x20a432188c304ca 0x109c63a88130542)))))) (q (q (q (q (q (w 0x211a03ac1470d5e 0xd641c7c83f14ea 0x1d442586f106a2 0x244c23288430c3e) (w 0x51c3578643084e 0x14bc423407587ce 0x212c22d85e106b3 0x86410d820b0a9e)) (q (w 0x237c33385990412 0x23ac3af88bf0d12 0x1d43d887bd0f66 0x99463a861f0292) (w 0x109c48984691186 0xf9c0a386af0c86 0x5260c181de80eb 0x19fc1c6803f00e9))) (q (q (w 0x211c297814880eb 0x20a41cb884b04e6 0x82410c82110436 0x20f414982910cfe) (w 0x51c248834b051e 0x52635783e7084e 0x5f60be832d15e1 0x9400480970f99)) (q (w 0x278c4688b0b0c1e 0x212c423852f160e 0xa4414486af072e 0xf9c0a382310526) (w 0x77e147883d04e6 0xd4c16086cd071d 0x20a21c7c67f0b82 0xa4c148817d03be)))) (q (q (q (w 0x109c0a384911562 0xd220bec6af07ce 0x115c0298583059a 0x104c0748009064a) (w 0x6dc1e780690136 0x293412b80990366 0x14e11882730f9a 0x9bc33588c1176d)) (q (w 0xfdc04880531052 0x5f40358bf7107e 0x18bc0a4838f1096 0x117c232834b1086) (w 0x1abc1c68a290922 0xa2421386430c3e 0xf9c0a3828f107a 0x1abc22d81a680a7))) (q (q (w 0xa3c41e82930522 0x1fb20a4c813028e 0x394202814915b2 0xa4414786f30e32) (w 0x9c432186670526 0x187c51b826f1052 0x3162072c6af084e 0x2ec04f824718de)) (q (w 0x20c072814514da 0x9bc13888291026 0x22fc5258a3704be 0x1ef43d986e9115a) (w 0x187c35780530f62 0x20f41188289084e 0x1d401f83e7051e 0xe342c3867f071a))))) (q (q (q (q (w 0x94c46f403f8cfe 0xf9c357821d0336 0x66c37b80d880a7 0x1e445708bb71496) (w 0x20143ff875f0dd2 0x187c3578077146e 0x1d61f38147084e 0x9bc138889f048d)) (q (w 0x31b4118807504be 0x1d60b782910526 0x14ec26483290ad5 0x86c344839b0922) (w 0x23ac45684830f6a 0x1c34387871111be 0x14c10e80db04a6 0x20f41188247013e))) (q (q (w 0x244c12f826508c6 0x1abc03a88c30542 0x51c213864302de 0xb6a029c03f07ce) (w 0x13ac4d581e70042 0x211a03ac57d0a5e 0x31dc11b807782ee 0x19c0e540e58b82)) (q (w 0xbe400e882904f6 0x1abc1c688130172 0x51c147883d0512 0x19fc4bb80dd07ce) (w 0x86c04f8099012e 0x27bc03b401d9096 0x3d4076810302ba 0x9dc123828917c2)))) (q (q (q (w 0x72033c16f0462 0x39403388130852 0x9dc5f08657048e 0x5bc41e8231109a) (w 0xfc00ec28f0512 0x65c426406780a6 0x2e6029884c80ef 0x1e3446f81c50739)) (q (w 0x83c13e40e58d5e 0x19fc07282530852 0x27c10e80b90cae 0xfc0b78231048e) (w 0x40e35783e700ce 0x23ac20d8425159d 0x86c46f875504a6 0x1abc1f3821d04fa))) (q (q (w 0x193c05c8067013e 0x516081883d01ce 0x14b458982eb150d 0x1d5441f884911d6) (w 0x9f407286f105ca 0x8cc0a3803f0d5e 0x51412386170c26 0x40c41e864f01ce)) (q (w 0x19c01f816f0172 0x20e40388824807f 0x1c613b827304ea 0x1c441e80e700ed) (w 0xfe0338053007e 0x14e05180bd0529 0x303201fc03f1089 0x27402a86110712))))))) (q (q (q (q (q (q (w 0x19e075807d17ea 0x1bca038c17f12e1 0x9dc3be40778286 0x167c2878af6813b) (w 0x2f6210866a8173 0x295a072c6651395 0x235a073c37507b6 0x2fb2081c61f04e2)) (q (w 0x1f04639414584de 0x10c457981028293 0x5dc630417d8c3e 0x2d520d3cbdb0aca) (w 0x1f0c4e541b3842e 0x7165ed85650ffe 0x5f61ba83db02f9 0x224a0e5c4470ce9))) (q (q (w 0xaca0efc6a90d5a 0x79e356828f04c6 0x40a107c21b14f9 0x9c4473821d9182) (w 0x9ee1378ac284a7 0xa8658189a711cd 0x31ea159c4ad0ef1 0x2b457f42cd8272)) (q (w 0x20f4423800d0d26 0x204c10d8a7f0172 0x28ac57f8a088173 0x7dc42342e59026) (w 0x34172816f0306 0x204c05c8265107a 0x167c13d82531052 0x86c321861f0a2e)))) (q (q (q (w 0x303432f83248173 0xbe621c844903ef 0x1344a5866103ed 0xbe45fa810700aa) (w 0x28240c0800901d6 0x360068aeb0693 0x1b4205cc0b91091 0x77c05c4389805e)) (q (w 0xd742e540b99096 0xe5e01981a0871f 0x2a2205cc0b91099 0x18b429284b5156a) (w 0x33c5578388873b 0x2a8c0d040d181a2 0x147455d89f501a2 0x1e4439c82930522))) (q (q (w 0xadc57087ff0f86 0x187c33488050ebe 0xe262ac821b0c86 0x344202c9f70a05) (w 0x1ce435289f50b32 0x19a43ff8791100a 0x1fea20dc6430c3e 0xcc41ae442583b2)) (q (w 0x288c34280cb0b96 0x210c1ba83dd1516 0x1484173883f1346 0x1b8420d87690f16) (w 0x1e4437f8ae1056e 0x1ffc40087970ebe 0x19fc33487f9100a 0xa4410d86430c3e))))) (q (q (q (q (w 0xe2442384b50526 0x32e01f848509da 0x153c2b08ad51511 0xe2442385250196) (w 0x18b4276803f090a 0x1f8c02a8bf48197 0x60400480ad05f2 0xb2c1c4c08305ca)) (q (w 0x9bc40988290462 0xa3c41e80cb04be 0x94c05c803f0512 0x211a065c1df0c86) (w 0x170c2a78559073a 0x1ccc34489790b32 0x1d5c3ac88eb117e 0x86c30f82af0eaa))) (q (q (w 0x4d4174439d8c86 0x28bc15a82fd08d6 0x1ffc475875f0ede 0x14a174c7f9100a) (w 0x1dec48686d5026a 0xd5c17486670842 0x273453b8173069e 0x187c1f48033057a)) (q (w 0x147447885a30b3a 0x63a029c6430436 0x3440d080610e56 0x2aec2e781350286) (w 0x1e443e186ff056a 0x1ffc400875f0e72 0x86c01f8485100a 0x2b2c1ae40618a3a)))) (q (q (q (w 0x1e043b0872d0f0a 0x167401f848500a6 0x184333842115b2 0x1ccc32188f10b46) (w 0x1f0455d82c30eb2 0x1bfc2e7861f0eae 0x14e10d851d0eb6 0xad409a81431219)) (q (w 0x2b64333842100a6 0x23c42ce85a300c2 0x190c10d861f0a3a 0x20c392834880a7) (w 0x186118881f1066 0xfc030855900a5 0x173a029c64304a6 0x1e4437f81a101a2))) (q (q (w 0x20143ff88010e72 0x346515800880c3 0x268c0c7c81b0106 0xae4012891f05b6) (w 0x2a24273809f0b12 0x22b441481830d26 0x187c33f838d0eae 0x76a161c4b50a4a)) (q (w 0x28bc4b9891f0b46 0x1ffc47587910d12 0x76e321861f0ff2 0x202c456891f031d) (w 0x1064250845f145e 0x268c18181db0cce 0x9416d89b307fe 0x27c2c485750572)))))) (q (q (q (q (q (w 0x60c3498a8909ce 0x4bc09a81431052 0x18b424282c3056a 0x190c129821b0c3e) (w 0x19fc01f84b50a4a 0x94c1614025871a 0x18c4ae418f8c86 0xc9402b865f00ca)) (q (w 0x4bc0828107068e 0xe4075818f056a 0x9c12280091022 0x138c54480710306) (w 0x12d411880250a9e 0x99441e80530a4a 0x32c1ce825f04de 0x86c05c84ed0cfe))) (q (q (w 0x960ef864304a6 0x4e42188c891605 0x96012884a8073 0x14e5448a810a05) (w 0x1cc202bcbf905f9 0xfa415e8a6b11c6 0x9442640638a3a 0x1c60ac8ac8804b)) (q (w 0x5f205cc13515a1 0x20fc4218813057a 0x24cc18c40cb908e 0x1aa401c4105969a) (w 0x63e138803987d2 0x9420edcae10dad 0x1cf423781af0226 0x8b436980010f4a)))) (q (q (q (w 0xdcc58687eb0146 0x2fac22f85a50796 0x1d144758a2f0d12 0x190c30f803f090a) (w 0x27f2000c6a91602 0x2b8c1808a3715da 0x1dac3fc8ae11556 0x44e01986a90eaa)) (q (w 0x2a43ea870f01ad 0x2dbc28984ad0002 0x44c4758a2f08be 0xcc0e285130c3e) (w 0x1aa41f482bd1602 0x22b43e080e48003 0xdd417182fd0eda 0x1db206bc2bd0c3e))) (q (q (w 0x20c17e82e50292 0x210c065817d05c6 0x20fc15e84ad0c3e 0x9cc1c4881281cb) (w 0x18bc1fa8475031e 0xfa4019882901ca 0x212441f8c29038a 0x1aa41448c6d108e)) (q (w 0x76a0a4c2ef0c86 0x1d7c3ea84b117d6 0x1dd43b6883d11d6 0xbf40728a230ed6) (w 0x190c17188290912 0x69c01983dd06ea 0x2124354861f057a 0x20d2072c83f1086))))) (q (q (q (w 0x361188821001a 0xfa401980d71085 0x99441e800d107e 0x30a4072825f04de) (w 0x211c35482cd007e 0x2fd402a81f6801b 0x604122800905f2 0x9d4414808305ca)) (q (w 0x394000883c81cb 0x11d41dd82cd1026 0x69c317803f07ea 0x2124354861f057a) (w 0x204a000c2ef107e 0x60450440e581ca 0x994072883c82fb 0x1aa4166800104de))) (q (q (w 0xfc1fa82ef08ea 0x2e9428688470c5e 0x9401f8149001a 0x1bcc36b8b9c8003) (w 0x1ba439c8ae102b2 0x153c4bc400d8ebe 0x1dd43e988051612 0x8444d6800c8293)) (q (w 0x524414818f8e72 0x204c28c8033095e 0xa4c6368849107e 0xdd45f3861f0522) (w 0x6be1ee86a90c86 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,623991301447075587091111788629),(2,1040457422366998728),(6,4828285577335492443312062671722640093577543684),(10,128450877253388956818538501),(14,67704531929913641822314533),(17,8707908163812835106949),(18,1135039056016490581),(20,584376917404924074385321590917),(24,99135754568064471178723345),(28,4686035991409791041565),(31,123153826103381),(36,3166831054731319291781066349023288816226664452),(41,4103671992930982542916472399429433579155554352),(43,54503053913254446329107316607352881160),(48,4248466203669483427175524191103117845078482974),(49,4169419070954866507796),(51,4543804501661673148192130451275923),(54,12544339963460102823956),(56,89471357805428339705757704),(58,4888627755098493260315520018972829),(59,215507366322206),(61,128451320029296518781566984),(62,67707963312574717930692756),(65,102815948365981),(69,9445818464107210014865),(72,1130514015912206399),(73,124824616366432827151122451),(76,1269911),(78,103916399198252),(82,1261056276323082245),(92,26575487009),(94,940873120095352198416634126396),(98,1139543212782469324),(101,564565342824883049417671655509),(102,1139548160852983965),(104,779212906361495684),(107,20771297059784267004598498721500995592),(111,85837127663796649277497364),(114,1013429775475507228),(115,103367511472574634396393545),(119,42208060040567997848007791489848926358),(121,1004422576154566802),(123,871548476862200092713994657813),(124,114852675792886372445421597),(129,14020102025499227365405),(130,16175079625),(134,106390194929469984315006999),(137,4594126395111244655071188335471957743858319419),(142,631425288764845945698136006820),(144,77379554481080115716653200),(145,9335160513813053661347),(152,12544308438262644121620),(153,14611262528635990933533),(155,11602063203521503219985536540186755559769168642094),(157,1261061226876870676),(159,1062181872851422762905601449992),(162,114852675801898521180643373),(164,2648343878575319793810191537709279916700058437546674716680),(168,15033704604),(170,8117522257818525106300),(172,1333122667527823368),(174,9334908288592876240924),(175,124825206662251983023669283),(176,9076843046387410583717),(179,190088477290387194492703893134018243342508977610276892),(182,38690312263668338736365613),(190,102815948243077),(195,68915708495540880294445188),(199,589390329264586479896492025355668010811400),(202,11806492700914382839840),(203,16980090908),(211,316951038064038608016018800685),(214,454916894383218717),(215,2854823456165908945803739800149356985889316924),(217,111225898279995991730724909),(224,4888526236156368524870305942093964),(229,9445872513899808170189),(236,15101272263),(239,138554572284031),(241,527425932905113608858195280020),(243,38387564200828335089254429),(251,65893984287358909412515987),(262,911213334147566810042928242735),(263,38690312250164139675598908),(265,90673421238057828436123665),(270,11843386224801500274717),(271,132503030833310),(274,16107577516),(275,1139548159779242141),(276,1135039063399366828),(283,1139548157295591468),(297,4722929499900859818013),(307,1477242806694649926),(309,38690238310050062934695965),(317,38388006981262590249599021),(318,139100838297628),(322,9445881522746786422941),(330,38688873133874673795383316),(331,90675745743992145096056868),(336,4722875436361681698845),(337,71636898511421706172063922),(345,38690238463182897035386925),(352,314474553079768624538828922928),(357,8080529691580627828893),(358,4722938508747502764061),(361,1062975419631042706),(363,65289853522529363233710237),(366,1026932878649893005),(367,97021019962582740853686332),(370,842268249081266204),(378,1058448727910678691),(381,34155954888303855178162196),(386,8117526774615044055188),(391,1067470223769706644),(393,125352715100269),(394,8560226109437932273733),(397,8523409186332670984328),(398,222658218901580),(405,106390194929471083827011616),(408,102762974708232082422341652),(413,139654083911805),(416,9445881507353825304774),(424,871548477452536439869004161056),(428,16175145060),(436,2854838429919464007050920296804328849406279838),(438,77380144799411771899379857),(444,125358553669749),(446,3911101602428839280644),(455,500951474279872621650486660753044017643536),(456,316950433490380778415399182396),(459,1333122669205651494),(461,12544200349672429617172),(465,123706736386205),(466,8560320693827207323812),(480,292182262275129503884385632276),(482,465548818416342428629939870885619211747350),(486,9076798001593970114583),(489,111229993524735998929010736),(492,106390194929471083759968285),(498,106389641527147772827476000),(503,968391031631978653),(505,77379554490086765215948960),(514,6004202381119869449360039592984584),(530,628946084029577267477340651720),(553,9335178533708785746077),(558,911162559226249510770317238320),(560,32040113316027771239383056),(563,174245343444566197243618975680204938723388),(565,38387305910397901178519568),(569,14757962764753532796958),(579,1261056279879876613),(580,849262534061933691272201576518),(587,5213188402648113280125190794789062),(589,68010305578557651431817352),(590,5192928284428498142170624722452692),(596,77380144799410672119685280),(599,125906632155293),(603,1062978720246833316),(610,8671014675665416429732),(611,56494482003045594499138172182635757572),(614,107598678099293235464388644),(615,13134568226422339960868),(618,1032472521720035148502118506532),(633,179777265418316),(634,6957158682964443558174159394095172),(642,1071984270166769830),(644,9445881516150992199878),(645,9408947492308324499622),(657,132506655170733),(659,9372085527159139655881),(661,77380661380311127124738249),(664,72846230213461798211363014),(668,8670375080394481713168),(670,107598678090285486655184964),(680,1139534415213011092),(685,15385138550811373772820),(711,132506252411079),(715,4612172460519364100125),(727,9076883580983483097254),(734,1144046262788374699),(735,348491351604552249970239636916306733236389),(742,316946806270213578210335391776),(751,1148557009711120574),(760,9445881518899435651262),(767,14020102025497213894707),(768,316951037510582242059179712585),(770,103669890568996971143118898),(785,1441220606745346093),(822,14020102025498287898684),(823,9224480053770520772786),(838,14093889002892771967038),(839,1638409),(840,636378257774015594384877756566),(841,125906632155284),(846,1153061708313116862),(847,9076793500193768792262),(871,25390246441303525124358148),(873,216056316706820),(874,218255339962372),(875,3209940653101562331140),(876,3099206142165107490820),(877,220459195646028),(878,217706389553168),(879,224852409729028),(881,103670111835338168452448288),(882,213858098855952),(883,3481897),(884,3547417),(886,3219725),(887,3350797),(888,508960089911664702),(890,126035018231867610875183154),(892,3481929),(893,1031427680707567764),(894,3481959),(895,3481969),(896,3514697),(897,3219733),(898,1441222257086545980),(900,3252503),(904,3449113),(906,3514649),(907,14020088511401206521916),(911,3416349),(913,3547421),(916,3252519),(921,3449129),(922,13422993545),(924,3547433),(925,3186987),(927,3416365),(928,21270183535851542844432479982553694220),(929,3547437),(930,3383611),(936,3350847),(937,6003850763226274190184816056762401),(943,3547457),(944,216061149134924),(946,3252549),(951,3449161),(952,3285329),(953,3318111),(955,32040223973968167777640452),(956,38690238463182896901144621),(957,217710416576588),(959,8154447272264659714180),(960,224307486343244),(964,990909029164671124),(966,1441221706256990268),(967,2793753),(968,3449173),(971,3383639),(972,1441222256012787729),(973,103669226351082535891025928),(975,75868729288488652715499668),(977,9445818464106941358256),(981,980563363789814064093692657693),(982,7859155234852317593747),(987,2892105),(988,3514721),(989,9224480051571094864050),(992,3416421),(993,3449189),(994,3121509),(996,3383655),(998,1126004372998037658),(999,8191327264458147430550),(1004,66801010702470958015553683),(1009,65893984296366659362726035),(1010,11678343335),(1013,124826092412252981700476978),(1015,1130524467246309524),(1016,10920927395333814984712),(1017,140753663484120),(1018,139104396042456),(1019,102266125385789),(1021,76775645023141755411300550),(1022,139104127639596),(1027,4685909891718998089757),(1028,111225898279991043458408493),(1030,2596435660676447532393141599707156),(1031,2596462902913208863816162149056520),(1036,9335106465116342353948),(1045,1135009372221972524),(1069,1035945575461994585),(1079,1144031967324332116),(1082,139653413519479),(1090,131956832239721),(1094,174243349399718713272423840064641396244512),(1096,13134617764367899893796),(1099,1031445275377049801),(1100,3925105397127491764044596155415348647865589776),(1101,139103926198429),(1102,17114816716),(1103,102814336778268),(1104,114852675792886373586272315),(1105,9445872513899808170197),(1106,3911115109376611991556),(1107,103366038691861),(1108,12819316881),(1109,9445872506202757030113),(1110,3416405),(1111,139103926198485),(1112,1535761561820725280),(1113,3481957),(1114,47189459978138878384724701075998933008),(1115,2629929),(1116,1053968771944571045),(1117,125355869642899),(1118,596759340850394841636372840584),(1119,3416445),(1120,3121473),(1121,4612235510913945813052),(1123,4686036008453831901213),(1124,584378427639960483573290868876),(1126,1085493419445690532),(1127,9445818463007429754929),(1128,1085495068914892973),(1129,871548477895258300936769241117),(1130,959370086669648029),(1132,16980598910),(1133,74357350594493037107806406),(1134,38690312209626244867145760),(1135,1441222256012804144),(1136,9224480046622621474994),(1138,15369281682),(1139,1441222257086529565),(1140,1139548710340739245),(1141,3383679),(1142,633901773269419509667746979988),(1143,38690312227644489519824944),(1145,316951037953344634974037065776),(1146,71335183677956398759051412),(1147,9076770979996406825031),(1148,21270183535851542438757256940415844384),(1149,2892097),(1150,97021019827457707991564320),(1151,1715941830799261728),(1152,140753059381374),(1153,9445872493555621273726),(1154,9445872497405053149372),(1155,1153056760712175832),(1156,8302007727800892760212),(1157,972894631593811989),(1158,3911115109377417396240),(1159,1004422574141300882),(1160,1085493417432350883),(1161,21270224100671354205007912149505785888),(1162,140752992379096),(1163,107598567378293647781568557),(1164,9445872513899338105005),(1165,959364587500781715),(1166,9408839395470833500310),(1168,139105067049173),(1169,990912329042010260),(1170,1139548160852983981),(1172,71782125306129033434434345598039244868),(1173,12819243169),(1174,117112149655684),(1175,8449599694786998206597),(1176,108203214751036999385817126),(1177,2023623),(1178,15385147560759206051860),(1179,114852675801898520173576237),(1180,8523368657784919367830),(1181,1148557009375518910),(1182,1153061709319864540),(1183,1153060609606656197),(1184,97019691495217125602263052),(1185,1139538264443338925),(1186,846774598091694228),(1187,139099832082580),(1188,1062977070912282820),(1189,75564800543957035869487248),(1190,8707709982337003790499),(1191,140204712984792),(1193,628949106676212739968446455986),(1194,16980598988),(1195,1153056760712044745),(1196,1153060607593242781),(1197,125908377297061),(1199,1139529467410686109),(1200,1157550457016418404),(1201,9445881521098324631742),(1202,9408979025751650787518),(1203,140200551866512),(1204,1135030262943187005),(1205,1135009369000747053),(1206,1148557009979408572),(1207,316950433490448332410413842461),(1210,3023169),(1211,139653010940059),(1212,114852675801898521180602428),(1213,631423777755086811763161129138),(1214,13577312604388730871825),(1215,3172993119559591542788),(1216,115457101755155197662519358),(1217,213862125879372),(1218,140203303641289),(1219,1085496718383685828),(1220,9076883580983483097286),(1221,1053968221517553861),(1222,9335183030712350212309),(1223,1040457422299799716),(1224,8449599696438547857613),(1225,4648863265240255807504),(1226,19275915559573569796012425065751937032),(1228,1139534415078654100),(1229,37783433390990833270661180),(1230,9445872508951737442492),(1231,63145550654552837226653139162414678052),(1232,1715941830933577776),(1233,9372026980363983839433),(1235,2629913),(1236,9445872500152691040382),(1238,1333122667527905285),(1239,8449626716386507464867),(1240,15033663521),(1243,1261054629807128596),(1244,1153056759906762953),(1245,1153056759906836681),(1246,1153059508685906121),(1247,12544673229832528240660),(1248,102762421305910970848714772),(1249,7221379649562506678158901750562836),(1250,9445732885817342558304),(1251,35666890770368059739914260),(1252,1080995318115123374),(1255,31435318153129906894192648),(1257,12544781314024360411156),(1258,106389641527147773028802592),(1259,2695489),(1260,508960089106317374),(1261,8634049121127664689300),(1262,38689463429685032769552392),(1264,1261061227682537501),(1265,1031427680707649684),(1266,38689463420677833514811400),(1268,1441222257892270109),(1269,140752992248009),(1270,99139185693987378546917384),(1272,114852675792889672457035836),(1273,106390195001530327400783904),(1274,21270183535851543029116124290437578800),(1277,12544308441011288948765),(1279,8302007727799416422557),(1280,7969952814327913545876),(1281,17249067104),(1282,8301994210404001357972),(1283,38688873124867474540642312),(1284,102815948374164),(1285,114852565098911131708653597),(1286,2941225),(1287,8117414164280441520261),(1288,106390195055573523063545888),(1289,38388006990260992337231932),(1291,103367511445551387431854150),(1292,131403183644834),(1294,9224227824150619857043),(1295,911162558709718157058575507504),(1296,1080989263283986477),(1298,1032480683002335215376782622780),(1299,131407546106060),(1300,1585335794821480533),(1302,77380661380308376802107568),(1303,115457138711705835902058558),(1304,3813556047655863219273580453986451),(1305,8154447273364238590130),(1306,846774598091571333),(1307,114852675801898521180471356),(1308,9445881518899972595902),(1309,76170222585368194451161149),(1310,8892375604548789969060),(1311,77380661420849022000521406),(1312,1720444883154165819),(1313,2596457951152867254853227287904276),(1314,106393699950458326626271264),(1315,9445881518899032973502),(1316,8080475629690918437011),(1317,12544308438262711230483),(1318,9224227824150619988131),(1320,114852675792884723245228092),(1321,2023550),(1322,563012082338537531),(1323,846786653983331405525146026057),(1324,140752992272585),(1325,32038231518424479794610180),(1326,17248010336),(1327,1481732658064179208),(1328,9445881518900173889758),(1329,140753663353033),(1330,140752992264393),(1332,9335119983066211024940),(1333,162735304810532),(1334,1261061227883429905),(1335,619035913036677177452637946002),(1336,9445872508950931800237),(1337,1071983720075436198),(1338,140752858046665),(1339,21269940112270350409158223820442959880),(1340,2596462902913799249707862002745392),(1341,1337603178216423456),(1343,572019281995726907),(1346,17047404663),(1347,115460680878382805588852798),(1348,129757876101284),(1350,8560320691627378376852),(1351,63140926262687324013773832639188549648),(1352,129662016957052695708631072),(1353,1787976883103784964),(1354,77380144848956865694507184),(1355,1153060609606779037),(1356,1441222258026045469),(1357,14020102025499026227260),(1358,3969935580539473968679928652049837540841488420),(1359,1157548810836099116),(1360,1153060609606656188),(1361,38387158192307580954755088),(1362,34156213156237184156237841),(1363,563012082607071291),(1364,1441222253529751599),(1366,139100904849436),(1368,871548477969045275582340440096),(1369,11806492721256891637789),(1371,1324114368627269669),(1372,153937533632529),(1373,13134604257418583777315),(1374,140204712763580),(1375,77380144799411771899748512),(1376,9445872513900143747292),(1378,12544308436063486509075),(1379,49851485795126144171606686325478227984),(1382,1333122671084699653),(1385,1148542164492017842),(1386,15369281580),(1387,1466500),(1390,9482653343878499565664),(1391,1080967821934297116),(1392,175930450870289),(1394,7221379650771543236786418746949652),(1395,9445881518900375281886),(1396,107598678076774687773073476),(1398,14020102025498220863548),(1399,37783433390988083753091117),(1402,1026932878649893029),(1403,314474553079809160784839671856),(1404,3121481),(1405,316950433269051371977819160608),(1406,140203102314697),(1408,38690238323562511285649468),(1409,153937332740125),(1410,140203907670214),(1412,3992279883542566323808570193092847555458965512),(1415,140753059455191),(1416,1441222257891852333),(1417,1044962122311188642),(1418,13134644787616005505069),(1420,21270183535851543029125133690326188080),(1421,316950433490434823810756190268),(1422,9298149886439818182740),(1423,1022435876964696212),(1424,70126147119328882098208916),(1425,7969952822025367298181),(1426,1130522268021661844),(1427,76472970819351034809909448),(1428,10805764242),(1429,76170738909518935374766109),(1430,122060220833990),(1431,11806492721256891645983),(1432,16912957563),(1433,9445872508951536042110),(1434,990910679572963476),(1435,1950128464149856316),(1436,7969961829224554422295),(1437,9408979025752724570300),(1438,30528623901015523035709462),(1439,1139548159779446972),(1441,76473302856242410617045036),(1442,1148557008368713906),(1443,84931392655893696445202454),(1444,139103792013527),(1445,1044961021927170211),(1446,135256105296073),(1447,97025115144264106394845232),(1448,131956697792617),(1449,2393611563733162676467502080901140),(1451,13577380161132323151945),(1452,945889557857517473087800000574),(1453,316946805790553200696398168096),(1454,348491517940618170127999490393093551030304),(1455,584377824689863854081204355237),(1456,139103053717532),(1457,1441185969645920288),(1458,124825944802264998271033414),(1460,1139531116745236628),(1461,9224480051571229081778),(1462,1022571721747150195846537592854),(1465,990910679707459780),(1466,103367511432038939215175750),(1467,14647093138680357363716),(1470,8376952117345945655770400118325310),(1471,9076770979996205891733),(1472,871548477452536443167740338208),(1473,103366039601189),(1474,7932942211147155800211),(1475,812122821726039217393512292360),(1476,130307497607341),(1477,38688873133881270865149960),(1478,38387564236874176417480720),(1479,114852675792886373922201660),(1480,4685950425765851422736),(1481,959364588775964829),(1482,3121449),(1483,140203907670232),(1484,8302007727798409789597),(1485,216059739389973),(1487,140203303641304),(1488,129757876101293),(1489,1013428677710069917),(1490,132506722246871),(1491,1144037465621504158),(1492,1144037465084567750),(1493,12819161250),(1494,74356907868128918665093266),(1495,14462814860124271362078),(1496,1724948482781331516),(1497,314470321470415540719135735824),(1498,314474553301111536276256292896),(1500,114852675792886373519163437),(1501,120960709206164),(1502,9445881521099734106271),(1503,9445881521099398504607),(1504,9408965510005369086167),(1505,959364588775956637),(1506,8338788606713825362083),(1507,153938138046484),(1508,138554572284001),(1509,9445881518899301408958),(1510,14093884496543493054526),(1511,123159664336981),(1512,1139540462862303419),(1513,4706083592785844875715963922743428),(1514,9445872505652396794013),(1515,8117540287063797284996),(1516,1157557054086283376),(1518,1153060609606778908),(1519,9445872513890478956629),(1520,139100973129882),(1521,31737914862267780449245997069094289440),(1522,32040260867454665727688722),(1523,316950433490322225022972166173),(1524,132506520920279),(1527,68916741670855888258367620),(1528,128657693253789),(1529,633902378359595186577796161735),(1530,66497819940297229112336524),(1531,106390194929469984315351057),(1533,15385161086952794718268),(1534,8855473100956046975073),(1535,107598678076772488548261924),(1536,128657961754837),(1537,1153060609606779067),(1538,1139541012484030637),(1539,9335119975919050653869),(1541,114852565058374337016070204),(1543,1112515016337727652),(1544,139104127590618),(1545,38689795687284129957134368),(1546,131956428505137),(1547,5152301560964863849787328862765204),(1548,123158724812885),(1549,990910679573217413),(1550,70730314827175176548343986),(1551,68916741670855888258506900),(1552,127243722645510762393255972),(1553,14362271847),(1554,1950129013905670192),(1555,77380661330760533892063328),(1557,15436791927),(1558,140204578652364),(1559,1441214009675579440),(1560,1441214009675579437),(1561,1080987064529297504),(1562,10330573032681321521160),(1563,5192928284428645743150860080742444),(1564,8117540287063193190533),(1565,1261090914697478152),(1566,9224480048271284650147),(1567,9445881522747860590797),(1568,9224480046622352752787),(1569,1139539363417989324),(1570,1139541012685430828),(1571,1139539913710534820),(1572,9408979023553500029150),(1573,17047535735),(1574,1589841041232887840),(1575,141304357847136),(1576,1153054011127693438),(1577,9445881518900173824215),(1578,1144037465016688736),(1579,1144046261109710960),(1580,95118830092434),(1581,14295515285),(1582,1144031966519025736),(1583,4686036010103099531324),(1587,831929560123145891236173897744),(1588,1603350193733673005),(1589,963886882651070610),(1590,12483289151),(1592,1139545960823275707),(1595,139104396026044),(1596,1139545961830064344),(1598,9372085532107076313286),(1599,11806492736652403261469),(1602,8523427205130032324756),(1603,8449581680389965447316),(1605,1589841041367203872),(1606,1333121019938185224),(1607,1139514063106441244),(1609,1441222257086545952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462735,get4 s2462735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8240c1827f00e9 0x1d7c58882af1052 0x14bc35480330292 0x1b2c1c68813107e) (w 0xdd45f3861f007e 0x21241ee86a90c86 0x2e943658843035e 0x20a203ac03f0a5e)) (q (w 0x20f40a4c813095e 0x6be137826504e2 0x414012800100ea 0x392000c03f004a) (w 0xaf401c82cb034e 0x32c11882750a3e 0xa246368847107e 0xe632186a90c3e))) (q (q (w 0x1aa4108816d108d 0x1aa432180ca80eb 0x41c0a6894a834f 0x91433080ed0872) (w 0x8c404182e501ca 0x5e436a40e584fe 0x8b4570819f0dba 0x7a43af8739045e)) (q (w 0x185c0c889290fd6 0x14040c481690956 0x1a2423685990a0a 0x20f408988eb145e) (w 0xfc421837501ca 0xb3431686430c3e 0x1aa415e8b010066 0xbb441f882904fe)))) (q (q (q (w 0xfc01c81a700ea 0x20fa01cc38d000a 0x1442380390a3e 0x3944144039871a) (w 0x9c441e80cb00eb 0xf5c01c826f04ca 0x2d345d2863f000a 0x1aa401f86cb071a)) (q (w 0x4294862d0c86 0x2562000c84d004a 0xfd448a40258896 0x10dc1924039800a) (w 0x19e455085730197 0x15dc06540e58cee 0x3b621289148197 0x22ac00285bf09c9))) (q (q (w 0x16297857917d2 0x162c083c1771051 0x1954097832513ca 0x89c0aa867d0ca6) (w 0x204c225828312b2 0x1b1c331838d0542 0xc92089c21b0066 0x19dc550840d0a8a)) (q (w 0x8c45f082570cf2 0x5a61448c6d0cae 0x10dc192826d0ff9 0x19e433b8aa11026) (w 0x64612f8657004a 0x89c5ea88e90cf9 0x98440988290896 0x97c0c8883d04c6))))) (q (q (q (q (w 0x1b1c42586ad0226 0x2a62089c84716a2 0x19f20d3cb03134e 0x19da0e2c4470b16) (w 0x2554065c6790196 0x76e12f87f7038a 0x7a60008113007d 0x20fa128cc051059)) (q (w 0x41c4e141e983d2 0x2c0c38788ad0f82 0xaf428f83e9014e 0xa0c1408813020f) (w 0x22b44e9867c8543 0x2c0c083870f0b02 0xaf41f486c7014e 0x211c2e082a104fa))) (q (q (w 0xc92083c03f0002 0x41c41f42a1838a 0x2d8c41b410783d2 0x69c38886ad0eb2) (w 0x7a614781391606 0xb0e4118a7f1041 0x9dc140883d03d2 0x195c07242cd8506)) (q (w 0x7144aa891885b7 0x19f432a8c10838b 0xb0c174c44b044e 0xb6c41e81c503d2) (w 0x19fc36380ed059a 0x97c16d40ed871a 0x7a417487f683d3 0x716363825f038a)))) (q (q (q (w 0x20fa002c6c70009 0xe340e2800501da 0x408380ed8cfe 0x25c0c34107807e) (w 0x96c5378003000e 0x30142c885450462 0x19dc5508187886e 0x195c01282770cf2)) (q (w 0x29fc42440258d8e 0xffc52c82c39096 0x20d2166c03f0d8e 0x1ab410d8a790542) (w 0x194c32a854f14d2 0x76c22582270cfa 0xa3c166825f04c2 0x2214012883d0c9e))) (q (q (w 0x41c1ff8a59020a 0x96000803f0d8e 0x9dc150c2c31079 0x1fda161c6c701ca) (w 0xb0c12f81e9044e 0x26f429986091286 0x296408280251376 0x4363810707fe)) (q (w 0xf6c4e04001807e 0x1de09a8076804b 0x89a083c5430981 0x29c14a41e98506) (w 0xffc52c42958272 0xb365c484e48587 0xb6e2cf821b15ed 0x512174c26514fd)))))) (q (q (q (q (q (w 0x51613782171342 0x35609c80a701a9 0x1f9209ec13d056d 0xd0c16e41fd83fa) (w 0x7660ec858e85bb 0x142a17cc2331785 0x18c451c43018c62 0xc6631585de8607)) (q (w 0x30fa1a1c63318a5 0x12e44d743498d7a 0xe7613f8a0e8713 0x7da20dc6511675) (w 0x9cc4a641f784f2 0x115e3148930884b 0x2132073c62901cd 0x1adc5ab445b8d52))) (q (q (w 0x11be147880688db 0x5b223ac6b518fd 0x9e4518416d8d52 0x120e35a896e84f3) (w 0x267a250c62516f9 0x1aec61b44af8c3a 0x138e6138c4a8963 0x35a285c6b11635)) (q (w 0x107423340d78a22 0x143e1f0880e88cf 0x12c209bc627026d 0xf6c06b44b18ca2) (w 0x1d603a881281af 0x2a3a1edc6af0a1d 0xf7c09b450f8d4e 0x14460da8a6e826f)))) (q (q (q (w 0x1de429dc0751089 0x86c2fb82c10a3a 0xb0635685f504a6 0x9ec41481830599) (w 0x12d44d1883f0a42 0xb2c16088470a4a 0x17ac2e082890d02 0x8c433f8a851896)) (q (w 0x17d4129881304ea 0x1bc441f42c18d5a 0x1d4366884514ca 0x312c2f582c1028a) (w 0x2134129867f150a 0x1ab42e080010bea 0x153c5d0884684a7 0x1d5c45f8a9b0e2e))) (q (q (w 0x5141328829055e 0x86c1298c6d107a 0x312c42685eb0d5a 0x31aa129c0010cfe) (w 0xddc26342c18136 0x22b43e0839f15ca 0x18c387817302f2 0x14741f482bd1606)) (q (w 0x44c41f4063814e 0x2a145a4852d0a4a 0x170433f80011896 0x1a0c612411384a6) (w 0x29c4fd880d0f2a 0x17e42f5821b0d5a 0x59c0ae42cd87ce 0xa4c1488c6d003a))))) (q (q (q (q (w 0x198c33f838d0512 0x211416688130506 0x761298113007e 0xac1a5820d00e1) (w 0x147415c83170622 0x13440b984c682bb 0x1d84393815d0996 0xd44558851d08ba)) (q (w 0x1bfc3dc8847090e 0x22b43e087110e66 0x14b429383f705d6 0x1d5c3ac875b0eba) (w 0x7437888df107e 0x2a14422814707ce 0x17ac2fb86251896 0x1ab433f8113007e))) (q (q (w 0x130200ec21b04a6 0xaca01fc54b02d6 0x1f1433541138a26 0x187428984ad09a2) (w 0x5960b28c5a82bb 0x5b20b3c2811249 0x10f40fb416d8422 0x94e033820d889e)) (q (w 0xbd42a682050325 0x275c3cc41938376 0x119c2d28b910062 0x81635782e30c02) (w 0x8142d2842b026d 0x1abc28c82e30c02 0x1b2c48341378522 0x4de1ef8136840b)))) (q (q (q (w 0x2b02159c6cb0fe5 0xec2166c2050c0e 0x184432f86611316 0x110c36382cc85eb) (w 0xd461488aa2859b 0x13c2013c0270011 0x4f21cfc59f0a2a 0x1b24560413d8432)) (q (w 0xe7e171839e87bf 0x19fc437801d18ad 0x14560008840898f 0x2104293c01d1095) (w 0x2a141fa87f28a87 0x14542a2c6cb1896 0x15ce2a1867f0ad7 0x1874137856515dd))) (q (q (w 0x22440b782e48b03 0x1e4c41e88b30106 0xe6413288291026 0x317c2138581035a) (w 0x20fc42283e9057a 0x17e42fa85eb108e 0x15cc28a8841109a 0x3640c58a928b0f)) (q (w 0x1d7c37484570266 0xafc3fc88050f92 0x190c354815d146e 0x4e41f180330c3a) (w 0x11ac5c88a2e8267 0x1f2447584f10b4a 0x1b5a0aec6250d52 0x29406c819f0316))))))) (q (q (q (q (q (q (w 0x10cc0ae870d0e5e 0x82c10c81330846 0x12b4354813913ca 0xb8c1f180330a26) (w 0x100c1bd83be8267 0x3e42b18b9082bb 0xf8c438419f95da 0x1194509437b87d6)) (q (w 0x115a09bc625026e 0x20143e4875f032a 0x2fc1e141958ff2 0x1dec1be84f50daa) (w 0x2bb407c84c90ac6 0x187409c81950cd2 0xb8c1f1817302f2 0x22fc0cf866881f3))) (q (q (w 0x281c06c82190e1e 0x187432186a91716 0x4cc42141958272 0x1aa407c88428267) (w 0x3e609986250c86 0x24244ff838318b1 0x9fc17c884507f6 0x20a44098137016a)) (q (w 0x44c30e80f91086 0x236a07cc6a90c86 0x20fa089c3f10c5e 0x13b4177811301f2) (w 0xb7c47340f98b0e 0x4ce30e86a90ab2 0x120a09bc3fb0565 0x2e544bc419f88ca)))) (q (q (q (w 0x1874354855914d6 0x65659c81948567 0x21140cfc643033d 0x4dc1bd861d1086) (w 0xb7e099884b1092 0x5bc0bb8b991051 0x4dc42582b31026 0xdf616f83fb1092)) (q (w 0x1ffc25585551841 0x10742878b13121a 0x86417c82930856 0x20a450988f90416) (w 0x51c2c0846513ca 0x190c35488451026 0x14a41bd88430c3a 0x2a1415988491096))) (q (q (w 0xace019851f0cfe 0x100e321850b1089 0x2d45048c6d1425 0x2114409882908ca) (w 0xacc0b781771086 0xbb454282df06fa 0x4cc42542b38cfe 0xb7c5d1881285bf)) (q (w 0xb7e1f8837f03b2 0x21141f581950905 0x656019861d0c86 0x16bc16e81fd03c9) (w 0xed460f827f0ae2 0x160405a882913b6 0x212c42288130a52 0x284c59c8b8a86fb))))) (q (q (q (q (w 0x100c0ca837c88d7 0x18bc08982ef05be 0x161c15983f106fe 0x3e641f80f90c86) (w 0xbfa0cacc1f11a9 0x1b8a159c48f0f6e 0xf6a16fca17083a 0xb7c5c8890d0182)) (q (w 0x16a4159834d06aa 0x144c17186010b4a 0x51c31386430d52 0xdf601983e108ca) (w 0x156410d83531119 0x9bc03a43db8a3e 0x94c51d440384e2 0x206c0418b93016a))) (q (q (w 0x1076118825f105e 0x221bec37d1089 0x25a4041818104a6 0x97c11888d5016a) (w 0x245f8806684a7 0x60431685291312 0x20a4424884b0106 0x1aa41f1837d07b6)) (q (w 0x51c11888d5016a 0x204c129883f08ca 0x9bc12f8403083a 0x237a129c2ed04e2) (w 0xdf610d826713ae 0x6521edcc1b17ad 0xfc41188813016a 0x97c2c3825306fe)))) (q (q (q (w 0x3e4132883d04e2 0x51c354846a81f3 0x3e607c8846832b 0x2132129c21113c9) (w 0x242c17e40f981f2 0xcc388876f178e 0x160c2f4446b87d6 0x2ce059810a89eb)) (q (w 0x2fa4285ca850a29 0x143e07c867f0a86 0x317c2c3c26f1051 0x211442485270a46) (w 0x162e42080010c4a 0x21120a4c26f0291 0x163e420800118be 0x143e287858b01f1))) (q (q (w 0x2cb43e4839f1085 0x172422f85ef0fba 0x167c479883f04f6 0xbbc32186a90a2e) (w 0x158410d867f1896 0x1984192427b9092 0x2452683890cbe 0x9cc34980b7015e)) (q (w 0x212410788290512 0x212c32186a904f6 0x9d44ad89fe841f 0xd5c1a8427b9746) (w 0x1ccc37f81a10b9e 0x27943ac875b02e2 0x9ec409813911ce 0x86c41f80330a42)))))) (q (q (q (q (q (w 0x14842cc840484f7 0x20fc47787330066 0x9ec15781450eb2 0x12d427686a90ac2) (w 0xbd430d41458436 0x1a4c27383a9075e 0x20a213dc2310306 0x149425a827b028a)) (q (w 0x83c42583fb0c5a 0x5bc3b78056828b 0x4e415b89e50eb2 0xcc28c83e305c6) (w 0x20fc42488431026 0x20a430486a90422 0x182430588d11746 0x15e2978be9040a))) (q (q (w 0x100c1fd8145026e 0x14a0a2c50f01f2 0x14e0d0816f0312 0x212a02bc3fb00ad) (w 0x99402b884905d2 0x14840298a6a80af 0x12d4292862d0066 0x1bfc41f80538436)) (q (w 0xabc3ac875b0e66 0x4dc42586a90436 0x20f4132828f00ae 0x15e28780f9028a) (w 0x18bc5968497161d 0x13c209bc3fb06fe 0xd545d941458966 0xb7c1598601069a)))) (q (q (q (w 0x62623282e30a32 0x150430d86611315 0x58454483a509ce 0x18b429284b50a02) (w 0xcc0a381891092 0x20fc42188450462 0xbb435482930522 0xf5c1f8867f150a)) (q (w 0x83e1f88842840b 0x20a411880b513c5 0x97c13782711026 0x211410784651426) (w 0x8141f8867f150a 0x284c2328842840b 0x2a14132828f108a 0x81441e820f8cfe))) (q (q (w 0x15c28780f907e2 0xdec1f08854840b 0x62213dc37b10ae 0x21144248033028e) (w 0xa4c148883f1086 0x9ec33f8a850d52 0x284c21681488313 0x1aa442184651226)) (q (w 0x51c33f8a850c86 0x52613d8189108a 0x58436685d31511 0x149425a89150a02) (w 0x19fc17681490c5a 0xed412284e68293 0x186c32f86611316 0xbbc29284b50462))))) (q (q (q (q (w 0x5241bf862f1752 0x2ed40ca41498cfe 0x27c1d9841907d6 0x1c4441f8bc70066) (w 0x21140a3878d0eb2 0xa3c132820f06fe 0x3e41028149107a 0x15e42680570a1e)) (q (w 0x3e6372878306c1 0x158c17e8af90cd1 0x23520a4c61d0576 0x5dc129418984ea) (w 0x10841bb8a42832b 0x121c05186de840b 0x622107c3e9136e 0x23ec5c041898462))) (q (q (w 0x51c232821b185e 0x1b1c36288451096 0x20fc421816907c6 0x152c2de425384ee) (w 0x21145fe85070a0a 0x1b1431b863903fa 0x8c40b482570d8e 0xbb432b82890cfe)) (q (w 0x9dc0b442df84be 0xb7c12986a305d3 0x1f3c1bf884084a7 0x1b1431d89770a4e) (w 0x2f8417480990d8e 0x20f412982890cfe 0x2ea2129c057051e 0x19fc28542df85de)))) (q (q (q (w 0x8dc136819485d3 0x1abc2328b5b04fa 0x211428f8033028e 0x9ec423883f1086) (w 0xba432b8277167e 0x11940a38b5a85eb 0x1abc356887e869b 0x15ac263851486a3)) (q (w 0x443543558cfe 0x29ec3f84361898e 0x442943778422 0x21921bdc67f18ba) (w 0xd840008863069a 0x21d428a434d898e 0xd3633f834d0fea 0x1abc62a800110c9))) (q (q (w 0xd5413d8401069a 0xdc2000c67f06f6 0x127c4cc83390112 0x36c22f809f0946) (w 0x1d6447587110d16 0xfec36382b50eaa 0x4e4409427b8886 0x19fc542821b04f6)) (q (w 0xce6327884b0066 0xce41a6c3e31085 0x7a43088ba28673 0x31445141e987f6) (w 0x127c5b487ef06c6 0x1a2c06d845f013e 0x1d543ac88eb0e22 0xd5622183fb0d8e)))))))) (q (q (q (q (q (q (q (w 0x193c1aa81db0561 0x204c09c834d0d8e 0x2a1417a80330672 0x76e00081e90cfe) (w 0x20ba19cc28114e1 0x20a21aac87306ee 0x98c1b8c84706ee 0xce401988130272)) (q (w 0x7a40ed86ad1096 0x76e00086c70886 0x305443b846f1045 0x23ac543437b8436) (w 0xdec15a839f8eaa 0xdee1a8864f1362 0x19e41d4c63b0765 0x114412386130c32))) (q (q (w 0x323a1d7c0b50506 0x51c42244038422 0xebc0b7840313ba 0x2d441bd80f50506) (w 0x76c1a880010066 0xce4490892486f7 0x206c13183550502 0x11bc42243398d8a)) (q (w 0xcc4d883391026 0x3d4141827c8673 0x76c1bd83390b82 0x2902000c83f0002) (w 0x441e41db9762 0x6129805705ea 0x2112072c6c701c9 0xbb433f8c7d17fa)))) (q (q (q (w 0x9dc63b80e505eb 0x29fc43440e58cae 0x19fc1b087fb038a 0x216c13d41c585da) (w 0x1ab410d813903ce 0x193c019884b1026 0x31f441f867f150a 0xbb433f81c503d2)) (q (w 0xfec16641c581da 0x1633f81c5000a 0xe7c15841c585ea 0x211435789b10c9e) (w 0x71463b825f0506 0x4072883d000a 0x2172000c25300ae 0x2412002c853003a))) (q (q (w 0x2c9c22183b10486 0x150c072c37f0aa2 0x402b83f50d8e 0x118c4be8b8c838b) (w 0xaec26486ff08d2 0x1d6c4ee8b5b0b9a 0x51c1f5835313b2 0x86c433886511be)) (q (w 0x21aa0f3c033003a 0x2d4400281e70a4e 0x48c17741e786a2 0x9dc1238ba918b6) (w 0x48e317837f0462 0x31c40918165183d 0x19fc0f383f106fe 0xb845d441238c5e))))) (q (q (q (q (w 0x59633f884506fa 0x1d6405d88f708d5 0xfac1318ab31716 0xcc0b2887f1046) (w 0x26c41bf83510c5e 0x79c41f83f112be 0x714091883d16a2 0x48e000825300ae)) (q (w 0x19fc2a280e50a29 0x409183f50d8a 0x9b413e40e580ae 0x21140a3823706e2) (w 0x195c13b89250b82 0x65c13e41658066 0xdda0d3c5c1034e 0x69c42041c584c2))) (q (q (w 0x1abc42241a7907e 0x59441e81a703cf 0x48c1298057107e 0x1fd416f416581ca) (w 0x433f816507e2 0x39607280570246 0x21a2076c0ed1081 0x1734170859f0ff6)) (q (w 0x14841a9837d028e 0x149c43588650436 0x94c33f8351000a 0x1602b80e501da) (w 0x2a24076cc4b0a29 0x142bc8c770482 0x1607280570cfe 0x110c121898d0cf1)))) (q (q (q (w 0x48e1f886c70aa2 0x31c45d484b505dd 0x596091837f0c5e 0x1bfc41f80531095) (w 0x1e343ac875b0e66 0x12d44a188450fee 0x5945d482ef0a4a 0x19fc4af812306a2)) (q (w 0x141f88c7904a6 0x431780e500ae 0x1614781da8003 0x204a029c0330389) (w 0x9cc408405784ea 0x24dc42340e584ea 0xae418d888e8247 0x133c015834b0b3e))) (q (q (w 0x5dc0ca85cf0366 0x48c444855d0a3a 0x1bfc3ab88bf0f82 0x77c10b82b70eb6) (w 0x4144258001020a 0x4cc41b41658002 0x4e40b2809d1066 0x9cc12f8001020a)) (q (w 0x133a04ec2751026 0x22242ae851d02ee 0x1d5c3e088bf0246 0x4140ef8217055e) (w 0x5b444341238002 0x281415c81231126 0x4140e18287016a 0x20f4147825f0002)))))) (q (q (q (q (q (w 0x27c44234123813a 0x2a640b2c757117e 0x9fc40f416d8c9e 0x1d5c45f89f11066) (w 0x97c0b6821b055e 0x77c426864f051e 0x27441e8001020a 0x4082884b0246)) (q (w 0xffc1218b20813b 0x404e82410a66 0x414150409d8ae6 0x1b1c4f5825f04ee) (w 0x2762b98001013a 0x190c1bc85591335 0x74436886710ca 0x213416d88488247))) (q (q (w 0x190c4f8416d908e 0x221412f816c832b 0x97c09189eb0b82 0x2742e086cd0002) (w 0x7442041238cfe 0x69e1208c0e803b 0x14cc00e83fd0c7e 0x2742e086cd0246)) (q (w 0x163a00ec0010cfe 0x274426812384be 0x190c2c08828838b 0x210a0f4c27303b7) (w 0x7a441e8237800a 0x94e12f8845108e 0x19ac6368b371009 0x190c12f861d03d2)))) (q (q (q (w 0xc1420c8845108e 0x7145d4837f0486 0x94c33f8001013a 0x71642686a9013a) (w 0x2112091c09d0245 0x8c47a41e9813a 0xc5c1b585dd006a 0x255a011c2cf0a62)) (q (w 0x90c64241a7834e 0x212c0d3802305e2 0xff40e28533003a 0xed200ec0010246) (w 0xb3c00e837f0486 0x40e2812307fa 0x8dc422401d909a 0x27412f8277107a))) (q (q (w 0x298c2a14023803a 0x198c00081550ce6 0xa0c0a882770046 0x7a4357809d003a) (w 0x55636289568247 0x1a24424859f1096 0x48c5d482eb1896 0x1abc3c6875511d6)) (q (w 0x20f4147864f03d2 0x27412f867f04ee 0x4011862f003a 0x22140b6884a803b) (w 0x9c403a883c8047 0x213404ec26504de 0x321c05b80348247 0xb3c18b8311010a))))) (q (q (q (q (w 0x48c011816d8a66 0x41417483fd05e2 0x2a720d3c001003a 0x16640bb87390f86) (w 0x2bdc03a88050ffe 0x4cc28e8559032a 0x18b410d88470c3a 0x211a099c0010a5a)) (q (w 0xabc3ab88bf032a 0x212c10d813318da 0x77c4268001020a 0x4ce0d38001020a) (w 0x65630a84bd07b5 0x3212091c1230265 0x48c099c98f048a 0x417483fd034e))) (q (q (w 0xbe416b83da8247 0x20f440982890832 0x67c50988f91052 0xf842328581000a) (w 0x2a144228843028e 0x187432186a90cfe 0x1f62002c84d108e 0x24033841917c6)) (q (w 0x2d40c482f90302 0x204c0a383e108ca 0x107411888451052 0x9941378271107a) (w 0x19fc54286a90c86 0x19c0b6800480cf 0x48c00e82f1109a 0x5b600082e907fa)))) (q (q (q (w 0x4cc00280671099 0xba41fe812302da 0x2c82002c01d0002 0x21401a8019002e) (w 0x5e16783170622 0x321c60082450989 0x8c1fb8533112e 0x41400e80050ae6)) (q (w 0xbac09b40198002 0x142b980190a5a 0x163c00cc09d0002 0xd633f80ec8047) (w 0x2640958ba700f9 0xbac49c83cb16fe 0x7f4094825680cf 0xe1c28380ef018e))) (q (q (w 0x204c03386150c22 0x8c401a852d05d6 0x8c1328271107a 0xfdc00c862f003a) (w 0x8e33f8001000a 0x186c12b81b70981 0x8c40ed8091149a 0x41448c6d108a)) (q (w 0xd44638844806b 0xd640988470c3a 0xc9430d854b04ad 0xa24636809115ae) (w 0x187442340678002 0xac43ab88bf146e 0x10f4422814700ce 0xfbc5918bbb0832))))))) (q (q (q (q (q (q (w 0x116c317801d016a 0xfdc00c802306fe 0x7401a8001000a 0x2ea4175837f0c5e) (w 0x1433f80190046 0x244400440358002 0x1b3405b80af048a 0xfdc53a82cf182e)) (q (w 0x22033c2eb06fe 0x10f4414808303ee 0x2d41f78b231776 0x41bf83f71026) (w 0x9941378271107a 0x8c5d48067006a 0x6400080050cfe 0xb241924005909a))) (q (q (w 0x1954011c3b10033 0x110c59f86110ca6 0x4082854307fe 0x298a01ac005003a) (w 0xba42a180678d8a 0x31c203ec001000a 0x8c412b8637007e 0x2114636809102d2)) (q (w 0x1400e80010512 0x2604421403f806a 0x23ac422884b1092 0x2262042c2b10eaa) (w 0x1d7437f87b908ba 0x167c4738aa50eb6 0x204c1f084650436 0x2114421884b1092)))) (q (q (q (w 0x2141498291108e 0x22ba076c9b1110a 0x181c33b86790ade 0x4077c6c502aa) (w 0x48e03e8005003a 0x5e1fe8533002d 0x4ae14482a318d9 0x19ec4228147010a)) (q (w 0xee43f7823d0592 0x114405a83af16d2 0xd4002812301da 0xbc400b801d07fa) (w 0x30e2042c00100fa 0x6dc62d8009115e 0xe0c1368829149a 0xfc409823104ae))) (q (q (w 0x741448c6d0122 0x403e83fd000a 0x212423288dc81db 0x3b4091c8431096) (w 0x5c01a89b1108a 0x214000807d05e2 0x51c0958122810b 0x8f4164867b108a)) (q (w 0xebc5b483b90fde 0x140428451016a 0x1f400e83fd006a 0x7400080ef0002) (w 0xd40f3807d000a 0x2f444a98a72810b 0x8c41fe87f5032a 0x12ec2a48a7281db))))) (q (q (q (q (w 0x95c0fe80ed115e 0x211463680910462 0x74000867f0512 0x7603e8035000a) (w 0x13ca048c0351089 0xcac173859d0c9a 0x1ee45ac868d179a 0x1d543ae879711d6)) (q (w 0xf84232821b11be 0x417988431096 0xd4400e8091028e 0x1404284ed0fea) (w 0x403e83fd006a 0x1d542508848803b 0xfc425821b11be 0xb841a8837f110a))) (q (q (w 0x19fc5d482eb108a 0x1f4000801d00ce 0xb4a01fc035000a 0x9143388085815e) (w 0xfc53a8897182e 0xbac1fe837f000a 0xd403e867f1752 0x316a000c001003a)) (q (w 0x29c40640058972 0x195421b83de803b 0x2a545af84e4806b 0x1f6137896a807f) (w 0x14fc0d840919056 0x3b60e781cd02e2 0x294205ec6470179 0x187c05e40ef885e)))) (q (q (q (w 0x19743618962817b 0x20ec4188837105e 0x21f432e89628247 0x278c439888b15ba) (w 0xd6a095c2310246 0x1b545c7815905ee 0x11c45ba807b0db6 0x187c213842f0096)) (q (w 0x1b6a099c771017a 0x19b451286450666 0x22fc05e861f0cd6 0x5564f18846826f) (w 0xd6c28f81699052 0x2a6c03d80710b8e 0x10bc099804b0c52 0x1dcc0618137084e))) (q (q (w 0x1c2439486ed0ee2 0x1d2c3a4874d0e9e 0x8c41248a070532 0xbc05480a301ca) (w 0x1d543cb875b0432 0x1d643998757117e 0x12e000809f15c2 0x1c607785630255)) (q (w 0x1c414c87610e91 0xe4c335866d0c8a 0x2f402583e707ba 0x45708757117e) (w 0x394124861f0512 0x41248993013e 0x17fc0af88a48097 0x6641998071817a)))))) (q (q (q (q (q (w 0x95c06c81a50336 0x19042fd8645144a 0x1ba43d8861f11f2 0x22fc213866d0f7a) (w 0xadc1f38a110f66 0x14ec50887bd0ebe 0x2a402581150232 0x39411882890146)) (q (w 0x2ae44d38ae08097 0x2e3c077890c80f7 0xadc3ab88bf017a 0x4ae03d861f0436) (w 0x4ce10283311219 0x12c124807b1325 0x1b044b1415f8002 0x10bc2b1866c82db))) (q (q (w 0x65605e8aed121a 0x57e0af83e70a75 0x67e49a87b31421 0x69e17280831025) (w 0x57c08c819f0a75 0x2e0c038404b8096 0x19b419685fb0c8a 0x1244243866b1496)) (q (w 0x187c29d83e7084e 0x22fc45680e50462 0x1d7438887b9113e 0xadc3aa87570eb2) (w 0x12c0f881eb03da 0x2c19b80488097 0x1c8c06d80fd00e6 0x19b403687950dd2)))) (q (q (q (w 0x39621880a70206 0x1cc00583350091 0x1e4406d80fd0736 0x20143ff86e90e46) (w 0x2e21880a701ca 0x22b445f806d0205 0x29c00582b70eae 0x2a7c4b1400b8862)) (q (w 0x1f3441d8831105e 0x3ec08180dd0c82 0x126218871f117e 0x1e4403883330741) (w 0x66401681a50126 0x95c38e87210336 0x45413980fb01a6 0x86c4c981230222))) (q (q (w 0x17ec2fe86450432 0x40c2ff866d0c82 0x1c3c21882310c3e 0xf740248757056e) (w 0x29c124800b07ce 0xb600082890096 0x3f4088806f1325 0xb4402872301f6)) (q (w 0xf740248757056e 0xa24000800b07ce 0x9240258431014e 0x24d409880488017) (w 0x29c30f8001115a 0x7ac15b402d8862 0x12c01687570016 0x313c4b1400b8512))))) (q (q (q (q (w 0x126108800a805b 0x284409b811908e5 0x222a025c3e7084e 0x22542b2806f97d2) (w 0x1974334887b1106 0xb1c56240718c82 0x15940b8820f0daa 0x121c02381cd038e)) (q (w 0x1ce3b286ef0c3e 0x213c016c02d1085 0xa240008071108a 0x1d5c45f800b0c3e) (w 0x40258049056e 0x22fc05e875d0f72 0x12e02482b70eae 0x1c63c080730ef5))) (q (q (w 0x17602f805d0531 0x6943c080710ea2 0x8c4124828904ae 0x10bc2b48afa80e3) (w 0x197442740738c3e 0x204c13a80710127 0x1c44456873f0002 0x22fc5dc80bd0eb2)) (q (w 0x1cc30f82b70eae 0x12c1ee800b0092 0x1d4402e80468097 0x7243c0800f0dde) (w 0xa2412b81a5039a 0x190402b82310492 0x1cc02585610cd2 0x1cfc45f80bd1772)))) (q (q (q (w 0x402482b70eae 0x1dda007c00b0c3e 0x17f403683a107d2 0x3f405e81030086) (w 0x155c38f88ad117e 0x1cc57d87570aca 0x2c30f8049056e 0x2e0078431014e)) (q (w 0x3e02f81f5071d 0x186a021c6cb0951 0x95c1c58a1902d6 0x19741658a1d0d32) (w 0x12e01688448093 0xd7456386ef0f15 0x17242e58521065e 0x20143a181cd0096))) (q (q (w 0x3a025c8010dfe 0x1cfc3ef85c90a42 0x1e043c286ef158e 0x2f45dc80ef0ec2) (w 0x213c01685610096 0x7d430f8289108a 0x24c124899303da 0x10bc19a8398801f)) (q (w 0x297402488128097 0x8c41c6884f14a6 0x3c1dd82890386 0x4d409c800100ae) (w 0x2c15381470286 0x2c0a381390a76 0x2c40c282468017 0x1762c3800a801f))))))))) (q (q (q (q (q (q (q (q (w 0x293450e8c59034d 0x97c144805d00db 0x9c4409800b04e2 0x2c451a400b8016) (w 0x4049800a80bb 0xdc45e863e8017 0x186c1b28a63078e 0xc940b5887f00d2)) (q (w 0x8042a48a1902da 0x294c34d86990092 0xe34058810101fe 0x96407482570596) (w 0x2862038c23104ea 0x294c34c824702c6 0x8c413a825700e2 0x293402e800880e3))) (q (q (w 0x413a8a1d00e2 0x126a038c2310512 0x18fc43f83ff006e 0x74445c84f90b66) (w 0x278c123861b009e 0x25c04d87e300d2 0x3c400381bf0006 0x104409382010a92)) (q (w 0x95c529869b0d32 0x243a01bc23104b2 0x5b4422404f8822 0x5ac30d840f0716) (w 0x8c4027825d1432 0x26dc42a404f94a6 0x1ce4b18877020a 0x21c453189b710ad)))) (q (q (q (w 0x1e44098807310fe 0x10c407d87210e22 0x97406e8813014e 0x1a6402780071432) (w 0xdc1398a530d36 0xa24000838d00e2 0x1ad435182310c3e 0xde15582a50d66)) (q (w 0x1fc40e4873f0e61 0x91c445816f0aca 0xb02007c0b1001e 0x11241b68043078e) (w 0xc9403483a30c36 0x3a40dc81bb02d6 0x174007883a8087 0x95c0d280430012))) (q (q (w 0x9d41658a1d04b2 0x1ba007ca530462 0x4c41cd887b057a 0x10c4581870f115a) (w 0xcc0078827014e 0xcec082886107d2 0x41c680371106 0x1ad4351861f0512)) (q (w 0x2c04982a9054a 0x2e6c099400b8002 0x192430f81ab0352 0x7340258ac6801f) (w 0x50c03b86ed001e 0x1ffc3c888050e86 0x187c32482650cd2 0x1ec102890c801f))))) (q (q (q (q (w 0x10e054800c806f 0x1464073818f0f41 0x16cc41f88490066 0x23fa025c3dd020a) (w 0x212c2b08669001e 0x9ac30f82110096 0x994324837507ba 0x1342c188c8801f)) (q (w 0x16c410f8069064a 0x261441f404b8b6a 0x1e82027c50d0a42 0xcc07380370086) (w 0x2bf4544883f1092 0x154c2ac88470306 0x13c58c854f0abe 0x9fc025884b0436))) (q (q (w 0x9ac409800f1052 0x187c421837507ba 0x11ec2cc864904ca 0x1a6c34c8bcb08be) (w 0x4529816d0d82 0x1afc52a884a801f 0x109c47c845f0d36 0x187c422814707ce)) (q (w 0x4529864904ca 0x2c145828d001e 0x3e005883d0512 0x1e7407c86f905fd) (w 0xb8c073806b064e 0x1a419280330a32 0x16d42d8883f1092 0x11ec1ee81050b66)))) (q (q (q (w 0x2114016884b1796 0x294c34d845f0d32 0x3c35186b50d66 0xa3414582890002) (w 0x4427800b107a 0x26f41898b18801f 0x166442582ef0436 0x1a7428681d909fa)) (q (w 0xfd423c8b0f0682 0xbfa016c6c10c82 0x1d7c3b78ae101f2 0x10e01988050ffe) (w 0x8642f4819506b1 0xe5417e404b8412 0x1d64388876f136e 0x19a42a7804b056e))) (q (q (w 0x146417180430cd6 0x20fc58280331092 0x212c08281d906c6 0x1b0424283270c3e) (w 0xbc0ac404387ba 0x2f45c788a5121a 0x1d5c3ac88bf0e66 0x4ac15b80a30152)) (q (w 0x187c021804f0436 0x39a017c3dd064e 0x117c28c82e30f36 0x2c1425280331092) (w 0x4140ec8363107e 0x1214193884b01f2 0x1d4a021c3dd0d82 0x27d4030859b156e)))))) (q (q (q (q (q (w 0x1ce430f85531632 0x33c006404b900a 0x201402580370152 0xa9c1ee828d04ca) (w 0x3614580b90e52 0x3405e8b8f1219 0x4bc0a18043009e 0x9ac4098449005e)) (q (w 0xb4421837507ba 0x190430f8289090a 0xc9c146828b04ca 0x3c32c865b064a) (w 0x211c29785e8801b 0x20a435f83910b06 0x2954311884b06be 0xd2c03c86e50f06))) (q (q (w 0x1ee415b84910412 0x19ac40288030ebe 0x21140a383e7084e 0x187c1928327001a) (w 0x3c32c865b0c82 0x20f4146828b04ca 0x16d41d1400b8016 0xd02006c69d094a)) (q (w 0x14bc584402d87ea 0x1bf4423857b005f 0xb8c3ce84890df2 0xd8c224800c806f) (w 0x2c0c3c78130801b 0x3440980a70862 0x30ac01b80e708be 0xcc424802d1086)))) (q (q (q (w 0x76441f8b0507d2 0x187c192884b020a 0x211432c865b001b 0x2c35186b50d66) (w 0x4427800f0512 0xd9411084f48017 0x194432e8850801f 0x19e42a48c1c8087)) (q (w 0x95c34c8aa10097 0x1be21480fa80c3 0x182038c00b1099 0x18cc03882770d72) (w 0x8c400580430512 0xc6455e804a80c3 0x21e413b82570d72 0x2c021828900c2))) (q (q (w 0x22d2025c83d0462 0x1c4c38f86e702b2 0x29c4f082110e1e 0xa0c14088131052) (w 0xc940348abd00d6 0x11f423f80330a32 0x20fc42485b50b62 0x51c18c869b17be)) (q (w 0x211435f80671276 0x23644b286331096 0x289c33b40618002 0x20a41408abd00cf) (w 0x12343de875f1862 0x1a6c5ef845f08fa 0x51c35b86b90632 0x23644b28633108a))))) (q (q (q (q (w 0x5dc0ce40738002 0x1cc03040778a3a 0x1c402582890516 0x2594422404b9086) (w 0xf9c42688d91086 0x2c14480010096 0xcc01b80e68097 0x4145e5883f064a)) (q (w 0xa0c066406187ba 0x20f414586e480e7 0xcbc1af8be10f06 0x1bc07e848b01ba) (w 0x1ba439187b514da 0x2d4c3ca879105c6 0xf741ba828913f6 0xc9203cc0a7028e))) (q (q (w 0x90452384eb127e 0x31dc2978b330af2 0x204c03c8621108e 0x1844228bdf00e6) (w 0x16c44248c2b08be 0x1ae418c893b0d36 0xa2408a884b14a6 0x18600088d90776)) (q (w 0x212a03cc2831351 0xf0203dcc2b1276 0x117c4098139014e 0xdd435e869b00f2) (w 0x1ec00088d907ba 0xc9204bc2890776 0x106c34c843f0b62 0x212c14186bb08a6)))) (q (q (q (w 0x204a04dc8d90512 0x1a6c22f83c1014e 0xf741ba82890d76 0x271a051c00111b2) (w 0x208c34d80a708be 0x26c4051887f17b2 0x236400580970136 0xa241dd807b0002)) (q (w 0x226a005c0610c56 0xa0c54b86770a82 0x19e550806680c3 0x19441f83ff0241) (w 0x170442485bb05f6 0x20fa03dc813014e 0x1ec18d80979606 0xd2433a8847067a))) (q (q (w 0x204c192893f088e 0x446c86b900c2 0x16c112808c8137 0x126424a838b0006) (w 0x16e449e861b00d2 0x26c19085410a8e 0xeec1c680db0056 0x4e452985c107ba)) (q (w 0x11ec0308813014e 0x236435c80670502 0x14b44c240038002 0x211c03d8025107e) (w 0x15041928349067a 0x18440980a70cea 0x38c29c405b8d72 0x3ec1928041008a))))))) (q (q (q (q (q (q (w 0x16c20c844701fa 0x204c053871f115a 0x19c140882900c2 0x8ec00140418d72) (w 0x20f414580410e1e 0x2c5e5806704ee 0x4e4529869b022a 0xa2418c80611026)) (q (w 0xe00088d90d72 0x20a4022c2811231 0x1ef4423875f1862 0x1adc00e83d90c42) (w 0x1844098003108a 0x1ae418c869b08be 0xf741ba828914a6 0xe005800111b2))) (q (q (w 0x104455085490649 0x8c45f0827704ae 0x21145e58040803b 0x1c3c2f588ad13f6) (w 0x4e405380d50782 0xa2c14680611026 0x1a6422f801d107a 0xf741ba82890d36)) (q (w 0xc005800111b2 0x19e2001c6b90c56 0x2e41484190502 0x762a482010b75) (w 0x1a6433c8a4700cd 0x12c00180708083 0x10635c80408007 0xc12f828914a6)))) (q (q (q (w 0xe038800111b2 0x12e49f85851291 0xe0008003109d 0x213a015c02b0629) (w 0x112455f405b8002 0x1a5c2d8832500c3 0xd8c49585e480e3 0x10e41b6407b80c2)) (q (w 0x13f41b4407180e2 0xb414e829b0d2e 0x1b0458783f508f2 0x210a04dc65d02da) (w 0x28e36081d9005a 0x1b0457e803905dd 0x2e652f82fc8163 0x212c10d8165055d))) (q (q (w 0xb405886490006 0x212a058c38d0d82 0x20f405880cd8d66 0x4529838d0136) (w 0x33e57e80388163 0x28e05180b11085 0x14a42d98bf30a11 0x30a058c6bf0fe6)) (q (w 0x1ee4525870b021a 0x1d5c3ae88ad026e 0x109c01982b11716 0xc422883f028e) (w 0x1afc5318c190c3e 0x34c35a884481a7 0x20a404f815481a7 0x1d5c2b08559126a))))) (q (q (q (q (w 0xabc57d823104ea 0x86c0a38427107a 0x212c42280e594aa 0x210c069861f0006) (w 0x3a435a8c3281d3 0x204c051884301a6 0x259c1d180708147 0x1c634b869b0b6a)) (q (w 0xc94423856d005d 0xdc24486f90dfa 0x117c23b8b750f3a 0xb8c1dd8c2b0d82) (w 0xbe0ec8b051092 0x211a01bc65d00e1 0xbfc01f876b16ca 0xd2c2eb85db0baa))) (q (q (w 0x10e420b84a50c2a 0x1a40308125064a 0x16c42da88a90746 0x20fc34b869b0b32) (w 0x160c2bd8370807f 0x18434a812f00f6 0x196c32c8325001a 0x14640178037007e)) (q (w 0x20fc424803305c6 0x7640828b051856 0x294c001838d0b82 0x1b041ee83bb0002) (w 0xde3598704801b 0x1684035804701d9 0x26b402485c912ce 0x9d403a81c30ac2)))) (q (q (q (w 0x11c201fc2490462 0xb8c07383c3022e 0x27c44238afd107e 0x30ac424803f1662) (w 0xdd41dd8a53071a 0x1cf4360848507ba 0x1ea44c186eb063a 0x2f430f8b8f0db6)) (q (w 0x7bc563403f81de 0x17244b385ad00d6 0x1d40e185610092 0x211a023c23104ea) (w 0x11c59889f1019e 0x1f6c375803f09da 0x2e3c077831d1306 0x22fc39986ff017a))) (q (q (w 0x1d643ad87970e7e 0x13c01b87550eae 0x3442586b30436 0x294c001838d0d82) (w 0x28c1dd861f0002 0x62c63384f6801b 0x16cc4b3884900d6 0x1e0c34b869b0b32)) (q (w 0x1244452898308be 0x19b405483331452 0x24d451287b91496 0x1d743e488ad117e) (w 0x191c59887550eae 0x17d432085fb0c8a 0x1ad421388c30562 0x170435f8845028e)))))) (q (q (q (q (q (w 0x187c0008a530006 0x1acc072403787ba 0x3401b884b108a 0x204c051861f0006) (w 0x145c48b400d909a 0x140c1e48a60806f 0x1fcc29485b30a0a 0x11e41f9403f8d7e)) (q (w 0x204a023c6c306ce 0x12600086bd00f2 0x2ab44088abd0195 0x124006404f8d7a) (w 0xa0c60886768093 0x446c8a97087e 0x1d7422f8a9080c3 0x1adc2a082b10d2e))) (q (q (w 0x21f4192814707ce 0x19dc0018061110e 0x10fc20c82831542 0x452988d9152e) (w 0x1ee41f3848c80c3 0x51c35b8c2f0eba 0x150434b845f108a 0x294c46c81c30b22)) (q (w 0x1ae10d84c30002 0x166434b83e71489 0x1d7437f87b90b92 0x51c35b8c2f0eb6) (w 0x86c28e806b1686 0x153c52980611096 0x19dc5508419087e 0x23640398283152e)))) (q (q (q (w 0xa7a030c00d0002 0x1ae4030406b823e 0x36409800d0092 0x2c0a024c21d0561) (w 0xab2030c2ad134e 0x15fc0e54071919e 0x105c12a867880eb 0x25941928437070a)) (q (w 0x1d4319847915ce 0xf541c2832480f3 0xa7c023812905de 0x2f0403a807900d6) (w 0x18cc624820715ce 0x26fa023c96508f2 0x2ccc2bc84eb0832 0x1242ad875680f7))) (q (q (w 0x25a051c4310562 0x210c09887950dd2 0xb4426861f0862 0x294c05381d9169a) (w 0x28a04bc6c10002 0x33405140a98d66 0x3409c80a7012e 0x211a04bc84d0006)) (q (w 0x2b9c0128325006a 0xcc387802f115a 0x29c421883f1606 0x11c03a8a53169a) (w 0x34360800111b2 0x9dc0354025812e 0x27241858677094e 0x259462482ef040e))))) (q (q (q (q (w 0x11e41fa802d161e 0x86c030402f8d82 0x4e4001883f1096 0x2a01ac025001a) (w 0x22b43e08131006e 0x86c31082ad0eae 0x210c424884b108e 0xc017803515fa)) (q (w 0x294c00680a70272 0x404b88d90d82 0x13f4624400b804a 0x1b0423c802d161e) (w 0x211c3108062806b 0xb0c01c883f1096 0x1b04006838d0016 0xb442a400b804a))) (q (q (w 0x9636081d9169a 0x20f432480cd0091 0xc1c6884d0136 0x294c1f480251086) (w 0x4e400583dd0002 0x23640174037801a 0xfa40128843006e 0x4529800b07ba)) (q (w 0x1acc3208048804b 0xd427e885f0d2e 0x215442e8479005a 0x2e7c01282c30fe6) (w 0x2c1eb83e907ba 0x3409c80030d82 0x28a005c00114a6 0xc422884d0d6a)))) (q (q (q (w 0x34012c0a70272 0x1afc531800b1832 0x35423e83cc805b 0x24fc30a86e908aa) (w 0x1ec27584e50f2a 0x267459985790482 0x29c07a838d0a5e 0x1afc5318c1914a6)) (q (w 0x211a01bc00111b2 0xe641f8845035a 0x2c006802d006e 0xb635f8a6305de) (w 0xe342008c510071 0xb435f8001001a 0x2f3c01240378016 0xc343af8070804b))) (q (q (w 0x90403d84eb0f2a 0x27ea01cc99d0af2 0xdd431082111162 0x211442188471052) (w 0x2c00681390006 0xe400088d902ce 0xdc29a863f004a 0x3405381390006)) (q (w 0x2f3c35f800114a6 0x21fa012c00b005a 0xb605180a90d6a 0x224a01bc8fd0561) (w 0xb441f88810de2 0xc09c80a71832 0xdc35b884a8073 0xb442640478852)))))))) (q (q (q (q (w 0x1260018139014e 0x127422f80471089 0xc1c680490d72 0x4529800d0272) (w 0x2112012c0250016 0x96005802507ce 0x11e35b8c8b07c9 0x88a024c00b1089)) (q (w 0x148c3d182031152 0x217c59583250d3a 0x197432c83c91186 0x2c458286410ca2) (w 0xfc2d98a630686 0xc35f85290fe6 0x940008a53001a 0x84441b403f8092))) (q (q (w 0x12d429282ad1286 0x6b438888870eb2 0x29c09c80030276 0x10a409c8003008e) (w 0xa5201cc039107e 0x2f6434880bb0436 0xfdc532852d0d46 0xf9c01f802d0072)) (q (w 0x4e400180010092 0x94005800d014e 0xa7c2038c02807f 0x2efc34b81f90902) (w 0x24d442688d91276 0x8241568757108a 0x10045828309145a 0xe3435f87f30b66)))) (q (q (w 0x3405381390006 0xfc012800114a6 0x8f452440478016 0x139c19288e5048a) (w 0x188442384b50096 0x4c42db80dd0572 0x22b434b806f0736 0x1d5c22f80bb0e3e)) (q (w 0x86c1588037052a 0x14b4421884b0d6e 0x10a446c86b90072 0x11c0168845109a) (w 0x3405381390006 0x2f3c012800114a6 0x5c00b007e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,696383),(2,125909316837525),(5,17113456700),(7,9445818460806594273425),(10,128450877253388956818538501),(11,125908377215174),(12,1053962173867958469),(14,131957436235947),(17,70730277996751719241498825),(19,108312969625746),(20,584376917404924074385321590917),(21,8560226109437931724809),(23,631425893818114619813794685143),(24,99135754568064471178723345),(26,9408979023553030267095),(32,9408979025753059868860),(33,140204577882170),(34,1153060609606852781),(39,77078356178957519290728476),(41,3726571099750947725344),(43,12685107228),(45,254),(46,846774598091645061),(51,9445872513900009439420),(53,105015844126881),(54,75564874335441878942720028),(57,139105000104093),(59,10920981453922506219558),(60,633902378470293667068367265979),(62,138550947848237),(65,102815948365981),(66,8707894644217054789781),(69,9445818464107210014865),(72,138550948757565),(73,16845856894),(76,1269911),(78,15100518461),(82,1261056276323082245),(88,9408965512754819293399),(89,66498779238544706290942085),(92,257518127232930543141914853384),(98,1139543212782469324),(102,16107184253),(104,779212906361495684),(107,309516143387834308217084026888),(111,85837127663796649277497364),(121,1004422576154566802),(123,871548476862200092713994657813),(124,33853465088905123471802384),(130,16175079625),(131,1067479570826682530),(137,1026938926836285638),(142,631425288764845945698136006820),(157,1261061226876870676),(158,1441222253529505809),(159,1062181872851422762905601449992),(162,108203214782565496453390406),(164,174245343525666126306060990852793601851400),(168,15033704604),(172,1333122667527823368),(174,103367511427536988922372166),(176,9076843046387410583717),(180,846774596413456428),(190,102815948243077),(195,344407298567223161018059266963938393677980),(196,117110539059357),(200,1153060607928787005),(201,619041354937053067386018889891),(203,16980090908),(211,102815948374044),(215,15368953917),(217,111225898279995991730724909),(224,4888526236156368524870305942093964),(241,527425932905113608858195280020),(262,8154420250116200046739),(265,90673421238057828436123665),(271,132503030833310),(274,16107577516),(275,1139548159779242141),(276,1135039063399366828),(296,76473302829213116002795564),(307,1477242806694649926),(316,463042169349179571497212215443),(322,9445881522746786422941),(331,90675745743992145096056868),(345,21269757543346214365297005674597974024),(366,125357748953229),(380,117109599527069),(384,1148547113099509926),(385,1153061708111863998),(391,1067470223769706644),(422,14362026057),(452,1031441426414936227),(459,1333122669205651494),(461,12544200349672429617172),(462,990887036314665093),(466,8560320693827207323812),(468,1157546064809181332),(482,465548818416342428629939870885619211747350),(489,111229993524735998929010736),(493,990910679573217442),(530,1062952328209211555),(555,13208332683068834390054),(560,32040113316027771239383056),(563,21270183525948022124460701743250456636),(566,1657386792662081609),(570,1441220606745362461),(577,37783433390982036238041117),(590,5192928284428498142170624722452692),(599,7708197101385844351988185782779940),(600,77078356160951922042830892),(603,1062978720246833316),(614,107598678099293235464388644),(615,13134568226422339960868),(618,1032472521720035148502118506532),(625,9445768912414129971296),(644,9445881516150992199878),(648,5071142199596459437693659790934162),(661,77380661380311127124738249),(670,107598678090285486655184964),(704,563017030409396269),(707,11543748669),(715,4612172460519364100125),(760,9445881518899435651262),(770,103669890568996971143118898),(785,1441220606745346093),(822,14020102025498287898684),(823,9224480053770520772786),(839,1638409),(841,125906632155284),(846,1153061708313116862),(847,9076793500193768792262),(871,25390246441303525124358148),(873,216056316706820),(874,218255339962372),(875,3209940653101562331140),(876,3099206142165107490820),(878,217706389553168),(882,213858098855952),(883,3481897),(884,3547417),(890,126035018231867610875183154),(892,3481929),(893,1031427680707567764),(895,3481969),(896,3514697),(897,3219733),(904,3449113),(906,3514649),(911,3416349),(921,3449129),(922,13422993545),(924,3547433),(925,3186987),(927,3416365),(928,21270183535851542844432479982553694220),(930,3383611),(943,3547457),(944,216061149134924),(946,3252549),(951,3449161),(957,217710416576588),(959,8154447272264659714180),(964,990909029164671124),(971,3383639),(975,75868729288488652715499668),(981,980563363789814064093692657693),(982,7859155234852317593747),(987,2892105),(988,3514721),(989,9224480051571094864050),(992,3416421),(993,3449189),(996,3383655),(1015,1130524467246309524),(1017,140753663484120),(1019,102266125385789),(1022,139104127639596),(1028,111225898279991043458408493),(1036,9335106465116342353948),(1102,17114816716),(1104,114852675792886373586272315),(1107,103366038691861),(1108,12819316881),(1110,3416405),(1113,3481957),(1115,2629929),(1116,1053968771944571045),(1117,125355869642899),(1119,3416445),(1120,3121473),(1124,584378427639960483573290868876),(1126,1085493419445690532),(1129,871548477895258300936769241117),(1132,16980598910),(1135,1441222256012804144),(1136,9224480046622621474994),(1138,15369281682),(1139,1441222257086529565),(1142,633901773269419509667746979988),(1152,140753059381374),(1153,9445872493555621273726),(1158,3911115109377417396240),(1162,140752992379096),(1164,9445872513899338105005),(1165,959364587500781715),(1166,9408839395470833500310),(1169,990912329042010260),(1170,1139548160852983981),(1174,117112149655684),(1175,8449599694786998206597),(1177,2023623),(1183,1153060609606656197),(1184,97019691495217125602263052),(1186,846774598091694228),(1187,139099832082580),(1191,140204712984792),(1195,1153056760712044745),(1200,1157550457016418404),(1203,140200551866512),(1206,1148557009979408572),(1210,3023169),(1213,631423777755086811763161129138),(1215,3172993119559591542788),(1219,1085496718383685828),(1221,1053968221517553861),(1223,1040457422299799716),(1224,8449599696438547857613),(1226,19275915559573569796012425065751937032),(1238,1333122667527905285),(1240,15033663521),(1244,1153056759906762953),(1250,9445732885817342558304),(1252,1080995318115123374),(1255,31435318153129906894192648),(1258,106389641527147773028802592),(1265,1031427680707649684),(1266,38689463420677833514811400),(1268,1441222257892270109),(1269,140752992248009),(1270,99139185693987378546917384),(1272,114852675792889672457035836),(1273,106390195001530327400783904),(1280,7969952814327913545876),(1281,17249067104),(1283,38688873124867474540642312),(1284,102815948374164),(1285,114852565098911131708653597),(1286,2941225),(1292,131403183644834),(1295,911162558709718157058575507504),(1296,1080989263283986477),(1305,8154447273364238590130),(1310,8892375604548789969060),(1311,77380661420849022000521406),(1321,2023550),(1323,846786653983331405525146026057),(1325,32038231518424479794610180),(1326,17248010336),(1329,140753663353033),(1330,140752992264393),(1333,162735304810532),(1335,619035913036677177452637946002),(1339,21269940112270350409158223820442959880),(1348,129757876101284),(1350,8560320691627378376852),(1360,1153060609606656188),(1363,563012082607071291),(1364,1441222253529751599),(1373,13134604257418583777315),(1374,140204712763580),(1382,1333122671084699653),(1385,1148542164492017842),(1386,15369281580),(1391,1080967821934297116),(1392,175930450870289),(1395,9445881518900375281886),(1396,107598678076774687773073476),(1398,14020102025498220863548),(1402,1026932878649893029),(1405,316950433269051371977819160608),(1406,140203102314697),(1410,140203907670214),(1412,3992279883542566323808570193092847555458965512),(1416,1441222257891852333),(1417,1044962122311188642),(1418,13134644787616005505069),(1422,9298149886439818182740),(1423,1022435876964696212),(1426,1130522268021661844),(1428,10805764242),(1431,11806492721256891645983),(1432,16912957563),(1433,9445872508951536042110),(1434,990910679572963476),(1438,30528623901015523035709462),(1442,1148557008368713906),(1443,84931392655893696445202454),(1445,1044961021927170211),(1447,97025115144264106394845232),(1448,131956697792617),(1454,348491517940618170127999490393093551030304),(1456,139103053717532),(1460,1139531116745236628),(1461,9224480051571229081778),(1462,1022571721747150195846537592854),(1465,990910679707459780),(1467,14647093138680357363716),(1471,9076770979996205891733),(1474,7932942211147155800211),(1475,812122821726039217393512292360),(1483,140203907670232),(1493,12819161250),(1494,74356907868128918665093266),(1495,14462814860124271362078),(1501,120960709206164),(1502,9445881521099734106271),(1503,9445881521099398504607),(1506,8338788606713825362083),(1507,153938138046484),(1508,138554572284001),(1511,123159664336981),(1513,4706083592785844875715963922743428),(1518,1153060609606778908),(1522,32040260867454665727688722),(1527,68916741670855888258367620),(1530,66497819940297229112336524),(1531,106390194929469984315351057),(1533,15385161086952794718268),(1535,107598678076772488548261924),(1539,9335119975919050653869),(1541,114852565058374337016070204),(1545,38689795687284129957134368),(1548,123158724812885),(1549,990910679573217413),(1551,68916741670855888258506900),(1553,14362271847),(1558,140204578652364),(1559,1441214009675579440),(1560,1441214009675579437),(1562,10330573032681321521160),(1564,8117540287063193190533),(1565,1261090914697478152),(1566,9224480048271284650147),(1568,9224480046622352752787),(1569,1139539363417989324),(1570,1139541012685430828),(1571,1139539913710534820),(1574,1589841041232887840),(1576,1153054011127693438),(1581,14295515285),(1588,1603350193733673005),(1592,1139545960823275707),(1596,1139545961830064344),(1602,8523427205130032324756),(1603,8449581680389965447316),(1606,1333121019938185224),(1609,1441222257086545952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5a006c55915f5 0x960ac81a1031a 0x2e000800b109d 0xb64268847035e) (w 0x213401bc09d0015 0xfe2c3800a8073 0x1c3c0568c3b1709 0x5ec01984d50012)) (q (w 0x51c213816f0302 0x21140d3883f1026 0xb45318c19007e 0x99441e82710072) (w 0x35a01fc00b0d7e 0x210c41f88490066 0x1afc1c684010fe6 0x2045e940478016))) (q (q (w 0x91413c836b001e 0x2414d829d12ce 0x20c02e806d034e 0xe3417888131052) (w 0x9bc13884c304be 0x99441e82310cba 0x87c2ca400f8016 0x179c295831f0646)) (q (w 0x2efc34b83090902 0x240400785b3160a 0x130c01f80470a6a 0x20f432e8039005a) (w 0x1afc0008a5304ca 0x1332007c84d0016 0x1f0445f86670bf6 0x211c46f85590eae)))) (q (q (q (w 0x109c0b781830436 0x20a40d3884b1792 0x3c0018037108a 0x20f413782710c3e) (w 0x3e426800b04ca 0xb61c2847d079d 0x12343de875f1925 0x51c1f3884b0d6e)) (q (w 0x19c34b845f108a 0x1064529800300e6 0x97c33c843f044e 0x1ae400088d90016) (w 0xd40174037801e 0x232017c6b900f2 0x74c1b78a090e6a 0x6fc49281d703aa))) (q (q (w 0x2b4c12d816b12ce 0x54422a8323081a 0x19dc33c8abd005e 0xd614d82310d72) (w 0x2c00786b90321 0x174427c85368073 0x253c34b8c7109ae 0x115420084070812)) (q (w 0x2af41c680350072 0xdc35c86770cf2 0x3c46c8a530082 0xd6005825f0002) (w 0x298c22a84070939 0xbe35c8a65005e 0x2af40828afd030d 0xe635c86770cf2))))) (q (q (q (q (w 0x1c441cd802b01b5 0xd2c3ab8759115a 0x1adc10d8c13056a 0x13fc04f88451096) (w 0x7544e48a090a5a 0x16640b581bf124a 0x103434b8c7104b6 0x2f3c19184070812)) (q (w 0xbc01c89b108aa 0x8c4020829b006a 0x2af45298003071a 0x19dc2a786790832) (w 0x2364005825f0d72 0xae01b8001001e 0x101c15a8b4f0d2d 0x26c435b821b0a3a))) (q (q (w 0x2074411881f064a 0x249448c8577009e 0x20f43fb826104c6 0x19e455e8a530006) (w 0x97c35c86770a9e 0x400788d90016 0x2052001c02b006e 0x1a2005c27104ca)) (q (w 0x16a007c8c9009a 0x183c08e40038006 0x30c44608c0a8057 0xbbc089402f8ac2) (w 0x255c1f88c510fe6 0xf4c5ae403594a6 0xde35b835307d6 0x12da01cc98b09d1)))) (q (q (q (w 0x14349403f8aea 0x316c4708510800b 0x1a4c0028189015e 0x1611882730306) (w 0x10633f86bf18a1 0x11e33f86bf0069 0x105a024c10f1869 0x19645b5404b8cb6)) (q (w 0x13e3248580809b 0x134a02ec8e5131d 0x188c2fd87570f82 0x18740bb85650b02) (w 0x18e2b284ae80c3 0x2c52033c0af1411 0x85403b406d8a3e 0x1c61f88b7280df))) (q (q (w 0x1ce18f83230b21 0x26e203ac3f105d9 0x1de1fe80171266 0x1e632882810ced) (w 0x1ee0a0826d056d 0xda040c59b0289 0x1d943c34037828e 0x19142aa8666812f)) (q (w 0xc045d583028137 0x28e1198944813b 0xe5a053c52f1479 0xcd426740a98a32) (w 0x8a056c567039e 0x255a011c615097e 0x25459440bd8c56 0x19643378698812b)))))) (q (q (q (q (q (w 0x33e328896c8197 0x132069c41101e5 0x5dc03140d58c62 0x2a32031c8bf0f82) (w 0x14405940d78a66 0x37630485f08167 0x30ba072c2351235 0x31344ea40e78436)) (q (w 0x166434e40e98d6e 0x3be294884881db 0xbc2078c4ed05dd 0x12d442440f389da) (w 0x3fe27684c081fb 0x2122080c4ed1171 0x16cc424410389f6 0x4362808848820b))) (q (q (w 0x2122087c4ed0b75 0x18d442441118c5a 0x45e3188848822b 0x212208cc5251091) (w 0x13b429b411d89fa 0x48625e8848823f 0x2122091c5b71091 0x2454424412585d6)) (q (w 0x4c654488488257 0x2122099cb131091 0x2c144244135972e 0x50e4f58848826f) (w 0x21220a2c5091091 0x13b427141518606 0x57e0b0884882ab 0x41a0b0cc851091)))) (q (q (q (w 0x13b40c9410789da 0x2c6058884882cb 0x2122026c04d1091 0x354424405d80ba) (w 0x27604e884881ab 0xf4200ec4ed0039 0x5b61f88167975a 0x139a0c3c3fd0769)) (q (w 0x4ca0c7c0fd0232 0x70c11441918c7a 0x6d40418a6e8327 0x1edc1334007800e) (w 0x7e414f408393e6 0x1784045812d12ce 0x240a045c6990d2e 0x2bc0b041958506))) (q (q (w 0x23941d2405d80ba 0x238400341618706 0x2dda0ccc1110242 0x1ccc26587ab159a) (w 0x1d6421987c1117e 0x18744738afb0eae 0x66e138821b0ab2 0x31a20cfcad31315)) (q (w 0xd720d0c7310f82 0x25e19482c5012e 0x5f20d2c3e3170d 0x301c33c417d816e) (w 0x261c19241a79542 0x14bc226843b0756 0x6a65298c791666 0x1d60a180750c7d))))) (q (q (q (q (w 0x211205ec6bf0179 0xfe442241ab87fe 0x6be1fd8844835b 0x21120dbc3f51089) (w 0x110c42241b98d7a 0x71624988448377 0x21120e3c44b1089 0x1114422414d829a)) (q (w 0x73622088448397 0x21120e8c4791089 0x11ec42241d388ee 0x75e24a884483ab) (w 0x21120ecc4991089 0x10d442241db87da 0x52e0a5884483bf 0x21120f3c49f1089))) (q (q (w 0x121424041e9894e 0x7b6242845883d7 0x26a0a9c48502a5 0x1adc404409b8c3a) (w 0x7c6137862283df 0xba0fac62914ad 0x9bc030402f84de 0x7de0dd867880c3)) (q (w 0x2c407782ed0289 0x2c635c81170ca2 0x2264e2808903cd 0x105c05a811b029d) (w 0x77c4e283b30112 0x67a044c65b0702 0x3561bf80d501fa 0x53e20984150c35)))) (q (q (q (w 0xc920cfc00111b1 0x1dea0f3c1cd03be 0x1120fec2c50eca 0x87c2f2404591b2) (w 0x454092869e8407 0xc7c191858c822b 0x8160e883ca824b 0x2cba107c29f0d31)) (q (w 0x283422b421d851a 0x22820cec19d0443 0x22dc054422384d2 0x2b9c0ea8202844f) (w 0x25c2e742038b62 0x25e37f88b3099e 0x7440dbc1b70795 0x8de0dd86748453))) (q (q (w 0x59a129c5351201 0x19da0b3c619046a 0x2aa0d3c8d9034e 0x23c06187070e06) (w 0x30e11a8c408157 0x2aa12ac6b1143d 0x123c02480f7077a 0x2f1c06c8acd04ce)) (q (w 0x1dbc3dc88df056e 0x1f9c3af86e90e72 0xd4c28d87e90fc2 0x1261f580330436) (w 0x76c1bf86330409 0x3de00c80f08157 0x105a0edc11d0d2d 0xdfc114414f829e))))))) (q (q (q (q (q (q (w 0x1d840608bae840b 0xb8c0ae83c303ea 0x1d40a2415d87c6 0x90464340ef81de) (w 0x2420a2c3fd01ae 0x279400480bb0f5a 0x5bc0bf8185139e 0x13bc2364091816a)) (q (w 0x8a60cf86788177 0x97632286470ef5 0x9a634c812d03d5 0x2394123426b8d2e) (w 0xc3c57a824684eb 0x49c0f54279876e 0xb4405b83b4824f 0x45c082808a84f7))) (q (q (w 0x16c41348ae68117 0x9a613b81f6820b 0x80a129c6bf04a5 0x12401b42038ae2) (w 0x6860d08c8c806f 0x30436e820b0049 0x2db2012c0bf0daa 0x3643868797078a)) (q (w 0x634110427d8c52 0x5cc0bc86d7004a 0x25fc110c0330a32 0x2ffc55d808f057e) (w 0x1f0c5e380d915d2 0x2bb440287ff0dd2 0xfac019851f0aaa 0x2aa2141c6b5028e)))) (q (q (q (w 0x89e105818d044e 0x92141c2831219 0x5645c3801306ae 0x1c44399876f01b6) (w 0x9f44f282b70eb2 0xb8c1f180330a42 0xa3e2ac82548027 0x212a074c21b01d1)) (q (w 0x213c4238aa7017a 0x20f4148c001109a 0x3240948a330527 0x186c07280ff022a) (w 0x7b4191840b081a 0xe0c1da8bef067e 0xa445f740c98012 0x24106883d01cb))) (q (q (w 0x18dc31d80c9125a 0x60c1208245047a 0x35a064c18102f6 0x1dfc0034085810a) (w 0x5f432e8c5b036a 0x35e11882731412 0x153c41f8085108d 0x22fc3dc866d13e6)) (q (w 0x2a9c07387570eba 0x51c351841904ca 0x35c41e884b109a 0x792042c0c90d7e) (w 0x1dfc0f68345068e 0x5f40338009036a 0x51c07440c984e6 0xeac05340d787d6))))) (q (q (q (q (w 0x20fa020c84b0082 0x1dc02080a781ae 0x2102020c2650832 0x48400440778006) (w 0x50c0778b5081d3 0x21441440ff822e 0x1761fe805c810b 0x17f43d8879703e9)) (q (w 0x20a208ac483091a 0x82410885e90afa 0x10b40a08114822f 0x15642cb41158d6a) (w 0xa04414418386a6 0x82630283be836b 0x744bd81270d41 0x1bea00ec25904ae))) (q (q (w 0xbe406841278466 0x77441440b38166 0x776212882881a3 0x20a213fc27f1051) (w 0x5ec41441818302 0x9ce139882882f7 0xa1a140c5831051 0x162441442878386)) (q (w 0x15602a8828852b 0x20a20f0c1e11051 0x70c0de41e583ca 0x6fe0e181be837b) (w 0x20a202cc1c300b1 0x70c2c8405180a2 0xa760e185928533 0x20a2150c9471051)))) (q (q (q (w 0x70c50c421f843e 0x78e0f188288547 0x20a20e0c1c11051 0x70c11242a597ea) (w 0xa9e1c48828844b 0x20a2154c2f91051 0xe7441442ab93c6 0xa161428828855f)) (q (w 0x20a2158c8cd1051 0xfc4144005800a 0x3e0078828807f 0x20a2106c20d1051) (w 0x19c41440a38146 0xad60e188ba80cf 0x20a2003c0071051 0x5f441441998332))) (q (q (w 0x69e0d3882882fb 0x20a2022c0451051 0x1e441442038406 0x1ce0e1807280f3) (w 0x20a2048c1c30121 0x10441440c98192 0x2ce05988288083 0xeca0e1c00114b9)) (q (w 0xaf60e580b5035e 0xe0c1dc8027048d 0x72c05a82a90c32 0x9e0d7827f057a) (w 0xaf60ff81f901a1 0x1a640fd820101a1 0x76c0b340d1857a 0x60449641678c26)))))) (q (q (q (q (q (w 0x66632e819883b7 0x7e405781e30649 0x4a414f80c703fe 0x2b4c34e804d123a) (w 0x40c0b381d106fe 0x210c10281d1023a 0x6bc33f89010c56 0x16c50180031082)) (q (w 0x316c4968bee818f 0x31c118817d0332 0x21040d781430256 0x31e02d8a030006) (w 0x40e07880ab1085 0x7a448e8095030d 0x7441bf830b060e 0x24043158843040a))) (q (q (w 0x40c33f8a03035e 0xc42080c7012b 0x5e44ca40c780b6 0x40e29f8be514b6) (w 0x36415682190049 0x1c443998755014a 0x9609c87470e8a 0x93c07080e30205)) (q (w 0x62c0c68025049a 0x12b4314845709e2 0x3e2012c2e307c6 0x86410580c10576) (w 0xab406c82fd05fe 0x1f443af86e90e02 0x362060c3e30fa6 0xafc4ca40d9968e)))) (q (q (q (w 0xf8c25686d70442 0x229c0d140e185c6 0x1d64388873301b6 0x3640708219055a) (w 0x62c0c6822b0c06 0x18a40608457004a 0x9617183e30272 0x7d407d842308e1)) (q (w 0x1c3438787970e3e 0x92c123809f01b6 0x13c2060c3e30456 0x8243e5845f01da) (w 0x1c4a071c6290dea 0xf415f8179002a 0x1e9c04f86d501b6 0x8ac1f180c1048e))) (q (q (w 0x5ec4968c1e802b 0x28fa01ec2450302 0xecc12381e70c26 0x1be44f683b08183) (w 0x36c065871303ce 0x306060809f047e 0x364117801501c1 0x3041b980e3045a)) (q (w 0xa24145828d007a 0x12b41f182e3004a 0x211c41f868f0c3a 0x18ac425852f017a) (w 0x192433f89010a1a 0x204c09c862904ca 0x21040d78027018e 0x5602d8a030006))))) (q (q (q (q (w 0x56405283570dad 0xf8c1138b87140e 0x211c4dc883f0d1e 0x1c44399876f13e2) (w 0x27a43ab8759117e 0x4e400a86b30436 0x1434013862b1026 0xc42081af1202)) (q (w 0x31c02d867f1406 0x27a200ac2650c92 0x211c35989f11182 0x4ac012c8131096) (w 0x19241328015026a 0xc4208027035e 0x22200ac05b1406 0x1acc0cd408983a6))) (q (q (w 0x204c42588470272 0x186c17982530956 0x1c62d892d17de 0x8c40be865d000a) (w 0x9c3158015107a 0x22433f89010a1a 0x280c0018841035e 0x1da00ac84d00b6)) (q (w 0x19fc00a88d903ee 0x1e7a00ac05b1406 0x20fc09c80130cb2 0x212c359821b1086) (w 0x31444dc80f10156 0x18ac50181af0cfe 0x1f5c29e85aa8027 0x1f04369805f09e2)))) (q (q (q (w 0x5cc0bc82210f92 0x26543b5876d017e 0x12b431482fd0172 0x80a013c2e307c6) (w 0xee40f38ae703ae 0x20fc34780270572 0x4e430e85c1017a 0x4c04a8847004a)) (q (w 0x240428680890c92 0x20f4121867f035e 0x5412f827f04e6 0x16c3158a0300ee) (w 0x204c00a81b5109a 0x204a009c01504fe 0x1924012405f84fe 0x4c09a812b109a))) (q (q (w 0x9fc41e8077035e 0x5412f8273036a 0x2132009c05b1406 0x11fc1074015836a) (w 0x294c0898167023a 0x4ac00089010286 0x2da419240958c26 0x254176884d013a)) (q (w 0x2cd416e833f01a2 0x28c1238a010c26 0x50c095803d0492 0x2d12055c00114a6) (w 0x213446c8679074e 0x8fc05b80af01d2 0x5600080150156 0x2ae44981b5034d)))))))) (q (q (q (q (q (q (q (w 0x5405cc6b91099 0x106406b8250802b 0x19e455086770876 0x2ac42681b511b2) (w 0xff417681370172 0x4009801507e2 0x2f2410d8036802b 0x3bc05580ff10be)) (q (w 0x14444838d0286 0x294c0a38043107a 0xeca021c0130002 0x4c021863b010a) (w 0x8c40cc8c5b125a 0x10e41e827302fa 0x10c0678abd1885 0x5f40cc892d009a))) (q (q (w 0x294c41e823104e6 0x1ff440c40438002 0x1ae403c8285019e 0x97c131884d071a) (w 0x30e200ac043002a 0xff41ed892d18b6 0x60402f82468087 0x2ae30c892d18b6)) (q (w 0x17c12386170321 0xfc417680b70302 0x5a202fc04307b6 0x204c425827f154e) (w 0x86c14740b98026 0x205c40f88230092 0x145a882dd054a 0xedc05c883d0cba)))) (q (q (q (w 0x17c00480af046a 0xf6c1f882ed026e 0x1ad41c681470156 0x294c0218013002a) (w 0x9cc0cc40498002 0xaa4409405f8466 0x35401240498092 0x9c407a804700e2)) (q (w 0xbb409b40b98c92 0x9c407a8291004a 0x2382060c6630c92 0x46401f898b0056) (w 0x2e4060402b831e 0x5ec090802b007f 0x452980130466 0xaa05cc049002a))) (q (q (w 0x4529803f01fa 0xf6c1f880c08057 0xac56a8181125a 0x2e400a80130092) (w 0x1e2416c80c08057 0xf6c1f88009016e 0x2e40158619046a 0xae02480150026)) (q (w 0x1d7c01fc8e71095 0x2e613886b50f8e 0x221a060c61d09a1 0x304063c85901ae) (w 0xae40458b510172 0x12ac31d863d02de 0xf6c03383b704f2 0x2462d861b0086))))) (q (q (q (q (w 0x1974002805f125a 0x20f4118827302fa 0x124138842d0056 0x540008a530026) (w 0x187410d800c800b 0x1ad413880c71096 0x51c07781430832 0x14042800114a6)) (q (w 0x3600a86630026 0x2401e80510579 0x8d411883f1012a 0x2740a8804d05da) (w 0x10f422780ab064a 0x50c4118adf0552 0x2140008a5301de 0x4c00280150cc6))) (q (q (w 0xdc40b402b801a 0x197402f8009041a 0xe34553883d02fa 0x3fc0a381430d6a) (w 0x294c015821b001a 0x4c00280850002 0x27201bc0150cc6 0x113c041832505c2)) (q (w 0x207c42c82a9087a 0x1ad4006802b006e 0x2140a381430832 0x543318013000a) (w 0x63c1d5812a801b 0x14042800d15aa 0x1600980150cc6 0x92006c6150751)))) (q (q (q (w 0x213441e86490016 0x77403f81e4802b 0x745378967024a 0x2bc35f8243002a) (w 0x5ac25c817b016a 0x1ae4042800d18b6 0x452980050026 0x264025401d8c1e)) (q (w 0x3c4011847d005a 0x961f8861502da 0x340578c5b003a 0x294c00986b9010a) (w 0x11d2006c0050002 0x21340a0842d1282 0x17440f0803b1026 0xa24103810f0bb2))) (q (q (w 0x294c00980dd0d2e 0x2f9200ec60f0002 0x2fc23380270136 0x10b430e8183117e) (w 0x1c3c13e86b504e2 0x33c09d82e3109a 0xff41d6883f0d1e 0xf8404f800114a6)) (q (w 0x452013c513028e 0x9c430e801d08be 0x47c41f84b1109a 0x211c409800114a6) (w 0x76009884307c2 0xae03c8c45019d 0x212c35b819b109a 0x18fc00e82f312ae)))))) (q (q (q (q (q (w 0x211c0a38513004e 0xe3400988431026 0x2d404f860f0956 0x14611800114a6) (w 0x12fc25c817b02ae 0x3462d824302d6 0x32414980f0803b 0xac00e802502da)) (q (w 0x316c0bd84b90486 0x1400980af016a 0x4529800d0c2a 0x394106883c803b) (w 0x7ac5dd83f103da 0x242a38697025a 0x60419083230196 0xaac05182470202))) (q (q (w 0x185430780050026 0x740008a53001a 0x7b4183869e804b 0x11c19f84d9023e) (w 0x2eec1f88b1f0c7e 0x1874505402794a6 0x22fc423884d1662 0x119c141402d8eae)) (q (w 0x144c30e82e30292 0x211c41f83e10d1e 0x87455486491086 0x204c611884d027a) (w 0xdc35a884c806f 0xde409802d805a 0xf641e8015017a 0xf5c08b834b0565)))) (q (q (q (w 0xfc000852f18a2 0xadc144869b08be 0x5040008a5308ea 0x136c584403f8d6a) (w 0x212c3e4876f0c7a 0x1d543ac83b3076e 0xfc02083e101ae 0x20fc347851905c6)) (q (w 0x204c426842d1086 0x183c01e8ad5002e 0x9cc41e825f0c2a 0x9413f802701e6) (w 0x4c000800d003a 0xa840834025800a 0x740128079008a 0x360028001001a))) (q (q (w 0x760da86b90055 0x9aa012c65b11c1 0x186c192837f0a82 0x9fc00a4027985a) (w 0x9c140829504e6 0x294c00e800d004a 0x91a015c0130002 0x5201fc0a303b6)) (q (w 0x316c0038041816a 0xa0414a8611007e 0x740068025004e 0xac009800114a6) (w 0x10632e80408057 0xa04015861b061e 0x740098027052a 0x4529800d004a))))) (q (q (q (q (w 0x22741538040804f 0xae05780b70012 0x2f440982630059 0x2274153802b008e) (w 0x2dc05780b50012 0x197441e80050026 0x194043800e8057 0x42c084811b02a6)) (q (w 0x99401e844f00aa 0xc9459283f1109a 0x14009802b0556 0x19640138025003a) (w 0x3430d865d107a 0xed2007c00114a6 0x2eec1f881ed067e 0x197401e80048057))) (q (q (w 0x9fc015825f0c36 0x740068025001e 0xae009800114a6 0x20f2016cad50071) (w 0x90c0154037806e 0x186c32c800f005a 0x4529800d004a 0x1c496400f804e)) (q (w 0x1e308827302fa 0x9e01b800b1099 0xae13f80b5007d 0x2b5415880a71095) (w 0x204c0058027085a 0x52005c013109a 0x2c1fe89571372 0x3c1bf80070056)))) (q (q (q (w 0x34012801d000a 0x2a007c00114a6 0x140798015002e 0x3c35f801d001a) (w 0x2dfc32c80f6802b 0x2eec1f880710c36 0x186a00bc02506fe 0x52003c65d000e)) (q (w 0x3c0428005002e 0x940038013003a 0x1e0008a53001a 0x1c05a802b0751) (w 0x3c009801d010a 0x21431d8b34800f 0x8d400480b70026 0xf2006c0070466))) (q (q (w 0x14009825f04fe 0x1a6a007c0070462 0x2cc157806b01a6 0x8400780d1004e) (w 0x14009878905b2 0x60405b82310c26 0x8d40008a530012 0xfc400680070466)) (q (w 0x35c425400f87fa 0x994192883f020a 0x2c426843d089e 0xfc41fe800f0832) (w 0x184c30b80050026 0x45298231107a 0x87a005c00d000e 0x3440e085d9177a))))))) (q (q (q (q (q (q (w 0x8ec16c8021023e 0x2c31f83b504f6 0x8c43098005001a 0x18640048181016e) (w 0x8cc11a800114a6 0x4427801d000e 0x94a002c0031082 0x312003c67f0356)) (q (w 0x6bc11b80890afe 0x1afc32880031082 0xcc0d0400b909a 0x3bc0d78c51108e) (w 0x1dc31586bf0cfe 0x1c41f800b000a 0x2e05e8076800f 0x1c5409f80a50dad))) (q (q (w 0x67439b828b0316 0x5dc6468b3d00a6 0x210c28c83eb0066 0x204c0a0883f108e) (w 0x1405881950422 0xd40d4800b000e 0x3633f86bf00ee 0x19dc55e843b0189)) (q (w 0x1dc32886bf019e 0x36006883d04ee 0x234c0c684611085 0x51c1f580a917ee) (w 0x1ee43ac87330422 0x19b42b485570eba 0x10b40f88757117e 0x1441f86b504e2)))) (q (q (q (w 0x18ac0778813109a 0xd4006800b000e 0x211a007c67f0d7e 0xfac01985190122) (w 0x31a441f8211028e 0x6240f887570f82 0x3bc42686b5000a 0x3400580070c56)) (q (w 0x1b5a007c00f0d7e 0x5c40ba876f0062 0xb8c50389e50eb2 0x14640a381f1044e) (w 0x20fc421868f07d6 0x98442682110d6a 0x1c315800501de 0x3c41e800d0016))) (q (q (w 0x1dc33f86bf006a 0x9bc031400780b6 0x361198c3c8017 0x6c2007c52104a9) (w 0x1b94050841f01be 0x1d8c36781fd0e76 0xb140f9815b0a7e 0x1bc0d981c90426)) (q (w 0x7bc56680ad099e 0xc0bb851d0aba 0x1f0439f871f04da 0x1bfc3ac87330eae) (w 0x85435b807b0eb6 0x564ba82548027 0x3e10a8561001d 0x204a00bc1cb1025))))) (q (q (q (q (w 0x7344c8401d816a 0x9e1388812804b 0xae28c851710b9 0x204a016c00716a1) (w 0x2f1414f40318216 0xde0e8884e806b 0x25a01cc1b9109d 0x39c28e8a6b159a)) (q (w 0xf657086e70436 0x217201fc1d3109d 0x9c3364041800e 0x1d2013c4190396) (w 0x195c13440459266 0x12635989e8808f 0x592025c61904e9 0x18a40ae404d897e))) (q (q (w 0x156319884e80a3 0x213a02dc659109d 0x1ae4427405f8cb6 0x19614d884e80c7) (w 0x213a033c5b9109d 0x754427406b8246 0x1c634c884e80df 0x213a03ac69b109d)) (q (w 0x3ac40940798d2e 0x1fe0e3881280f7 0x204a041c14d1025 0x3d402c40858296) (w 0x21e07a828680b3 0x1e5c3e4808100a1 0xdc0db405185c6 0x248a01bc37f14a6)))) (q (q (q (w 0xf8c17e408183be 0x6bc040408985c6 0x184c11d86788117 0x85c00a8c308123) (w 0x6bc0308846802b 0x306c42680031082 0x2449782b90c32 0xc4208c5b0f12)) (q (w 0x1404882350466 0x99451080148123 0x1c00281af12c2 0xc420888910b2) (w 0x18442640158002 0x540018841035e 0x18c002883d005a 0xae416880910002))) (q (q (w 0x186460d8789125e 0xc4208c5b0462 0x5611982350012 0x6ec00380131095) (w 0xc420801516c2 0xb640c28c46805b 0xc94002802d108e 0xc420844d0876)) (q (w 0x5411982350012 0x139c31e83b4805b 0x186430b82d9030a 0x1c01788868123) (w 0x316c04840959112 0x8d400480031082 0xbc42640918466 0xbc0278892805f)))))) (q (q (q (q (q (w 0x10640488095000e 0xb4118883d002a 0xa8c0ff8070805f 0x8c4309860d037a) (w 0x894046404f8466 0x1a41da80210036 0x75c0ec806f038a 0x240038c5b0c32)) (q (w 0xbc0018841046a 0x6e11980150002 0x9ec11e8029023d 0x22a402c81af1202) (w 0x1ac033801b00ea 0x183430b804f0a9a 0x5c62d86190c26 0x240ef8325000e))) (q (q (w 0xc42081cd046a 0x8cc00a8001005e 0x7141da401b8462 0x64c2a082d900f2) (w 0xc9400381c30036 0x183401781df039a 0x210462d86190c26 0x8cc11a80090006)) (q (w 0x140168001002a 0x6e1448070802b 0x2f72010c1bb0451 0xa646c803900fe) (w 0x20f412b82891621 0x190432481630eae 0x73c3a080090e7e 0x91c01d82b5003e)))) (q (q (q (w 0x187410881770062 0x5413788470aca 0x1d7c01e884a803f 0x5dc11188051002) (w 0xb613785650c3a 0x19439f829704ad 0x20c15b80690eae 0x24c00f812f010a)) (q (w 0x5dc016883d00ae 0x9bc42385650422 0x33400a801d002e 0x1c00280031082) (w 0x12200fc029109a 0x1474002800b0eae 0x7341dc400b8d66 0x6b404083250032))) (q (q (w 0x17c02d83248033 0xb6003884a8053 0x2e00f88470016 0x14a017c0471099) (w 0x213441f88d90036 0x6e5298139108e 0x90403780230069 0x1c403c804300e6)) (q (w 0x23640dd82370452 0x170400a801b109a 0x6e01781af14a6 0xa64121893f0771) (w 0x213446c82370452 0x6bc2e0806b03ce 0x150412180188047 0x23640dd82370452))))) (q (q (q (q (w 0x6c011811f109a 0x6bc31f802f107a 0x1dc005800514a6 0x1c42585c1003e) (w 0x741d9400b94ba 0x441624019802e 0x9740e7806d0eca 0x1d5c215873f0f82)) (q (w 0x7c403085fb15f6 0x8440bb856504de 0x211c30e80050b02 0x2c35a81470006) (w 0x1c4494011909a 0x2d840318bdc8037 0x4c001884111b2 0x2c0088847000a))) (q (q (w 0x152c0df4003805a 0x186c12c825b00ca 0xa005c09300f6 0x23c36c40038002) (w 0x77c1c0814e8023 0xa009c05f007e 0x12e4001401f8a66 0xbe16c80028047)) (q (w 0xa018c4df0005 0xb54001403589c2 0xee0bf80028073 0xa01ec1850005) (w 0x139c001403f89ba 0x11e3dd80028087 0xa027c98b0005 0x63c001405391da)))) (q (q (q (w 0x16608c800280af 0xa02dc1310005 0x584001405f81fa 0x1960a2800280c3) (w 0xa025c04b0005 0x34001405d80ba 0x19e0938002801b 0xa034cb4b0005)) (q (w 0xf40214003804a 0x340044025805e 0x434176837f0186 0xe414e85410052) (w 0x94003805700b6 0x14000805d00be 0xa201cc11100b2 0xbb431d80c3164a))) (q (q (w 0x57c62d8009008a 0x402e80390076 0x44402c805f004a 0x2e11c800a804b) (w 0x114030800d0265 0x67c00080630c7e 0x17c02c8111004a 0xe0c025400d80ee)) (q (w 0x9401a83b6804b 0x745b082470cf6 0x11a01ac197033e 0xdfc00183250052) (w 0x99a001c00100aa 0x42014c0a90176 0xcc5e38a0702b2 0x51c388826f0082))))))))) (q (q (q (q (w 0x7c43ac8733135a 0x3c41f4011800a 0x7c43ad86ff0022 0x84401a8bc9071a) (w 0x19400a802b000a 0x3e0068007003a 0x10643b781a51639 0x51c15b80d70eb2)) (q (w 0xd4c01980071792 0xf40044011801a 0x91c03380250016 0x217c008825f00fa) (w 0x194108800f0036 0xe34002801d006a 0x260008a53002a 0x19400f806918b5))) (q (q (w 0xa4007c83f0017 0x1d6c399876f0dfe 0xb435b88e70eb2 0x14108800904da) (w 0xfac0074009801a 0x2fea004c0770012 0x1dac3b6834f00a2 0x1a3c421808914ee)) (q (w 0xee41b982b9107e 0x84413780170032 0x1acc0d781550056 0x3c401b884b0ac2) (w 0x1c004800114ba 0x3e00680050016 0x13c043804d1259 0x94017803f0062)))) (q (q (q (w 0x9c1d983b90fde 0x3c0248757117e 0x6bc48086630116 0x297442585610d66) (w 0x1400380090002 0x1a3c06d4005801a 0x4e402487590e22 0x212c002809f003a)) (q (w 0x20fa002c0070016 0xc0058007869a 0x141eb80090102 0xc003400d802a) (w 0x8c529800b0026 0x400a800d18b6 0xe00283d70012 0x840dd824300a5))) (q (w 0x29740d78901109a 0x1dc00480010006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h90 h92 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u90 Z1424 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u12 := (R (R (R Z3943 u27 27) u76 76) u91 91)
  have u20 := (R (R (R Z3982 u27 27) u84 84) u91 91)
  have u32 := (R (R (R Z4035 u27 27) u91 91) u96 96)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have good : Claims4 f s2462735 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3877,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u71 Z1171 71),(R Z2271 u76 76),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z365 71),Z4151,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1544 90),(R Z2430 u103 103),Z3229⟩,⟨Z683,Z1844,Z2641,Z3401⟩,⟨(R u90 Z907 90),(R u121 Z2096 121),Z2794,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1224,Z2335,(R u57 Z2954 57)⟩,⟨(R u12 Z441 12),(R (R Z1604 u91 91) u96 96),Z2483,Z3263⟩,⟨(R u71 Z740 71),(R u101 Z1892 101),(R u20 Z2666 20),Z3454⟩,⟨(R (R u20 Z995 20) u28 28),Z2142,Z2813,Z3724⟩⟩,⟨⟨⟨Z261,(R (R Z4041 u27 27) u91 91),Z261,Z261⟩,(R u92 (R u90 Z1325 90) 92),Z2366,Z3105⟩,⟨(R u12 Z500 12),Z1729,(R Z2537 u97 97),(R u124 Z3296 124)⟩,⟨(R u32 Z774 32),(R u101 Z1937 101),(R u101 Z2729 101),Z3531⟩,⟨(R Z1075 u69 69),Z2193,Z2859,Z3776⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4113,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u32 Z1502 32),Z2383,(R u121 Z3150 121)⟩,⟨Z605,Z1765,Z2586,Z3328⟩,⟨(R u65 Z840 65),(R Z2035 u39 39),Z2768,Z3620⟩,⟨Z1125,(R u12 Z2230 12),Z2907,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3881,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1182,(R u101 Z2307 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z369 71),Z4156,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1553,Z2456,Z3233⟩,⟨Z703,Z1849,Z2645,Z3425⟩,⟨Z917,(R u121 Z2109 121),Z2798,Z3692⟩⟩,⟨⟨⟨Z87,(R (R Z4000 u27 27) u91 91),Z87,Z87⟩,(R (R Z1234 u84 84) u96 96),Z2342,(R u57 Z3013 57)⟩,⟨(R u12 Z455 12),(R u32 Z1615 32),Z2487,(R u32 Z3268 32)⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),(R u124 Z2678 124),Z3501⟩,⟨Z1028,Z2152,Z2824,Z3754⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4045 u27 27) u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1447,Z2370,(R u57 Z3112 57)⟩,⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z1749,Z2560,Z3304⟩,⟨(R u32 Z778 32),Z1957,(R u101 Z2742 101),Z3608⟩,⟨Z1098,Z2201,Z2881,Z3784⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4135,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1509,Z2392,Z3180⟩,⟨Z628,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2592 u122 122),Z3339⟩,⟨(R u65 Z853 65),Z2055,Z2773,Z3651⟩,⟨Z1129,(R u12 Z2238 12),Z2911,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3961,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 (R u20 Z1193 20) 32),(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z398 1),Z4161,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1562 32),Z2461,Z3245⟩,⟨(R u7 Z719 7),Z1865,Z2650,Z3434⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2126,Z2802,Z3710⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4010,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u121 (R u90 Z1268 90) 121),Z2348,(R u121 Z3036 121)⟩,⟨(R u90 Z483 90),(R u32 (R Z1629 u28 28) 32),(R u57 Z2497 57),Z3278⟩,⟨(R u12 Z759 12),(R u37 Z1910 37),Z2685,Z3509⟩,⟨(R Z1049 u5 5),(R Z2164 u122 122),Z2834,Z3758⟩⟩,⟨⟨⟨Z290,Z4063,Z290,Z290⟩,Z1471,Z2374,(R u121 Z3132 121)⟩,⟨(R u12 Z564 12),Z1753,Z2565,Z3318⟩,⟨(R (R Z807 u76 76) u96 96),Z2025,Z2754,Z3612⟩,⟨Z1103,Z2220,Z2886,Z3791⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4140,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u32 Z1516 32),(R Z2406 u39 39),Z3198⟩,⟨(R Z647 u69 69),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2615,Z3382⟩,⟨(R u20 Z865 20),(R Z2060 u103 103),Z2783,Z3656⟩,⟨(R u7 Z1146 7),(R u124 Z2252 124),(R u57 Z2917 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3971,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 (R u20 Z1199 20) 32),Z2329,(R u121 Z2944 121)⟩,⟨(R u65 Z424 65),(R Z1579 u27 27),Z2465,Z3259⟩,⟨(R u7 Z725 7),Z1869,(R u20 Z2657 20),Z3443⟩,⟨(R u20 Z976 20),Z2138,Z2806,Z3718⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4015,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,(R u121 Z1280 121),Z2359,(R u124 (R u92 Z3096 92) 124)⟩,⟨(R Z488 u76 76),Z1712,(R u121 Z2523 121),(R u124 Z3291 124)⟩,⟨(R u32 (R u12 Z770 12) 32),(R u101 Z1932 101),Z2700,Z3515⟩,⟨Z1060,(R Z2169 u122 122),Z2847,Z3762⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4108,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1496,Z2379,(R u121 Z3142 121)⟩,⟨(R (R u12 Z571 12) u28 28),Z1758,Z2570,Z3323⟩,⟨(R u1 Z814 1),Z2031,Z2764,Z3616⟩,⟨Z1115,Z2224,Z2892,Z3823⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4145,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1534,Z2414,(R Z3207 u122 122)⟩,⟨Z671,Z1831,Z2621,Z3388⟩,⟨(R u20 Z880 20),(R u57 Z2074 57),Z2790,Z3663⟩,⟨(R u71 Z1163 71),Z2260,(R u57 Z2921 57),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1172 71),(R u37 Z2278 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),Z4152,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1545 90),(R Z2432 u103 103),Z3230⟩,⟨Z685,Z1845,Z2642,Z3413⟩,⟨(R u90 Z908 90),(R u121 Z2100 121),Z2795,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1229 u84 84) u96 96),Z2339,Z2999⟩,⟨(R u12 Z444 12),(R u32 Z1608 32),Z2484,Z3264⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),Z2674,Z3458⟩,⟨(R (R u20 Z996 20) u28 28),Z2143,Z2815,Z3733⟩⟩,⟨⟨⟨Z264,(R (R Z4042 u27 27) u91 91),Z264,Z264⟩,(R u92 (R u90 Z1326 90) 92),Z2367,(R u57 Z3106 57)⟩,⟨(R (R Z519 u3 3) u27 27),Z1732,Z2541,Z3298⟩,⟨(R u32 (R u12 Z775 12) 32),(R u101 Z1938 101),(R u101 Z2732 101),Z3534⟩,⟨Z1076,Z2194,Z2860,Z3778⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4132,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 Z1503 32),Z2385,Z3158⟩,⟨Z609,Z1773,(R Z2588 u122 122),Z3333⟩,⟨(R u65 Z843 65),Z2051,Z2770,Z3632⟩,⟨Z1126,(R u12 Z2232 12),Z2908,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 (R u20 Z1187 20) 32),(R u101 Z2310 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z370 71),Z4157,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 Z1555 32),Z2457,Z3234⟩,⟨Z704,Z1850,Z2646,Z3427⟩,⟨(R u20 Z921 20),(R Z2112 u97 97),Z2799,Z3696⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,Z1235,Z2343,(R u124 (R u121 Z3026 121) 124)⟩,⟨(R Z465 u26 26),(R u32 Z1616 32),Z2488,Z3272⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),Z2679,Z3505⟩,⟨Z1032,Z2154,(R Z2830 u39 39),Z3755⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4046 u27 27) u91 91),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1459,Z2371,(R u57 Z3116 57)⟩,⟨(R u12 Z547 12),Z1750,Z2562,(R u124 Z3307 124)⟩,⟨Z788,Z2011,(R u101 Z2745 101),Z3609⟩,⟨Z1099,Z2217,Z2883,Z3786⟩⟩,⟨⟨⟨Z334,Z4136,Z334,Z334⟩,Z1510,Z2394,Z3181⟩,⟨Z631,Z1799,(R Z2593 u122 122),Z3372⟩,⟨(R u65 Z856 65),Z2056,Z2776,Z3652⟩,⟨(R u7 Z1137 7),(R u12 Z2241 12),(R u57 Z2914 57),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3963 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z1194 20),(R u101 Z2320 101),(R u121 Z2941 121)⟩,⟨⟨Z410,Z4163,Z410,Z410⟩,(R u32 Z1563 32),Z2462,Z3247⟩,⟨(R u7 Z720 7),Z1866,(R u20 Z2651 20),Z3436⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2130,Z2803,Z3712⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4011,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R u121 (R u90 Z1270 90) 121),Z2349,(R u121 Z3037 121)⟩,⟨Z484,(R u32 Z1630 32),(R u57 Z2499 57),(R u32 Z3279 32)⟩,⟨(R u32 Z761 32),(R u37 Z1911 37),(R u124 Z2687 124),Z3510⟩,⟨Z1051,(R Z2166 u122 122),Z2837,Z3759⟩⟩,⟨⟨⟨Z292,Z4105,Z292,Z292⟩,Z1473,Z2375,(R u121 Z3136 121)⟩,⟨(R (R u12 Z567 12) u28 28),Z1754,Z2566,Z3319⟩,⟨(R (R Z809 u76 76) u96 96),Z2028,Z2755,Z3613⟩,⟨Z1106,Z2221,Z2887,Z3792⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4141,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1531 90),(R Z2408 u39 39),Z3200⟩,⟨(R Z651 u69 69),Z1818,Z2616,Z3384⟩,⟨(R u20 Z868 20),Z2064,Z2784,Z3658⟩,⟨(R u7 Z1148 7),Z2254,(R u57 Z2918 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 (R u20 Z1200 20) 32),Z2330,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z431 65),Z1594,Z2466,Z3260⟩,⟨(R u71 Z733 71),Z1870,Z2659,Z3449⟩,⟨(R u20 Z982 20),Z2139,Z2807,Z3719⟩⟩,⟨⟨⟨Z247,Z4016,Z247,Z247⟩,(R u92 (R u90 Z1315 90) 92),Z2361,(R u124 (R u92 Z3097 92) 124)⟩,⟨Z493,Z1724,(R u121 Z2525 121),Z3292⟩,⟨(R u12 Z771 12),(R u101 Z1933 101),(R u37 Z2703 37),Z3517⟩,⟨Z1067,Z2170,(R Z2855 u103 103),Z3763⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4109,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1498,Z2380,(R u121 Z3143 121)⟩,⟨(R (R u12 Z572 12) u28 28),(R Z1760 u97 97),Z2573,Z3324⟩,⟨(R u1 Z823 1),(R Z2032 u39 39),Z2765,Z3617⟩,⟨Z1121,Z2225,Z2895,Z3824⟩⟩,⟨⟨⟨Z360,Z4146,Z360,Z360⟩,Z1535,Z2418,(R Z3209 u122 122)⟩,⟨Z675,Z1839,Z2623,Z3390⟩,⟨(R u90 Z895 90),(R u57 Z2076 57),Z2791,Z3665⟩,⟨(R u71 Z1165 71),(R u124 Z2261 124),(R u57 Z2923 57),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1174 71),Z2299,(R u57 Z2929 57)⟩,⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1546,Z2435,Z3231⟩,⟨Z699,Z1846,Z2643,Z3417⟩,⟨(R u90 Z910 90),(R u121 Z2102 121),Z2796,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1230 u84 84) u96 96),Z2340,(R u57 Z3010 57)⟩,⟨(R u12 Z451 12),(R u32 Z1610 32),Z2485,Z3266⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u124 Z2675 124),Z3477⟩,⟨Z1023,Z2145,Z2817,Z3752⟩⟩,⟨⟨⟨Z267,(R (R Z4043 u27 27) u91 91),Z267,Z267⟩,(R u92 (R u90 Z1328 90) 92),Z2368,(R u57 Z3110 57)⟩,⟨Z532,(R Z1734 u33 33),Z2553,(R u124 Z3301 124)⟩,⟨(R u12 Z776 12),(R u101 Z1939 101),(R u101 Z2736 101),Z3589⟩,⟨Z1087,Z2195,Z2862,Z3780⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4133,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1504 32),Z2388,Z3178⟩,⟨(R Z620 u5 5),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2589 u122 122),Z3334⟩,⟨(R u65 Z847 65),Z2053,Z2771,Z3635⟩,⟨Z1127,Z2234,Z2909,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z1189 20),(R u101 Z2311 101),(R u121 Z2938 121)⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,(R u32 Z1556 32),Z2458,Z3235⟩,⟨(R u7 Z710 7),Z1855,Z2647,Z3432⟩,⟨(R u20 Z924 20),Z2117,Z2800,Z3707⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4005,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u57 Z1253 57),Z2345,(R u124 (R u121 Z3027 121) 124)⟩,⟨(R u90 Z472 90),(R u32 (R Z1627 u28 28) 32),(R u57 Z2490 57),(R u32 Z3273 32)⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R u124 Z2681 124),Z3506⟩,⟨Z1034,Z2156,(R Z2832 u39 39),Z3756⟩⟩,⟨⟨⟨Z287,(R (R Z4048 u27 27) u91 91),Z287,Z287⟩,Z1469,Z2372,(R u57 Z3117 57)⟩,⟨(R u12 Z548 12),Z1751,Z2563,(R Z3314 u96 96)⟩,⟨Z799,Z2022,Z2748,Z3610⟩,⟨Z1100,Z2218,Z2884,Z3787⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4138,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u32 Z1514 32),Z2401,Z3182⟩,⟨Z635,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2594,Z3373⟩,⟨Z859,Z2057,Z2780,Z3653⟩,⟨(R u7 Z1143 7),Z2250,(R u57 Z2915 57),Z3835⟩⟩⟩,⟨⟨⟨⟨Z61,Z3964,Z61,Z61⟩,(R u20 Z1195 20),(R u101 Z2322 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),Z4164,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1568,Z2463,Z3252⟩,⟨(R u7 Z722 7),Z1867,Z2653,Z3437⟩,⟨(R u20 Z971 20),Z2135,Z2804,Z3715⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4012,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R u121 (R u90 Z1271 90) 121),Z2356,(R u121 Z3039 121)⟩,⟨(R u90 Z485 90),(R u32 (R Z1631 u28 28) 32),(R u121 Z2516 121),(R u32 Z3280 32)⟩,⟨(R u32 (R u12 Z764 12) 32),(R u37 Z1912 37),(R u124 Z2690 124),Z3512⟩,⟨Z1054,(R Z2167 u122 122),Z2841,Z3760⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,Z1476,Z2377,(R u121 Z3137 121)⟩,⟨(R (R u12 Z569 12) u28 28),Z1755,Z2567,Z3321⟩,⟨(R (R Z810 u76 76) u96 96),Z2029,Z2758,Z3614⟩,⟨Z1109,Z2222,Z2888,Z3816⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4142,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1532 90),Z2409,(R Z3205 u122 122)⟩,⟨Z652,Z1819,Z2618,Z3385⟩,⟨(R u20 Z876 20),(R u57 Z2067 57),Z2786,Z3660⟩,⟨(R u7 Z1149 7),(R u124 Z2255 124),(R u57 Z2919 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1202 32),Z2332,(R u57 Z2951 57)⟩,⟨Z436,Z1595,Z2468,Z3261⟩,⟨(R u71 Z736 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u20 Z2660 20),Z3451⟩,⟨(R (R u20 Z992 20) u28 28),Z2140,Z2808,Z3721⟩⟩,⟨⟨⟨Z258,(R (R Z4034 u27 27) u91 91),Z258,Z258⟩,(R u92 (R u90 Z1316 90) 92),Z2362,(R u124 (R u92 Z3098 92) 124)⟩,⟨(R u12 Z494 12),Z1726,(R u121 Z2529 121),Z3293⟩,⟨(R u32 Z772 32),(R u101 Z1934 101),(R u37 Z2712 37),Z3524⟩,⟨(R Z1070 u69 69),Z2188,(R Z2856 u103 103),Z3764⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4110,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1499,Z2381,(R u121 Z3144 121)⟩,⟨Z599,(R Z1761 u97 97),Z2579,Z3325⟩,⟨(R u1 Z830 1),(R Z2033 u39 39),Z2766,Z3618⟩,⟨Z1123,(R u12 Z2227 12),Z2899,Z3826⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4147,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1536,Z2420,(R Z3210 u122 122)⟩,⟨Z678,Z1842,Z2626,Z3395⟩,⟨Z897,(R u57 Z2080 57),Z2792,Z3666⟩,⟨(R u71 Z1167 71),(R u124 Z2263 124),(R u57 Z2924 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1175 71),(R u101 Z2304 101),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z368 71),Z4154,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1550 u96 96),Z2437,Z3232⟩,⟨Z701,Z1847,Z2644,Z3424⟩,⟨(R Z913 u84 84),(R u121 Z2106 121),Z2797,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1233 u84 84) u96 96),Z2341,(R u57 Z3011 57)⟩,⟨(R u12 Z453 12),(R u32 Z1614 32),Z2486,Z3267⟩,⟨(R u71 Z746 71),Z1905,Z2676,Z3500⟩,⟨Z1024,Z2150,Z2821,Z3753⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4044 u27 27) u91 91),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u90 Z1339 90) u122 122),Z2369,(R u57 Z3111 57)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z1735 u33 33),Z2559,(R u124 Z3302 124)⟩,⟨(R u32 (R u12 Z777 12) 32),(R u101 Z1940 101),(R u101 Z2738 101),Z3593⟩,⟨Z1097,Z2197,Z2871,Z3783⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4134,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1508,Z2389,Z3179⟩,⟨(R Z621 u5 5),(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2591 u122 122),Z3335⟩,⟨(R u65 Z849 65),Z2054,Z2772,Z3645⟩,⟨Z1128,(R u12 Z2236 12),Z2910,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1191 32),(R u101 Z2313 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4160,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1557 32),Z2460,Z3236⟩,⟨(R u7 Z713 7),Z1864,Z2648,Z3433⟩,⟨(R (R Z943 u3 3) u27 27),Z2124,Z2801,Z3708⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4009,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u57 Z1254 57),Z2346,(R u124 (R u121 Z3028 121) 124)⟩,⟨(R u90 Z476 90),(R u32 (R Z1628 u28 28) 32),(R u57 Z2493 57),(R u32 Z3274 32)⟩,⟨Z758,(R u37 Z1909 37),(R u124 Z2684 124),Z3508⟩,⟨(R Z1046 u5 5),Z2161,Z2833,Z3757⟩⟩,⟨⟨⟨Z289,(R (R Z4049 u27 27) u91 91),Z289,Z289⟩,Z1470,Z2373,(R u57 Z3118 57)⟩,⟨(R u12 Z557 12),Z1752,Z2564,Z3317⟩,⟨(R (R Z805 u76 76) u96 96),Z2023,Z2753,Z3611⟩,⟨Z1102,Z2219,Z2885,Z3789⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4139,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u32 Z1515 32),(R Z2404 u39 39),Z3184⟩,⟨Z644,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2613,Z3380⟩,⟨Z864,(R Z2058 u103 103),Z2781,Z3654⟩,⟨(R u7 Z1145 7),Z2251,(R u57 Z2916 57),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1197 32),Z2325,(R u121 Z2943 121)⟩,⟨(R u65 Z418 65),Z1569,Z2464,Z3258⟩,⟨(R u7 Z723 7),Z1868,(R u20 Z2654 20),Z3439⟩,⟨(R u20 Z973 20),Z2136,Z2805,Z3716⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4013,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,(R u121 Z1279 121),Z2358,(R u124 (R u92 Z3085 92) 124)⟩,⟨(R u90 Z486 90),(R u32 (R Z1632 u28 28) 32),(R u121 Z2519 121),(R u32 Z3284 32)⟩,⟨(R u32 Z768 32),(R u37 Z1915 37),(R Z2696 u84 84),Z3514⟩,⟨Z1058,(R Z2168 u122 122),Z2843,Z3761⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1495,Z2378,(R u121 Z3138 121)⟩,⟨(R (R u12 Z570 12) u28 28),Z1756,Z2568,Z3322⟩,⟨Z811,Z2030,Z2762,Z3615⟩,⟨Z1112,Z2223,Z2891,Z3820⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4143,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u90 Z1533 90),Z2411,(R Z3206 u122 122)⟩,⟨Z664,Z1824,Z2620,Z3386⟩,⟨(R u20 Z877 20),(R u57 Z2070 57),Z2788,Z3661⟩,⟨(R u71 Z1161 71),(R u124 Z2257 124),(R u57 Z2920 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1212,Z2333,(R u57 Z2952 57)⟩,⟨Z440,(R (R Z1600 u91 91) u96 96),Z2482,Z3262⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R u20 Z2663 20),Z3452⟩,⟨(R (R u20 Z994 20) u28 28),Z2141,Z2811,Z3722⟩⟩,⟨⟨⟨Z259,(R (R Z4038 u27 27) u91 91),Z259,Z259⟩,(R u92 (R u90 Z1317 90) 92),Z2365,(R u124 (R Z3099 u122 122) 124)⟩,⟨(R u12 Z497 12),Z1728,(R u121 Z2532 121),(R u124 Z3295 124)⟩,⟨Z773,(R u101 Z1936 101),(R u37 Z2716 37),Z3528⟩,⟨(R Z1072 u69 69),Z2191,(R Z2858 u103 103),Z3775⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4112,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1500,Z2382,(R u121 Z3149 121)⟩,⟨Z602,(R Z1763 u97 97),Z2583,Z3327⟩,⟨Z833,(R Z2034 u39 39),Z2767,Z3619⟩,⟨Z1124,Z2228,Z2906,Z3827⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4149,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u90 Z1543 90),Z2427,Z3211⟩,⟨Z679,Z1843,Z2632,Z3397⟩,⟨(R u90 Z899 90),(R u121 Z2093 121),Z2793,Z3668⟩,⟨(R u71 Z1169 71),(R u124 Z2266 124),(R u57 Z2925 57),Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
