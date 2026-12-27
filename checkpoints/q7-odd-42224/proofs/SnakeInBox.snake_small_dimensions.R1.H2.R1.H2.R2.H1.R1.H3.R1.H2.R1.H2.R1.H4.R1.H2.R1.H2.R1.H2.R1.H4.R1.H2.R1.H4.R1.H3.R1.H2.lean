import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 59926403964941) (lf 103367511432038939215052822) (lf 1007735)) (node (node (lf 1187975) (lf 117658213859356) (lf 1187975) (lf 1187975)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 2072701)) (node (node (lf 32437673631771) (lf 15033172035) (lf 32437673631771) (lf 32437673631771)) (lf 125907840344261) (lf 9003074085041039229124) (lf 3244301)) (node (node (lf 3422871587) (lf 138553901154406) (lf 3422871587) (lf 3422871587)) (lf 15906480325) (lf 68726792478821) (lf 3408201))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 66526426882073) (lf 2023651)) (node (node (lf 14026940553) (lf 15301640232) (lf 14026940553) (lf 14026940553)) (lf 68723570860061) (lf 140202833862875) (lf 140204578693311)) (node (node (lf 85837127663781805736280084) (lf 123158724870216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 127008023060679) (lf 9076870068535266394278) (lf 3522841)) (node (lf 11611185315) (lf 101553901350691461298487312) (lf 130307900350637) (lf 3391829))) (node (node (node (lf 1122439) (lf 16107044871) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 123159866687688) (lf 16443547861)) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (lf 35738356244527) (lf 1013431976714698912) (lf 8523620417)) (node (node (lf 4228112411) (lf 1695864) (lf 4228112411) (lf 4228112411)) (lf 119311039013063) (lf 66528037642341) (lf 3424553)) (node (lf 15503581351) (lf 5839151123) (lf 62129856897071) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 14362001432) (lf 24740957888517) (lf 24740957888517)) (lf 1548437) (lf 68725718605909) (lf 13872496543863466164312)) (node (node (lf 47830433718291) (lf 647232) (lf 47830433718291) (lf 47830433718291)) (lf 680003) (lf 8634112179769926238370) (lf 3252619)) (node (node (lf 35736342749213) (lf 14362280022) (lf 35736342749213) (lf 35736342749213)) (lf 1794253) (lf 131957033582792) (lf 3350935)) (node (lf 58827831894059) (lf 121510599237843) (lf 1974385) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 90673421238059478307651620) (lf 9076798002144061571222) (lf 1007715)) (node (node (lf 1433735) (lf 131951865233436) (lf 1433735) (lf 1433735)) (lf 105016045559963) (lf 139103322218653) (lf 139105067049149)) (node (node (lf 10404368998033204142098) (lf 15436636262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125907571875973) (lf 9003074083391570215076) (lf 3260687)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (lf 15906480269) (lf 62129722662989) (lf 3539273))) (node (node (node (lf 13221568645) (lf 1597575) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 66526426865737) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 16912449576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570745373) (lf 140202699612319) (lf 1148555360443678910)) (node (node (lf 121506840682651) (lf 13422755912) (lf 121506840682651) (lf 121506840682651)) (lf 1646665) (lf 9076870067985174806694) (lf 3391773)) (node (lf 15369347237) (lf 123709085556881) (lf 132507057823917) (lf 3539285))) (node (node (node (lf 1122313) (lf 16912449543) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 8523817079)) (node (node (lf 15944596496389) (lf 12482773050) (lf 15944596496389) (lf 15944596496389)) (lf 12819325103) (lf 6913040483) (lf 8389533793)) (node (node (lf 10805829787) (lf 17047347326) (lf 10805829787) (lf 10805829787)) (lf 128107668906121) (lf 66527500738601) (lf 3244331)) (node (lf 57727112224777) (lf 14698602707) (lf 110621361578709332299202606) (lf 3457381))) (node (node (node (lf 86321394720901) (lf 16107044888) (lf 86321394720901) (lf 86321394720901)) (lf 12684927125) (lf 68725718556749) (lf 8523833403)) (node (node (lf 14429642899) (lf 15033172032) (lf 14429642899) (lf 14429642899)) (lf 1728707) (lf 59930162274341) (lf 3350935)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 1925339) (lf 109412288176133265261609002) (lf 3473729)) (node (lf 102815948431523) (lf 9003002018649834406084) (lf 132507192107217) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 1777753) (lf 811059)) (node (node (lf 1140957193) (lf 524328) (lf 1140957193) (lf 1140957193)) (lf 1126003273486385306) (lf 139103053652125) (lf 1139548161054572732)) (node (node (lf 102814874558611) (lf 1597560) (lf 102814874558611) (lf 102814874558611)) (lf 7822338331541218279556) (lf 108203214782563847118798886) (lf 3211543)) (node (lf 1351717) (lf 778319) (lf 68726792429613) (lf 3260747))) (node (node (node (lf 11074183301) (lf 1695879) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 53332287234073) (lf 8121131109)) (node (node (lf 1812127763) (lf 13087637548) (lf 1812127763) (lf 1812127763)) (lf 103916399599773) (lf 1843297) (lf 9408965512754617893054)) (node (node (lf 6936696433977169445004) (lf 14228774996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 57729259970569) (lf 57731273498697) (lf 3359011)) (node (lf 1368103) (lf 132505178546321) (lf 139104127590605) (lf 3490135))) (node (node (node (lf 40134926082057) (lf 10469212184) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 14832853147) (lf 8523800663)) (node (node (lf 10537312403) (lf 123157785346106) (lf 10537312403) (lf 10537312403)) (lf 17114325151) (lf 6913024035) (lf 8121098305)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 8560262138234951729288) (lf 62129453998121) (lf 3522861)) (node (lf 10920940888539839889416) (lf 1744981) (lf 140203907735783) (lf 3408231))) (node (node (node (lf 95118293049477) (lf 10469310492) (lf 95118293049477) (lf 95118293049477)) (lf 1368215) (lf 105181121531399715726917660) (lf 16980599019)) (node (node (lf 13745439023113) (lf 983104) (lf 13745439023113) (lf 13745439023113)) (lf 55531042054213) (lf 107598678058756990325784612) (lf 3514795)) (node (node (lf 123705863954589) (lf 139653010145376) (lf 123705863954589) (lf 123705863954589)) (lf 6241755205) (lf 15906726059) (lf 3178821)) (node (lf 129205167022243) (lf 9003002017000365523092) (lf 1085498367919390896) (lf 3391859)))) (node (node (node (node (lf 872488965) (lf 196615) (lf 872488965) (lf 872488965)) (lf 8707709976289488437388) (lf 66526963769431) (lf 2056437)) (node (node (lf 11879456909) (lf 1695784) (lf 11879456909) (lf 11879456909)) (lf 35738222026781) (lf 52232909938719) (lf 2089087)) (node (node (lf 981871590655615122) (lf 17047249022) (lf 981871590655615122) (lf 981871590655615122)) (lf 56630687899719) (lf 131407277777063) (lf 3408153)) (node (lf 24741763391493) (lf 1827023) (lf 132507057873125) (lf 3211601))) (node (node (node (lf 73735) (lf 15033491552) (lf 73735) (lf 73735)) (lf 16040452267) (lf 119311441764553) (lf 7852564565)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (lf 16980091037) (lf 123710025179297) (lf 8523817073)) (node (node (lf 8117414155484147122316) (lf 15302516836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 99135754527527676485861384) (lf 62129454243881) (lf 3309863)) (node (lf 10846892702916925472774) (lf 5839167571) (lf 8855504637150434525356) (lf 3277149))) (node (node (node (lf 109960357789828) (lf 1597464) (lf 109960357789828) (lf 109960357789828)) (lf 97318457409680) (lf 14698569883) (lf 2089207)) (node (node (lf 14295474325) (lf 139650460008506) (lf 14295474325) (lf 14295474325)) (lf 4362592289) (lf 15369789603) (lf 3187075)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 745551) (lf 132506789404873) (lf 3391803)) (node (lf 32438747504683) (lf 102762089264516544363790356) (lf 140203773485231) (lf 3359083))) (node (node (node (lf 647185) (lf 13087506460) (lf 647185) (lf 647185)) (lf 34638576115739) (lf 139103053766869) (lf 17114816731)) (node (node (lf 10330573011789929414664) (lf 13423370312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 97926090784102505085681668) (lf 130307497681093) (lf 3211529)) (node (node (lf 123156108132496) (lf 138553766936676) (lf 123156108132496) (lf 123156108132496)) (lf 14027432133) (lf 16846250155) (lf 3211591)) (node (lf 1053944578930204834) (lf 103367511432038939215151174) (lf 1007733) (lf 3424633))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055082509) (lf 122609976631495) (lf 974947)) (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (lf 94905178124558541550600218) (lf 123709890928797) (lf 8389501021)) (node (node (lf 32437539397651) (lf 15033983072) (lf 32437539397651) (lf 32437539397651)) (lf 112713432342661) (lf 9003074085041039229092) (lf 3162383)) (node (node (lf 87650737709102135901454371) (lf 139653412798566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13758931085) (lf 59930565189677) (lf 3424585))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 3154468903) (lf 53332287332425) (lf 2023635)) (node (node (lf 11879587985) (lf 15435874344) (lf 11879587985) (lf 11879587985)) (lf 35738221912093) (lf 140202833862871) (lf 140204310388927)) (node (node (lf 85837127663781805736280076) (lf 125357748158536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3244315)) (node (lf 125905692565667) (lf 123709085556937) (lf 139104127639725) (lf 3424597))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (lf 26941189365801) (lf 123159866671304) (lf 2007269)) (node (node (lf 15944596496403) (lf 11543707692) (lf 15944596496403) (lf 15944596496403)) (lf 35738356244511) (lf 1013431976446263456) (lf 8389599345)) (node (node (lf 4228112407) (lf 16912449615) (lf 4228112407) (lf 4228112407)) (lf 128107668906183) (lf 62129454227529) (lf 3457321)) (node (lf 1035923583015338118) (lf 14430150867) (lf 69826438324271) (lf 3375461))) (node (node (node (lf 42334217805837) (lf 15033171992) (lf 42334217805837) (lf 42334217805837)) (lf 2007229) (lf 51133398294557) (lf 2056315)) (node (node (lf 47830836387863) (lf 1695808) (lf 47830836387863) (lf 47830836387863)) (lf 811075) (lf 1876069) (lf 3260675)) (node (node (lf 35736342749209) (lf 138552827412566) (lf 35736342749209) (lf 35736342749209)) (lf 1925325) (lf 1925227) (lf 3375425)) (node (lf 10994736874783114616866) (lf 119311307530437) (lf 62129856946257) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 90673421238059478307651596) (lf 9076770979996205891734) (lf 1007699)) (node (node (lf 1433759) (lf 10469965852) (lf 1433759) (lf 1433759)) (lf 855787295844155546) (lf 139103053717709) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 16107044931) (lf 87421711769747) (lf 87421711769747)) (lf 125908377247941) (lf 9003074085041038983332) (lf 3293455)) (node (node (lf 15235080355) (lf 16912449656) (lf 15235080355) (lf 15235080355)) (lf 8707854109071898083468) (lf 62129722662957) (lf 3162443))) (node (node (node (lf 10000375941) (lf 13422362631) (lf 10000375941) (lf 10000375941)) (lf 91277957943850287122169894) (lf 48933972287513) (lf 1126035163149254866)) (node (node (lf 1204243) (lf 17046683688) (lf 1204243) (lf 1204243)) (lf 12685107373) (lf 140202699579551) (lf 1148555360443547838)) (node (node (lf 103914386186389) (lf 138551887888456) (lf 103914386186389) (lf 103914386186389)) (lf 57729259987013) (lf 1908841) (lf 3440925)) (node (lf 125905692565637) (lf 132505178579089) (lf 139104396091597) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 16912539772) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 14967087323) (lf 8121147495)) (node (node (lf 46731190542357) (lf 13893058618) (lf 46731190542357) (lf 46731190542357)) (lf 12819325087) (lf 7181475939) (lf 8389533761)) (node (node (lf 10805829783) (lf 117661971955796) (lf 10805829783) (lf 10805829783)) (lf 8560262142083443769540) (lf 57731139051561) (lf 3375405)) (node (lf 57727649128457) (lf 14430134419) (lf 110621361574202983892762670) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 983064) (lf 95118293082253) (lf 95118293082253)) (lf 134153036398740) (lf 51132995575837) (lf 8255266875)) (node (node (lf 14429708439) (lf 15301640256) (lf 14429708439) (lf 14429708439)) (lf 1859779) (lf 107598678076773038304280644) (lf 3416479)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 1053962173398220994) (lf 16040960235) (lf 3506497)) (node (lf 129204227498147) (lf 8117540287063797563540) (lf 132507192074417) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 8707655931444491223180) (lf 48934106603593) (lf 679987)) (node (node (lf 3288473609) (lf 1597480) (lf 3288473609) (lf 3288473609)) (lf 1126004372998013082) (lf 8265136760400524181660) (lf 1139548160517701820)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 8412634141899923931268) (lf 108202919607636519910162470) (lf 3227927)) (node (lf 24741763391523) (lf 909391) (lf 59930162339885) (lf 3293515))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 66526963769369) (lf 8121131093)) (node (node (lf 82814444134824463330082835) (lf 109962706092076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100906021021) (lf 123710025212121) (lf 8523849849)) (node (node (lf 8117288054694580748428) (lf 14362001487) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3457315)) (node (lf 56627600613411) (lf 132506252353681) (lf 139104127590573) (lf 3539287))) (node (node (node (lf 79791760533807327459983364) (lf 327704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446953) (lf 14967070931) (lf 7986798679)) (node (node (lf 14295408787) (lf 131953878499386) (lf 14295408787) (lf 14295408787)) (lf 1144019321196232862) (lf 7181459491) (lf 8120967233)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (lf 8560262142083443769480) (lf 66527500509225) (lf 3440943)) (node (lf 10920940892388331929608) (lf 51132995625029) (lf 132507192058031) (lf 3457383))) (node (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (lf 12819161239) (lf 123709890978005) (lf 16980599003)) (node (node (lf 18143619768329) (lf 16912449600) (lf 18143619768329) (lf 18143619768329)) (lf 55530236715013) (lf 107598678076771388835266596) (lf 3547567)) (node (node (lf 123705863938193) (lf 126459138850916) (lf 123705863938193) (lf 123705863938193)) (lf 7315497029) (lf 16040943843) (lf 3227973)) (node (lf 837765199746654370) (lf 9003002018649834291348) (lf 1085498367650955440) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 1105944) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 53332287348761) (lf 2007267)) (node (node (lf 14026940557) (lf 14227767336) (lf 14026940557) (lf 14026940557)) (lf 68723839311931) (lf 105784551419033653416149022) (lf 115457101795695841518534718)) (node (node (lf 981886983952621714) (lf 13422420040) (lf 981886983952621714) (lf 981886983952621714)) (lf 98530627489893313900199942) (lf 131407143526599) (lf 3424537)) (node (lf 55528357437477) (lf 1958095) (lf 139104396091627) (lf 3244369))) (node (node (node (lf 188423) (lf 15301640199) (lf 188423) (lf 188423)) (lf 12819226791) (lf 123709622509769) (lf 16980549861)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (lf 139100905906333) (lf 123709622460577) (lf 8523817057)) (node (node (lf 8117414157133615890572) (lf 16107044943) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 114912455614661) (lf 66527500755017) (lf 3326247)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 9298240007368015970476) (lf 3211615))) (node (node (node (lf 109960827576454) (lf 13422362648) (lf 109960827576454) (lf 109960827576454)) (lf 3959840803) (lf 16846119067) (lf 16577781975)) (node (node (lf 14295408773) (lf 548928) (lf 14295408773) (lf 14295408773)) (lf 11806208975238779502624) (lf 15772475619) (lf 3195139)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 876623) (lf 132506789388489) (lf 3440955)) (node (lf 32438613270563) (lf 102762974726248130400632852) (lf 140203773452463) (lf 3391851))) (node (node (node (lf 647199) (lf 109961632350236) (lf 647199) (lf 647199)) (lf 67624193450011) (lf 121510733455517) (lf 17114816699)) (node (node (lf 10330573015638421454856) (lf 1597519) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 97926681079912863791333380) (lf 125909316706469) (lf 3227913)) (node (node (lf 123156108116112) (lf 139653278580836) (lf 123156108116112) (lf 123156108116112)) (lf 14832771277) (lf 9224444023324234498218) (lf 3227975)) (node (lf 1053944579064422562) (lf 103366625961301253300994070) (lf 958563) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 59926672416805) (lf 9076798002144061571270) (lf 974931)) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 94905178115550791936065562) (lf 139103322218701) (lf 114852565098911132447113276)) (node (node (lf 50031738724379) (lf 15301640259) (lf 50031738724379) (lf 50031738724379)) (lf 125908377215173) (lf 8707908163813707907236) (lf 3211535)) (node (node (lf 11476967587) (lf 16107110512) (lf 11476967587) (lf 11476967587)) (lf 15906611405) (lf 68726792478765) (lf 3457353))) (node (node (node (lf 10000343173) (lf 524295) (lf 10000343173) (lf 10000343173)) (lf 7449468971) (lf 66526963769429) (lf 2056419)) (node (node (lf 14027071633) (lf 16107044904) (lf 14027071633) (lf 14027071633)) (lf 68723839311917) (lf 140202833862815) (lf 140203773386943)) (node (node (lf 85837127663781805736230924) (lf 126457259802696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3277083)) (node (lf 15369281699) (lf 132505178579145) (lf 139104396091621) (lf 3473749))) (node (node (node (lf 1368199) (lf 983047) (lf 1368199) (lf 1368199)) (lf 35737416622125) (lf 1794139) (lf 2007253)) (node (node (lf 46730922074131) (lf 138550008840236) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956091) (lf 1013430876934635680) (lf 8389599329)) (node (node (lf 6375596055) (lf 16913129596) (lf 6375596055) (lf 6375596055)) (lf 128106595147913) (lf 62129454227497) (lf 3506473)) (node (lf 26940786663433) (lf 14698586323) (lf 69826438291503) (lf 3391845))) (node (node (node (lf 9887797112474236461060) (lf 15301640216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1351829) (lf 68725718605853) (lf 8389615707)) (node (node (lf 10256777031044682629126) (lf 14227767360) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1614019) (lf 59930430971973) (lf 3285391)) (node (node (lf 18143888220177) (lf 139652339056726) (lf 18143888220177) (lf 18143888220177)) (lf 1794243) (lf 7315742763) (lf 3408193)) (node (lf 96218878664867) (lf 121510330785989) (lf 111225344864161882050265136) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 90673421238059478307602444) (lf 9076798002144061472918) (lf 1007667)) (node (node (lf 927837191354318982) (lf 138548935098396) (lf 927837191354318982) (lf 927837191354318982)) (lf 1126004373065261226) (lf 121510330736797) (lf 1139548161054703836)) (node (node (lf 102815008792731) (lf 16107724912) (lf 102815008792731) (lf 102815008792731)) (lf 117111747289221) (lf 1892455) (lf 3326223)) (node (node (lf 15235113123) (lf 17046683768) (lf 15235113123) (lf 15235113123)) (lf 663631) (lf 68727060930605) (lf 3195211))) (node (node (node (lf 11074117765) (lf 13422878792) (lf 11074117765) (lf 11074117765)) (lf 11879702699) (lf 66526426865689) (lf 2007157)) (node (node (lf 1543675923) (lf 102266124582956) (lf 1543675923) (lf 1543675923)) (lf 12685107357) (lf 8265145767599913156766) (lf 1148555359906676926)) (node (node (lf 103914386186381) (lf 139651399532616) (lf 103914386186381) (lf 103914386186381)) (lf 40136939708425) (lf 62129454243941) (lf 3490077)) (node (lf 15369281669) (lf 132506252353737) (lf 139104396091565) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 17046683655) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672361) (lf 14832853203) (lf 8121147479)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 17114325179) (lf 6778806307) (lf 8389402689)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 7969930299079227113608) (lf 66528037642313) (lf 3391789)) (node (lf 10920688686960707141640) (lf 14698569875) (lf 132507192090855) (lf 3539301))) (node (node (node (lf 112710479126669) (lf 16912449560) (lf 112710479126669) (lf 112710479126669)) (lf 1564839) (lf 68725718556701) (lf 8255135803)) (node (node (lf 963857191810515078) (lf 15435874368) (lf 963857191810515078) (lf 963857191810515078)) (lf 1613893) (lf 107598678076773038304280612) (lf 3449251)) (node (node (lf 35736342700049) (lf 15033368672) (lf 35736342700049) (lf 35736342700049)) (lf 1679437) (lf 15906726115) (lf 3522881)) (node (lf 129205167038635) (lf 9003002018649834406036) (lf 1085498367919587536) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 8707709976289488486540) (lf 66526426882133) (lf 111830139851395718072385586)) (node (node (lf 5435957257) (lf 13422362664) (lf 5435957257) (lf 5435957257)) (lf 1548349) (lf 9298154428528259072156) (lf 9335178535360133824700)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 8412670172895966150788) (lf 108203214755541699262988326) (lf 3277079)) (node (lf 55528088969251) (lf 1712335) (lf 68726792233005) (lf 3342667))) (node (node (node (lf 13221798021) (lf 14362001415) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 66526426767385) (lf 8389566565)) (node (node (lf 10134659219) (lf 11543371820) (lf 10134659219) (lf 10134659219)) (lf 12684992669) (lf 123710025212113) (lf 8523849841)) (node (node (lf 8117414157133615939732) (lf 15033172047) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 99135754527523827993837576) (lf 66528037642343) (lf 3211559)) (node (lf 56628003282983) (lf 8855378520966094717072) (lf 130307497500845) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 11543085080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849709) (lf 16846151899) (lf 17114783975)) (node (node (lf 10537312389) (lf 12483231802) (lf 10537312389) (lf 10537312389)) (lf 4362592317) (lf 15504023779) (lf 7584096321)) (node (node (lf 14966579355) (lf 14228062292) (lf 14966579355) (lf 14966579355)) (lf 8560262142083443753096) (lf 132506789404901) (lf 3457327)) (node (lf 10920940892388331913224) (lf 46734814781461) (lf 140203907735727) (lf 3506535))) (node (node (node (lf 774704907479523460) (lf 102265050841116) (lf 774704907479523460) (lf 774704907479523460)) (lf 135252682260630) (lf 139103322218715) (lf 16980598971)) (node (node (lf 18143619751945) (lf 17046683712) (lf 18143619751945) (lf 18143619751945)) (lf 55531042086981) (lf 107598678076773038304034852) (lf 3383707)) (node (node (lf 88521290514576) (lf 131956697071716) (lf 88521290514576) (lf 88521290514576)) (lf 5167947789) (lf 16040943787) (lf 3293509)) (node (lf 1053937981860438178) (lf 1761367) (lf 1085497268139327664) (lf 3375481)))) (node (node (node (node (lf 4630618117) (lf 10470088732) (lf 4630618117) (lf 4630618117)) (lf 3288719403) (lf 66526426882121) (lf 2007251)) (node (node (lf 10805715081) (lf 14362001448) (lf 10805715081) (lf 10805715081)) (lf 33539064438813) (lf 105785658228184424395685918) (lf 140204578824415)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3473689)) (node (lf 55528088969221) (lf 1712209) (lf 132507057873069) (lf 3342673))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (lf 16040452263) (lf 123709622493385) (lf 16980549845)) (node (node (lf 14161240211) (lf 123156845821996) (lf 14161240211) (lf 14161240211)) (lf 1135011022429847708) (lf 1013431976714764496) (lf 8523817025)) (node (node (lf 4228128799) (lf 16107823216) (lf 4228128799) (lf 4228128799)) (lf 119310502125765) (lf 66527500754985) (lf 3375401)) (node (lf 11745419427) (lf 5704933395) (lf 9298226494919463764140) (lf 3277151))) (node (node (node (lf 1155085) (lf 647192) (lf 1155085) (lf 1155085)) (lf 3959840787) (lf 9224371956933029675162) (lf 2023655)) (node (node (lf 954848892909928580) (lf 1597504) (lf 954848892909928580) (lf 954848892909928580)) (lf 565315) (lf 15504007331) (lf 3219847)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 12175328519692063703106) (lf 131957033582820) (lf 3506491)) (node (lf 58827831877675) (lf 102762974708232082422267924) (lf 8855513644349823500462) (lf 3506539))) (node (node (node (lf 647215) (lf 13892812828) (lf 647215) (lf 647215)) (lf 94902964506261946789871642) (lf 139103053766813) (lf 16846250171)) (node (node (lf 10330573015638421438472) (lf 14228676692) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 97926681115943859833552900) (lf 128108474179749) (lf 3178765)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 15906513101) (lf 1941613) (lf 3342663)) (node (lf 1417261) (lf 103367511432038939215151126) (lf 958547) (lf 3473785))))) (node (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 59926672416781) (lf 8191327264458147414166) (lf 974899)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (lf 105016045559979) (lf 123709890863261) (lf 139105067180221)) (node (node (lf 10404224882845128286226) (lf 15302418532) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 117111478853765) (lf 9003056068993060733092) (lf 3244303)) (node (node (lf 15235063971) (lf 138554572243056) (lf 15235063971) (lf 15235063971)) (lf 14832738445) (lf 68727060930661) (lf 3490121))) (node (node (node (lf 11074084997) (lf 1105984) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 53332287332377) (lf 2056403)) (node (node (lf 14027202705) (lf 983080) (lf 14027202705) (lf 14027202705)) (lf 68723839311901) (lf 140202699612375) (lf 1148555360443678942)) (node (node (lf 103914654638235) (lf 131954818023496) (lf 103914654638235) (lf 103914654638235)) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3375389)) (node (lf 11611185285) (lf 132506252353741) (lf 132507057823949) (lf 3490133))) (node (node (node (lf 1630343) (lf 1106040) (lf 1630343) (lf 1630343)) (lf 35737416622121) (lf 6376104027) (lf 2023543)) (node (node (lf 46731190509587) (lf 139649520484396) (lf 46731190509587) (lf 46731190509587)) (lf 69823216705583) (lf 1859683) (lf 8389599297)) (node (node (lf 6375858207) (lf 17046683727) (lf 6375858207) (lf 6375858207)) (lf 128107668906181) (lf 66527500738633) (lf 3522857)) (node (lf 57727649128487) (lf 14295916691) (lf 110621361578709332567638062) (lf 3424613))) (node (node (node (lf 9887797121270329483268) (lf 15435874328) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 2007205) (lf 53332555767837) (lf 8389615675)) (node (node (lf 10671546515) (lf 14362001472) (lf 10671546515) (lf 10671546515)) (lf 1630403) (lf 64328745918501) (lf 3326211)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (lf 1925315) (lf 7449960491) (lf 3440961)) (node (lf 102816082665643) (lf 121510330671253) (lf 132507192107241) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 103915728511147) (lf 9076798001593970114710) (lf 811091)) (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 1126004373065261210) (lf 139103053717661) (lf 1139548161054703804)) (node (node (lf 120407194837147) (lf 983107) (lf 120407194837147) (lf 120407194837147)) (lf 125908377182341) (lf 108203214782563847118798918) (lf 3391763)) (node (node (lf 1017906985415508131) (lf 139654889193596) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 647239) (lf 68726792429645) (lf 3244363))) (node (node (node (lf 13221601413) (lf 1105999) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 66526963769417) (lf 8389599349)) (node (node (lf 1812111379) (lf 11543248940) (lf 1812111379) (lf 1812111379)) (lf 16980091067) (lf 9371950412022486253726) (lf 1148553160883421374)) (node (node (lf 121508719763613) (lf 14227767375) (lf 121508719763613) (lf 121508719763613)) (lf 57729259986953) (lf 66527500755045) (lf 3522845)) (node (lf 1026915284114751620) (lf 123709085524113) (lf 132507057627309) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 17046757502) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 16846135515) (lf 8523800679)) (node (node (lf 46731190509573) (lf 117660227125306) (lf 46731190509573) (lf 46731190509573)) (lf 17114325167) (lf 7181492323) (lf 8121098337)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 8560226109437932765320) (lf 66528037642281) (lf 3440941)) (node (lf 10920940892388331929636) (lf 8043744303020015894674) (lf 140203907735787) (lf 3359079))) (node (node (node (lf 112711552868493) (lf 17046683672) (lf 112711552868493) (lf 112711552868493)) (lf 1564823) (lf 68725718491165) (lf 17114833147)) (node (node (lf 18143619768341) (lf 16107044928) (lf 18143619768341) (lf 18143619768341)) (lf 55530505183301) (lf 107598382910851810972958756) (lf 3482023)) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (lf 5436448837) (lf 16846266603) (lf 3547567)) (node (lf 102816082649251) (lf 9002984002601856041108) (lf 1085498367919587504) (lf 3359091)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709974640019669132) (lf 48934106603545) (lf 2023669)) (node (node (lf 10805715085) (lf 647208) (lf 10805715085) (lf 10805715085)) (lf 35738222026797) (lf 1826911) (lf 1139544861982818492)) (node (node (lf 837756402579759250) (lf 17046683715) (lf 837756402579759250) (lf 837756402579759250)) (lf 1630279) (lf 108203214782563297027211302) (lf 3375385)) (node (lf 55528357404707) (lf 1695943) (lf 110016824881924623630434348) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 14362402902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226795) (lf 123709622509781) (lf 8389566549)) (node (node (lf 10403094675) (lf 13892943916) (lf 10403094675) (lf 10403094675)) (lf 16980091053) (lf 123710025179345) (lf 8523849793)) (node (node (lf 8117414157133615939724) (lf 15301640271) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3227943)) (node (lf 56628003266595) (lf 1728595) (lf 139104127393965) (lf 3490139))) (node (node (node (lf 79174032212100) (lf 524312) (lf 79174032212100) (lf 79174032212100)) (lf 132503030833297) (lf 14967070875) (lf 17114783959)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 4362592305) (lf 15772459235) (lf 3162371)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 647245) (lf 128108608659657) (lf 3359035)) (node (lf 1400875) (lf 102762974726248130400632900) (lf 140203773485287) (lf 3539303))) (node (node (node (lf 253969) (lf 10469507100) (lf 253969) (lf 253969)) (lf 1531963) (lf 123709890977949) (lf 17114816747)) (node (node (lf 10330573015638421454868) (lf 13422362691) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 55531042021381) (lf 128108474425509) (lf 3178761)) (node (node (lf 123156108132508) (lf 15301804132) (lf 123156108132508) (lf 123156108132508)) (lf 7315496973) (lf 15772442795) (lf 3342661)) (node (lf 1053944579064430763) (lf 52232641372183) (lf 974965) (lf 3408249)))) (node (node (node (node (lf 2483200005) (lf 1105960) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 48934106505241) (lf 2056439)) (node (node (lf 11879456905) (lf 15033172008) (lf 11879456905) (lf 11879456905)) (lf 68723570860077) (lf 123710025195735) (lf 140204578824383)) (node (node (lf 85835946946058649289785356) (lf 117661166649416) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 98531217821735768159698950) (lf 9076870068535266394310) (lf 3490073)) (node (lf 55528357404677) (lf 101553310987325458780586000) (lf 139104127639781) (lf 3375445))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 16040583343) (lf 119311374647496) (lf 2072821)) (node (node (lf 945840594210685075) (lf 125355869110316) (lf 945840594210685075) (lf 945840594210685075)) (lf 1564735) (lf 1013431976714764448) (lf 8523751489)) (node (node (lf 2080595991) (lf 983119) (lf 2080595991) (lf 2080595991)) (lf 128106595147973) (lf 57731273269289) (lf 3408169)) (node (lf 15503515811) (lf 6107619411) (lf 1957999) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 14227767320) (lf 24740957921293) (lf 24740957921293)) (lf 1548453) (lf 1810525) (lf 2023639)) (node (node (lf 1237015) (lf 13422362688) (lf 1237015) (lf 1237015)) (lf 581699) (lf 15772442787) (lf 3227907)) (node (node (lf 18144022470681) (lf 131955757547606) (lf 18144022470681) (lf 18144022470681)) (lf 1679555) (lf 128108541542600) (lf 3522875)) (node (lf 32438747488291) (lf 102762974726248130400518164) (lf 9372022478413690945710) (lf 3539307))) (node (node (node (lf 9961593105864873607174) (lf 116558702215196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 94905178124558541550665770) (lf 123709890928845) (lf 16846119099)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 117111747322053) (lf 130307497435301) (lf 3195149)) (node (node (lf 2617548835) (lf 15436021862) (lf 2617548835) (lf 2617548835)) (lf 14832738501) (lf 62129722712165) (lf 3375433)) (node (lf 26941055131661) (lf 103367511405016791359471638) (lf 958515) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180c2784a898cde2a1e4a489190c322a16529897115071b4c47a4a818c721e843e28a7094ff094c02881d501fa1c763a187ed0e3929f621589491232294c34b897108be05bc53480fd138b27143d04a7b8afa16ac2db8989118e093c0cd81d509ea29e64fe873e94ef13242754a7585e2150c27a4a738992162c2764a7189e2183c1ee4a69884629a2537c2f113e529a617883d894cf05a452d4a6185da0f6252ec42b14b7014407e4a598c96260a3fcc07302751e4632584290f1b14ec330472986161422376c19903a91b961ae86e50f211b760398218850b08d40c481fa844f1ffc100c7c10e3d06062a486610ffa1bbc3a187f90dda1d9c3fb86eb0f8a1ca43fa86f50eae059c48b884d128e0a5452c81d505b6073c028804d00961b1c3698227125a263c4b882af056e236446382c300fe1c1438386dd0dc21b6c3c6873714ba164c2c18a5b06ba19b408281230242080406182850302000a52ec4ed149213340dd4a5b88be0adc463863f1292245c48c89470afa164c2c1868d06ba189c511846312b2098421e82ff07d5296612488c7056e1b1c4c7499f8c76189426b899f0d19295e184850694ab1a1430484ec94a71a5c3478671133d293e26a865b0642155c29249d388f2294a3d5c8170f5527460a780a30119273e18583e88c8f191c3178633111a21fc52a86470c6621fc40e8631110a21e44e789d301a60f1c31683f109fe27424e7c6470c622214317888d139e295c52789d094af191c319887f0c5e223452ac48114a9274643c887d0c8e18bc446863310fe18c4442830b144618b434649cf8c8e18cc43f8631110a18bc446862d10fa21e440e8a570a121884312862909b227444e783f094af191c31888850c5e293c4464a53878a0fc2526c4d5060a155c28346478c8e294c526887a94a729643238a531106297421d852b10fa21e440e8a5714c20d0419e832709b629a453588890a82221431d859f0a01295e529888310fa21e44cf8a570c8e296c337863b0d1a293e2d28a4e94bb191c52e864714a6220c295887d10f220741d68a6710ee1b1c35e888d111e29b44cf84bd098a1294250878b06d616ac2f64a6d8b9e29aa533c52b0be617d453388870a5e22142d28a5894cf174452b4a5d94ba2222530c64714a6220c2958a61075a22242a08535110a221c26a8a690a3e19545334a618c8e2984323852b09b629a428f8655111e1ae43598889111a29ae2cd85ec94d317342eb888914cf1ae44474a65893e0f242024a6389421a9a530c8870a7a21c252fc59909ae140252ec54f10e1296e442854910e129362a988709497189435446478c8e2952506c66f1419191e526864d1102192c4438649111e191c52584a311121744353866f14b322343638876949b293452bc88f0d7a21da526c661149a22042108850949b293452ac88314a71b4c43b4a5187620232526c65709462934527ca4b11112936208887d10f2207443b86c7111a19bc35386ab0baa173c4cf84bf097a05341d9808c94971b4443b478b814608cc04646d98db21e2c1ae43d38c2a0f4c2754a498c621324276417b82a6045a0bbc177010605ea523c3b907f9025619a80950665291640687a38ff61e8a349c6930c321a5a521c3b70811290651a808d147f0434165828e946b079c51a4a3d860a140251dc4d90a0528e63c6835c946f0aac1474a3585920a32396c6f10e5928ce14b88d69463128c32b86aa945f189c2044a2d83d20a42515c48f0c7a0f0c1f64a298cea19ec4c74a1f851e0a440a68a1e944f18fc4c542b385661a42512c62907d9288e338867306d5288636986d112d5287e11b808c943b13542804a1b856e28660d0826a942f202c3944a158afa117c3464a13897a13140a7817494230e041bf868c941f19bc3464a0d8ba21aa2505c6ef0ff92826190865b0815281e3d187fb0e55203e3f6880e940b190418285069407132429784f094031f243f687a493ff08c40a6808c8e5f1bcc397499993321f124fec80b0f890f7e21289ef07bd27ee2d6868e93f30f141f649f78d1e1a5c33889a493eb10544f9c3b907b927c632b840887bf119c21283de8e9b202c3a649ef93ce19824f6c7f70cc127ae31d85b30d1d27a61ee89e793421fda47ec8fd002d27961e380be8f8f1fec3e349e38c7e19144ab49e180fe0d7438289df900a1e324eec62907c6141a4edc48307d92766247869093af19bc3474815902e20524eac7fb0ff127464d284d713a214224e9c1a5035a005a4e8c3e50c55273e06980db002d27361e184089397108448f49c9854a237a4e3c3c308092716405871893871fbc30a46f780fe015438188030ded270606c826a8e1b1df4374c07f0dd21c324dfc477098126f62d481a90a05268e4d183da8f4f1bc43d349bb843208540c281fa9013202c40449b9876613023e7c8170f9d26de0038011035d26d63fc87fb0ecd26ce092812100c2040c08089b1800601fc36d88050e0926be092812100ce040c38089ad800626ae37086de93531fb43e449a78792103a3b6c6f30ed9269623c848b06d5268e3b289a190161e824cfc475090a0daa4cec00306ba1b7c3f9878e93371204346499990161fda4cbc17302e202321b3c367002d0f661ec85fd07bd265623e849106d5106620c843310c1264e18283e892e726444b9853512e926462a0852f12f9) (q (ReplayFast.packedGroup 6 0x1e163f687d28eab1fb43c24753902e1d4a224c8170891060e40b81828c2b1fc430a45698fba15a23a9c7d90ad11cce3ef85688e631f6c2b444498f6a1122387c7b708910d763c9835c84571d4c115470b8eaa08aa0c1c73103051c1e399818281671c3c059407f8e1601fa381c70300fd1b8e383807e80071b8c00146e78dce000a4d9c29d1365142e2858a9c94a7154453f46978c7229c21efc63307bd133e17184ce8847108c34b4a238c72288a37ac4150de91bde01c86f687ab17f41ea4a4d8c7229d24cfc2eb133d29261e28a52940714bc52447918c661e424fac63313e9274e3188a028b930e4c2e441bb807a06ea0dcc03d0371171e1c985c685f70b7417d45cb8726172a17ec2dd05f90be616e82f880ab00e402a40538072014a18fc03f063d0c7601f831c863700fc18d439f871a0e7a1d0c38d074112761c8849c81cb00ec07249bd8c8626f23c5c39b0f1527463208a4c876b0e644e843118c7a274a02bc2e506210106020805680b7010402d4395872a0ed2076c04301d9070e02281c28bbb0e6c2ee43cf85d20f3a189c2e50625138617584e0895f0e6425744ad873212b2193c2e7064d0c8e17383228bbf0e6c2ef432585ce0c9202cc04100b12a3611c8a8c93bf132428847bb8cb60c8428f47098e1201fa24dc49b06ba277c3dd46db8db6000a56cc2f106692b5e2a4854f12e908460f5821095ab1ff44d484f48ebf1dbc3af4757902e1d5a4ffc0a313fd2b4e26c818e95a3154c3304acf89462b361d6843b0979270e40b89c284ab095c12a808c959707a41464ac98cfa0a324d5c1eb031d1c8e084800313561c8a563c415085a2182562c44f08961aaa561c043008a213c32c827491971b0c35989889047232c4114ac185622afe33e81ed05192af62e786a895770dec1c285f0957316a42824ab78cfa15c41464ab58a8e1982559c81703ae1d5c13f440d8bae1aa2203c4070c461032558c65b06421032384c7e30e112abe2e88a4b15091096212842d10c52ab62278451051d2a8e2d785f0953b2a74551431585ca0c52555c559155317442f94495823a1252553c5cf0b3a17c2517c657094610ec51786aa87ab183c1ea84f0954b0ee41ed4aa38be617d41c2856b06d529663248a589543037c1fe4a9f86fe0dec1a54925924a154c29d88a2953b0b94173834a924b225429e892495370b3c168808c8d5f1eac3fa46ad8d5e187c356450b87360e542f945058a16186c2824a998c0a0f6a54bc3b907fd16362c8858d12e92a562ad8500952717443534a9189aa2a12411c82301192a3e32f862a951b15d40fa4a898ab2148236bc8030dae000a543c60f07f11dce3f987728df71fcc37d4a858caa174428f4a818caa13743154a7d8c7a123c53dc3f107d60f0c22047958f2a0d7253bc2ab04d5299e0fa829294a711e422e4a45890610f41f543f38c8a09aa1f5c3eb0c3a0fca511c3b908260bc41ee8a0109d5133e26784d11339282e30583da934b0bc4496499585e229da407c61307b51fbe31b8685148a0f6a3e4c3190a291c6e40787c8886310c453346878ff61c6a134c16711e9060633789490ce224641e98959134a288c31386250c3206043f7897a830319bc4ca8971129219c448c83d312b22694511884f0cea189c3128619141626242d583a714a60ae415b818107d20fb43438a13061a034c13480850146005c0fb85f50be2063c28c85de830319bc1e98959132a25c430c89191292288c50589890b56294c4c6863110de23d415b88c70572223c208843712ca1934455819b03011c8640080fd0de71bcc3904a0b8cde27de47a89e78da226324cac66f132a2632382c70500fd26563378a828fdf16c418589f707e209a428447c58992143a344c2ed06691a1e3138619098a0de41f443d38cde0f4c4c6415582aa046a1e9c66f11ea0f4c49689191292288c33987c505721a1c34482b7111e1b4c4b883a311ea1b4c4b88a8b118e22ac47a863312921fbc2ad855912f6260c0cd864b13291d0e5058742932b21bc21681808fdf17b42fa823304b2020c05189b9098a10ec25747c58cde23d448c89491446186436889890b562a123d0c6d312e11d063fa86608e3f076c4ce46f58c9a0ee433089e707b51bc63fd87408dd706a413546e1870614221e9c66f1232252451183d312f616c44c686e1057223d4375888e8ddf155428146eb8c4a186412f8503115618cc214886f02ce032c02880fd0da21c7c4c486f10aaa1ffc3c889828dc319bc4c689191292288c1e9897b0b622a1a34bc0cb14cd0f4e33783d30a8e26321e9c66f131a19bc455842905e20f4c0c886df04be0bc431c866f1232252451186710c3223d44378051019629ec44789950d2d1b7e31c8a810dd61fdc33086030c0a13c450083dc87a719bc455842905e218e448c89491446186436f83d311ea21bc0288a7b14f90f4e33789191292288c1b68917109a251c33182b90d0e0adc44786ef07a6231a36fc66f0c32030413582b910de032c44743d38c721fd43fb86f50dd61fbc3d087c50dbe0f741ec819f032e1814307861307760ef454483d28dbf1f143d08639150213c406780c70c1e132c266800307ae1b7c23186e10f1f1e3c1ae4a85929224645424a8b8da22622544c58313391bbe31c866f15122a2c3e486ef0cc21e9430283dc95170adc463819b0cc2) (ReplayFast.packedGroup 6 0x1f3c3aa850f0bc60cca5c1c2ed06992e061cf85e482830484092814100ce1bfc382470d8a22143c0da870d06352dfe1d6835496fb0fa45bdc3ed16f300cc18945278a4e0dfc46e4b778096032407e4b5b8b062d6a1dfc3bf0782267224cc78f09321b8a4d8c0e301c226c2551c25707562a8a5bac641060a2dc42834b738cfa0b3432c8abc96e3186c31483ee96df17643544b6d8a7e0c643298335066e0bb41ce85010bda131c2df850e96d716445704ab983522ae25b4c4eb0c1e0f5a5b3c0cb02ce29725b2c0e9079628224f9c41713e52d8e3aa87a4954b105c5524b618202057c0904b5f879a18aa5aec06313c12d6e2658ae096b301ac09d461584b6133430a4b5784ba0ef430a4b55845208840e74b53899613aa5a8c60f0a292d3e2e786770d4d2d363c784cd13592d2e2ac8b498cba13740df8520968f014417d4b4593fa268417b819d0d2d2d0e1dd83d68dd7190c3754b41909a245c4f04b3f9082242c4f04b3d886a247259dc2e105ba0f5a585c4cd161524165308508807300e457f89e0907724dc482883b13c12ce61e4862a966f1964355404f809e03f2376c04b0dd92cd60b686e2966713642844b318ab6015a597c25b13852cb625189b915361ab2595c04b033a0752594c64312f12be60ea817f03a5078e2b381e295eb0824105819900c9162657a8af90b121dba2bfc5890afe13a43ca86e7077a03141ee4931928a005400580130fd9205e4988816964f19643544b258c7616943464b238c7e1a42590c6710ce6289249cca411271092e12581d4963f28942d588ee963b0e9c2604b1b809a059407e4b198b5a16dc49e4a418b4a16c449ec93d002a002c0098016927325d449c85ab002a002c520481f8b5a207a58bc2750362144258ac64d148d2c4e1d684c0962323042d288be961f22242d28884900b20144574b0d849a094c4574b0b832a13b2584c04d02da03f2238c37108e12c1e45e81a912cd2c1602881d096070ae443b4b01856e0ae4439481f8b6625d23dcc2e905d618aa36cc7950db21b9c3b8825b103e0bea1b8c3db06e20f72238c6e50f7211c2223c3bb020a118c223844895ff0b8416e83dc888f0eec22383da95fb096c0ca84cd07aa270a57dc3dd05ee1b6a57ccaf509ea0bd43b748999132002c00a80130f7d2bde29585f495eb15fc26584ec952b0c0454a4af392821a4c348859b0b5619cc4834af18602155c28046518ca22582577c4ed039e131c0d88520902f002c40b4aed85721a42575c20d041201940ee86d90df92ba60d88ae781be09d2512c8e3144929d62158a748fb3002c3ec4039807600e407c4a698196119c534842295cb0cd42788ae393fa1e02534c719134229a2570c19b09d92b7e06f80f895bb15ac2ee4adb816a03b256cc16f02ce220a564c7ab0e2d2a7621380cb08ce0f6a53fc6e30ef60c7253ac54b05e21a5a48cc5ad0d25241e00589069213250448c890894e701442a881d489a3076c268818294e3092c02f820c949322dc46085ab1223002c4884a4180261f4a51cc3bd07b5289600a801300161f7a50dc1d50e8e1e22402c6910ce61a4c2db85a311c6246400a88049397035406887e29327152c56c49198d221a4c33886730b6e002a48ac13b026e034408d4911802600543db490d8642147c314840492131a4434986710ce616dc48347d9802a004c3ec4817802a205a483c01500261f8a481c19b0c7229ca47fc8ff10e60a5c43a48ff85320a8c45648fd8336075247dc6550bae147a47cc9670a92227a46ec6190c4e0fb2458c3b30989224e1d985f490f3175c26d857a90b3186c512483f83d22b2400a483d8fd610843ee48378fe210cc3f544198832256c2108862906720cc4e5885a9067107421a8860885f10bc4318435124110be219842f10b520c620384090cb60c92417c64109ae18aa416c64113250b2e1c2838107e10a2e08682cb051520a6166867b0519208626589c2903f13344e1481d8c821422293c6190c4e0fba291c5230c42149a40bc0130ff5202e17283f0900b004c3ef48038562290237ac6330de9005e42180168fe320e43f847ed90961fb23f5c81b0fd51f8e42387e28fbf209c3ef47fb906623f23eec8370fb91f6e41f87da8fb320743ec47d3907a1f4a3e0c84f0f811efe40f87be8f6f20843db47b5905a1ed23f9c67314911d8631f8a1a86d720c41b54397905e1d82173c04705cd0c9e1cb832686470e5c1914325872e0c9218fc38f063d0c761c7831c86370e3c18d431f85be0c7a18ec2df06390c6e16f831a86d720a41b54015802a0daa005c00b06d5004e009836a802f243400b47f19206005a3f6c915002d1fae42c80168fc7244400b47df91ba005a3eec8ff002d1f6e48480168fb321e400b47d3920e005a3e0c919002d1efe44980168f6f22c400b47b591f2005a3b0c8fb002d0d961b2801685cf0b9c00b42e985d2005a1afc35f002d0b96172801685d70bac00b46e78ec21b9a39dc7610e750d763df835c80ff1efc03f47758f7e1dd2001c7e300051cde3f987368e271fcc389477b8fe61dea3b7c80514711b6e40286da8dff201437f470390061c0a3a3c76f0e8d1d463b787508f071fec3c1461590161852398c80b0e6102ce40580b28eb3202c3ac470f8f821c3a3d8c7c10f611e1e3e087868e171fb438547078fda1c1a3c9c7ed0fd5))) (q (ReplayFast.packedGroup 6 0x4c409d84510235035e06b830d07d531c61cc8aad0026002c1b587b892132424461403387d200cc1f64c6f88f2122c4834b7987d20fb45088b78953f2c642ac8321138e2a7c225890698db180c2fb858b18d7151457049099212121423a89070ce2306a634c1730275319e2ac83ad06953196215892898c71154315481f903e23142d4898698c30c141f547138e26039262fc957111a123423d893098bb123c23c848b0fb12b5601a83128efb1b9c3be49c186320fe24a4c645138125160d281ad12830f1c17448e397821c1235ac1b503a50e664a088e30d6a25141cc86bd12910e6632c8398945b190c0d48a76919710a41788ad50cc120fe13686b09007070c13a43998cde0e6235ac8e30d8e2502145c8a515ae261210bc2b1001e07a4401883f0516085c12a85af0429085e15881e91052085c46586b5130920fe5168015056220fc0f484df034209b40c74c5b8f4e1d1262cc9a113fa2f8262bc74703a5314e00880ed17711ad636586b511e9085e10b8a2d18ae313c4c54217945a0ac410b8c5918a61b3c3688c4f0d2612244744c598562261c5208693091228844774217900607a451682b1042e313c60a4c57856207a4401821698ab1e641cf42178342085a629c6d111e531464cc89d28b0f25dc4c285871315276631e89d88e53068c2da8728989716846254803801e28b4039806b002a19f44014c4f8b6e168c00a4c4d83422f92625c5b50029312634783850d212e1e17888fd0b222e1c39f4a2d8562045433f8a2c988f03345a24a39818a28e2622c48907a61a42621c3b707b53106039821486fb17cc1be85ee987f0c942074c3d83522f9261dc9d50cc130e60ec8282955315545544c3785e210a45f04c35834a09aa598c5090a060dfc5984c338b32140a618c67f185f045414744e98b361a3a272c3b9154a291c1eb80f109d213940ea47158e121c540724c2d8b4e16644984c2b8c6213245e68ae09853120c613c43d09892e5e3788b96984b06840d387ec980f0fb46038c0491fb152c47e4c158b5e16744984c0b8cfa15c41494bff83022e6e31e84790d191b660658b9a816b186c05a457f85ba1b62273c4e70afd2bf631c8afc973718dc5cd4be38c6e302a2c4c6390b110bce16e82f297c318e45f149b1807626c224cc3910931111e336844697bf17fc5f040b58c5202d25e4c64517fd2e1e31b8bc88daf0b7436b45e385622e1a1dfc2e1077d14de29b85e29683251c5a04b3f92762cfa557c655155d2dae31a8b6a89a3096c26849958a6226525e9c65717a51bbe26a86ee95e313545784a958b4e2a5258ac415162929265208a4897af197c60a4b198ab22f5a588c5a517bd29062d18b189223167c520481f903e2c4243cc67710f123ee26d88fa916f22dc48849079282241a5f3c67d17cd0c9e0238326864b011c1924c199292002c60c4a6188be29842804c238312070a38ec71d03992e6e2368b9a98431d1c0e74c1f83da0a4260ec24513c1306e2d1868e8e371c6c3424c199292005400987c0982f25541e189608687103c1a184088647011c19140b587d20fb401980b505d52d8e5b183d6982b0f2c074840e98270ac408881388f9314c426487c885e70bbc179899c982300cc02b4c0f8cf60b343544c0d879e18aa605c685101a1e8c3e38b68932b18e44ca4c098d521a9c0ad84ac980f123423d800a980b0fbc1f6837f0625300e1e380b507e12d465a883fe97f302e45fc4c018cea0abc147431587020c5237bc2f70ded2ffe1f683e901a60b925fec3b10be92a8624b8aa08737132429684ec87330e6c1cc86a697f70abc46a82c511e12fe60a880ec97ef14841a1852897eb1e3c0f086e297e7128433c86aa97e3136c2e6852897df00a418a4bed88da2a9243ec9a113fa1a5a3ecc87d0fb12bb631f8aec97d725042cf85b1120d2fa64a085ab0b36241a5f3c6750cfe24c259cc6790cae2ce2370c3890dc102de1e680b708b908462ce821097cb191415a89c097c70f7430784ea97c3181c3088be10cc12d362658b4c8ee3073c3a186608daf1b5c3b882f897c32664276499b8c7a266a110c221043e1442506c65514192f7e2aa8bdd89aa2f6e31d850097b312442d5869497af173426d87ba97ab173426d852094a32aac5e88a50952315545484bd389461a9a51ec64114792f462e886550d4e056c354410f821e11725e7ca03179b26643304bcb81961bd25e4c80913420f5c3058684978f1db43d94bc58b0206544ce49db81b2276a5e1c2ed16e12f0606280cd0db52b8e2758ae306652efe4d083d6977b1e143d24bbb847a1ab25b1cb6306712ee632e81bf04e9292e32a85d1149614a25d5cbab0a012ede38186fd00c92ed61dc83f897670f0c1f44b8389e201245c14bb189b618aa5d7c47907d92eb63e7850e846717d42f682330bbd2eae01a805697530c642874ba78ce611e43484ba58ce21a3a5d1c3b907b60fe45d0c9a10f592e7e11f85dc973b13ac50083d694e71f343a38a729737059c1ed89c501ed10c640086f308612b261fe8ac901ed2e661e1862a8f631ec43ea4b978ece0b6a5cac54b00a2075438e80fa9727094c5394b9183022c925c7c59f0d1d2e3611d8b8b847a1aa25c4c3a50715288e11a8a22970f2e1456587ec970b04441474a23831207d22f1c2f10c72132421586530632288c4f9879f0f4a) (q (ReplayFast.packedGroup 6 0x358a53fc03f14fd336631d8cfe8f93194c3e44ccd8cde1a424eec64113b915e630e857899171964645472989b21ca205ac043016932fe32f8d56884b12c42124a3b8c8628ea65ac481196932ee31d8cba9913195c66c4c5f8cb2317a206c6550819313e32a8cbe985b1974666481f89c6207a60ac5ad18292afe2d28c2c805f0e0c01747f980260b92305c04301d602320f3c167019603da073c217108e30c41468b8503ce07b43f18997120e01c407344718c1611c233fc88d055a085c55f8d510cfe121c3fc4a758c8609aa537cae901f505ae0b58bf9146d1ed62b684e08e8b058c6ae4413882629ba27ac01300163222112c2c50cd20bc42a580510856352c2588249033623f439e873f0e8a1bc44d089fd0f0e1d9c53a84f506720b6c57e8bc10b2605b43cc83a081bb19d4157822513f61a443478c4908ea166c009800b002a06bc06e826a8e9322cc62787b4856711d43ec422589120aca0f1c9ad0e461d24141822503c52cd60b18b3490fb151421582f1172621f439f4d51911a03446a84c2f8222307c09a4be780a2074a33fcbe7185e24c233ec07300d6287c33f867c983f11dc243867d983e19f400948e3836a238a073c487027502fe073810b017d35be5f489071adb12143464ba595e6121423a890717d22e92486c65b121935ae0c382ea8343069c0d087e29ad311ac17a83d69acf18fc331866911aa0abc579868f08ea2fa26b2c6210af5358e1dc841313813586264853315c1357e1dc841507b535760b687049477069451d4d519aa222326adc9cb111535664618d5511151c5601d87149a7f033469f4d57879603a42044d55842e272a6a9ca170e31354606a87ec9a9f01442a981d49a9b08e44dd41cd81e607326a5c6c10d7a25b2238c471141535262bb8a229a8f094c4534a0b8bf2282a6a2c24911f9350e2db8a249a83124423e8a24856719d41594d3f809603f267dcb2519f62c42621c62b08be310a69ec6db0df20152212c433084a217a695c6270cfe19f46954945860a27444a283ee9a77166c60c4cbb89ae32ea5d7c63d078a2eba5bdcb7b17651f1629787c49a730bb44fe84ef89de17ec27a4d37851a34dc14848ad918a0a6c4564d3782a6046269ac59b102d307e0888c1f002534ce14d82a511aa230c53b8217034e1f8a692c19d1a4934c60d281ad0fc534be0d3826a996b11e465a4d2d8ce634ae65483f0805f00bc1894d298d821aec478477d8efa0c72693c92512fe14fc49447b58b46004c00587b49a4b0bdc2784d23856e1baa628c79105e23142690c2f113a5347e31f826a9a0f341c4aa4d1d980a00d41f74d1b866a1d563aa87fc94df18e45374d1989ae15ea68bc3b707f131de23c8c769a2b11641e74d13899214cc5b54d11860a156c1a54d0f8c76141a686c4c912ed342e1e080ad07fd1cd636d873503713426317863112f1202e174880a9a0f18e44bb4d05989225ac2cd847d1959340e12a8218984708d46114d018922306267eccfd02d5100601d803f080133fe2d2855b0a0533f613a8189051931ce6398153026105ae13a828d046a070a0b0c16102d61b8a53fc38f14fd20d601d803f152e20d267dc37f19f10f8631e847909160f8467a862b06d6002c00a801305d533e658885a500ae00d43774cf7859228fc04642c98cba0704164827499eb19c45d84ccd89ba3332515c0d9145533ce06980db0f711946328898c99e3239c369895a99df256c362896299db01b409d4cd78016005466b4ceb8d8e1b4c4b74ce98cee19e400a4ce78d8e3396368898699c7168440e4aab87622aaa670c46115d5103633b840c83570c3c0d5881c99bf07ec10a471f83ba1c7a66ec8c30b5e16744834cdb8b4e16644834cd98cf2129c3534cd780261faa66ac5d70015334e23b8930814f17b405385ee99a32a442d28b1106460cec6474ccf8cf232a2666c1bf0a49332e4178ca899932184329886698eb1a44624868f111e31d44634cc797e6241a662c66f0d4d2cf62168b3c99871b2c4c24cc18bae241a65fc5d709b614a265ec47d0922241a65dc59f0a11257665d864b0c9a257265dc9610ca625fa65cc677105d32de1f6833d07e132d62458cac98bf0b3413a4c5d87a2317462f4cb38afa13aa658cca90a0d32be1e5862a95bf014456f4ca18c76121465047dd8016004c00a87dc995b004c00580150fe1108e54e89c508452b9e0e08ae69957154c2a4892299530c3c1858ca786d63296009801505c9328e009801500161f6a650c5b1141d327e4cc84f0993b13643154c9b8b9e241a06bc48d01ad326631e8691189211e44834c978ba22f4a3c5c3ad191d011e1a585f50bda011c3c54c95962627fc3564c938ba2155454885ed062e0e7419b4c91890a11d44834c8f8ba215642f64c8d8ab22a12645c67b0c55322600a87b4963f23bc2cd8b1e990f154c2a78926990b16ac1d285ec99072a6c35586a9095632062ea808c98ff2534244887e98fb2fe41474c7b8ba2148263cc677126131de2458a24955f2abc2e8826d0a4515e631483e50a110e662bc818e842f0e6410b4c078732301a627c399189d312e1cc8c4a94a30e645284b2d87322cb2005c3990015004e1cc8012802b0e6400a49ff873227fa54dc399153509561cc8254933f0e644cf4a1f8732287a046c3990119265e1cc899698eb11f42d18c1898e7) (ReplayFast.packedGroup 6 0xf444878845127e211c4b689850cb228c45f988ad0d561aa41dc8417092e12942e885d50b9e25fc4ae808d120e023c382881504ea229c0e1801102fa062c1e78bc10c562b2432189b112ee34fc2998b450e312056423808d01be2fe456d86d91116265c243806d02651c064c286ab0d522fcc25288470baa173c4cb808d120e1b2624381f180da2452086c2250d8e20543638225131a0b6416a86cb0d9a1b1c15f810d0d920aac445896d130a07c445680ff0772105c14986d901be317c5b98a228d930a3c07f81f18c6e222c4b680cb08da22b40908a071549043615f811d021a07f4158410d8d920ab4147810d051a30c44b6884703de2a3459341ef83de07c400a8997011a121c67646c9855a0a3c1468b8501aa25b43f18a3103122fe462f465181aa34ba0f6c28d03da2b2c147810d170a30c43f189070ca21b244c246518b5e1942360c295051e1b041fa8bf9051a196462f8a130d51082e32180d5035a09aa032c417077218dc409880d0de61d443d1820b0412066c0cc819300ca11a41ba83d680cb105c03287010ee626b406280e113e62d1c07c4a138aea288a456ca3112c1205633d898c8e1f185c35446f78cca118438742b1856225b2360c8c7117a22ec33d8a308d6f223c4418889110e325c440469b8cfe2312102c093040a1bda278c2c505c613c45e284ea8cfb00340688c130cfa30ba328c00500e2069c681464f915a170e1528a3289372eac28143518ce611d459242c588c22d0a102c995040a3482112c6bd007103765d687f48073361435b80390c7a089421e86bf130a35cc1308ba48073352c35b80390c76089435f89850b4a267c66c825f174901066ae812080731afc4c286b70c7e00e444582b9174a352a01ccd4b12aa21ac0658167023a1adc31f80dd06a2341c35f8985127e211448782250d320eb46b38ba5052a0abc15b88d51186170c24d8039082e2584020897f0c9e117c2428475120e36442b182db0ec61d9440a8a170d3604840928b610b8a041402f8b5c807321ac11286b712aa1afc4c28d0706a2037431f8ba5055e235415b88c309360eb42e182951ace032c0b3811d12ee24fc34c82c512c201044bf864f08be121423a89070ac6364416d87630eca1d9c40a8a1713421a1c34d812516c2111c2e2805f00c600e2327c4bd098a284c24f808501462fa42f8868d0ce2177a24dc295075a059c24d87651b220b6a2e1c6990c9e1944020897e8937268450b84b1019624fc4878497097a117c2428475154a2d840908125120e0414031856309350d464aa8d0712ee089434c84110d8225b421d89610ca20374162c6bf130a1adc31f8d67174a0a5415782b705722354461888b114e21ac0658167077224fc422890f044a0ca412482db0ec61d943b389a10c2a1a1c1ee8371088e079c5848d3f01c226c42bf82e303b2160c2e1873081bb0b1446a86c112da1afc4c286b70c7e03721a5ca9f12fd0c0e4b680a18d9a262a020c32116ca1564616834b06a61f8c1818bee804f00cc1f482ff194d00961828351069602840208027004a2dd25fdc627078e33f451f80ec972f18a426e8d7c90e70ab41558872844b08946c247158e2a03940ec871104fe096c36d4225844a1adc31f8b96844b1adc31f8225125221ac14a8bfb056e0ae4461888b02ce1afc4c28d8d0b4a229c12482db0ece1a1c5b38955090210dc6ba899a9b1b21ac35b82b91116059c15b88c3055e23545fd892912ee229c696c0511b1908966c286b7044a18ec5cb8d8f11aa0b1435b82250c7624a44358961083e0a5415b82b91186222c0b386bf130a1694453805104920b6c3b3868716ce03f44aa80c10902266c31386711a59363e6c78d849b2309244534d8f8d6e089431d82af172f2e946c842259b0a1adc34c8651044a18f4494886b114e25dc2408d8f11aa0b146c88ba5052a014448c82b91186222c0b38b969b231afc4c24d8f8d6e19d434c8651044a120431e82af0d212b5613583f105962b52112c8a712ee24a4422890f0d6e21ac4aa8d070d7e352c4c2863f174a037414a82b711aa08944614d8d852e2e5a6bac6270ce219cc6ba4d8b81c603ea48cc2b712312e5e1248b9711f9362606d80d30fc5361e2ca85850f293616360896c958306845f242b191160ac456088c28563230c4458d59056129de15689488f2f1c0c3cb83a08d6f1adc4c542b18562039c6188619120e29dc2438073182606826c1c5a70a01360606d80d30fe135fe2d785f49afb00cc5e44c3389ae30ca6bdc03505c935e661687e29aef090412485f50b5a230a6bacca907d135ce5d7848117d223744cd4d7181b6034c3f549238a7614bc491403f807e00f428a473b8e761f9a6b1c477120d357e2c784ea9a1b14ac2ad8d0d0a1d357609f80b10e292ac621d8ab09aaf15dc0c684e09a2b10ec192487d87b20dd409244e78196151421582f116ce21f438c8195033a26844fe83dd17c20eec27340bd817a3452657c00b002a1ee2615ccaf1a611c3e1dd870e89cb105c27248cb8a8e232a54fc439153d2d363258b4c8e53190439444e58c721392238c5f908e1039e15880e6919718c44654a9f8cb62a7a5bcc63d16f12d362998c2a928b19044a242e385c62d32641c659190533ce3228cf2985f0ac46174d258c72349267cc63b19f1307e1588c1e9aa318cc6af4cff8ca6)))) (q (q (ReplayFast.packedGroup 6 0xadc4f549df844a0f4c1fa82bf07a22c9c06f8985044a2b0c32c83d3082e0ee41fa8a0d119e1aac4ae888b092e277a593c6590c7e09d44c28a0d0d562a5e5c6818b838600440c5862b08a60f3a4efc16701962b223a0c63f05723112195c041164e1b4432c8417021a0afc4c3832b0c32190c4bc89df0c9a18cc35586a9092e17443a08a4693bf0434195864312f218644c386590c9a18cc20b82bf01be09d445481b10a9219843fa87cf0d5216fc2e889df13010cae08689870cb21934319841716ba189433c8677140e24c45d5888d01962eb40f387170e3208043d589a10ffe2a5c4f98661062e0cac4958a9512f232342978980975b0b043268633021a105c15f80df04ea22a40d882d7175a08043ff86610a92154c4bc8a9512552eb606581670c9a18cc4898943082e2d9c58d8b77125626c454a89790a9206543b84bab96ba043420b82bf19d60df633b8679126219ec31289870cb21934319884b07ea0f441d38141092e1a74252837d01be291c384c7ab0fea198429585ed157e22a42a4897886fb212c13a88a903620a141be8709152a23144bc8249174b066c5d0c5490ee12a7e32c83f5122a021435586a917e6125c2e88a9f15912d760868417057e33ac5a1c9870cb21934319884b07ea0f4448a80850d561aa45f984970ba22604454853d0cc21fd43d58b15153f037c13a81c31467062c4d9c01118191d064c087ab0a5e1d022f1c6510bc5010608682bf044a0104216842713160f4c3eeca3312c1010615f8b4300821f7454f895e8fbb089432c863f07a61aa42e7896119e22fcc3ee85ab090a283a467c63f05722d72020cb43119e0afc16089b30da20102544c3bb07b5010631f82bf044a0f4c518804102de2b6415c8a8880830afc16089b3044a2b0c319863f07a628c432b8a210da61aac3548a0d1906173c49a889f1512129c4b4808f168e0ae4325853d0b56220c3308a0f0196200422f86f30e5e01040f34b75914a14ac29e828b190e25f426b85d70f752d765ec8ccd0d522b142e78b47802632ba544ca310cae2a244b549b3844a0f4c51889b30daa25b254ec5450336073a4d9c63f044a0f4c5188657158625b449f890f108a26140b78a0d19061aac4bf808f010a129c5f4868f141e0ae415b845f1116230c06588a7153a037c0f387170e32285c4d98b45832606cc2684a9d8196117c422890f127e0f4413a825f038600240be818b166226cc3158d070e560edc3d18a9c968704344b18b4313161b44086898b0c6619e433b89310c32189415f898719d6128c22486ad111a1744509898101be192c0f382010ffe1e44330892b0a5e2a544bc4b43964e1b4c15f810d12c628c44b74b27821a262a519ca3112d9233e4678a330da22352519c8cf14662a7e3688960946719640868a07057e28cc31f82af153d28ce08686d11315233e15f810d1466233c5108984955b119c0904a9f851a1aac3548c490d22129c2ba8aac919f043415f88cf153e234436988d4953f043450382bf153d2ab600a8c70919f281c4b188cf0c7e0abc6668c490d1e2ab42cd87dc953f195c35485cf0d56129c54f86d31316241c31f82af18912a7e32b896f0c7e0abc544c6ab0d52312425385cf195928ce5038a3112c6257c467863f055e31243478ccd0b3611d43ee4a078cde19ec46b43ab8756095c6bf41c5838a14424e5c497094a2ed4046832d011e29fa28bc391140d051e33b8679130a25844458449120d04f60a3813c89a7104c5d08cfe865f278426989b08637145c288832f063504f609e8143159122b64878845127e241c1b689e0821b089408688118d8e2632086c6c702191ef6252869d04aa17c2224c4a30d5a05042e88043142505061d38487153d043616b82d90d961b3408688d505860b0414d88ad0cee19e43318637057e08944878845127e241c4b6898506da229c22489610772105c399888b019611b455287ef0f521bcc3978d3f163604840a086e9020a361a399c961082e0ee445389850cf219dc48383a7108e24fc422890f11aa198c30f86190c4a18dc2438a9f092e129434e873304ea037c0768a4b01561ecc3d686f31a7e03ec02680510dc624a44d68a9512ee1854544895c8e67121c08e8961082e229c1b68985108e24fc422890f11aa18dc1e881b1050a0df454a89770e12230c2c8819b093a25fc5a581c10f16272c4cb808d0712023c099807f01fe1f942e487bd0d0a11844f084cb03ba08243a887328f7b204c40886f30ea21c9e37b8d3f15d51c262d78255146512762998d13033630843e6437d890e0e9c21f84c5132e08bc0e0837d0be2169c2af444992da19e433b8907074e0db4423893f108a243c16182c10536198c30c86250c6e0afc11283f509461ab42ea85d112fe284c06f860b011e28bc38486e911161ef4065846d093a2c9c208842b098612f449480a30a162a54295897716861a142c089e107760414224872702412d0e409880d0e5e1d1c3e38b2b1a260502593c46d019618dc0f386d90e320eec50b89a1101204941ec8685003a361c0a04a4b8772291c1fd895d062e292a584c241049217c42d788c2953f1ab426085d5132d28ce15a8c40945f265c24389b89427128c30f8627145e30fa456c6c71159281e1c78bb51265245635586a9094a3202456c225131a043446a82c305820afc36686cb05b2) (q (ReplayFast.packedGroup 6 0x1dc05e84c502ba0b6c5e388ce817b19645f98847010a245433b89070c4a17541fa83d1087e051c54a897680ef1964366896d108e021448a821b0bc2089403b816d0e65016605e888d131633ac454827b12c610b44258ce70da20df416882cf059a2a6c4cb81f100b2008e011867918f1008e42582cf132e2a6c13d89630c9a18cc21686590082109c3308801027a1db401182da827b04f423b89b8804718cc326842d0cc21fdc4d088010e8e1fd43d5884b1536023c1dc89131286125c250832f07f224c407980ef062e074c57c81d513e609b40118c4f136206d44c044278aa614f42a4892b130225e43c585d114c62afa02cc3b304820924462865100d62a9c054893100b211dc2508b1286fb0df45a1427b99d6212c32c84a319ce09ec1678a9b132e28bc4dc8477084e24c205ec6c7017907c61b086c8817b19641e8884711161b34365896d130a039c1fa80bd03e20b441678a9b132e11241d986a109421a9436489070e120954553470991161c2426b856d09be17c46ad809904d631cc00381ae8e1318ac1e78007002203440f9826b0af616640d7469d84822c2412485f1120e167446141f187a20fd405e8985114e211c32c8041044a2fcc38086250cee241c2438141074e1a742528b090f7a230c38482db0ec61eac467899703e1233e4c288470cb22fcc33b89070282125c20b83f504361ccc0718a47149607044ae4709914e0e9c58488470282129424b84870cb22fcc1e883f5017a05740b684c5087e2a544bb814703e307c4046414787a20fd421f890f127e196410d81470e1225fa3dec3a70b5e1ef2384c533082e0fd4689849d0f861f340d881b30f561d1c5258b2b1361051e0e08bf681cf1b2c4c286cd12da222c423865912c2128c07382cf08922a6a073c147146102f632c867b10520b34073828f17f202f413a8cfd1916136c5114449908e265c4dc8a2f08ee241c213c67702790cbe1d9849709421a9438483fc81cf355407342d5962610fc25f427b8cae28c45f9844918f1051e36386cb028d09e6216842712d904f635385cf168e04362438b1c80bf1b344b6404185aa08940868041131e18fc02f40918d0e079a02fc05f008208944c6864d0c66105c086898f07a60afc46789a3055e0adc46c88c70da22624048845f17221a344bd857d05ae22ac2a48b4d033619844c18771100219740d886f304ea037c0f340918582017c1dc84170c9a032c09e81670c6608940208917128e2134552879f0f521bcc39781e701fa1e74092827b020a09e400c809100c60cbc4e149a3808208944c68225021a01044c783d30d1e1a4462486d30da225c44c4890988ea34ea467c041044a26344478225021a01044c782b9188a1e823eec3b713451e760b380cb0241017e0208225021a263c31f82250082017c4c64297852a0a5c14c8c7480bf0894020805f0f410cc606586f30fba03f202fc041044a26340208225021a263c3a0888f01960f4c4b2842d00be0cc434582b7118e1e7445586d1131216942cd897b183215240cd849f0dbe2b344d247e98c66151c3308999186d1e762d58a8a86631a44624847518321b442cd898880bf18cc2168041044a04344c78741111e032c15f83d30f3a236414c816705860b044a3868f0d1a0adc22f848508ea231c60c856300be03f43ee83310f522a6202fc7170e32285c4d08125088e018c02f8b40866318cc21680cb008208944b2894700921f743d4880107b2198417683310da214ac496898908762dfa3eec0cb02ce1bcc39781e7024204940488d5c8f3b0abc3488c490d1e11d455b8c188e3b12142db8a0e8db728442d88bdc8d3716ac3ec45e3885a109c3ee44e78196119c37a432b852a222c4b682a3121108d6579868f08fa2fa2020c2d50081066608e884b051a0a3c5fc8275115206c411a85490ee2265c0cd869a83271964146828f0bc62fe405e82751a92322a025c4e10c550106020804b065502ee32c86ab152e09d2025c0bb0f3a1b4432c864d0c7e08941e9841707720fd415f83d100962b6435586a9092e288450685d50316037c56486d30196220a0c5c18b04e9050e3548691158a139a025c2bf044a2b0c32c864d0c660f4c20b83b907a21aac24b804b148e0b643d58ac90fea032c323404b8c7e196415f8bf30d52139c15b86ab1756129432683f50076037c0a180e104ea08f4046808f1466070c5068889118222940b3824903620afc485893b1112234c46088a505821c140c986db16ee012c0cc871c83271aa411e81b117e605f40c981c30ee2103456b8ca1168d139e62484e70d1d1e7615f82251586196405d863f07a60ae462288cf1441139e2b58b468177277c15f83f5044a0f4c32c863f082e0ee435586a9092e2eac46a82c105862f14445816701961b544b68bf3094a2f6415b88c3073e037c07681e7159202ec38c895d0c5627f426a88a718da25da1cfc2251a8e2b0c32c8275114e08941e98b8d03621aa45e2888b0b7e1aac422893f0c7e0f445f984a5011a023c374879d17b20adc461839f120e10342b989b303850e7e2588845121e24fc11283d307a20db42428ca10d1a25dc683857d153a151427386f1073e1fa42f24bd998921a3c2b58906978b18fc15c8aed0d1e15ac65e4bad82de032c0f38d5315592eae31f8c01055e0a3422b8c490aea2d1e1b58b4696bb) (ReplayFast.packedGroup 6 0x19e448383a70cf6198c313846d0482017455d8737159e24a2403c67b11aa19e4331865909462d3c1fa846d0c6e243c49f8847108a032c0b3804114261ab406f80eb0baa1b640f3808d0c260eec38b8719011e02443ab8a1710120b6c13f8b610d0a08742b288ac8fa319642518b4f1316211c0118a3117a6325c64182cd0b7e25fc04783b311aa11c4208842b098612f449489ff013a1604399c90707921cae13789f08b03199c23686370196059c020836106fe142c1a6855b062e229c4bb8d0d0fae1f443b6872f10120b6c5b0879d0d0a091c0828581115911c64238c83076628c41668c970cb2128c5a7898b00461ccc48383c90e56184c36c80df08e2103a395c98b11aa199c04783f508da18dc487893f108a059c020809105b61cac2be8685100e204c3a9c7570662087413f472b848217d413783428123199c23686370196059c3b28753142e202409283770d09017623680cb02ce09043a785f500ba0d0c09280df01221caa406c3c9192e128c567845d064a1e8e5eb81168e6728c416688d5108e320c04783f50046262c2368637121e24fc42280cb02ce01041b687330ed7184c12d83db0f521db4379872f06620b6c07e8125048a1d1600c89ae8e670db44c58a31059a2354333884719060ecc04782cf192e19642518b4f07ea008c2368637121e24fc42280cb02ce04740208733070a0e1c3a982db048217d43a782bd0ed60edc1e5874507b51dae315834301d20684109818d03f50d0e207834306491d4e333846d0c6e032c02087138ec61d943b38757142e1a1c13f8b6103ce26841ed8a3907761c4c5fa474f848226ec3a5cd9111851cce4c58a31059a2354333884719060ecc64b897f059e19642518b4f07ea11b4065811d00822b3c4dc8929064a27fc04b8bd70e6e0e2c39982ed057a0f643a2c1a10f3e2acc10947378afa169c4bb82f10a622f8a399c93f0196059c020838b13760bb446183d90f521db41988727848a0b6a384c0e304091c1e2cd88788dcb173c2cd8a6d0be214ac12086c98cc226d416d46478b5635b2238cd1508110c5627c831500121ed2159c66b0cda11c2011c2b30046220c369888a80470acc323865900460ae411283d315da1a3c624847d168e166c51046b7995a166c4b5467d922224e42cd89748c8f008c1598659057208941e98aed0d1e312423e8b470b3617264b684e58daa2612159c22500461d04445822500461d04159849d8da22222159c659044a008c3a086470fee27f44d088010e8e1fd43d5842d07a619f443d83ad0b9222043268871093a221415985cf0b362d3c2f8868f0f161a3424b82411602221c22f84e516990ace1598691141e2c040cd86b6893b0eb424e855b14d91ade2be85ab14061f6444384a10ba2331233ec659044a1d0432387ff0f0e1fdc4fe89a110021d1c3fa87ab0c6610b41e9867d077221c42a980510d6e0bc41eb845f0d22351458046b78bc22c3c4428c93093a221c0e68b4e8cfb178425883d311021adc2518b4f093a22144ca857d05661a322e4c4a3159e2d3c159c4850565127665083510fb111262a382f1186e28541ec437d899e14442b387068177196433d86ab154202ea13dc847165a10fc26288b1097e0e9c250810c839b125c67f410d8cb2211c4838a9b0cee2452084c6c7198501de29c890280b3044460f867c8047016403b888d13160ad4462810919d6339c4c5827b12c619341dc82490c6610b4425865900820f442f0837d059e2a6c01189970766121c08688b10d421a94197843f084e02f433089791002066c3b6874705b603cc0ea410980b201dc45440e797822bea03bc6c71986222c15688d5056a230c45380e7082e0fd412480410cce1b344b68845121e24fc42386370cb20f4403b82cf1536265c04784490766125c25086a10d4a07345a3856307f625dc2c8819b027a058c24e832900ca1a1423084690dca278439281d904121d2c3ab827f050609740844065882e16440cd813d02c60ee4124880d101201943e381db03b2344c59a8a7f0e6e06ec0a3449d87a210fc49484c500a2117c5c3413d8492199c31b804105b61d94404868508d204f21fdc59909ae18ac2bd83cf002207ca0e6c0410cce1b344b683b3011e178420b83f50492222c422890f127e18dc11283d106c60db424388b1087e02f44bb8591033604f40b181cd0d0a118416281d904121d2c3a787570f8e09fc141861104ba096c27982f70e450b160b185910492199c3a286e913c21bfc3f384cb03ba2bd43a5874f0ea61f1c68985c8839b066c2c88417108a243c49f86371026203403287510f4607740ec820d115a2edc17b82c4827b0924333863700820b6c3b287670e9a20243438d3f19c21a1205ec5a70ab617b203bc88b0d9a25b4423865917e601dc3568141193501de44582ad11aa199c366896d0cb22fcc15a88c3114e039c20b83b907ea0924487893f108e18dc1e88497094a01dc4cb808d011e02f43128677120e0db4243881500da22c413a843f04c206c454a813312ee03fc2c8819b093a25fc6468317027a058c0a3874d1012082434281dd03b2118445641478f5a1cfc0e683fa827b092402082db0eca1d9c3b5874d0d0e1c9a05ec65917e60f4435485d10b9e02ec40a890680ef0104366896d0cb22fcc2f083f50492211c1128085122a19dc4838487074e))) (q (q (ReplayFast.packedGroup 6 0x27545da8661062e14ac55740e78cb22a6c3568497094a2b24573808c81271b1c4b183a71226250c42480cb07a2024c4bc8a95125610fc3c8853b0fea1bd422f87ab039a12f2049c64d077218cc21680cb02ce0104264852f0cc21fd440087f70f9e1db437989a10c2a2d5c16d81e701fa039c049822101c61c12048c6c70cf219dc498884b085a059c02084a30122174435688a915362a8c462824905b61d9c34381e716ce037c558892a81231b1c33c86771262281c4258633085a19644c0864b038a02442be8abf070a25e4567852f125619844cc899481231b1c4c083f51226250c424810d08be02420e2c4a31536284c35685d50c1505f601180470d8e212c4c38633085a19640658167008207ec4b1864d043a0ecc111817d15562aa449589790a8e27bc209417d8046196402386c7130e07ec4b1884b043a032c4c08327043e006c0be86f48037032c21686c712c60ecc02081670c661934111801b038a0ee422f846308d6084c352831b0be60b6c2958c3b0ecd084e1d989630c9a18cc21683d10d4e0b5425e85e7013a10fc1a782ed13ea26843fb82128637023c326891312862124250832f126230540718563183a23120e2c57d0b4e16bc4bc88c5169a22a200dc3b30d8e258c3268943109218cc21680cb02ce010444985f10a5616fc33086f50fea20043fb846308d61f3c3b686f313420b6c0f380fd13e6038400d84cf038a22a2111c24105b622a43b384271875087e01186c7130e212c0fd89630c9a0ee421680cb02ce0f4454f421d8cb22a6c48a41fb80461b1c4a1884b0c6610b432c80cb02ce047402083f5094628c45e98c9719062d3c16882cd0b7e235c0fd8931101a117c10e88010fee1db44d082db01770f6c3098a0b0175087610e89808177059c02080ba843b192c31982138cc205f629e88a8821b192c21680cb02ce0104109810d0c1205f450542138c9618cc21680cb02ce0104308861307b605f63cf87a90f9e1db419882db044209042958892821b10b40658167008205f408682db0eca285c4d0887c83f71b1c4c0864b0c6610b406581fb0afa0e142d38acf12f224ac264852f05e213ac50087e883f70db436389810c96023c1fa89131286212421680cb02ce0104048845f03f605f4304866b0cda282c3c7879f0f521dec3e7876d0de60cc416d80fd043e0c6a0fdc6c71226250c4248633085a032c0b380410ed505f60478633085a032c0b38041021a1c4c16d410d8c6610b40b380410482224c295866101771fd43a9880081230ecc4c084a30c6610b40658acf137224ac19280970f220e2c40087f705da1bcc4d081e707ba037c1db840e808f196401180cb023a08944c2804707a602442508a9302f90246011811d044a0f4c05d89610c8e024442386590196059c02083d117d235bc086868d0b9e021404183b308be17c4120825505b61d944d083fb03af341c552417d81760c9c4bf8961108e19641e8847506a212845f98a0f05aa341c4bb86a7153615f42d685e70bd2027446184bd087e0d3c17689f30f4a26a46b088a68177191c0488659094628c45a782d11ade017623a880c808f2614487893f108a008c06581670082262c31b846d008e25841dc8417154a1b643cf87a901c61d5c3b686f30e5e0b6c07e81250126006402e86630cf61fbc46a820706ee26bc033825b0dfa09fc10e870280bb01040118167131611b40658637130a011c4b08aa50f521db416d8241082e0ee4423865900ba174435482cd153623541d986670be215f43f7405d8046059c4c5846d019618dc4c2804712c22a943d4872f024a105c37980fd003201043b682db01261e741dc86d901c21e7c487893f108a25744bf805d0122235433381050fde081c1bb89af099e2cba048c65916e60b34663405d92fe2614023895d0046059c4c5846d019618dc4b08aa50f521cbc09284170de603f400c80410eda0b6c049879d07721b64070879f121e24fc422836d00ba235433381050fde133c10389c304b626ba02ec985008e2574011898b08da032c31b8961154a1e7c3d583b9082e0f4416680ba808f1964011811d09462d3c04886070c02180c0eb86270cf619e402e8907082210ac1d384c3097a27c42028929070e0e141bf80eb0642011c0ba8345011e02140518abb0b7e05f20ebc0910c061804303865909462d3c423802314622f4c64b8c8308e20b3c16685bf011e0ecc208842b098612f449489ff013a025c399817d997e23544bf898b08da18dc065816700820d841b6838506fe142c1a6852b0ab60c5c453897702fa0b6c3b187650eae1f3c50b880904fe0a042898b610d0a15940828223115905f646a898b08da243c42280cb02ce0474020874f1b220af40d0821303ae07ec13f817d0eb61d743e3872d1a4a26ba048c65909462d3c4c58023023a1f44313867b0cf2235448383a700ba104421584c3097a27c42028929070a0dfc0758321008e05d44bf8345011e028c55d85bf0b01017632c84a3169e19e448383a70cf623541fa8023131611b431b890f127e211c42280cb02ce010402e85d10d5a229c54d8b09011e024202ec65909462d3c33c89070cf623541fa8023131611b431b890f127e211c42280cb02ce0474020880715361a7c0478aa3057a0174048c2db0eca02444d0880e80bb008c403869f059e25fc32c84a3169e) (ReplayFast.packedGroup 6 0x211c03b8019082210ac20b85e31252258454d8321075e128c53284bd0d4e1214660401980ee1434487893f108e21141128023008e01741e986590196059c08e804107a2024c4b083b900aa117c2428475120e158c2eb840d0d4e0b3c16688d51a8e33d416d83cf0ec61d943b380ab0eae1eac50b89a10d0e1e740928b6107b6282c1ec80fd020a00642fb85ff04fe0dd44ce81df13950156020802302ce011c02e822507a601dc42385e10cb21a4450780550d561a9c54d85d70122241c6a382db0ece1a1c15b85b9114e13545b3862b12520f342ab83af1a62141c25e8309067a35e2048c04700ba328407340558046011c02e8a0f044a0f4c020811d02ce032c03b809312c21434487893f108e0f4424b84a1094a2fac0be8d0712ee023c07389070ac6136c2d180911186118c235824f0ede0b6c3bc86f90ec61d943b387ab134227f434389f3082603f417b831d00aa31b45da40e792ee0f446838023008e0174507857d044a0f4c020811d02ce032c03b809312c224fc422836d0e3a230c12782db0eca1d9c4d089fd0d0e2a944f981e708c60bdc07082e318d6229a049c65909461a9c2eb8c910cb2128c35385d7108e28c454d82cd05a2024c08689068127283c2be84a319421c741d48977118612f4127843b05b624a43b2854305e2316203bc90f127e211c42282250046011c02e83d30bc219640658167008225fc03b84110856105c2f1892912c20b3c1668a9b075e128c46a808f0d4e12f42df85dd0ad6117c2b1868f1a8e0b6c3b28769142e2d843ce81250206041415b88c300c601844f0899d03b206dc3854077921e24fc42388450046011c02e80cb02ce0104049896101ce0b3454d88d5011e01dc22f848508ea241c2b18d4705b61d8c3b28757142e26845b0879d024a2a9450583d90206041400e85ff06ea267413f81df13c101de07382cf012625744b0897f044a011c02e83d30bc21964507857d00ee062c56e86a6831715f44238a9b011e0ee4487893f108a08941e984b10046032c0b3804107a2125c2508ac917d6241c0718d0712ee158c2d1856d0a5a14dc4618091049e118c23582db13c21dbc3b485c10f321e4c5c04077908e039c54d808f059e024c4b083b912ba25fc4878845044a008c023805d07a6178432c80cb02ce01041e8836319421c742ee8d0712ee230c3538537049e125c16d8ac90eca1d9c07089a113fa1a1c4f98077073603f417b81971a79039e0498961077225741128023008e01741e986590196059c1e886a90d56125c56480df01c6039c2ec818a81cf196411283d30d5217842ee821b073d024e1128023008e01741e985e10cb2032c0b3804107a2128c51886a7059e17741b4856b0ae62f64346845f1a8e0adc31582db01220f2c3b28d071a62268448240918cb2230c12782db0fba18aa02ec6d10d96262a023c6590046032c1128047085a18cc04883d300ba024c4af864d01ce072c0e2845f08ea1bd449e852b0bae23ec3538317092e2e8a0e2c05d0cb2011c04880e703960734049895f044a0f4c0118633085a059c0208691141e0714353856b056e24f4222857d10862a6c04782cd11a6257c32683b9127621044858633085a008c0658167008223042dc84e3114a092416d87650ece1d344d0868713aa27cc1b881e701fa2d9c69f866101c60bec0e4877317ea08220e2c64d0942290448881c4839b2fcc206893c8397011c048805d0126257c3268633085a008c0b3804119421c740e2c8c1114a0a2c12486c882fb19640468a9b0bb61aa2073c09312be08941e98023019625f4073817d0d1a117c37a853d114905f611283d30cb205f435586a7059e2b720bec64d0772210c11283d30c6610b432c80cb02ce010424b84a1159224f4520867d01c6158c2b588c113221aa437a86611536118c2358801011e2cfc3b6872681cf25f4326893b0c6610b401180cb02ce010465084850e3a25d44b98a0f11821324330857d169a1fd440087f70f9e1db437989a113fa0b6c0f380fd13e608843844093844a0f4c32c802302ce04742518a310d4e0b4416680930bae039c49e8475021b0f2422e811717ae146c59c40e7844a0f4c51882cd11a6210c54d84a300823284242871d075225d425e88c10876249c69688a4812708941e98a31059e196425186a707ea18cc216802312fa1774325856b0d1e1a3422f809316ea1982049c93b02ce0104400876d06620b6c12282b711810176112809107a61964011811d07a2191c02e8093141a174416782cd0d4e1284073859b09b61c1c347868d0f1612d419185f10a52083c51981f28127008c08e8091044a0f4c02e8647008e18cc21686590196059c02083d112ba0c9c04983b30dca039c23a83510942283c25e89b90d4e179c21f809d069e0bb418a862b076e0f743d489a10eda1bcc3fb82db01fa19840e588a30a5e2282073c659168d024e02e86470cb20874043817501262d3c16a847506d5024e32384a106d6166c37284b50d190176323865909462d3c5a38a31059a0b4402e40918046011c363842d0196059c0208987109605f431286630cf219dc50389310122258c1dc864d012626042e880e71546231408686a11152092416d87650ece26843438d5116ce117c4958c95155504362e8864d0d8e18cc216816700821ab424b88a904920b6c3b187670f56)) (q (ReplayFast.packedGroup 6 0x90412a88a70652230c032819b0d0a04f42308469028e1d3457540678032185c30c805d0ba21a9c2508847043a0ecc321897700aa258430d80670a561564453832312521a74294841300a206c462b87a880cf006430b861900ba174435482cd11aa199c3538497108e08741d98083011e01544b084170772190c4bb890f127e21142f0861b008208945428521169217b42f98317036215f412080a304aa026445387ef1186117c230846d08d2066c4458d5b027a04cc0a382c501fe1d6461c405d80321864423821d010a185c03380cb111601b45a7805c80db006403380cd12fe01544ae8619108e08741d9808f12c2105c1dc864312ee243c49f88450c5a010424b84a100da1a9416688d50cce024c453869d01520b6c0b180f501de291c3d987ad0e8e185447181d281531d8c3b387ab0de20ff40788076812714cc453406d8c32211c10e80cb111605cc060870f0b9e241c036848704c604ea033c0190c8625dc4bf84c900aa257430c8847043a02140478961082e0ee448788450c2e18b40338b4f0d560174166888b11aa059c23680470cce1fbc3cf87a90b22163c4e186f30e5e096c07e87450249019e00c864312ee25fc264805512ba1864423821d010602144b084170772178430b84a100ce16fc2e786a5120e205413a8263036233f445387010a66222c2888091977a011a033c01900aa2584321897712fe125c26984a10992257430c8847043a0ecc04784170772243c49f88450c2e18b402086a9059a235433388a70a661a7403386d9148e2b243d987ad02c61d7c4d089fd0c2a2d5c6238aa506e2344c37389ad08c21a0c0f1879517ea1cc2033c5330082019c16d816701e602443d48747165601da048c0e301c214cc333841707722a944f9837108c20bdc03b873d0e7e1d5c2bf86150e4626c40f0828280ef2be40e981b51361019e07180e10a66199c264841707721d8c3b287570f9e26844fe8615188e011c5528d13136211840da81e30a21015600c863f00aa262c67380190c7e01544c5864312f2187430c86170c5a33ac216884b0946325c5e9821d169e26042df85d50766192c264852f0cc21fd440087cf0de6143c18b840f01be079c4468173145e334c26040558212006431f805519d6017c02ac6c70032186451884a30c8618744bb805508221caa02ac4a30c2e2d3c30c8bd30baa211c641805d111611b464b8a310c3a015421d872a80ab032c30e8617064a24a420782f101be01541ec405d908e265c5178d631371011e065863717d9008e45985b70e9100763da862a8033007436882250046006400e8ceb07a618cc13c8a2100ba1d943b386d313fa1a1c37888390cb2011c50685d117a20b3c54d889f16ce248452885590762090412a85ed117a15f42d2896711f2066c577405d8046006413c801d1442089467583d30196059c08e804107a20b6c12086d3120224d441c8659008e28342e882cf15361a9c528808f092e01744908cfb141e259c2d685ab0d6e0bc42a388bd19121b7c122895b033e065c1dc864d13622b22023c633008e1d9c36989d512d2192c330853d113d011e0118ceb0c66032c0b3804105b61b4c49a89690c96011c2be85ad0b4a22f44b38b4d048a14bc33088010fee1bcc39789a113fa079c07e8a0317c2080c102813f023d011e3258839126a090432c8225004633ac1e98633023a05dc06581670d1a117c02382cd1536234403387f71342354405d40678c9618cc3c88661124214ac5fe404788be20e431983d1008e2b144ad84930dea0dec57b405d8d4a112c55d849280ab27140f340478cae1aa43558ac50baa12ac249808d06f60e1c2fa80a90a5601243908660803b00644b686d5044a008c00c830307a625b4233890f127e211c42282790196059c02083d1130a00745068bd1059e0b3454d88d5011e011c120825505b6229c46187630eca1d9c3ab8a1713421a1c5568b6114160f640f38d3f01620bb438a8b1103ad011e42383d114a224a467d897714d2229a00ec985044a008c00c830307a625b4233890f127e211413c80cb02ce01041e8804712c2015416d87630eca1d9c3ab8a1713421a1c5568125154a282c1ec81e701620dd400e85ff1a0e037c2d28b270d1e0b3415b88d51186041438f827e80ab00644c2830300aa16b43a54055844a006418183d300a9011e4c282250046006418183d312da119c487893f108e211413c80cb02ce01041fa8c83011e011c16d87630eca1d9c3ab8a1713421a1c556812514160f640f380ff027e02c41ba801d01ca1c4437f80670e2a23541668c00808f089400c830307a6261432c805d0d4e011c2f485e71aee229a023c659044a008c00c830307a61aac16688d50d4e16fc5a78241023a011c4238c83011e25fc4b68467121e24fc422817704f2032c0b383d10d1e024448384450792024c06f81e7175a2ce438c82010202131c50b89a1024a282c1ec8375056e01da049c9f1081e0d0c22183410be90246120808f08ce243c49f88450196059c1b6837b070e02a402480fd0e32080450b89a1155a04945b08a0b07b20414081801d056e133c03bc8c3048a081c0ff856913c10176112801906060f4c4c284a717d2015634782b70e95011e32c8691141e2e442cd8be90792129c22e86ab051205ec00884e11671006602386d1044a011c02e83d30cb2) (ReplayFast.packedGroup 6 0x196431584c70152342409788f9160e327c330412f8d8a1b4c47940a9860623c200ec66f091e007434a405d81b21964322812f00ba02a2058c41912c202c443540a98882301a02ec6450cb204bc093894901b2047402e847b091a317465686cd1449017609783f1196e00d417f805d0c4a19e46468a25120e1b4449e405d968e02a40bc808100ba044c172413191221b1c453412f8cee2ec2093c0d90cb2191415c82b5024e04bc1f683f1082211041768cb7060e0d1c17f813111f604f40a784ad08aa05e43158081098e0b944f282710a4617440a08891114e050e36888a48283050c0a3814111e605ae672898a828f25dc47586d112e9050e46088c30da222ba0a0c6350b1a066c27989fd0fee050402f88f082832b5c330864d19dd04f632283f1021e047c1b582e48263036432283f107da110417f83070822196409880bf0096043c08f41318fb61f4c3f687bf0f6e1f8c2c88b4c823f196432289e5002609bc33b862b0ae61ac2087c67908b9012e256845506d2012a086c25f027503fe1b08679062613ec31540f5878e0f1408d40f38cde0aec4ec40f1875e30a2077c64d063214ec28a40e7878610dc32289da81cb0b7c17083fe8177129c3f940b1883625b2036c63d18363262033cca91b05016631e84e9193100a63378b24803300a400c822500b2236414d898f07a618fc14b4059844a00a400c8059111e0a9c4c7863f0546231c514829513f6279c4c44059844a00a402c87a1044a00a40338741131d019e3638059844a2634014c01900da019c47f822500b20f4c01482950c7e27ec00c80b105321272058c6d111a502ae4dd806b011902a6254810e80cf00a4368822500b2006414a863f188a0f4c01486d300cd01b6112805907a6006414a82cd0cb218fc0a140678c7e2bb4682868e80b300a400c829500b219ec327806711ae0a6444686790cee24c4425867b0c3e1b444c385af00da09541688ceb0f7a0502036c0730dba26ec10a8c2504ca02140458237050a09d405c81390262121c0bc40598032016403680a911ae0a6444640a9854e0a6c43a406d80320164014829500ce223415188c50da2261c67582cd1596196451886a90ba205aa02cc02900320a5402c864f00ce212c6758ce7043a020c0b98257076607c45538931094226fa033c6c700510166036811d0052006414a822500b228d41668ac3132e1b1c33f4059896201643218617005218cc2168019052a089416686c101520a9425188a912f2019c124864d033102a630b86aa80b30164036cceb0051017609c80970269016600c829500ba085c328805900da024e32c87b880db010c0228c5e80bb196400c822507a201b402e84b1052a0b344148a3f0d8230c40f78a8d054a1ac4251819280db006402e829507a2035406887b900da0b341468c31031a3032036c2cd146101760068005001e212c15287b680ab2904524859b118100a6112802907a61a0400c829500aa222c1518a27118627ec272832a80ab089401483d30d02006414a8a27188a08d42e440298052186400c8295144e0a9c152829b1116230c46a82cd03da0ac2020c3c9094e1022014c98b00320a6c46a867b054a0a9c14a888b1ab234cc1668b84803300a431f8019044a01744c74029844a006402e898f07a60154319842d109e010445586d30da225c44c4874100da223c15b81670196231c12482db0eca1d9c4d0868713aa2d9c496809312f61524330864d14b200a44b24093964a16944cf855b14c101b6323868f12121a42032c6330a8e19843fb89a113fa1122014c559075a10ec1908b6518ce0d4c616802905c901763638055844a00644c6401b88a612ba00cc05d0032006c31f8ce68037017400c801b0c7e33aa00dc06d00ba024c1dc842d00320104363801b00aa019430b86190ba21aa416682cf0d4e1284326862d0c7e212c46b821d07660cbc0778223115217c45288c15125634b446240658c2e18642e886a7092e193430d862d0c7e22a421386610fea1fdc3d589a1176a104c18b8c8d1255015631f8980803701b40498019003618fc06680cb0032017432683b9085a14bc264862d0cc21fd403282cd059e01543d588350a2e20043b687cf0fee1b1c2f086190c2e010411283d11226212c46b888d043a023c055832f01de02a411082da8157212c4cb8b4f05aa28bc66940a993fa1324297864d0772038c4d886e90e0a18543f3866b0cda1dbc2e382f50a2205fc4e9401b8032024c036863f00ba193400c862d085a14bc33087f7134227d417b8d5108be2bfc1dc84c90fea019416682cf00aa1eac28b88010e8e1db43e7850d064e1b1c36986190c2e01041e8884b11ae0874047801b111a0acc4cb861505aa0cbc4d8822111520b6c079807680db017400c86c700d9024e02e805500321b1c033406d8c7e2ca2033c63f12c5019630c86170d561aa424b85bf0c2e1eac3e783fd15d2144202ec019144e042402f80550032186430b861b0c5a0f44321884712c225dc1dc8417043a0ecc02e85d10d4e128403380cb111605cc032852b0ab2229c191892904f61a7429482f100a2117c0d881d318b60f5a032c067019a032c00c86170c3201742e886a9059a235433386a7092e211c10e83b30106023c02a8961082e0ee43218977121e24fc422861b0c5a2a1429085ed0be60c5c19181b10afa))))) (q (q (q (ReplayFast.packedGroup 6 0x93454e404b91d622bc0cd8890805b06b406b401d823e196406c864501fe00b445388f1131621ac00e86250c4e19ec33c867707e204b448382ed12ee0b2c17f830d070624a402880a9118631345f282b5009602fc05540a98a9609240cd859111fa00d653c84ee803b03fc016886b121e24fc42388f1114e047c32c80d90c8a0f4400e8c3d006a03cc46184d9034a092409683b70786305c097897f12ba02a417683051252349c028841f06320cd43bf87890f561d1c1ff86ed03a6037c03b81b1011e2a6c13a40a9803a30f401a80ff005a211c07981a50c8a036432c811f09b204b41e1812f078a207404d811b027a04e204dc2cf04da063c2b881f6803b03fc01688f10c8a262c43588a7023e196406c8977003a0fc431483c3078e2b0446182490d9a25b452289290646014447e873f13fa344c4bf81090ba21aa41368528803b03fc01688f11316211c054801d043a042200ec01d01520bb407f802d131625dc31a88f10c8a21ac453811f0cb2036404180e7118609240cd859101e20ab404d813301ea0fb4315843d098e24a427980510f9a1d1c47e409b805e026c61340f181b2047c054813b01e200ba073c2b516b102a607f802d0151017e4c586cd11e1007607f802d131623c400e80e700bd007607f802d108e047c32c80d90c8a043400883c707da007425c817315361aaa086c0ff005a262c42388f10cb20174366896d02e6265c54d8b8b04e903fe08f866f15d900b608f865901b219140168c3d006a03fc26c81a5021a04b431383c3078a04bc09c813d02ee140c2b586a882ef189c32c8abd0ac1046e40e811b0a0d04f61828a45027904e632280d90cb2047c09683c50786189c6548b47103a141c2d3811b148a1aa43558add011612b2097c4d90cb227440df8323031e313c294823903ed04b61f88cb9199e18aa08dc5610bce1aa2086c02d01fe069426c800f187a00d408f86590c8a0b3c168826d1536063c0fb83690cee20bc2b883c314762ccc18283e30646313c2b08b4f095a265c45840ff805a03cc42586c7104d03ce08f865901b2191407983f107da32e4182830f05ca32a408989e5021e03a4250844081e700d408f865901b21914314862707860f1c1e287b904160c3c0d683eb0236291408680f3153601a407f411b861e141c32c8441027a0d245a386e1006d0436314830f0c8a06b4283811f01b2082c1e28627006a291407980ff00d21b8410e800b081a158207fc133006e05cc02d40f381ea04b4041805b006d00d634c82ad059a19ec53b8b85006a082c56180d7834a0ba2016c11f0cb20364322869901ae039c07982ad059a19ec53b828d051e2e1451f8c31006a2b0c5fd81ef17f2202c67b802d18d103ce06b80e71a12047c32c80d90c8a04346268be5056a06440d3804b148a0bfc21e82ed13b623741e383c50f722d1c0798045189e1f4c3ed812f13a620f44d487fd12ba1982025c0e7023e196406c864502ee0fc44ed80ff005e02fc09c813b17f2046c0b9804b097200340468bbb04e905de08f865901b2191434c8627078e0f143dc80871586046c0258134821b043445781298d8e2312086c0d701ce342432c80d9021a1b1c4bc88a910da258c2a4812904921934210866110021fdc3a389fd1a9e24ac52282ed09de274c2be858b13021e2c4c3414790a6108444e410d9a1223cc475889110ae16442a4819b11ce193408684210cc2291469c87f6821b239c326819b0a92164446f8051086a2d3436188ed11de1744191866110021fdc3a389fd03a22dac0d884c70a5102ae08f80d90d32097c08681af009605e45618085014602aa01ac11f01b219141f88699055a0b3433d8a7719162e1456180351ad5050632788f3115e0a7c464413d8cb220742b58c08825f1f6c29787d28253066c454411f8906123c08f412793a206940d682e6823f035c05440f38c8a313417382b50ca101760a580ec80970b4416782cd04be036408f804b005e0c4c1b08363091a0e0409c811b001a00444ff8cdf035d012e167804b00ba265c07980b19096209c363884680bb012c626811f04de0b4406c86590c8a05e453d80b1010204a41e189e505ce1ee4350840e8097047c13682cf059a0afc0ae80d90cb219140d7804b001e061c4cb8a7b14fa10bc23d848d1a1233a400a862b07860c8c627895d124a017208fc2cf059a0afc0ae80d9000a00d40d3899714fa012c06bcceb11e61b1447440b1803a110406b80b102f1035e1e283c70c4e196404382d1029e047c17486b101ae3352058c441064600741e283c70c4e057406c86590102021404182e9095a03b401a81a701ae002c53e80b1189e175c41f40b1816219644ae81c318be09d415f804b124a342402ec6610fee27f467588f3112223b445788eb09922daa025c8f1114e24a4435897711aa34b4461401d81b219140938949003a110468e401d80ba047c0bc80a5013a191432c804b064e04bc23d848d027a00741a7800b169e157208fc65901160b440a58802803b049c4a481af025e123423d81290c8a196402e801d01b2020c025811f0fbe309436381a0827b123423d812900ba049c4a480d90cb2191401a80bf02f2012c040811f05c902fe04380bf05c904be3228659024e017400e894901b20fc401a82ff025e19e433b836b0ff104be01a81af03fa0bb44ae80b10322) (q (ReplayFast.packedGroup 6 0x24ba255c4930d5e0e0a254c4350f19124e20e89c087270e3c1c9850e891b0e9418e40bb92da02ec3408ceb11d111ee40489a1055211b408f44718ab62812230c73f13fa344a22bc4d905d51156095862a88870f1c00289dc868f049c0698346817702ec4b6410d94e6293205dc8e912de02ec45e82b70c7e1af44b8866f13f6288205dc45508ae02ec4b386d10cb225bc337896b0b4a00a465a810d0af220ba158c5a50561106631989e90cc102ee431845508c2220c151865912de19bc44f82490c7e006456c894d0da2288405d82db057e0a6c35486ab0b9e32d4507857d0b562d3435b84a7083102ee44f819b0a9218c44b7863f0eca1d9c4fe86f11a9e248405d8a0f0afa3584101821d051102ee4b786990cde110c157863f196a11e42e78c0908720f0c15d80bb0c56274c6c08bc288c3007422bc8630032253222ac6bd12e1112610186a684ef10e413b444392de18fc4b88ccd0d1e312423c86b6817725bc337801112d618fc1e186570c56137c65a868d0b561adc05d84a702f61aaa013c63d196a009a217c239084f088431544138cb2303a206c6a9014e0e7a204c63b171d0fee18b868887c7023c04643e181c203e21eec7ab0f9e2d4210bc01103d2085c69b402d844209d2002c00500590436002810c831b00140c643cd800a35ea1a8c00506a10f2e0028d7c868f00141a343b5800a33ca1d8c00517910b9600282e485d700141754367800a0d9a174c00505d10d7e002835e875f001441843a9800a27fa1cfc005153509560028254873700141da4387800a287a046c00501190e0e20e878c86f718cc216866086ef1f7c1b2c7eb012700141af836506ce0ddc3f68093120d0dde36387e2812700643fd863d0d7a024c3e040bf855e02fa049c0050cde024a055c0050fd60b941748411085a20dc3fd863d0155047e5058684802f005c08f43758a1a355a0bec17d023d04e609c811e838b14340e24127824e047a073c0e7023d0dc62868adc868714341a1436b8e0e047a1a9c6db023d0d465cb811e869f243408f43498a1a1ed21a3c945023d0d1667d811e86831434693433d87c2047a198ccf9023d0b26164811e865f33d408f432b8a1a2572193c50d19910c96206811e8643287408f431d991e047a18dc78b023d0c56627811e861b334408f43098a1a308a181cc53023d0bee5f8811e8467143411942d58f76047a162cbb9023d0aee58c811e85672f5408f42b18dde047a14dca0d023d0a5e588811e851f2a4408f428d95e2047a145cb4b023d0a26577811e850f21e408f42859502047a13dc9d1023d09e6527811e84ef282408f41c18382047a0dfc1bf023d09c6190811e84bb174c08f42578a32047a127c5db023d09362eb811e848b173408f423989ba047a11bc655023d08d632d811e844714342af42218cba047a10fc557023d08762ac811e838714340e1421b8a1a1772109c529023d083e290811e8417149408f42058a3e047a101c5d1023d07fe28e811e825b136c08f412b89aa047a058c50d064d022628685de810f143419240818aaa047a022c50d0ac1010e2cc85ec802f19542e8812c801f1184544400d8352135c6714005801e001400680170cb2011200bc00f001a001400b87fb0fbe006440d4017908e003c002800d002e1fc43698826802f02c431e804304ee003c002800d09021f7c35e86d10f82060400b8843141e1a445c886470b360c4c1b5831109422fcc1e2810f025605ea022c84f044a1f7a021c0870102022441188470086011462f884f001e001400686bd0fbd07ee39d85ca83db156c51e41e7849a1bb20f1c63101e104060808280823f23b40f188ed12fe047c3638980823f25fc08f81fb003a19140f6896911da120433786910d1a0abc10181e70b3607fa0f3c1e71945080e2d581ff8da225f20f3c66f0cb212845f983c503cd047e32281fb0cb207b44b481ff090219bc65080290d1a167c08f8ca283ff260447686c712fd07ee476897f0d7a260a0f8c3f105960c4a0f7c57d05da13ba0f6c8ed0da625fa0f3c62b05a21fcc2708011022d078e4a8801910cd07866258b3283bf0ff41fc80e10ef9075e4fe880914a9074e36288f2839b190469541cb8a8e23c20aac45702a9068631a81a11a25016631e8af300b219c463741a18b221c6a0ccc009034a2cc20c6c30705fe329204dc67716dd005e0c08199031a068400b84810c7a10f41f6862307d60bfc0c5899b0ad61aa45d781cb0d220c1c1e38859055e1f8c12f809a802f120431e843d07da188c1f582ff0316266c2b586a90d222ebc0e582af087a0fac18383ed078e216412f809b002e1b443ef41cb890218f438e85a3032507260bc88ae838b239c44888f110ae23b447581b788422d320d7c62909be009a0d0c19913ee26220ccc481087a060431e899b0c8e166c0c9818d175d064e1b580150016004c17282e907d106360c084810c7a0984348418b8c7a2ebc1f68623168d061e2c9820d06ea13ba0bfc6a9046e15ea0bec5d1181d05e62d18d4282ef14fc5f3413d90ee166c6a041398cb62e6200dc14f003504be1e28cd6823f047c5cf8bf2825b19e4531411f8942331208dc0cb16c102ce12e80b2821b06b40d28941197103fe143823703e503ce219866081e310d455a40e78caa31ea06bc36106d216e205fc6750d2102ae24083e88153) (ReplayFast.packedGroup 6 0x89447243fb8b4a0d4636389568537128407e422d92aa143411642318362131c109422d90be226c472894f12aa278c4ab822d0a52178421288b90da60fec4ac8181046e0a6c07e8351057e128415c82af0a2621fc466848d02ce34b448e422d92aa239436984251172226c472824910be25544a7819b0a6e247429784c90c9618c429483ad0a3a2564116894b016210845a686610afa16442a1895713c61964507848108ea121427e422d875a10ec2518657097a2d3c363895708ea121440b409b846208b46b2809a8a8720043fb874713fa2e0c0ea453792aa192c4a78631084a22e4472889b10be014407887431a8914b6242868c8a5304144aa45258eea1f92082c9530da22392081c103020a142a246c203043a123420686790cee205a169c25d04060b4a212c42512a9101625184048a470adc4eb435988220d62212c4250a4314344ab42159a9a0852212c2b7084a18fc34781810d2619c433988170d761212212c52112ae278c2db85a3102e19cc15b869108ea16b44a986cf12a908ae31884ed140608aa1acc42506b11486286895486eb0dd4315451f84aa17c228ec6bd12a9146e0c08b5c8a33127c25e4517802e2c92289c5ab1a69143636388e486a3254c34786911892166c1a844fd969e205a26dc65709461aaa224c475090a0e5a1fdc6bd11c90d4623a88168417082c4ac42978c8230cc658428d878a11cc41642458d661b1c47a422b898e109a105c01911e9010e122804281fb08dc2244089860a136c188801280630d4409c4017802e06b407e4017802e0224478889110ae00c44728633045618ec338867303020e5c14688df0aa6192421486610ffe1e1c400874701fa064430f862500a21ae40e888ef0362020414b83fb0415022600b80fd035223c4338867303020e5c115866f1a521ae424288ef0d260e9c15c823309fa0e2c03a8099010a02242f84017844a0602000c017000101de00b807689c3005c270450b802e267227dc0170f2d13ce00b8b3485c7005c1714161802e0582179c01705e50efe00b83be89ab005c4d844cf802e1c3225cc0170afd116e00b858886bb005c1ae4459802e1dba218c0170f290e6e00b86e886ff005c382407f802e01fa1b6c0170dc50b1e1d384ba8487153444a422b830219cc33884e30b6224e4009801500161afc3ef40fd830203f401cc03911e103f600b863b06fe0ddc31285b10a12347c69185030a560c04176836d0302192401886750d7a34a435c88911606239446f8825119222bc477863308520ac456888010ffe2754379878710ae014406580fd06722c6c0af879703b2090c0da82c70b8a08aa1bfc63b06ee16c4312850906fe098434943778ce619c41cb40318ce619c4312863b195200c41cd8508806319c43398ca90c4e18ec018837709160fc40d280d306bd0dde31d86710ce632a40188013002a0dda018c6730ce2189c018800b09160fc21cdc5b1072f28941c9c013002a002c1b24391819610c41bd438f88a6318a1c6c45908b618aa1adc855003222ba1acc4a309790d5e1cd84bc802f24fc00b89430d8e23821a2c3c316f502961d3847f0979009610f831b004901f610f812b147901e625f80a50979005e49f88e100fa01e41a2893b002e0d5c11289470297195c2518b4e802f238403e8079002e128c35e8946804f009c261859b0d19005e03e834512760d6403c8017097e12f405283ad010e101c0a5835b145605d21adc4b911c10d66470807d00f210dc25c435780fa121427943458da2238203ec4d5127d01ee21e84bd075a16942f48b790c461a9a03cc93f002e24cc3298391071e01e403e83450fea01ec2fd85fd099d0d163298391071e0e4a03ec42110b901ee00b86530cc101e600b853d112d005e42e8897002e246c49f839706b601e403e807b06ae0d641a288e1056e22d431f86d1071a24ec0cd82b110750e5e12f8344871b10d41c7838d0aa601441248a1b066d0d161a2893e868f1b4c21b4345868e251c3378017123618fc1c7838d18921a3c348857d08be0e5c49784290c660d1449b854705e20ccc57187810c1e2efa1a2c0170c7e0d1c4a3866f18921a3c3488397068a167c49d86cf09f50e5e21e84790d9e0e5c2cd893a868f24fc35e88e0802f238400b893e804b0d1c01244fb8d223124279c475072d13c625186a689d3130c1bec43d0d210006000837c89c318d427844ab8ca612aa269c03d0e69075e31a81d680cf0d8403340278636009a262c65313810e0e3298382817b0e9405e44c38636134a258c43d18fd11062588440895b12c425640bb898602ea260c4c1017512fe25f80ba897b12f405d44bb898a02ea0b8c1710175127e24f80ba88ef11dc05d447588ea02ea239c473017510de21b80ba887710ec05d44b7896e02ea25ac4bb01750ece1d980ba875b0eb405d44b3896a02ea252c4a50175128625080ba8947128c05d43a7874e02ea23fc47f0175121e24380ba890b121405d43a3874602ea241c483017505ce0b980ba8913122405d4481896602ea21ec48101750c6e21e80ba802f135405d86bd0da2251c49d831b002e166c2d5839689bb091453544db8b3e28f21cbc0150026002c1cb44d58da62382269c6270ce219cc01344b9897221721fcc553086a014419b87550cc10e4e3d587cf07f2183c1c944cf87261ec41fc44b98032))) (q (ReplayFast.packedGroup 6 0x214a020c86f075a0c74319866f14da17d40208ac70cc214bc432812f1721010625184db08760ea2014c22510de09b4137839f10d6214c0bd80290d8e21b2014c53d044a21bc1cf808f057e19642ba863307a20a5440c82b9056e214407886d304921b4443483b300520254432819b00a619842088ac700820d640a5858080a7132440087f70eda1d1c4fe82db039e075469281b500a61bec0b0417b8d8e21b4369822510de196433786d110d215a407e83b301ce0624250812d10b6335c2d5831c825f11d42c040958652062432c856510da19bc42b86d30052219404a82f110be0d4c2cd85ab025e002204ac6590aca21b442b86d30052219431f866f0652062404381990b5a166c2d580f119ae0254250847507f6218435580bf17ae0f240bd810e833318fc2918a0f01e211d4242809519ae052c43040298c7e19bc34c80290b4a146c21e8475090a1a3c0cc8cd6861b169c1bc4189831215944364189865215d433780fd10ae15cc419830d10ca18c42a388530cc21fdc4fe863f0afe1b4c3478a0f0a4612840c48581890a335a2bfc63f0afa16b42cd85ab01e2335c0cd8453045515ce33785728af318fc29145758a0e21a42b2886d10ae1924437866f0c96193443085738da615a22b8caa301e115a625180fc85ab087416a45658d8e215a0d4c1a901e1158632281388abf10a442f4519835a087c52b45078da2215a281c59b0b560e5a280c12b084d13e61e28426898b2464078400d801a03c2246c2b701e111862d480f086971eac26242778c961f1211cc63d0916283a009c47f002502d611c8629087209dc1a580b48347068c07842e7802a002c00982e6885f26f4078442b90c200644a543c1802e27aa1d5c3ad0a32009a1c1c63d087a2ecc32b84a3138e0cee19d84bc85c3152c21582f1134227f462382e0867b01442a5842b05e22d8c19c8781134227f4623833c85c30cf41eb419f8b9e14040cf41b988c235120cfc59d091903961d580f0812b10743258631012a067c2174095883a192c318842f0c6206e404a87ab01c906e631887cf01cb1fd41c1409586321074318854701ca02543c387ff070503963e485470992065c0cd83190c96143c114803f083a06e41e0873905c2039403f81450989134e318842e86ef0ddc1a94425855e14a2206c437138d0f0632583190a1e08a401f81b909a61ce41e0807f07fe051424940cf8b26160c4d086310a8e0bc459d80ce880b08dc101840c86cf05c42124057875a015a022c6290c460f0c1e383c5000a140c2848ca9060a0c3c1b38323008a06fc2028ad2851708e40df822105161552274c63d0c4e19c4339818d07e10a263a389fd05111026338840888ab197c64e43078c8a0c1c06d83ee86430c1410f832088830f0c21b83ec851b0c6c14643a9875202ea217c52f179a274a202c5750425100e09585070a1202042dd435b892e12aa1a3c3b7092e131219ec60f077a0cbe6af84e0864b154c5824315802e0c520f8c437176506e62878515045206e2094c0ed17f2022c53340f1918622bc09488af118603c4337845481e30d6c45c80f1078a191445788c30da2015420184e9141e231a078c8af06b622e419788c308aa22cc2b086451186196431584c7068e07c42178325062a0ed419e88bf07e218c42a382ed10aa110407887f706a627f465941f191861b4c004c6450cb218ac21e852906a600241da834909f20fc2004c6450012136413081f0868f19641a380870abe10dc20243478c8a0d1c46145618c8a230c325864d11760f0c1a3c3470649157e36988c289d31af4461432f865e0d6c45c88af0abe231c46184e90cde230c32282610da21b4c21e831b06a627e402a44e98c8a1b4c274455f91861af4457455d875a12f222ac6bd118d100e46186d308790cbe457812911850c961108325091611e419788b6864b10bc1e543158c761152143c15b09590a1623c8673078a2de20c4c68b0ce20da411b8325049a0a1c353815b01fe00441428189062a100c256843d079d0e6626f83990c5505460a8845c806310dc0184559871a11722abc5b10b3e004a073c0e7040608742aac323042515361e683ea85071844304828084fb09f43068282895b112c2564537886e0f0c32b840485d30f1c17443d3844a0f4a294c63d06f9148630b851d873e1aaa0f7c1ef0d19144e26084bf075a10fa27ec4af098113ae18d83ad097511ae1b083a70982056c2574431875a17b21eac3171a2e32da1afc2af11910c4e06980db06bd015e1d38056818f0604063859b0c7e13f2063c0c703022bb2063c47d1a01001e32280070022034c1e583f106360c4a00fc4290a8e0bc431c84eb186e13bc5a9860f099a007c06383d70dce118c2358430819f18e44d089fd07ae0f641dd83bd019e0f540cb850a8a1b26844fe8b68866314f42a4833112f50d4e31e843d0d190cc60c0863b172202041a9843d08ea0cc460c83ad09b9140635483b3073d037629d838306320372246c5cf169e129428f442582e60232082c95506a204121fdc47d15d90d464aa88e5045a0fec472848d12b208b44aa86c712ae00a41a886d309090d464aa88e506a21094472822d12aa140424689590cb2190c34786d308ea205c0ccc4d70b9e15ec0cc80ff0d51140624689590cde14321bcc50106f217b2286c52112a913f615c868e891b) (q (ReplayFast.packedGroup 6 0x26014800904720412004c66f01fa00a42d583930cde041418d83c5001103fe23a84851449039e014866f164a16d42d940298cde173c0148160813716e446f40298cde166c1a985cf029612940bf8a6d0be214ac04d808d013e05ec2408489032a039c1b5857b065602c426b8223069a0bb408281d300520ee420b80190196106447840e78cb215dc25285cf0b3605fc2f8866f0136147c1a9814b06d21aa407383090c7e1a3c07f8011030a0e62073c0e7037e104c0f9417f894a166c33784b30766283c046861b0c2e05fa0e9c3d10cde0eac0c5c42b11cd051e124857311dd050e0e988f081b303640ca40cf8056229a03dc31907b900ae44880cf11361b4c0c4814303f6033c44d86d3031200ac0a1843d0a2e22843188147112a1af40638181081600241a9807b113a0edc1ad4147887a130c1a9859b0b5609840c5402b82861b4c067889b086e2274326831b112a062421e81470a2e228401586310cc21fd43d581fb0992037435e80c70b7e06040048659068e1a9a0fdc6bd018e06041a980fd0b3607ea0a3c1470866214a0a3c147019e226c20886c71152214c21a889507061af40634351860a0a340f040cf91220064429401f819e007a015c02b03131b1c454402b8a8222942a3852f0a5600aa03ac29b018d00ae4488895114e00ac15c818900320d4406c848f09d22762015c891112a18fc116835d0c4e19c41e9867306a222640c685ab09160e945c483f10bea00ac04c807486bb224431f8221112a08941ae80c7075a101407e84dd0b5612845a3435d914e1b4c44841fb8b5616da0e4c805090a11d459081c90d1d04be23a812e83cb120c0ca41bd837a079456941bb8c8630d2063c8f5131a21bc0638a8a8153162c0cd88010fee1d1c4fe80a916aa2d6c58581fb0375065643b8195111e1af4445419590ee222c369888b079e221431881950992192c43b835d10fe1b1c368888d111218f4258866f141e102c1f08881094201ec18d887b01ba16fc0b0440b8a6e10dc1c1808687c30d7443f863d141e166c34d43cf90ee0d7444586c70da61b4435e888d111212c45c8419590ee065443b849d11150656445835d10fe1b1c44686d30d7a06041a9888f0b56166c0ca80fc8777034c06d80931ae10df61d3851e86f3164c28543738cd620821aec87700322142134c2470d69065625087d8800313243fb89fd1a4a26843fa87cf0ffa185457e8b0b04b606cc0ca83bb0d2e0dcc26880010b2e0d743f0422d879e123431f868f06f209a411683d30ce2060426288f10d761122134c3cf091a18fc34786710ce613142458396848b066c2c882a903ad082e06183e0818f2634063824483c3068c0f040c78416031c134888e8663034c2c6432781c2030c07b420b931a2a0c4c6824506fa102c447820b0c8a26344558917109a06042128331064e0d4c29488d912f615f42d5859b052a23d40cd8c19088a0f142e287cd0455171612485c18eda1d4416d8a710b7b083410482c305820dfc03181dd08b10df610586450b7a263c0c0848d06f916f640888f4881726340638245848a263a074c0e9081508e634c8bff04720e4a2ddc86d0032255a29fc53f175116e642d8019123916de250889883d7137c0f5857a8b6b18ec2d88485141d16ce23a8a2489c31524178842909c116be0d483c10a1116b617b80cd0d2d16a60fe83f087e7036c0d383f283fb16840fe826a85df038c17784fa83fb069c174417987020e141f440f182f203c2094c1fd0251035e0fe80d6880707f4201451f8a3e03c210ac21501e106ae0d580f0842f085c07840ff83fa03fa2d1c1fd136d0ea61d480f0828307f40a045a1943203c2025c1fd009501b603680f08b3b28b4078458d8dd603c22c4cc1501e1160656580f08aff1ca40784211842203c22bcca3701e115d655c80f08ae707f4586425584aa03c22b4c76101e101ae03580f083cb079407841eb83d603c22b2c1fd0b7515762d080f08a4707f42de451b83fa16e2038c07101e107a60f480f080eb07f403a425983fa09620fac1fd03e907ce0fe81f283ef07f40fb407380e603c2037c06f01e1141e2da80f083f307f40fc4219843203c215ec1fd057913c62ce80f089b716bc07843cf8b5a03c21e0c5b301e10aae15580f0834f069c07842b5856a03c2125c24b10d10eae32b84f08497254c00c88ee809b0134125421b847e086a1ccc3cf07310ea626f89aa86f30f0407842b78d6623d20bcc63f056e15e4348847502f10d661d6855b0be90c9e2d28352863b11d4250855c83c30784078426f80320f6c0658b02833f10f431e83c307550666435885703131b4c04ac86b012a141c434412f893e12fa04ac02910de01061128856805319bc0208029025e166c2e78a6d0bde029c259809b011a0b4435640298cde2c8c43580530b56166c66b84a10312215c25e866f0cb20254355885b063600a442f41898b56166c66b84a10cde17a40b0c6590d4d0106020816102f7166c02941618cb219bc02081610d4e179c02941618082128466b85ab00a718fc507404190d6010404a885a808304bc0a5852b043a156c19380b110d62194264843d10be18cc09785cf0b360eb42f8824110a619bc34c80410cb2067c5a780f10902066c2a1404190be18cc437805310b60eb4020852b0cc22b1c1ac814b025d014e319842915a2) (ReplayFast.packedGroup 6 0xd40e740338c8200cc295808900be02dc1a08237051e0c8c1e1819f0cf2109a0cfc0670c82241c14b8677185502de0f680b719b5017e04486410c421894314812b09b2135c1da834102fa0c141f88c6f00bd02de320867908e234c432c8b5e81131904019852b130a02dc29c827b021e04ac11b8519064234c40d482e91b120b2c0448cb90ac9019e320836300cd064e156819483070ae40ca417f859a031a0bec641051a0c6c18283ad0ab6344452f82e700ce18a4029417b8946031a0b0c19b099a076c12d8b0b0306071c104401d91e20a942c88039018e196400c805112aa06e46a2801d0e7e06543a68a71021205840be88d482c323c41528591049200e40638845121e006402889551a8a007439f86f1032a1d340eb876702ce11942de82da82a719140fe414b8c8a07f41f6401b818e261400d8cdc8293261404180c70766147c2fa8223040504ee09d8194825f34c456987e2821f13640d28a04816b02d409c40f18aba06aa075c9290a9625da05bc9290aa22612019c0b7006623c2070c67d157e261a05bc54f006623bc05b86bb018d02fe35988f2816f001c15b88f2815711f40ca40a38c8a0f14339842680cb001c4954033844a031a000c433167a0194000847309ea20cc1e18033018e195c29b8677010e04b4322862a80cb00044198b3d0866019401980c70a6e33a40438030806700cc359892a80cb2cf43228833167a0f0c20883ca806700044198b3d078610cc208843d0c7a0d14220803307d2005c32f8455199602ac24f80b6800310cc1b088df00ca24ac00086d1124d019636388de80a7190423f89ce80631914018402b897a0e8c0c98816804f16ec479401b8cf20a6a004c5f50be2088c12e40078012031c01c800108ea145c33983610c7e0fec05f80950036127c1e4845d0cbe0e340138007029203ac0a9812f04ea10ec04381fe800f065431f8691017e1924003811702f6041465f8225085a032c21d806511bd009e32f840f17ae03ac08b401b812a000433984750c7e1a342be83fb032a1a441168009018e00e43248517088a006c0bd8105044a0d7c4738669004e125c289815d07722094065842d0c62033c025854906f610645ef87f510020dcc37983270295009e04a801b000211d428b8009018e041411280390ce618fc348835f11ce009c289815d077219a441283fb032a032c216817b0c621a342be822d0c92111456480e1019e012c2a486df06f60bd417b87f505c62f7c4e140278012000433984750a2e031c01c863f045a1a44346857d012a006c0bd8105044a114c0638649019e012c2a4837b003f1fdc4fe822a8037000423a86730c7e1a44346857d045a002428b801b063609844fc401b818e00e400d86bd11d5006e06380390d7a031c01c863110660f1431f86490ce6237c0e5804b179a08aa000c0010036140c00f843d0d26028c11682b904b2022c0ba401b80020024281801f087a0ddc1d384bb098210dc257808b010609642624001800200240638503003e0ddc1d385f5007210f42f8804104ae1a4c1a9867502fe18f400d80cf004e05740158649005a037c130844110661af447588df0c620144568822701f500ae0a682d2804f0024281801f087a00041bb83a70bea17c412b84bb098210dc23584af02b200b200fc009018e006c0bd801f072e11240828225012a1a4c15c8195045a006c00480c7007210b4065802711be072c178804b0dbd009e11683a70002002410e85ed0bea0974013843b04b2020c05184fc804f0e9c1ab82c6803f19c400f863f0d19007e00480c700360414112817b0912065422f8009018e00e4000810f11be10a40e5882511b618c4324822d13da10a44d089fd003d006e00085170c7616940958081090a10f4224810f0935000600085a50c76005c3478009018e145c22484d7087a117c01c8649020a033c31982250a7a006c4738041085a0dec3fb865f134218ac1db826e803714f4244819508be2f2c0204001801205841d6863f000210f4275831b004e12f40cf801a800318fc1168009018e00e432486810bc205ec082822511b6209458f802b08921a4c346835f1606198c067804b012a14bc318842d06f603c43fa87f70b0626840298000805700240638105044a209446d817b007214bc318863f045a192434085e10ac619c4347835f160619a404a842d0056012c1bd80010fea1fdc4d0805282ff130c1a94161801205841cb85ab074e088c119416186c6166c1bb81050012031c0bd8039044a237c4488161045905ee11288ea80030dec3fb89fd134213245a685ad00022d5c1bc4161833631420a5c2f105ea0bdc25c410f875a087426e40858996160c27640538196111a004c0850012121402940299122006444d4009801200a41cb4009810a002433784a108ea01e42908a0e810b0024014866f0b56043c07f8a2509420212087c5ab0b4a0024014810f07260a140a58104821f00a418e839281fb14bc078408580f20212078c64b0c622f3a004c0290bc2002425080f10b560e4c58f40f18012120402940098cde00241d9808481cf1324298863905e22b8a042c6590a3900263378009166d001e1578007022d0026014839f010a002407f84c106ce0b3433780fd01ce00a407f80830bc203c431f8a0f0afa2c7c0e2843b0792021c3d1810e801300240a5c0190129)))) (q (q (ReplayFast.packedGroup 6 0xaa636381a1870a0aa4483856f0ad600e40d081e9858607a2184c23703d10686003898b0552337447882a50072336c4bb8635070a241c2b5856f0afa117c46a86670d0a204c3b688a70342092411b8351057e0b6c43581cf02ce079408242a980720a86227844b017e0dda0dbc86d12f206dc4b14291823e3194435411f967a10a442d40bf8ad60e1422f8007072e113c228844d08e60d8c08281cf0082080c01386c710ae032c03780bf052a0aa41508461119215e4148830906e902fe0828857085a009c325857d017e1fdc1bd853d112102fe4d08809023d01060208019017d073e435801911e101d61a28075046e073a1bbc2c306b50d76321850086ab0eb410e8354868b08dc31282d3059a073e173820482b31cfc0e7415182b20542188c63d174d07be31e847903de0c42194c8ef000e23ca15bc3c3086e0b2c0bd82b7075d0ac600380be84ef23c436186b311de080c133c21d0861098e18c841f066908ee23989f8842f048407341e982fe0d4208ac87303d2085c08a829084370ae40bf80c682f30f0c0bc834481cb0d740724219825a09341ad821302f60c8a10ac49706ad053606a80d10fbd039e1ad821b06ad03960558a248123125c0bd8cff11cd01be340861d0c32185c31686c30d661b144778645020a03941ad83570642080c037808701220e741d9808d02ae103c32180e68123215c35986c311de185c30c80e506b6080c0378087063a0c841ab86c50c3a0244473840f02ae02340a68173023613040d9c3671449053635986c311de185c30c80e506b6080c03788df0c8a0414214846d0196190c47582f107b226843fb8790812301bc46f86b30d8623bc30b861901ca0d6c10183210b7e0d5c32281050d8a0fd418c843f01760534321808d11d605cc048827680df1acc36188ef0c2e1864072835b04060c7419085bf06ae191408286c50c5a0ca41d682d1011a023c0378a250236215c065846d085a192c448853d0cc21fd440087f702fe1f3c39789a11192011c1508b6107b6183c158411b82e60d8c260406f9122191408286c311de1acc30b861901ca0d6c1908857085a080c325831d06ae18b429e866102fe0b443fa88010fee02343e7872f0c86023c464866713fa16fc082862d11b6209447584c9188e344c5ab851104aa136c03781b5036608544d68295056a0db4236811a81cb191408286c311de1b1435986170c3618b4090817b11ce193420a8377144a0e9c11d80e5043a080c2f685f3041e02f426d8241036223ac5d2889081cb08ec36286c311de1acc090837702f60d0430c861701ca0d441678a25017a23ac04685710b220712072c6c50d6605ec322810511ce1054326862d112214f45e686c50d8623bc359834102420ddc512823b0642023444880e50ab6179c2f588eb1a2601bc13182670431039636286c311de1acc0908377144a22441bc80e484771b143598645020a05ec47383b9092e18b446f84ab0d8a1acc0bd832311be04841bb8a250c8a0414473864d06821b0c47786190c2e186c1018213040a0d4411d8081011a23ac1c6857086ef191408286c50d6605ec473864d06821b0c47786190c2e186c18e835106ee237c191838305f6081411d8081011a23ac1d98373071b012c2c888ca870705ec47383b9092e18b425543778d661b0c477831d0d8a05ec4738341075a0dcc44886c311de1b141d686b3063a191408284150c9a18b41bb853d0cc21fdc4fe83799a26190c47543779122185c30d862d043a010c2f9820f11d6012c12081b117410dce278851e857b27bc1eb4195863612dc2f881950be903762df820309920372111c321011906561118202823b047415e4175823a05d208cc11d0231045e08e8116826f04dc0ca41338266065209ac13503290ad615a819482e305c40ca417382e606521b5c48903290d9e243819486c711dc0ca406b80d60652038c071032901a6034819481ab03540ca4361891e0652068c0d1032901ce039819486bb12440ca4115822a0652085c10b0329044e0898194822304440ca40c78d62031a1adc6a7018d0d5e35580c686a31aa406343478d5a031a1a0c4a5018d093612680c6867b176406342cf859e031a168c2d1018d0cce25380c6849f093c06343218baa031a18ec5cf018d080e10180c686131a8c06342e18d4a031a11bc237018d0b4e33c80c6859b19dc06342cb8cae031a161c659018d0ae633d80c6856f10e44e641df8802077a158c03f099d0ab631c833c853718d417042978c8a2b52147c6391739011630e8044823f18dc08f407b8ca601ea06ec65301b90a1631b847a84df154c1c841018532040212ec6530a7d096e31c8d6884af19142d44239886a296a119c64d092508ae32584a8835f186c0d741d38c8a074a113c64106a106f631d85ae8347068c0de41ff825614620fec6750849010e0408042801f18dc00741fb85d20ec20e5c671039503c626b80f081c3138c07041ed8c760ac2075ccab01d5000621a80008017189c30c88dd180a149c239800a81cf23cc47388f111d6237c1dc8923082a0bc418c80e706661e043418bbe83a70c4c1654025825600942aa41cb8b3e34620e3c007049506e61b3819482030b0c080419f848e0b0416d412588fe0e4a090c4a1018d02de36386d10da625e40038974811311cc1c9405f824204940308102806b) (q (ReplayFast.packedGroup 6 0x6c418d83ad0f5608ec1f583ed097a0bb40c68623092e134c1ea82fa819b013405b800900e61b1c0628019020a0794075831b01b223740668ce681d7006408281e513c60364220807112560604066c1830a5101c612486d1036e19344af404d809a0c4c479404d90ae02dc03985490c6200240cd8591065e01340f280eb075a13ac18d817102e612f4046817b064201c447381c5084208dc10e86610be6090406640eb90ae0cbc02681e50b221524318819b11be00045a6823704060364322844111ce0c8c32681e310021fdc3a389fd064a08c4570404d8bc216442a48631033604142168b4d046e080c02688df075a08742f98241019a0dec32688e7087605ec1a740cd90020a243fb404d8b2210b45a685490c62066c02882f1119613bc301864d051e1f343e58ae508d21d1c3c3831f009a0ce43bd879b074101ce189898b001200bc0e7886b020a079406c8073015b02dc0cd80eb003a24a2039c4eb063605c40b988dd011a0c840e8402f821223c2004c253001201cc08280ad03ca0ad406c814b005e054c18d84b502e205cc14b82230a3d02b6129800900e6041406680ad19c903360c08308818b025443640ad84a61b1c004407387a2006404a86c7004d00b606a836480130c4c12980b711e60dac15a802d020a079406c814b070600bc0a98008805b152410c802d032202b446f83ad00e605c40b9808d0642147c1b984db072e0b4c0e84073856a13040378341024209ac12a814d01a204541088155002a01cc09b40ad805a067442b842d11b620942a48051018a05740b88173011a0c84038837b10021fdc37989a113fa0a6c07d8a5d08d202b427040c585e200b40c885490432215c21682b511b62094318806f04d603040a680b90c9608ac20c82a90fed02e6101828b037e05ec1c683a909820b4c1d38014805b215c216802d11be0eb405c817102e6095404683210a3e17cc2be80fd043902e601688df075a152410c8857085a236c25d84c10876125c1a088e70c9a0ee41bd87f50fee1eac3e789fd188e2c5406f82c3017215f428f82770b7e0b842648b16817319342a4863101fa2c2c0ef402d8a92086442b842d11b620941788c510dbe080c06080c5019a00b40b88173011a01c41bd88cb0fee163c4d089fd09c101c632688e702f601ae1678346805b0ad409d813500de01ac03885a10fbe042c05c808d059e0704016421990ae10b4318845f06c60d9c01a8397059a0c741c688e704320bc446f83ad0a3e0d0416883468707079427583ad063605c40b984bd011a048419083730a3e136c512436b84a60cbe36188ee84a70c4c0e78253020a079406c82b5029600bc0a9831b001312d40b88173052e0022189c18104af0dac15e4253816e073c08281e511e2036415a8645029609ac12b886b130a161c18d819105da151412984ef14e624a215ec63f05790c265808528857b060c34841e9857207a208ac2b902290aa64fe89a10c6a183c1de8d25065d065e3398b9a816f02dc475402f81b2065c0f28257063600ba150c31b06260faa004c08d04aa002205bc0b712ed0a7e15f835085270c9c28541fb87ca332a0d7c3c308720c1c0d781fa8523080c1ad422f82f60d5a107c20306a1075e102838d064506de02881e30e8623f20d0c293010604620cbc0d9056a07940a541898b020eea0acc4c90162150a017c02f027505060c9826a827f044409a410787ce304201ac007006a027c05fc22511e5027e01a86b3034101060208104809700640824035817e0e1401a838d05a60b341cb4035820e04fc0cb818909e20684003857d055200d40db81a10afa1b1c0e2403580060eb42f982410ada15bc0d08007046e083c1ad81b1045e12041a0808d013e0d5417680350a920e444bc403589e215f4003804b12f2066c01a404b89e215bc0d080070afa117c02583090281012e36388eb0096075c0ac4189832e13c40d08007027e000c2be821d038a062436381b683a30b0c1678350832f0e141cb413f870a16641cb4003870a000c2cc82a1072d041e225844f06ed000e00181d1000e117c2be81a107320af2010c49706ed000e0d080030a8e32ac44a4003800e07441c283a306d212542788563034234241c18291073e02fc1c6891f0c9a19843fb88090ffe1fd422f891d04321bd42be82bd000627240eb40038f560bd4010838d123e0ee441588f7032e0ddc24b83fd015a142c00186650dee1c94342813f053e041a1d1c383070a0e7c05f84f508960dda148c29112390e7e16982cd09e90e0e00381a103a234241c180010abd0e0e0d0857d08be0a3c33087f707060bc408243838afa117c2868104851f180c302810505e20a3a15ecd09125625e44ab854708520bc428687f70cc2180c302828e843319341dc82bc83a306840038d09070a15f423982a919560e0c49589310b1225e42b7856b03360e344b1864d083a2d34330823704321fd440087f706b606c43d5874713fa125c0e88ae109de0cb4543438d82f60b2c1ad438383420e0c1c683a3010e0dd41cf43a3800e0e14291856b0ade068411b835b02f60e7e36388e6871b001c1c181e503420aa46558d0908be19341cc82450fee1b1c1c68660873306841c8c6c711d50e3620e88de870713c40d0838508e61b1c51242a9855222421bcc00711510aa600382a911510dd60bd82cb0819) (ReplayFast.packedGroup 6 0x33c02681310013002404a80b90016007400d80b707a2031436882490c8a008c0c08007087a07f41a988d30afa035c01583c3086e05e40d78a8e80572104151824903361524318816712be01c432684210cc21fd440087f70de61d444fe8b77064e061c27781610dad008e05b819b0a9218c40628987026e258c3268421036e19843b8892b100206c418d83ad0e8e02a40ea401b816e007400580950172002402486d1130e04dc4b1801b063a037404480228037002c05c80950092007436889870586006a00ec009012a002c05c805d018a262c07e81fd11aa06041a9843d058619141e880b70bc20074015856b06e2039c28d808b047a08fc0bd8a1104ea300c076402b908a243c1c6808f12c100762f0818106a6035c0fe88d5087a2114487864507a202dc0188961011e15ac28d8a11003a24a418d802b05420d041708302803b162c15182490336059c5c98d2d083e007439f82c114a61d340648a710412076c26a408f8b161514151824903360b0c0b381d106a20afc16882db1a5a02343b28767011e1d344fe86f10412061c27781e703b607640ee86d702060efc26a80c3016501764c5804983021234294401d883e2e52005c0950d8e002a00dc115017202540048351068e025c1a080c108fe0b1c2b881748017002404a82a7017202dc365886b02ce002c0cd8249130a04dc161801b0a66132468980b1003a1f0c3e689290f9e1db43a3831b075a0b6c0ea82bf00920d3417f809706a216fc18e805c812f0b4c1668392803702e400480950d96261409b82a7001621ac3408645040607a4145811d077602b4135831b04ce168c04f854c8017002404a886b02ce211405c80b7130a04dc4b0800b0992006c2df831d011214cc49480a504ba091c12887d70faa1bcc3c3812481130c6c1d6809701110496028841f0632098c07d82ef066d006e1618115003502964c2813712c221ac0b38125057e0b4416782db011a1d8c1d987cf022a16fc18e82e104ba24a418d8089814a022425e4115859e0b4404683b3026a048408a4125930a04dc4b082c310d6059c00d85bf063a01743eb86f30e8e04ec494831b012e02941ab82d30725025e0908125012d04ee028841f14de05da02ec32b12c20b0c4c2864504ba144449481b106360eb413a813b01a62b6c02e8341017504ee18d823b0726063423f83ea80370d441a382d3059a0d0466e837d0725002e00480b9012a261409b82c30036080c133828b0776002c16882cf04aa0524046400b81720d441a382cd0182002a086c5670b8d042e2df81e881fb001c4c240b9812a02e408240cd8d8e031205cc019018a1b1c0e740a98092056405440239256060431f848d0d1e1a4423a8022815308dc101821d06aa0acc13383810a4501ae190806a812b02dc00480b911e60604003863f11de03340a380a9020a0d4c21e8529052a0d7c04a80fd02f60dd421b81f1067605e207ec0b70b16066c47885490c62236c41288e7038a193421081b70cc21fd440087f70f561d443a389fd14e208240f38ae116b613bc0c38b0b03b2183c17c81df0ee61262054c00711de03342c581470336060447888db012a10b40868b4d11be08dc05488e702f60e34138843b06ae093420380ff02ae04ea054c42d0336152406586df05ea162c5a6810d0c62193437a837b08c620043fb87fd0de627f43c980a91636116c62a85e4819b18fc24681c8817302dc0048857019a041447885490c62209407e813711ce042c326842108be11bc232866110021fdc37989fd01720eb4275815d064e2ddc1718b6b012e0c6c25e409789d60eb40a781750242025c09a831d072e063426d838a817302dc47886310a92215c00480cd020a03f409b88e70842193433087f713fa2004379810b08ca209446f80b900a2066c2c88b5b041613bc58582f2826f05ec15b83c3086e029409b839705a611cc0a8813b897e01e40ba4137859a0c741c6410b81fa02dc0048857019a041447885490c62239c32684210cc21fdc122810b01720c6c1d684eb097a053c0908175013a04d418e8203031a02c41a6413586e615c41cb40b9801202dc42b80cd020a03f447388f10216237c19180b9018203741bb811505a60b341d3839681bb18c406e411586ee0d1c16982cd05a204d2060c341024209540ca84f1022902e646f8051016e23c431885490842193433088010de602e424b84bd097e0e740ae83f907ee03ea05cc8df016e23c431885490842193433088010de6191409b80c104ca034c06d82390fbe057416380b916fa0edc25541378586191446e83ed10b20edc2558203042609b41a841358a3e045626d8396821711fc2398397059a0c741bb831d068212cc1b940fd91de1b0c47840cd88da032c47885490d8623bc37a88e702f60b2c46d882501fa237c1d6843b097a00d406640fd82f60b2c216863100a20a6c38c87810fee03e44c9822b01be0c5c101840f0c4e0e32066c8f10a9210b436188ef0dea239c31888db104a033446f83ad01760574075837b0c9609da075c8010fee1bcc4d080f707b6037c52140cd855a0a6c1ce87190176057411c4073867a0742004c0091122214c01480cf114e1b1c026c8a9030214a2004c0b70012066c03986310a92013412486c7018a006408281e5019a001c4f180d90882258c3268421036e19843b8892b0fea))) (q (q (ReplayFast.packedGroup 6 0x5600a88f3017e019c0b540158062019c01b802f0256012406e81bf00b608843628061002a0b341268561004900560df812b01ba063c024822101160054096847f03e20094130824f03ee0ae40bf8c7d0589018611081bf025603740c7804900b61b1403481a9023a0ae4030817f06060d041ab4069811603640f281a90882064c012824f049a07da02dc3a902a90126095808b05a613e201bc03100ce00bc018801f044204ac03686c5010a00dc07382e9035a03b4166847f072d007e06d801e806f01240958221010a019c03e808b04d6047415c806102fe109c1e3804505d202e401b824d1816086c1a08118806f0e5c0948389059200dc0fa81a100b501260958221010a03640f2810f01da0f1c1748005017204ac110808501b20794076862700ce01f404584410646012408b806902ea093410981c104da02341a080c6809302e4045803700b60274041804881db022c0d683f1059a04b2036c067044204ac0c8806d010a055407682cd008a03f20aac12d072e032407a410f8256022c06c81e50292064c21380d384d60f1c002401f81a6007a03ec08b00fa05540ab810f0302064417481ad03a615bc2b2400983f600220d7c457001106b61ae800880a7014c00440f181e200220bec17d0011038607080088357072c004412f825e0022019c033001100960128008821f043c00441a9837600220d3c331001106961138008834706f4004419d834600220cdccdb001106561e08008832306a4004418d86b200220c3c1ab001100360068008830307fc00441798aae00220bbcc9d001105d6201800882e30c54004407d80fa00220b7c409001101160228008802f005c0044169861a00220b0c28d0011010e021800882b7110c004415983da0022095c12b0011055e10f800882ab09ec004415398c200220a8c279001102060408008829f0784004414b97b600220a4c1cd001100160028008828f332c00440bd817a002209ecb33001104e653a8008826b34c4004413399760022098cd0f001104b66548008824f207c00441258b3a0022091c57f0011045e3708008822b2fac00441118aea0022085cb6d0011040e28b800881fb20bc00440f5903a0022079c599001103b62ae800881d3167c00440e7835a002206ec1a50011035e2ad800880bf017c17e40cf8b4e0022064c507001103162d8800881870c2c00440c189fe002205cc30f001102de2848008816b141400440b389ee0022058c4d9001102b626b8008815710bc00440a988c20022053c5a50011027e3218008812b18ec004409386020022047c3050011022e320800880cf002411b812b0c8202041018067068a081409c862b06460f1c093408580121904169812108e60f142ac40718b1a0022036c6cd0d9e23ba032c0090352190406c82b504d50186004812b0c820ae409c405f89c6002202cc1a701aa09aa026c3870222024a014c065124d007e1dd87de801300a400486b9003d00a6014800900631acc01c40298052002411283288053007c35d8008803f00e4004401d85a6007200cc6cf11e10046085811c8013004444880090da6229a008c04d001202dc018801100321b3c369819b086615243188181104a236c4778059020a18f402e816900c20a541af801f0d1a117c63b8563063a00a43258b4d09a603cc2c987f51002017c5a2872f0192030c08186d70246081c0db401f80b2041431e88ef033610cc2a48631030215f458f8b4d078a08dc101835b0666239c326801f01e5018631e868f06222c7a02cc8ef11b620940cd84330a9218c40c0863f00ba032c53484e708ce1b7c46f88e705ea0b2c02c829506be01c4042805f04060aec045835b06660e5a02fc1690c9603cc3fa8801168a1cbc02f405991de060434786910afa2c7c5a6844b05210066008804d00120064369822d11dd006600486cf002300c402681810d02002405b88f1003205bc5138105015a243c422809f130a016415782c300c2023c1e18a8f00da1a345f48349066600441ab845d05a2045a036c681144e06041e18a8f0586261402c82af11aa01b4637868b063a01cc26f835106b60eec15f815b1a5a023449480a708720fbc183833f01d2024a047c0b70a66016415788d5030201b4151819b04920024031868d0afa2fa42228261015207ba031c2c3030231bc055831d05a20d42030c18111e205bc3408a270032041404f806d130a016415788d50546066c1248845121e025415f8d2d05b624a43b28767011e02d43a686870afa2fa44b0820d0412111420d806100c607740ed829280db123403640ad91e21b5400440ab830231bc256831d06b502a62e087cc814b080c04a828706b5027e0c1863f03020af434780ab06c22fa41254095846e083a047c203043a074405382590bdd022e101821d190900b6068802c8113080c16a405596021a3c34880ab00a900a60c08237005204b41ad815b0ac212b2038c63113fa1fdc33086070c9601c4101829e80e30a7431887c30f9627f43ab87a70fee1984300860504fe0a041eb825b03b6077417b810280bb2c0c31f818111de0af409e868e809b013447980090da6262a026c0090d9a050c004404987e203d4099403190ae0024369886a80570b2c1174029846e0b341268350804711fc2398906803b0b34483401b83721302005c02910a5002600488530052) (ReplayFast.packedGroup 6 0x3a010c00b0eae1f3c010827e8057002c02883190c9608ac01783f910020dbc3798d8b09f5009601c817f000600e415c82ab0312049200dc00b00060014325809f007203640f28065008601340128441007a170c004892b11ae212448989630a760c6416188a904920144368801b0de61d7c3a380190dda09a457c816d02c60b64279839b00ee26b43f380f91a1602bc3d7827d05061e14010c10d0a1d006e005802501b2001401c8043007a0794004892b013e11044b1853b063222a4028864b0f121ecc3eb880104c62b4417685fb0bfa0fc428782330c4e16fc010401980161db4379874705b60afc09d400f84c60cdc1b7805e80131b1c00140058da6000e00588f1000614d42f0864b10ae00e4002800f013e0024082842d0c660dec06587f713421b0c479801700ea006c0338a25003203a4621868c803700e41614009800a23c4001801b0011007e0c8808f02c20c6c0d2800d003e2dc40aa401b807201d400b80030bc2018407482c300ce0e5a007c00511e2000c03e80098d8623ca002c8f10d9e000e00588ef11e2192c42b882511b600e400d8003020a10b4319800506520024065846d0056026c043853b0f221bd43fa88010fee062c3e786f313420a14165817b009e0f6400783db0b2a16141db860f08b2103c06f80f901ee0cb40af850f0a2a08a41bf402b801604142368857019600e44788633085a192c1d688910a7a198437a818b058605ec21d80eb02ba02ea004c00b11de00e400288f1000604143198857085a006c32588910a7a19843fa82c30f56002404d8087012201ac0dc80130056130428983b3074e182c4d3839680570d8c0d94013863a0b341bb400980720eb40048035019e03cc1cb82d302420ddc2608321037100261d680d7031a17b418e832104b202640048a2506ce0102004c121023500160058003020a23bc478864b10ae00e400280cb0d8a23cc00b80a7012a1a3c448853d04de0f7c46f82ed01ae097c05a400580ba050a001c00b003623bc478864b10ae00e4045800911e618bc015817d010e000446f83750456239c3fa87ff06321f3c3c382c3000a224401782ed0026000c06780f3072e0b4c1e28177003e0fc2009c00b10ae05f446f8039010e0dd444880510586239c47880010116042c00882650166037407380850fbe0ba431583f1059a004a008c00b011600e407a813d098e007c12e801102710016005803910ae23c400d800911e618bc477802b02fa000446f808706ea239c16183190116192c0f28891005e0bb406c83f107d618a41db8627078e056c2558005092e02dc2f3835a805700e400d8143001323bc00b80a70206065c63b82c300120c74039813303d206ac0c281f28037002c47788f10c96215c01c801b112214f40168105085a18cc065837b10021fdc37989a100560ca4236804707b20f6c0c582ed076e0b2c0bd811101ae0d0c56f809a805723c4362802a805b002c47888910152192c42b8039011608b4479862f0d8a05f409b800111be239c18c802f05da00340c8813d003e005423f8473072d00ae11688f28037002c47780a911e2192c42b803900aa23cc362806f112214f4032810506f61fd43d58191056a01b409c802b01ae00b406a80b7013601c40ce80570122006a02ac095002e0152030c01706a500e6030822500721ae447740258306005c04f80d906c209ac34a802501820fc2036c0ab056a00aa030c22500d9013606c80790292064c03080dd01ce05cc0264079813e03640a0406d807234a41584031891a00c2034c47308b9019e0058369042d018604f81e501b201a40d4802504d60f341f8405b92c6001c4af405986f22292022caf90dce1ddc02f403d8016021c4198375008900ee005803b007a01ec415404f82ca013a022c001023e217a018c031034e0fcc0d740438636079406c81528083024c1c5402b80da027c058805905d5009604580d2803318940568b46802b022c1f8862301160fc43148627078a0ba40c380f101922d1a005c0150016073c4aa400b803201040058007004a00540e3802b002e04140cc804b01961ae4021845f01fe1bd4126838d0315010e00580410256005404a80170032001c11080750d1a0114033838f087e12f403c83948017010400c802b002a005c0d683b7020a18cc0cc800b0846026a015c015008500660208017035a0edc11080150256055c02d8019038e01841768015020a005c0cc800b085a032c2a784190c9219340c5815104e200ac0bd843b04e6101a030c14b026202040024019808200540cc804b0d760064030405b802a0104021c1990096060c00b805b0579010600a80410106009c02186c30495020e00a86c5004d010600a80408103005c04a8b5f02f101f600b825680eb005c04a80c50a5900b6016814c80e30d8c1b38107029d01b6068807080d3034409f40438256080c0408069075a02f4021807480d301a430c812b040605a41a24069846e04ac10181d680cf08d41e4817080c3005c11b80150256092c04480a50205016e0b780e4808b005c022404981d20e5a022c0c501d22d1a01bc2dd05be23dc000802e802b00541108017011604ac01b80c501d2028c5a34037802e06b41e38045000a0562018c195030e068c0ca8017011612340d3869505ca0f9c2b4402f95a2154c0288d1a804b321c4528c870485)) (q (ReplayFast.packedGroup 5 0x26140be81371252107c4b0400b8012000c0028411013e08ec00d800112c2107c0078928800b000443580030d96002c0008015125200e4004808706ea25840018005054a1a044c2801f0066092402882c30026362406c80b101ba059c042801903361e243eb801105da098a009c00b0072000400a89290012021c1ba89610d02007c1618051000600141248033130a0a9404f801302ce00643c487d704c60bb400e819b0216004409a80b3078e18ac1f8847f012d0076004809f078a11cc1f84013801600e4161831900060024000809f03ca0134010819b003a18a41db83c7026a02dc176812d066a004c3bf849706950076000809f00720fc4061801d028d0086005800903ca00e416180050002027c1b482d3078a04840bb83f100d201ac0fc80b90226070c097401f8002229a00ac0030012003e0be8108801300040018009001b012c43540098002000c004898b09ca005c000809f0072040c63780ad05862e6403140098d9a000a002c001000621ac02580311316042401c800110d6000c02580050586064405480090162048c042801d02aa0c740f54009800a000c000886b00960eec004800d00460052004c00b0072000443580030096001400f8929114e021c1ba896105860144019809f05da030c05c8263003a0ba43bf81470c561f3c09084c704ba16fc1bb40058002000c435804b00620282000c0010006012c0048199004d00060018001000a0332000c0050012003c20880010842058400d8963002e01d402483528037000c01c82cb07860dd402982e7012e03f2007c00b0012000c00d800f0546059c00283d10c9600e436880590a7a0924010808700520dd4028805b063200942fd85fd058600643c487b30fae098c19b823307fe00fc077836f028a037c0d881b504ea13ec16782d107c50096005831900a214f43258037005e0fe4330836f0fea200401d86f30e8e2ddc1938044804305f40b08ce701c20182007c00b0006006c0b3800507a2192c01c8031003e021c01e8375001224ac4b1853b063222a4028802511ae0a64368802b001e1d8c3b386870de21e0c4ea8b7704d2098c19b8ad106de17e42fd85ff00be1494010402b8016000c002801b02ce00e400f803d00620024495808706ea258c454802511ae0a6436881270586014429d81910c960afc16b80190f121ecc400826315a20bb42fe80f50466189410a400f8016000c00d8167001200c44548005003e00e40438375004a235c14c819f007a1b4449580510a76258c42483d10c960b6c128802b0bf217ec2ff800f01c6040407d82010eb9003e005805106320db403f87730fca008438b877f16ee) (ReplayFast.packedGroup 1 0x18001001a002400280010072262c00b800706a604541618066800b0004435800b01b2001400786cb0005003e00480010072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h64 h90 h91 h92
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1086,Z2195,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z319 71),Z3972,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1470,Z2367,Z3158⟩,⟨⟨Z602,Z4089,Z602,Z602⟩,Z1750,Z2588,Z3375⟩,⟨⟨(R u1 Z825 1),Z4160,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u101 Z1937 101),Z2758,Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3902,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1139 7),Z2233,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z367 71),(R Z3993 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1510,Z2411,Z3253⟩,⟨⟨Z675,Z4107,Z675,Z675⟩,Z1799,Z2642,Z3439⟩,⟨(R u90 Z895 90),Z2035,Z2786,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3931,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,(R (R Z2274 u76 76) u124 124),(R u121 Z2980 121)⟩,⟨⟨Z440,Z4013,Z440,Z440⟩,Z1555,(R Z2485 u128 128),(R u64 Z3274 64)⟩,⟨⟨(R u7 Z719 7),(R Z4127 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1849,Z2658,Z3510⟩,⟨(R u91 Z961 91),(R u57 Z2080 57),Z2813,Z3763⟩⟩,⟨⟨⟨Z264,(R Z3952 u76 76),Z264,Z264⟩,(R u92 (R u90 Z1326 90) 92),Z2335,(R Z3076 u28 28)⟩,⟨⟨Z497,(R Z4068 u96 96),Z497,Z497⟩,(R u37 (R u1 Z1677 1) 37),Z2537,Z3322⟩,⟨⟨Z761,(R Z4144 u124 124),Z761,Z761⟩,(R u101 Z1891 101),(R (R Z2698 u84 84) u124 124),Z3613⟩,⟨Z1038,Z2144,Z2859,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1098,Z2219,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z328 71),Z3976,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1476,Z2371,Z3194⟩,⟨⟨(R Z621 u5 5),Z4094,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1754,Z2592,Z3386⟩,⟨⟨(R u65 Z849 65),Z4164,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1941 101),Z2765,Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),Z2237,(R u121 Z2942 121)⟩,⟨⟨Z386,(R Z3997 u84 84),Z386,Z386⟩,Z1520,Z2424,(R Z3259 u128 128)⟩,⟨⟨Z682,(R Z4111 u124 124),Z682,Z682⟩,Z1818,Z2646,Z3452⟩,⟨(R u90 Z908 90),Z2052,Z2792,Z3715⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,Z1193,Z2299,(R u57 Z3000 57)⟩,⟨⟨Z451,(R Z4050 u96 96),Z451,Z451⟩,(R u91 Z1590 91),(R u57 Z2490 57),(R u64 Z3278 64)⟩,⟨⟨(R u71 Z733 71),Z4131,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1864,Z2662,Z3521⟩,⟨Z986,(R u121 Z2102 121),Z2831,Z3780⟩⟩,⟨⟨⟨Z284,(R Z3956 u76 76),Z284,Z284⟩,(R u90 Z1331 90),Z2346,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z535 91),(R Z4072 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u101 (R u65 Z1703 65) 101),Z2560,Z3328⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,(R u101 Z1901 101),Z2722,Z3617⟩,⟨Z1054,Z2164,Z2888,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1124,Z2223,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z3984 u84 84) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1498 u89 89),Z2375,(R Z3207 u128 128)⟩,⟨⟨Z631,(R Z4098 u124 124),Z631,Z631⟩,Z1760,Z2616,Z3424⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),Z2771,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1163 71),Z2241,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z398 1),Z4004,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1534,Z2435,Z3263⟩,⟨⟨Z699,Z4115,Z699,Z699⟩,Z1834,Z2650,Z3477⟩,⟨Z917,Z2056,Z2796,Z3722⟩⟩,⟨⟨⟨Z161,(R Z3939 u76 76),Z161,Z161⟩,Z1199,(R u101 Z2311 101),(R u57 Z3011 57)⟩,⟨⟨(R u90 Z472 90),Z4058,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u91 Z1598 91),(R u57 Z2503 57),(R u64 Z3282 64)⟩,⟨⟨(R u71 Z742 71),Z4135,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1868,Z2666,Z3534⟩,⟨(R Z994 u28 28),Z2117,Z2837,Z3786⟩⟩,⟨⟨⟨Z290,(R Z3960 u84 84),Z290,Z290⟩,(R u92 (R u91 Z1375 91) 92),Z2353,(R u121 Z3136 121)⟩,⟨⟨Z548,(R (R Z4076 u96 96) u124 124),Z548,Z548⟩,Z1726,Z2565,Z3337⟩,⟨⟨Z788,Z4152,Z788,Z788⟩,(R u37 Z1910 37),(R u101 Z2736 101),Z3632⟩,⟨Z1067,Z2168,(R Z2909 u128 128),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3895 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1128,Z2229,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z363 71),(R Z3989 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1503,Z2395,Z3211⟩,⟨⟨(R Z647 u69 69),Z4102,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1773,Z2627,Z3433⟩,⟨Z876,(R u101 (R u71 Z1999 71) 101),Z2780,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3926,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),Z2251,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z424 65),Z4008,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 Z1545 90),Z2468,(R u64 Z3269 64)⟩,⟨⟨Z703,Z4121,Z703,Z703⟩,Z1844,Z2654,Z3505⟩,⟨(R Z938 u27 27),(R u57 Z2067 57),Z2802,Z3746⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3947 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R (R Z1229 u84 84) u96 96),(R u101 Z2320 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u90 Z485 90),Z4064,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u64 Z1616 64),(R u121 Z2523 121),Z3318⟩,⟨⟨(R u71 Z749 71),Z4139,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1879 37),Z2679,Z3591⟩,⟨Z1025,Z2139,Z2847,Z3801⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3967,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1459,Z2361,(R u121 Z3143 121)⟩,⟨⟨(R Z570 u28 28),Z4080,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1734,Z2573,Z3352⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4156,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u101 Z1932 101),(R u101 Z2746 101),Z3644⟩,⟨(R Z1074 u69 69),Z2191,(R u57 Z2915 57),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1088,Z2207,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z320 71),Z3973,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1471,Z2368,(R u64 Z3172 64)⟩,⟨⟨Z605,Z4090,Z605,Z605⟩,Z1751,Z2589,Z3382⟩,⟨⟨Z833,Z4161,Z833,Z833⟩,(R u101 Z1938 101),Z2760,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1141 7),Z2234,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z368 71),(R Z3994 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1514,Z2414,Z3255⟩,⟨⟨Z676,Z4108,Z676,Z676⟩,Z1813,Z2643,Z3445⟩,⟨Z897,Z2048,Z2788,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3932,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1183,(R (R Z2275 u76 76) u124 124),(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨Z441,(R Z4014 u124 124),Z441,Z441⟩,Z1556,(R Z2486 u128 128),(R u64 Z3275 64)⟩,⟨⟨(R u7 Z722 7),Z4128,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1852,Z2659,Z3512⟩,⟨(R Z966 u84 84),(R u121 Z2093 121),Z2821,Z3775⟩⟩,⟨⟨⟨Z267,(R Z3953 u76 76),Z267,Z267⟩,(R u92 (R u90 Z1327 90) 92),Z2336,Z3105⟩,⟨⟨Z500,(R Z4069 u96 96),Z500,Z500⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3323⟩,⟨⟨Z764,Z4145,Z764,Z764⟩,(R u101 Z1892 101),Z2700,Z3614⟩,⟨(R Z1046 u5 5),Z2145,Z2862,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1100,Z2220,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z330 71),(R Z3977 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1494 u89 89),Z2372,Z3204⟩,⟨⟨Z626,Z4095,Z626,Z626⟩,Z1755,Z2593,Z3388⟩,⟨⟨(R u65 Z853 65),(R Z4165 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,Z2766,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1151,Z2238,(R u121 (R Z2945 u89 89) 121)⟩,⟨⟨Z387,(R Z3998 u84 84),Z387,Z387⟩,(R u90 Z1531 90),Z2427,(R Z3260 u128 128)⟩,⟨⟨Z684,Z4112,Z684,Z684⟩,Z1821,Z2647,Z3454⟩,⟨Z909,Z2053,Z2793,Z3716⟩⟩,⟨⟨⟨Z155,Z3936,Z155,Z155⟩,Z1194,(R u101 Z2304 101),(R u57 Z3001 57)⟩,⟨⟨Z453,Z4055,Z453,Z453⟩,(R u91 Z1591 91),(R u57 Z2493 57),(R u64 Z3279 64)⟩,⟨⟨(R u71 Z736 71),Z4132,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1865,Z2663,Z3527⟩,⟨Z989,(R u121 Z2106 121),Z2832,Z3782⟩⟩,⟨⟨⟨Z287,(R (R Z3957 u76 76) u124 124),Z287,Z287⟩,(R u90 (R Z1339 u89 89) 90),Z2347,(R u57 Z3123 57)⟩,⟨⟨(R u91 Z538 91),(R Z4073 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u101 (R u65 Z1704 65) 101),Z2562,Z3331⟩,⟨⟨Z772,Z4149,Z772,Z772⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101),Z3618⟩,⟨Z1056,Z2165,Z2892,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1125,Z2225,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z340 7),(R Z3986 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1499 u89 89),Z2377,(R Z3208 u128 128)⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,Z1761,Z2617,Z3425⟩,⟨Z865,(R u37 (R u7 Z1974 7) 37),Z2772,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1165 71),Z2242,(R u57 Z2949 57)⟩,⟨⟨Z410,Z4005,Z410,Z410⟩,Z1536,Z2462,(R u64 Z3265 64)⟩,⟨⟨Z700,Z4116,Z700,Z700⟩,Z1839,Z2651,Z3483⟩,⟨Z921,Z2057,Z2797,Z3724⟩⟩,⟨⟨⟨Z163,(R (R Z3940 u76 76) u84 84),Z163,Z163⟩,Z1200,(R u101 Z2313 101),(R u57 Z3013 57)⟩,⟨⟨(R u90 Z476 90),Z4061,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1603 u96 96),(R u57 Z2506 57),(R u64 Z3283 64)⟩,⟨⟨(R u71 Z745 71),Z4136,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1869,Z2667,Z3539⟩,⟨(R Z995 u28 28),Z2122,Z2839,Z3789⟩⟩,⟨⟨⟨Z293,Z3961,Z293,Z293⟩,(R u91 Z1384 91),Z2356,(R u121 Z3137 121)⟩,⟨⟨Z551,(R Z4077 u96 96),Z551,Z551⟩,Z1728,Z2566,Z3339⟩,⟨⟨Z799,Z4153,Z799,Z799⟩,(R u37 Z1911 37),(R u101 Z2738 101),Z3635⟩,⟨(R Z1070 u69 69),Z2169,(R Z2910 u128 128),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3896 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,Z2230,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z364 71),(R Z3990 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1504,Z2404,Z3237⟩,⟨⟨(R Z651 u69 69),Z4103,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1787,Z2632,Z3434⟩,⟨Z877,(R u101 (R u71 Z2000 71) 101),Z2781,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3927,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),Z2254,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z428 65),Z4009,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1546,Z2479,(R u64 Z3270 64)⟩,⟨⟨Z704,Z4124,Z704,Z704⟩,Z1845,Z2655,Z3506⟩,⟨(R Z943 u27 27),(R u57 Z2070 57),Z2803,Z3752⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3948 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u57 Z1253 57),(R u101 Z2322 101),(R u121 Z3039 121)⟩,⟨⟨(R u90 Z486 90),(R Z4065 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,(R Z1627 u28 28),(R u121 Z2525 121),Z3319⟩,⟨⟨(R u71 Z751 71),Z4140,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1880 37),Z2685,Z3593⟩,⟨Z1028,Z2140,Z2850,Z3803⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3968,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1463,Z2362,(R u121 Z3144 121)⟩,⟨⟨(R Z571 u28 28),Z4083,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1735,Z2577,Z3353⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4157,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u101 Z1933 101),Z2748,Z3645⟩,⟨(R Z1075 u69 69),Z2192,(R u57 Z2916 57),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1089,Z2217,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1472,Z2369,Z3183⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,Z1752,Z2590,Z3384⟩,⟨⟨(R u65 Z843 65),(R Z4162 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1939 101),Z2762,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3909 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1145 7),Z2235,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z369 71),(R Z3995 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1515,Z2418,Z3257⟩,⟨⟨Z678,Z4109,Z678,Z678⟩,Z1814,Z2644,Z3446⟩,⟨(R u90 Z899 90),Z2049,Z2790,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3933 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1184,Z2276,(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨Z444,Z4015,Z444,Z444⟩,Z1557,(R Z2487 u128 128),(R u64 Z3276 64)⟩,⟨⟨(R u7 Z723 7),Z4129,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1854,Z2660,Z3514⟩,⟨Z976,(R u121 Z2096 121),Z2824,Z3776⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3954 u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 (R u90 Z1328 90) 92),Z2339,(R u57 Z3111 57)⟩,⟨⟨(R Z519 u27 27),(R Z4070 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u101 (R u65 Z1692 65) 101),Z2553,Z3324⟩,⟨⟨Z769,Z4146,Z769,Z769⟩,(R u101 Z1898 101),(R u37 Z2710 37),Z3615⟩,⟨Z1050,Z2148,Z2882,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1102,Z2221,(R u57 Z2925 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3978,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1495 u89 89),Z2373,(R Z3205 u128 128)⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,Z1756,Z2594,Z3390⟩,⟨⟨(R u65 Z856 65),(R Z4166 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 (R u7 Z1962 7) 37),Z2768,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1158 71),Z2239,Z2946⟩,⟨⟨(R u1 Z389 1),Z4001,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 Z1532 90),Z2430,(R Z3261 u128 128)⟩,⟨⟨Z686,Z4113,Z686,Z686⟩,Z1822,Z2648,Z3456⟩,⟨(R u90 Z910 90),Z2054,Z2794,Z3718⟩⟩,⟨⟨⟨Z158,Z3937,Z158,Z158⟩,Z1195,(R u101 Z2307 101),(R u57 Z3002 57)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R u91 Z1592 91),(R u57 Z2497 57),(R u64 Z3280 64)⟩,⟨⟨(R u71 Z739 71),Z4133,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1866,Z2664,Z3528⟩,⟨(R Z991 u28 28),(R u121 Z2109 121),Z2833,Z3783⟩⟩,⟨⟨⟨Z288,(R Z3958 u76 76),Z288,Z288⟩,(R u92 (R u91 Z1372 91) 92),Z2348,(R u57 Z3124 57)⟩,⟨⟨(R Z541 u76 76),(R Z4074 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1712,Z2563,Z3333⟩,⟨⟨Z775,(R Z4150 u124 124),Z775,Z775⟩,Z1905,(R u101 Z2732 101),Z3619⟩,⟨Z1058,Z2166,(R Z2906 u128 128),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1126,Z2226,(R u57 Z2929 57)⟩,⟨⟨(R u7 Z341 7),(R Z3987 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1500,Z2380,Z3209⟩,⟨⟨Z635,Z4100,Z635,Z635⟩,Z1763,Z2618,Z3427⟩,⟨Z868,(R u101 (R u71 Z1988 71) 101),Z2773,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),Z2243,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z415 65),Z4006,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u90 Z1543 90),Z2463,(R u64 Z3266 64)⟩,⟨⟨Z701,Z4118,Z701,Z701⟩,Z1842,Z2652,Z3500⟩,⟨Z924,Z2060,Z2798,Z3733⟩⟩,⟨⟨⟨Z164,(R Z3941 u76 76),Z164,Z164⟩,Z1212,(R u101 Z2316 101),(R u121 Z3036 121)⟩,⟨⟨(R u90 Z483 90),(R Z4062 u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,(R u64 Z1610 64),(R u121 Z2516 121),(R u64 Z3284 64)⟩,⟨⟨(R u71 Z746 71),(R Z4137 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1870,Z2674,Z3540⟩,⟨(R Z996 u28 28),Z2126,Z2841,Z3791⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3964,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u91 (R Z1393 u89 89) 91),Z2358,(R u121 Z3138 121)⟩,⟨⟨Z557,(R Z4078 u96 96),Z557,Z557⟩,Z1729,Z2567,Z3341⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4154,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u37 Z1912 37),(R u101 Z2742 101),Z3639⟩,⟨(R Z1072 u69 69),Z2170,(R Z2911 u128 128),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3898,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1132 7),Z2231,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z365 71),(R Z3991 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1508,Z2407,Z3251⟩,⟨⟨Z652,Z4105,Z652,Z652⟩,Z1788,Z2636,Z3436⟩,⟨Z880,Z2011,Z2783,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3928,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),Z2260,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z431 65),Z4010,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1550 u96 96),(R Z2482 u128 128),(R u64 Z3271 64)⟩,⟨⟨(R u7 Z713 7),Z4125,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1846,Z2656,Z3508⟩,⟨(R u91 Z954 91),(R u57 Z2074 57),Z2804,Z3754⟩⟩,⟨⟨⟨Z247,(R Z3949 u76 76),Z247,Z247⟩,(R u57 Z1254 57),Z2325,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z488 u76 76),(R Z4066 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121),Z3320⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,(R u37 (R Z1888 u5 5) 37),(R (R Z2695 u84 84) u124 124),Z3595⟩,⟨Z1032,Z2141,Z2855,Z3808⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3970,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1468,Z2365,(R u121 Z3149 121)⟩,⟨⟨(R Z572 u28 28),Z4086,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1737,Z2583,Z3372⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,(R u101 Z1934 101),Z2753,Z3651⟩,⟨Z1076,Z2193,(R u57 Z2917 57),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1092,Z2218,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z327 71),Z3975,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1475,Z2370,Z3193⟩,⟨⟨(R Z620 u5 5),Z4092,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1753,Z2591,Z3385⟩,⟨⟨(R u65 Z847 65),Z4163,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1940 101),Z2764,Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3910 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),Z2236,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z3996 u84 84) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1516,Z2420,(R Z3258 u128 128)⟩,⟨⟨Z681,Z4110,Z681,Z681⟩,Z1817,Z2645,Z3451⟩,⟨(R u90 Z907 90),Z2051,Z2791,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3934 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1187,(R u37 Z2278 37),Z2999⟩,⟨⟨Z447,Z4016,Z447,Z447⟩,Z1568,Z2488,(R u64 Z3277 64)⟩,⟨⟨(R u7 Z725 7),Z4130,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1858,Z2661,Z3515⟩,⟨Z977,(R u121 Z2100 121),Z2830,Z3778⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3955 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u90 Z1329 90) 92),Z2342,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z531 91),(R Z4071 u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u101 (R u65 Z1698 65) 101),Z2559,Z3327⟩,⟨⟨Z770,Z4147,Z770,Z770⟩,(R u101 Z1899 101),(R u37 Z2716 37),Z3616⟩,⟨Z1051,Z2161,Z2886,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1104,Z2222,(R u57 Z2926 57)⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,(R Z1496 u89 89),Z2374,(R Z3206 u128 128)⟩,⟨⟨Z629,(R Z4097 u124 124),Z629,Z629⟩,Z1758,Z2615,Z3403⟩,⟨⟨(R Z859 u89 89),Z4167,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u37 (R u7 Z1971 7) 37),Z2770,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),Z2240,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z392 1),(R Z4002 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u90 Z1533 90),Z2434,(R Z3262 u128 128)⟩,⟨⟨Z694,Z4114,Z694,Z694⟩,Z1828,Z2649,Z3458⟩,⟨(R Z913 u84 84),Z2055,Z2795,Z3721⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,Z1197,(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨⟨Z458,Z4057,Z458,Z458⟩,(R u91 Z1597 91),(R u57 Z2499 57),(R u64 Z3281 64)⟩,⟨⟨(R u71 Z740 71),Z4134,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1867,Z2665,Z3530⟩,⟨(R Z992 u28 28),Z2112,Z2834,Z3784⟩⟩,⟨⟨⟨Z289,(R Z3959 u76 76),Z289,Z289⟩,(R u92 (R u91 Z1373 91) 92),Z2349,(R u121 Z3132 121)⟩,⟨⟨Z547,(R Z4075 u96 96),Z547,Z547⟩,Z1724,Z2564,Z3335⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,(R u37 Z1906 37),(R u101 Z2734 101),Z3620⟩,⟨Z1060,Z2167,(R Z2907 u128 128),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1127,Z2227,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z362 71),(R Z3988 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1502,Z2382,(R Z3210 u128 128)⟩,⟨⟨(R Z646 u69 69),Z4101,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1765,Z2620,Z3432⟩,⟨Z871,(R u101 (R u71 Z1997 71) 101),Z2777,Z3689⟩⟩,⟨⟨⟨Z87,Z3924,Z87,Z87⟩,(R u71 Z1169 71),Z2250,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z418 65),Z4007,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u90 Z1544 90),Z2466,(R u64 Z3268 64)⟩,⟨⟨Z702,Z4120,Z702,Z702⟩,Z1843,Z2653,Z3501⟩,⟨Z930,Z2064,Z2799,Z3739⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3945 u76 76) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1224,(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,(R u64 Z1615 64),(R u121 Z2519 121),Z3317⟩,⟨⟨(R u71 Z748 71),Z4138,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 Z1873 37),Z2676,Z3589⟩,⟨Z1023,Z2138,Z2843,Z3792⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3965 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1447,Z2359,(R u121 Z3142 121)⟩,⟨⟨(R Z569 u28 28),Z4079,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1732,Z2571,Z3351⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4155 u124 124),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u37 Z1915 37),(R u101 Z2745 101),Z3641⟩,⟨(R Z1073 u69 69),Z2188,(R u57 Z2914 57),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3900 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1135 7),Z2232,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z366 71),(R Z3992 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1509,Z2409,Z3252⟩,⟨⟨Z673,Z4106,Z673,Z673⟩,Z1791,Z2641,Z3437⟩,⟨Z883,Z2033,Z2784,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),(R (R Z2273 u76 76) u124 124),(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R Z436 u89 89),Z4011,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1553,(R Z2484 u128 128),(R u64 Z3273 64)⟩,⟨⟨(R u7 Z716 7),(R Z4126 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1847,Z2657,Z3509⟩,⟨(R u91 Z958 91),(R u57 Z2076 57),Z2806,Z3756⟩⟩,⟨⟨⟨Z261,(R Z3951 u76 76),Z261,Z261⟩,(R u92 (R u90 Z1325 90) 92),Z2329,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z493,(R Z4067 u96 96),Z493,Z493⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3321⟩,⟨⟨Z759,Z4143,Z759,Z759⟩,(R u101 Z1890 101),(R (R Z2697 u84 84) u124 124),Z3596⟩,⟨Z1034,Z2143,Z2858,Z3809⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3971,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1469,Z2366,(R u121 Z3150 121)⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1749,Z2586,Z3373⟩,⟨⟨(R u1 Z814 1),(R Z4159 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 Z1936 101),Z2754,Z3652⟩,⟨Z1079,Z2194,(R u57 Z2918 57),Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
