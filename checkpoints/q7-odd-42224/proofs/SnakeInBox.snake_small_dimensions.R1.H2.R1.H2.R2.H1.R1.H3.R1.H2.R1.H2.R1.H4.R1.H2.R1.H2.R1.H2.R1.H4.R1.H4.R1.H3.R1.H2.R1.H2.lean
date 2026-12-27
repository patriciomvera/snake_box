import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2470875 : Store4 := (node (node (node (node (node (lf 286739) (lf 89464347826477860678582308) (lf 7315529805) (lf 1859795)) (node (lf 5436219409) (lf 16040583343) (lf 48934106505241) (lf 3195139)) (node (lf 101715094446217) (lf 106115288719529) (lf 106390194929469984315408416) (lf 3162439)) (node (lf 106113677910173) (lf 9371810785588483047582) (lf 1941613) (lf 3539327))) (node (node (lf 13221666949) (lf 8560118005452542083208) (lf 62128917192777) (lf 2056379)) (node (lf 10403111059) (lf 62125695639569) (lf 1558297154291458074) (lf 3211535)) (node (lf 120409073885339) (lf 9224227823600260169882) (lf 129757943185572) (lf 3424599)) (node (lf 2886000675) (lf 9445602264933595480224) (lf 1941709) (lf 109962437656616))) (node (node (lf 92919001391241) (lf 1053937981860438178) (lf 14698602707) (lf 1720445434923434078)) (node (lf 30238650343447) (lf 12282388643) (lf 1810651) (lf 3178785)) (node (lf 1302559) (lf 35738356244511) (lf 9076870067985174806694) (lf 3359079)) (node (lf 11342749859) (lf 179227241021511) (lf 140203907735783) (lf 102266795671606))) (node (node (lf 918820095555379332) (lf 3288719399) (lf 1761367) (lf 70927023743041)) (node (lf 819742003801809042) (lf 7010591510958326464662) (lf 69825364418591) (lf 3408183)) (node (lf 14966841503) (lf 106115691405471) (lf 132506789404841) (lf 3252619)) (node (lf 96218610196643) (lf 8560262142083443769540) (lf 111225898279995991730552880) (lf 131955757547606)))) (node (node (node (lf 1335443) (lf 97318121824421) (lf 14832771277) (lf 17114783975)) (node (lf 11879456909) (lf 62125695688749) (lf 6510288921) (lf 3375365)) (node (lf 7969714099905612644488) (lf 105565532897448) (lf 9445746396616225063072) (lf 3375433)) (node (lf 88521223381137) (lf 96718788228421268288176160) (lf 1639371844329504812) (lf 105563317338136))) (node (node (lf 22541666230281) (lf 32438747504683) (lf 12396644407632368042000) (lf 16846250171)) (node (lf 1220629) (lf 106114751783081) (lf 14832853147) (lf 3326223)) (node (lf 981871590655615122) (lf 33539064438813) (lf 1892455) (lf 3391835)) (node (lf 12013838499) (lf 178125984563269) (lf 1957999) (lf 102266124582956))) (node (node (lf 756688309946753156) (lf 59926672416811) (lf 14564352197) (lf 141304358887647)) (node (lf 10256632915856673923090) (lf 837769598262853778) (lf 15101304989) (lf 3227943)) (node (lf 2080595991) (lf 69823350956087) (lf 62129454243881) (lf 3539303)) (node (lf 11342749829) (lf 15436677319) (lf 140203773452463) (lf 126456320278586))) (node (node (lf 148437157003280) (lf 7449468971) (lf 12617996333166656798742) (lf 8657838145)) (node (lf 18143619768329) (lf 9076653869361651826838) (lf 140202833862871) (lf 3522871)) (node (lf 53328528793625) (lf 140200686117047) (lf 15638012073) (lf 3473785)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 9445818464107210014928) (lf 127005875314855)))) (node (node (node (lf 2483101701) (lf 128104984289447) (lf 15906611405) (lf 16577781943)) (node (lf 11879587985) (lf 35737416605737) (lf 14564384921) (lf 3547567)) (node (lf 7969822190145161560200) (lf 1414164371881812010) (lf 15772475619) (lf 3162443)) (node (lf 106113677861009) (lf 141300197744829) (lf 1941739) (lf 94568469331996))) (node (node (lf 9740061028098951421956) (lf 10994736881380318601250) (lf 132505178546321) (lf 17248788669)) (node (lf 10537312403) (lf 97318390276241) (lf 14698569883) (lf 3277079)) (node (lf 51129237069845) (lf 12685107357) (lf 1612349146718330918) (lf 3277151)) (node (lf 15235080355) (lf 1646789) (lf 62129856897071) (lf 1523770))) (node (node (lf 42332338626565) (lf 90673421238057828838834188) (lf 14832836805) (lf 9445881521099197104318)) (node (lf 100615582834835) (lf 31339772698647) (lf 14832738461) (lf 3457321)) (node (lf 10805829783) (lf 34638576148511) (lf 7584161865) (lf 3195245)) (node (lf 30239321546787) (lf 44535120453641) (lf 1144045712696983726) (lf 131954281152576))) (node (node (lf 11678236816) (lf 11879702695) (lf 9076770979996205891734) (lf 17249067201)) (node (lf 84628054252200188107210760) (lf 4362543159) (lf 1008928926708973726) (lf 3522875)) (node (lf 35736342732817) (lf 105015911309471) (lf 7449976939) (lf 3219847)) (node (lf 1035923583082487970) (lf 876635) (lf 9445818463007429755056) (lf 1035923583082487970)))) (node (node (node (lf 11074084997) (lf 128104447385737) (lf 53331750395977) (lf 1693423835615526968)) (node (lf 1204243) (lf 62126769446957) (lf 14564270233) (lf 3260681)) (node (lf 50031738724379) (lf 105016045559979) (lf 15906709701) (lf 3178833)) (node (lf 8264866511433774596240) (lf 141300197630113) (lf 16175177933) (lf 117658213859356))) (node (node (lf 92918464454789) (lf 129205167038635) (lf 1080987069898653840) (lf 140754267373756)) (node (lf 10537312389) (lf 132503030800529) (lf 53332555816989) (lf 3195163)) (node (lf 103914386137229) (lf 864795044787617948) (lf 9076870068535266394278) (lf 3440993)) (node (lf 24741763391523) (lf 1613957) (lf 13503584177088541573166) (lf 1835104))) (node (node (lf 95118293082253) (lf 8707709976289488486540) (lf 120960776290452) (lf 8658083953)) (node (lf 118209782161559) (lf 1396146674501730326) (lf 69825498701911) (lf 3522861)) (node (lf 12819095707) (lf 69823216672815) (lf 13282160193960348811304) (lf 3375473)) (node (lf 56628540137507) (lf 99135754527527676485877768) (lf 62129722695761) (lf 126457259802696))) (node (node (lf 2214731785) (lf 12819226795) (lf 53332287348809) (lf 17248952513)) (node (lf 88520954929289) (lf 35737953443865) (lf 1843297) (lf 3522881)) (node (lf 53330676293657) (lf 140200551833775) (lf 16040960235) (lf 3408255)) (node (lf 31339370061863) (lf 1925339) (lf 2023603) (lf 31339370061863))))) (node (node (node (node (lf 141839281831940) (lf 89464347826474012186542088) (lf 6241755205) (lf 1859763)) (node (lf 82209907429036952849055752) (lf 1450033) (lf 5973401625) (lf 3227907)) (node (lf 119309428007061) (lf 106115288719513) (lf 9445746397716005191888) (lf 3211591)) (node (lf 106113677910169) (lf 1581121) (lf 62129722712109) (lf 85772107743256))) (node (node (lf 13221798021) (lf 8560118009301034123400) (lf 53331750363153) (lf 17114816747)) (node (lf 12013723795) (lf 62126769446929) (lf 14967087323) (lf 3244303)) (node (lf 102815008776339) (lf 1548349) (lf 127558517031076) (lf 3473751)) (node (lf 1306066984232058915) (lf 9445602264933327044768) (lf 1941677) (lf 126455112319016))) (node (node (lf 110511187435657) (lf 1053944579064430763) (lf 14430134419) (lf 1720445434923434046)) (node (lf 47832447000599) (lf 12282388627) (lf 14832853149) (lf 3326241)) (node (lf 2214846491) (lf 69823350956091) (lf 1908841) (lf 3424615)) (node (lf 11611185315) (lf 179227241136199) (lf 140203907735727) (lf 105565330604086))) (node (node (lf 918828891648401540) (lf 4228259887) (lf 1540282755513507910) (lf 70927023611969)) (node (lf 963857191877664914) (lf 9076653869361651925158) (lf 12913288357382577635358) (lf 3424567)) (node (lf 1318945) (lf 140200686117051) (lf 128108608430249) (lf 3375481)) (node (lf 100616656707747) (lf 7969930299079227113608) (lf 111225898279994892218925104) (lf 139652339056726)))) (node (node (node (lf 10872832132) (lf 92919941079177) (lf 15906513101) (lf 17114783959)) (node (lf 10805715081) (lf 35737416622121) (lf 5973286937) (lf 3449251)) (node (lf 7969822190145161576596) (lf 105565532897432) (lf 1892579) (lf 3424585)) (node (lf 106113677893785) (lf 96718788228421268019740704) (lf 16175177963) (lf 109961363914776))) (node (node (lf 40133852274697) (lf 32438613270563) (lf 12396716465226405969936) (lf 16846119099)) (node (lf 1243008891927830546) (lf 132503030849705) (lf 14967070931) (lf 3440913)) (node (lf 981886983952629915) (lf 35738221912093) (lf 61029942616103) (lf 3178845)) (node (lf 15235063971) (lf 178125984538628) (lf 62129856929895) (lf 117659287601196))) (node (node (lf 900803498022609028) (lf 33538393350181) (lf 14832787653) (lf 9445881521099734106334)) (node (lf 10256777031044749778962) (lf 1499191) (lf 1810637) (lf 3309863)) (node (lf 6375596059) (lf 69823350956079) (lf 7047274569) (lf 3178857)) (node (lf 11611185285) (lf 15436792007) (lf 1080995317913796782) (lf 109964048269376))) (node (node (lf 1302673) (lf 7449600047) (lf 9076798002144061571270) (lf 70926084087873)) (node (lf 31338296188937) (lf 9076653868811560468630) (lf 140202699612375) (lf 3359035)) (node (lf 53330676293663) (lf 140200686117039) (lf 132506789159081) (lf 3506553)) (node (lf 127005875298467) (lf 8560262142083443753096) (lf 9445818464107210014896) (lf 127005875298467)))) (node (node (node (lf 4630585349) (lf 128104447402121) (lf 14832738445) (lf 16577650871)) (node (lf 14027071633) (lf 26941055115281) (lf 123709622509721) (lf 3383707)) (node (lf 1269787) (lf 1414164371881811994) (lf 15504007331) (lf 3195211)) (node (lf 123705863905425) (lf 141300197744817) (lf 15906726061) (lf 1277980))) (node (node (lf 9740205143287027277828) (lf 96218878664867) (lf 1080987069898653896) (lf 15906611389)) (node (lf 86321931657349) (lf 132503030833321) (lf 16846119067) (lf 3326231)) (node (lf 33537319477269) (lf 12953559213) (lf 1612345848116068390) (lf 3318163)) (node (lf 12013887651) (lf 13490495621) (lf 69826572574767) (lf 1572928))) (node (node (lf 24740957921293) (lf 90673421238059478307602444) (lf 14564237461) (lf 9445881518900173848766)) (node (lf 118207768879251) (lf 34638307581975) (lf 1826911) (lf 3522857)) (node (lf 12819112095) (lf 69823216705591) (lf 7584161833) (lf 3285391)) (node (lf 30239724216359) (lf 48933703852041) (lf 1974385) (lf 139650862661696))) (node (node (lf 1187857) (lf 12819243183) (lf 9076798002144061472918) (lf 141304358904001)) (node (lf 84628054252200188107194376) (lf 31339772715033) (lf 1144037465621479582) (lf 3350935)) (node (lf 53328528777233) (lf 140200551866551) (lf 7315742763) (lf 3416479)) (node (lf 1035927981531652258) (lf 181426532859980) (lf 2056439) (lf 1035927981531652258)))) (node (node (node (lf 13221568645) (lf 6789194545579406164104) (lf 62127843418185) (lf 2089211)) (node (lf 10134659219) (lf 62125695672337) (lf 1008925627905540248) (lf 3326217)) (node (lf 10404368998033204142098) (lf 9224227824150620029098) (lf 15906709669) (lf 3244369)) (node (lf 8265006124671624773776) (lf 7121298999747529801888) (lf 16175177901) (lf 1376296))) (node (node (lf 92919001325701) (lf 129204361715875) (lf 1761491) (lf 137454792966332)) (node (lf 702645114753925252) (lf 132504104607889) (lf 53332555702301) (lf 3522845)) (node (lf 8117288054694580748428) (lf 1564735) (lf 8781695141208057757862) (lf 3473761)) (node (lf 24741763391493) (lf 1630279) (lf 13503584176538450182190) (lf 1884262))) (node (node (lf 95118293049477) (lf 8707709976289488437388) (lf 118761350267028) (lf 8658083937)) (node (lf 100615985488019) (lf 105015642841255) (lf 53332690001951) (lf 3440943)) (node (lf 14966579355) (lf 69823216672799) (lf 16175145191) (lf 3441009)) (node (lf 56628540203047) (lf 99135754527527676485861384) (lf 62129722499121) (lf 131954818023496))) (node (node (lf 5435957257) (lf 16040452267) (lf 6510288983) (lf 17248821441)) (node (lf 101715631349911) (lf 4362543145) (lf 106390194929471084095537232) (lf 3547567)) (node (lf 53330676293649) (lf 140200551833759) (lf 15906726059) (lf 3441023)) (node (lf 57727649128487) (lf 15705260236) (lf 2056419) (lf 57727649128487))))) (node (node (node (node (lf 1204357) (lf 89464347826477860678582280) (lf 7315497029) (lf 1728691)) (node (lf 9731940489) (lf 26941189365801) (lf 6510288969) (lf 3252619)) (node (lf 119309428072601) (lf 101717107875993) (lf 8302034753247350751392) (lf 3227975)) (node (lf 123705863954585) (lf 96718788228421268288241712) (lf 62129722466349) (lf 92369177608216))) (node (node (lf 7231862348606289805445) (lf 8560118009301034107016) (lf 62127843385361) (lf 17114816731)) (node (lf 12013756563) (lf 91882494649641645491191824) (lf 14832853203) (lf 3260687)) (node (lf 120409073868947) (lf 35738222026797) (lf 129757540286628) (lf 3490135)) (node (lf 11208532131) (lf 9445602263833815416992) (lf 15906480301) (lf 131952670539816))) (node (node (lf 110512261177481) (lf 1053944579064422562) (lf 14698569875) (lf 1720445434923302974)) (node (lf 47832446984211) (lf 12550824099) (lf 1843421) (lf 3359011)) (node (lf 4228128799) (lf 35738356211759) (lf 7584161895) (lf 3457383)) (node (lf 95119098552453) (lf 127008023060679) (lf 140203773485287) (lf 105565599039546))) (node (node (lf 918828892453732493) (lf 7449485359) (lf 1540282755513507862) (lf 8657969249)) (node (lf 963870386419851410) (lf 9076653869361651925142) (lf 123710025195735) (lf 3473719)) (node (lf 35736342749213) (lf 106115691372719) (lf 16175145161) (lf 3424633)) (node (lf 127004935774371) (lf 8560226109437932765320) (lf 132507192107241) (lf 139653010145376)))) (node (node (node (lf 1089541) (lf 128104447402149) (lf 14832738501) (lf 17114783927)) (node (lf 11879456905) (lf 62125695688745) (lf 15101272279) (lf 3457285)) (node (lf 7969822186296669536392) (lf 1531963) (lf 1925347) (lf 3457353)) (node (lf 123705863938201) (lf 96718788228420168508112928) (lf 16175177963) (lf 117657945423896))) (node (node (lf 40134926016521) (lf 58827831877675) (lf 132505178579145) (lf 17249034429)) (node (lf 86321931657363) (lf 132504104607919) (lf 16846151899) (lf 3195157)) (node (lf 1286173) (lf 12953559227) (lf 57731273252903) (lf 3195229)) (node (lf 11476983971) (lf 13758963909) (lf 69826572574827) (lf 131952938975276))) (node (node (lf 900812294115631236) (lf 90671650296583557193433100) (lf 14832787605) (lf 9445881521099734106302)) (node (lf 10256777044239291965458) (lf 34638441930791) (lf 14832738461) (lf 3375401)) (node (lf 86441664369572614550798358) (lf 69823350956063) (lf 7047274537) (lf 3441003)) (node (lf 774711505958748292) (lf 1646665) (lf 1144046262788374702) (lf 117660629778496))) (node (node (lf 1433745) (lf 91277957943850287122169894) (lf 8191327264458147414166) (lf 17249067249)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 140202699612319) (lf 3391803)) (node (lf 35736342732825) (lf 140200686117023) (lf 1080992019110232232) (lf 3539321)) (node (lf 127005875364007) (lf 745549) (lf 8892402629997261095088) (lf 127005875364007)))) (node (node (node (lf 78582687194285503361908741) (lf 128104984289445) (lf 8707854109071898083468) (lf 1056857)) (node (lf 14027202705) (lf 62125695672361) (lf 15101272265) (lf 3178761)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 15772442787) (lf 3244363)) (node (lf 123708011454617) (lf 106115557171377) (lf 15906726061) (lf 100066027552796))) (node (node (lf 9740205152083120300036) (lf 102815948431523) (lf 1008921229187940496) (lf 140754267504860)) (node (lf 10537345173) (lf 106114751733905) (lf 9224371956933029675162) (lf 3490073)) (node (lf 51131384569877) (lf 12953559197) (lf 13208364209916567142438) (lf 3342687)) (node (lf 8338730055520019054755) (lf 13490495621) (lf 69826438324327) (lf 1638472))) (node (node (lf 9887797121270329483268) (lf 103915460010125) (lf 14832672917) (lf 9408965512754617893054)) (node (lf 100615985504407) (lf 1396149973103861798) (lf 53332690034775) (lf 3195179)) (node (lf 14966595743) (lf 69823216705583) (lf 62129453998121) (lf 3309935)) (node (lf 56628003282983) (lf 99135754527527676485877828) (lf 62129856913489) (lf 117661166649416))) (node (node (lf 2214731789) (lf 16040468655) (lf 9076798001593970114710) (lf 141304358772929)) (node (lf 101715094462613) (lf 3825655849) (lf 1144037465621446814) (lf 3375425)) (node (lf 53330676293661) (lf 140200551866543) (lf 7449960491) (lf 3359103)) (node (lf 1384489) (lf 1794253) (lf 2023651) (lf 1384489)))) (node (node (node (lf 10000375941) (lf 8560118009301034123428) (lf 62128917192781) (lf 2056427)) (node (lf 10403094675) (lf 35737416572945) (lf 1794139) (lf 3195149)) (node (lf 87421711769747) (lf 9224227824150620029082) (lf 15906414757) (lf 3342673)) (node (lf 8265006124671624741008) (lf 9445602264933595545776) (lf 16175177933) (lf 100066832859176))) (node (node (lf 110511187370117) (lf 129205167022243) (lf 1794259) (lf 140753327849660)) (node (lf 1237015) (lf 8855234388183685070992) (lf 1567303803656044572) (lf 3440927)) (node (lf 8117414157133615939724) (lf 35738356244535) (lf 9076843046387410583718) (lf 3490145)) (node (lf 1315075282931302404) (lf 56630687899719) (lf 132507192090855) (lf 1966192))) (node (node (lf 112711552966797) (lf 1433647) (lf 120960373522580) (lf 8658083905)) (node (lf 118209782145171) (lf 100617327796375) (lf 69825498701855) (lf 3309873)) (node (lf 12819095703) (lf 106115691405495) (lf 15638257865) (lf 3457393)) (node (lf 10847144907794660253730) (lf 110514274869385) (lf 111225898279995991999184976) (lf 139651399532616))) (node (node (lf 3288604689) (lf 12819226791) (lf 53332287348761) (lf 1157564758318907584)) (node (lf 119307817394327) (lf 4362543129) (lf 106390194929471084095537184) (lf 3195205)) (node (lf 87045020344130017658339344) (lf 7084410014100092207262) (lf 16040943787) (lf 3473791)) (node (lf 57727112241161) (lf 1679437) (lf 2056403) (lf 57727112241161))))) (node (node (node (node (lf 1335429) (lf 89464347826477860678565896) (lf 14027432133) (lf 1126035161941164210)) (node (lf 10805715085) (lf 35737416622125) (lf 53332287234073) (lf 3350935)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 9445746397716005191840) (lf 3342663)) (node (lf 123708011454623) (lf 96718788228421268288241696) (lf 1639371844329750572) (lf 1245208))) (node (node (lf 1122313) (lf 1400875) (lf 62128917192721) (lf 17114816699)) (node (lf 7748434236364146507923) (lf 97318524526761) (lf 16846135515) (lf 3293455)) (node (lf 837756402579759250) (lf 35738222026781) (lf 129757942939812) (lf 3539287)) (node (lf 11476967587) (lf 1613893) (lf 15906480301) (lf 1409068))) (node (node (lf 110512261243017) (lf 1417261) (lf 14832836819) (lf 14093889002892771967038)) (node (lf 47832447049751) (lf 12550824083) (lf 15101305037) (lf 3195173)) (node (lf 6375612447) (lf 35738356211743) (lf 62129454243913) (lf 3506535)) (node (lf 11611218085) (lf 14362935495) (lf 140203773485231) (lf 117660227125306))) (node (node (lf 918828892453707908) (lf 3154468903) (lf 1540279456911376406) (lf 8657969217)) (node (lf 1253401) (lf 9076626847213796245654) (lf 140202833862875) (lf 3506487)) (node (lf 53328528793629) (lf 106115691372703) (lf 16175145129) (lf 3449251)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 132507192074417) (lf 139654083887216)))) (node (node (node (lf 872488965) (lf 97318121824393) (lf 15906480325) (lf 16577781975)) (node (lf 14026940553) (lf 62126769446959) (lf 14564384969) (lf 3482023)) (node (lf 7969822190145161576584) (lf 11584834534455803985946) (lf 1859747) (lf 3490121)) (node (lf 106113677893777) (lf 106115691421873) (lf 132507057873069) (lf 92369446043676))) (node (node (lf 40134926082057) (lf 10994520702001000833058) (lf 132506252353741) (lf 17248919741)) (node (lf 10268876947) (lf 106114751766697) (lf 14967070875) (lf 3227927)) (node (lf 18143888236557) (lf 12685107373) (lf 1612349146718330950) (lf 3244383)) (node (lf 12013854883) (lf 13758963909) (lf 69826572574823) (lf 1490998))) (node (node (lf 15944059559941) (lf 90673421238059478307651596) (lf 14161584277) (lf 9445881521099733975230)) (node (lf 87421443301523) (lf 34638441930775) (lf 1810589) (lf 3424553)) (node (lf 10805829787) (lf 34638576148527) (lf 57731273269289) (lf 3457387)) (node (lf 1368103) (lf 57729796874311) (lf 1144046262788341934) (lf 123158187999296))) (node (node (lf 1433759) (lf 11879702699) (lf 9076798002144061571222) (lf 17249067233)) (node (lf 84628054252196339615170568) (lf 35737953558569) (lf 140202699579551) (lf 3440955)) (node (lf 53328528777241) (lf 105015911309487) (lf 1925227) (lf 3187075)) (node (lf 819750800968704162) (lf 876621) (lf 9445818464107209818288) (lf 819750800968704162)))) (node (node (node (lf 10000343173) (lf 128105521160357) (lf 1712209) (lf 860217)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 15101272217) (lf 3227913)) (node (lf 32437539397651) (lf 105016045559987) (lf 15906660549) (lf 3342667)) (node (lf 123708011454609) (lf 141300197728433) (lf 1974509) (lf 109961632350236))) (node (node (lf 84122371432581) (lf 129204227498147) (lf 1080978823225868432) (lf 140754267504828)) (node (lf 10268876933) (lf 132504104607913) (lf 1810525) (lf 3522841)) (node (lf 85837127663781805736280076) (lf 12684992669) (lf 9076870068535266394310) (lf 3375457)) (node (lf 1351717) (lf 1679557) (lf 69826438291503) (lf 1753174))) (node (node (lf 86321394720901) (lf 8707709976289488486564) (lf 120960776290500) (lf 2105473)) (node (lf 118208171548823) (lf 1396149973103861782) (lf 69825498701915) (lf 3375405)) (node (lf 10671579287) (lf 69823216705567) (lf 7047028777) (lf 3342703)) (node (lf 56628540153895) (lf 99135754527523827993837576) (lf 62129856716849) (lf 123158724870216))) (node (node (lf 5435957261) (lf 11745452199) (lf 1777753) (lf 17248952545)) (node (lf 119307280507029) (lf 3825655833) (lf 1144036915530088606) (lf 3440961)) (node (lf 53328528744465) (lf 140200551866527) (lf 1630363545496281130) (lf 3383707)) (node (lf 57727112241189) (lf 1925325) (lf 2023635) (lf 57727112241189)))) (node (node (node (lf 11074183301) (lf 8560081976655523119240) (lf 53331750395921) (lf 2056411)) (node (lf 12013707411) (lf 62126769446953) (lf 6376104027) (lf 3162383)) (node (lf 102815008792731) (lf 9224218816401005428890) (lf 129757943185604) (lf 3359063)) (node (lf 1335331) (lf 9445602264933595545760) (lf 16175177901) (lf 105564391079976))) (node (node (lf 110512261111941) (lf 837765199746654370) (lf 1728659) (lf 2089087)) (node (lf 30238247673875) (lf 12550856883) (lf 15101305051) (lf 3522847)) (node (lf 8117414157133615890572) (lf 35738356244527) (lf 9076870068535266164902) (lf 3514795)) (node (lf 95119098552483) (lf 179226167279687) (lf 140203907735787) (lf 2080894))) (node (node (lf 774704907479523460) (lf 3288719403) (lf 120960776175764) (lf 70927023743073)) (node (lf 118209782210711) (lf 105015642742935) (lf 69825364451415) (lf 3359031)) (node (lf 14966579351) (lf 106115691405487) (lf 15638257833) (lf 3482023)) (node (lf 10847144912193109418018) (lf 128107668971721) (lf 111225898279995991999184944) (lf 123159664394326))) (node (node (lf 5436088337) (lf 16040452263) (lf 5973401673) (lf 3187075)) (node (lf 119307280507017) (lf 3825541145) (lf 106390194929471083827036192) (lf 3227973)) (node (lf 88521357631641) (lf 9371810785588751483038) (lf 9224444023324234498218) (lf 3506559)) (node (lf 26940786647049) (lf 6241787981) (lf 2056371) (lf 26940786647049))))))
set_option maxRecDepth 524288 in
private def p2470875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aba382c7610e091c3e3b8871280071dc4001470d8ee21d42380c7710e591bf63b886fc8d5b1dc4356469d8ee21a7234fc76f0d3d1bee3b78700829b1bec0a646d38df61b4a36cc6fb0db11c2e3b3870a89431dcc25046ed8ee61bb236dc73f0e491b1639f870e8d4f1d7c35340158ebe005235fc75f0eb91af63af87448d571d7c38641a38eee068a2bbc74d0aed1a9e3a7857689431ca4250426d8db609b20d1c6c50345053635f814c8d471af40a640838d56020a034c6a700d11a7e34f80688d1b1a8c03440158d1a0052344c689002923de18289029087154442148e78656239a476c43d11d9093615f824c90eb159c43a48498602212213dc27b11ed1a9635280688d0317d429240038d02000a491c039043524860eb82028de31bec37846eb8eee1baa427c091109d247e28781b4923b0374172425389a6094a48dc2350635246611b81b4922f20743b149158c26037c17249138bfe193a488c0d908d9243e30085fd0afd243615f890b8c5208e418d49098b36149a270c1b1035f06bc30344df89c2137c414490789a613ea360c06902fa1a7c3b786c088e7166c0e3852688db11b42fb84728d8f1dc436346a58ea61a92253c4a709520c72482c0d308dd240e17282e301aa21da480c36505c51f660f382e2894b1294251846a86cb0d9c1b280708f471f642ab854b0f451f663ec87a0908f0ad442348ff86f20dec03846538082025a328c6530be6194247ec4210bc523ee05e846e91f302f4269846e91ef15f412048f5839214823b2c4d508c5016602c8189027d1bfe3b086fe81df030c07747218eca1d9c3ad46978ec21a5a345c4fd0d161c82479c59d0c6921561808854888311c4239844109e51c5e267845d08be10ec24d43f38e2e0fca478c5f708ad23be267845891db130425a48eb88460f62426c2e705ca09f442648e98c0a116a421c6650842186442187648d0b030405f868491bb030c16b48d5890e237235bc48711a91a4634886b691c70a6417e88e28d431a8403448e789120bf414c88e08da3186c3df41038bfa115c081845c8d1f1a3c36848e5885601a438c876f0d3d238e333886291c319a40ba886390c61862367c7670d9d237e2ad852091bb108428048db81ba0b9a46cc32711ad1c5638a83f291af05b41c348d582de00bc07948d38abe148207cc0f90435224e43f861d0bfa224a468c1e305c5233e1db8524919b0c941c248cb83a60d3c16a46b58e7e1ad2464c3b50a452276285855f1139231e2428618918b155421083d89187036417348c18916186245fc50b0c1e0f142ae853c917b075c16a48bb8abe0872206c87d0c6e103443f48b9869219841c248ad898222b238fc7770e3d22de15f835d063922d60e4822091670554458c09100e122a62fe88a8915f0edc22b48ad887a1172455c50b0762157429148a988ae187430f88a7876e0fea452c1c90772148a451c58d0bd1228606a8070913f10f422b489d83821482155c2ab00e1226e16a852b0c8522662c588978a1a147a44ac0b708b5224e3fb83ad08ad0aee15d82ad00e11c46048827500e119fe33f871107e522461e58563078d21f631e86390b1a167443e488f82b612bc279488d86a60b5a445c11f06e20c72444c3b10a3d221e2d785dc910b17ec31d48238ce2208a389c71307e50dde30682e486eb0dd41bb80709107165c3e8486186a61f4a3bac0b5099e10ec22c4361857e047c1b8886086bf0d7c1b0469389b219122b9c37305c9094e34987750c8909360f3836f05c108c612682530ae608c2440c60108b121fe30e887d8c3e0fea43dc4cf066a18e243cc223034a089243bc1e700e121d615981c7044921ce0e0822090e3142c28f486f8b461482436c5970a4121ae207840d0c6921a60f4822090cf186c31a468f8d1e1da2432c3c50c1e11c2431c7fb07192186172885f8be60c7242ec3b10a45216e0f182c105cd21660f1821a90af0da4306864c86c30d84038485583ce212e425836510a717e4174485183c60b04170484f84e621360a9807090970d9417048498552079c11146bb8d221aea423c2a900e1211621e845890871404345c68b0e71210630e87f6907f1804287883508b520f63fd838a9077126408746b98ee21ae241cc5a30c6d20de24c80af02191b563b886d4906b02bc0054833887e029a3e7c66f0f9d20c62b287bc9027204c1c2482f903a1cda416c3530c8920ae2d885ab105301a41f986a10ee21c4a413c6010892148a412c4cf0c71208e30d86368e7b1cfc39e4821887611c240fc81d0eb1204e321880990121dd237cc6f9102619123a1c7670e851ba634886e8903b1ddc3ba481b8ece1d9240cc1570142038240bc4d909f920560b6838c90271a443c04811887611ba407c77b0dc71d9c371480d8ef6202e3b3872090131ddc37a480789061f52402c43b08d5200e057843f08b11f662a687d8806b01a401a869f0ede1a52354c7070d0f01a434386a89003166c290424584b609640d382448fff111430347418eee1d023fec6f50dbf1ddc36f47fb8eca1d9c37b4685800601a434087710d411a0e00186850d051fe634886f88fef13043fac4cb07f51fce0eb85308fe3076c2d885308fdf107425d85008fbf12e426a84fc8faf1f5c23d84850fa91f5e3ef847f0fad1fb623d84890f191fae23b847b090a1f543f4c3b108ad) (ReplayFast.packedGroup 6 0x1ec43c987a707fa1dfc3be873d0d7a1afc27f87ef0a62221c2f082610b060a6c46243fd8876184c2d7865f11da19044a789450676134c26b88d1140211d400580df03920ee409386f312761494301850d05c60fec0e781e707fa14c4505874100e61d644148583110d283e14d8583105126762af899c941b164431b48499092079c1548a0d00320872506c06d00962122505c365122a01c2110c08d00960882504c2f70f5d281e2a385af1351281628981e50a71280e05080db09ea12d2500c44301ba11d24ffc42302f614024fec42309fd27ee05e88328aef108c1ed415d85ce0574171422d8b5608b42bb49f98036086a4f9c8a5077227cc28684cd09860fea4fbc1e706f20b8a4d0c9a108cd27d610e80190445234616088d093e7229405c81ab8c021172071c51f0a4e180430181ab0392002c22e809b05c900fe01f83b507c9028605080e293e30ad41b249ef869616dc32149ed807e27ae0e4822493d3102c21c49e7896e20ba4f2c35311d9278e13c824093c30d741ce41578cc61a4a071c15701c5277e05a849908bd277616081eb05cd276e0858017021d023610e808d0441236e16188da93b30724429c1c100150b8642982e093530ef423c84d9135124ae330892a9163053c4584445888a027425a49d78abe22ac0f288bb04420ad402549d58972135c27e49d3884213ea174c307056a0aa41b2807101aa0ba24e8c0d1106d273e06c8613139b124441049cb8972135c27d498b8c22262a434c30510d1272618280d5021d0546088815102191b26364868c938f0994130853089a3156c438418f89a2167431d4181831e0604038471186d218341cf839d12261c424c4c3c5131127162e086090c960584326407980f601e427f49c382c60e8a4a1c06d009520be322882f09f903ce05480f285e7250c32142d385e61a4436982d301e1270605a845e89ab136c26a8828922705440aa89128b670d2c1a688288b5b16cc2d68828937f005c00f8220937b10842a388869377073c29a48f9896e02a447c43d98a8e0ef41ec427d88de0b9c13e816106fd244e48982e493730b0430881eb05d526de21084fe903f02a422d40e188e211ac0af809b01c1191e323881f0aa90fae1d883ea888311b423884410c0a058448a49b58876115a4d9c5110c0d26c605b845b003604324d7c4c108b126b61d98894900f109c4034555884215542f049ab8c3e130431c49a98a5e1d1c36d8462910f197c44349a78772007c29349a582de03b24d1c81d0d2510362cb8637081a17ec28f49a18db61d1a4cfc1c30396002a4cec50b0a79266e05e84d30e9926663028458932f1b444b04995890a23824c9c45d0a3a18ea436c56710d9264624c845a931f0d1c4c6c16b070d10b62168414857309dc15c491b858a246a15cc1ad04810aae15c82aa92c7198c4b146a98a6214bc0ea86a891f31ad439e80ed11f213f2354c6a9077d262e181836505c60b940f688a09313184c06c8820930f08f40da498585820b0c00549838dce1b6c23249818762148c4bfc60108b525f6320881f0bb925ee26c864092f309fc0f74977853e2052415c5e30bbe109c20e882a92eb0d4c4b9c8bd101e23b21a7c351069e1a320a1c341070e050c1894971839e0b8a169c2d3040925be145834b070925b6308851303d614e24b5c3530c8525a636e82a492cf05a406080f086ef0da41bb49658a1e14924b1c179070d25862cb863492bf169c1fd495d8b420fea4adc5970f7925662cb87ac924b178c49284270d41255e1938175070d0046100801104091f961a1878a8eaf00bc10145bb8eae16ea3e9c6710cf61f923e7c7cf0fa525563aa85ba907b154c14f883d0c3122fe19d88ec8fcf183c2ae88be8fa31f9c3e9866d0fa11f9e33886790fcd254e3df89518ce21eca0a3c5a30c7505160a281470c89251626e8944924b178c2ef841d1249253e1aa85b30c8522164428524929b16a429c494b868619124a4c34311d9251e2d78640928b0d5c32243af875e157428f4943903e177a4a0c61d0b2218ea49fc34311b124f61a5834d0d1924ee2d089398b220fea49bc3430d2524d62bc85ca9267026c07149318a6e14f413f85cc917f0f1428588bf0a6e09fc2e681ef0af20694290492f8c8220364068462925b09d42e5492b868624a61c2880911d9249e2118419118924962d6870e9217142c35586bf0bc617842c085a90a3e14dc1d3890387760f52476c5af0c85233634687050781231626b84dd105108ae0178555040d068e11581a290bf1eb4421c59d07f5201e20e88288f1b16042f1478b852223323bbc02f090e23123b9c1d10372080a3b8c6a907851dbe2bc85cc8ecf01ac15e47618bfa116210fc21f02020872153c2b1054e01c211ac2bf046a06fc0f181b50bea0b9c17180d506de01c402082b104351d7e05780d1019e041c126875d808201c23a9c2c712160fea3a8c751100e1e2a3a8c47f09161e323a7c489090a1e2a3a6c46d08de183c1e447458a1a181a392c2c70e49103e208840f08b91cfe31587290639025e01c80968e6717e442f40cf858e10fc0678123014d1cb608881070922039229fc60508b914ee29d85f50a7d1ca6092800a8e4b0b140054713890a210a379c61f11d91b0e37986c28d671bcc359469b8de61a6a034c73300d11a663a986988d931d8436446af8ec2)) (q (ReplayFast.packedGroup 6 0x1eae3fd86188f531eac49b87a88b3b1efc3348a9f08ee16743cd87b50f62155c24886190f6e1d8c40e89369117133c30e861f114e040a2cec2bf0c42222c24884cf144e13d431d867d0b1a16741fd81210de52a8e31d8aa18b3e19f254fc2fb0f35277630889dc953b1ec419287a69537188431b49d38cbe274a54cc0ad0166002a54bc6f512ad041608281891099223e161844301ba223c05349b38c3a26ca540c513150126c606c84911362002a41cc33310712a5621d846f09a61164549c4b709f92a4604785ec951f0c0c54481ed109526fe18281e9137e2a3a463c557118d2a3e4c282e6951b0c140f482e0912b0ee444a42e983d20ba2545c3b90397072c2924a898322060c0384a8781a60432437c1c710dd2a1624887748ebb042c08880d70eb90a3e1a2828f07092a0e19786369383133c4e045e98bd2025604a85ea950307ac29e4a7f91fe23da439c1e310e5015e0e480570049066e036819a8e8b1d144534037806e0442021c04300e129f60c4811094f70a7c2aa49bf80760c140f482e105ce29dc4df884f020d276e01d89db021a213c00f821a9123150444885388e2319c430d871094f316442924a7783d227d44c24a758c461d12539c55f0a1622944c2860694e322b449d4a6f914e148a536c331063929ae26585a110cd21ee338887a94d3143c30345a5876e16942934573857e15ca42bc29f10ad299e19b814694cb155c2a987da90af154c43147118e22215a531c6d11049298619d82e094bf0e9c1ed41ef834a07ba52ec29902f219ac1c64a5b8c02112c29244e38a02127c2714801838e142c4004a598876162252bc50b0b362222447c88f08dd129e25383fa8443157c1104a558662289a529c45700421162110c50b13b222941104223811e025411144ad895a181a528c5110c52163a2c4c48f0fd1161e1d8845e87ff13f41ff84fe87df161c1f78588949f0afc173498389b2260a526c66705320c94525c2f1067a0e12524c17911c5291e0ba8712948b0ef4468407b80f61782521c17b05460e32520c2f711b928fe0e780bd05c104d61de8462826704d409984fc81430b8c05082e0947b0c0c0c5839a83bf1b240ef4a3b8c4218ea51cc43f001528de0d681ee946b268c37a4a3381a20b9a518c33d12ad28be0bd8686817f02fc16c479f884217723cec79f05e21e72516c5af0f7d26e630881eb137203d41714a2b8f660bbc3d74a2985f61eca513c621104928963de829f0f35233e0e185a5119d288e3de88ed0f75288631b84110c7123ae01688ea8d1f0d4c16a422b8aa62304347822a943f0ee429f4a1d8ce616fc328475580d21d522c5c58b0a41286e3158121063924162218904819b1a9435880cc918f0bec4634a1986060b924a6c1cf1299163e11c858f0b7a15fa50bc6010a3d25fe4bf851e942722241d8849912fd280e3688a01898218d24c3c3070082041a41ec66710790ac630682b0924b14544c349138cbe2492323c65f0c8d1d7e182875e807f072401f483d85f620f211ac30504690ac61bd8912824b18ac09240e38562038a4f6c56913d927de30689f691bf142c46f4987858a261a1d7c50b075d24de3318936929319844a4485f92be217a46dc61311b527a617f879a89a3165c268495f8b2a257a3e7c7d30f9d25662d18958819f02bc06749e3835a07c24ebc549053e08024d2c15101c925de045804c92e30ec422d49238b2a18da480c0c308fa2692468c4210a8e0f5244bc06b00820394087473f8f6a281c3db42f985f225da203c407086d049609282c7001200141fc873f13c60c7a424c3bd0e3e119a3b7c5f50a4100fe2b483b5007e27a429344398b46096a104c35d057e0b8a071c1c51245028630980a081bf0bfc3cd8a0905da0bf43d980df0f6a039c07183b10b0213e431f893b0982187c21e88ad0fd2123c21c876f087a1fa4247856910ba22940e0800b088a280c27a836702aa0b84104839a887324ec21e84c10fd2123c1d888ad0c3e16842b4858109f2174c31f862f0ede217445281c100160b0c2228a030c0e13d4308806b06ce05541e5843907460b8410783e48edf1edc26c85690cbe17d4301850b0f760f2c2a285af12f625f43be84170d7a0f942988045039e2402071c76f0ad20ec407588890bea17ec3fb80e3072218d23b7c56901d622242fd87f70c751c5e2b4851e81d70ec42b48896816302e4058800a81bf0bf43d9848905fe1e6c50484f901ce0bb41e680df02de03ac3c9876f1092160419a84cf0c7621fc1db8717110a02e405888529093281c3db8613079a14a41e485af0aa2108432f84f9110e25f43ac875b09a620743858a0111da0f6c19d83a711a2002c05c87168edf0f342e9863f0f7607a4308855f0a16275c424876f0a71037e24480df12e1275e30881e90abe142c4ce889d114a0f1c46d800a92e31eec30881e9079a039c1fe855f0a1622944b888db078d25c64ec89d700150ff63dd861103d2267206fc55108420f3432f85290b5e281c1e487b70c2610ec1fe8a1311da190419d84d311a2280423a800b01be07241dc8a150b0224ec44384c10c3e12d4456875901721d040938531057e25c250ac3b90a4a221428687f69427184c32f877f0efa1cf435f850109fe221c25b84d30b02280431d85fb10fe0edc4ec85249423072400543fd8b5e197c19683350666) (q (ReplayFast.packedGroup 6 0x2bc3c981750f76002c3db87b5137211ec1d884d1067620f43de47c98df20bec09081010eda1dac3fc873d016a02dc05787bb0c420afc331879300161edc0ba89b909b211ec27e833b096e2a841c346f985f60484331810100ae184c06c80b5016e02bc21d8985001611bc26988090f921e4c37c8aae9043198c3b687930ff22aba3e4c33b068626e43e448098a1e2ada3d4c80912ad04863cd81210202198c46387bb0f6a0ec4285855d115a09f649d851e82431db43fc812105f6198c13e89b3155d09f63b1881d02421e4c13e834b8f6224dc3db427d80ae1dd2090c2fb0cc6040402b812104fa1eec46387b513121edc23d86190a86154c4ad8a1284fb05d433180570eda1dac3fc873d0c4209f426c847b09fa12dc5508459154e10f43d3832f111d09f63b5873d02ea198c3dd87b70c2203644108a95078a12143da412185f6198c090827d08f618642a185570aa6256c50987b482431e4c13e8461057e048213ec79300ae1dd43db410182021ee2084c3ff0fbe20a2045c2930f5100f630980d90882022c086803d079104063d9834b0202015c08480b7153e09f4472491b864e1ec213ec61301b210ec4c2827d05c904261a5852900ae042454f88e58f6e1ec43cd854d07b90d2e3cd8663069602d405b80af020206c43db847b09b2188454f854d0c321db43fc88e50f2605d4553838700161e9c19d832f12352396331854d152618620d8c2bf0c26036421d8a4f001606c455b434b8f36040415f805701160d2c23d87b68697153408082bf153e015c04586630c321db43b581210ff21cf43db84d9158225bc3fd8793069605d447288e09583040415f8a9f00ae022c2a686630c3204843db84d915271dac39e86210f2605d45498aa0957f0f743d8403d807a2612045c61301b20434085808b1099040608087b2957b13642324abb899e0cdc3b0863a911f257c31d434b88f20d2a129c5651425040633182ed00ae040444780f50f361ec42a680b506860f743c987b7155e184c21d86f504a611ba447c10105da14a402b879b0f6215341ee87b70213036408443dd8cc611ec49b81ad922e1862084c613104210ec1e4846f08b2116c25183dd09e60554084410185da015c3cd81ad020202d405b80af0f26002c0ba854d0cc614a4310888f07961edc26c847b0c321dac39e84fd09fe12dc20b8aa10696215c3da883107d12a86191832b0c7218ec55087a6911f188415f8613087629a20d6c79b0a9a198c17681ad017a03643db84d908f618643b1871f08c906b63cd854d057e198c176852900ae188444787b708f618643b68121035a1fe43c987a702ea2ae61958aa6911f184c44788210876181c1e4846f08b2116c25184cb0766002c28a83fa956f1884303490d810213fa0d6c32f0a521edc55c81ad121a1fdc55b4ab9867604120d6c621065e0afc0d64aab882e1402468c3a711a1015e02b87be854f06fc153821a95071cfc3de419b82a6066c1bf4059864e1e4a02bc0590f7100fe1da8057007e0aac4f6480d8e7a1daa02cc0590f65167638f846282ff00ec0598189020e05fc038434b89b20ef440684d9077a118c0ba84d90cc61c9c38f87f90e6e0e1c3fd89d513fa0ffc1a588290b6a25ea1b0c3bd1019016602c83050b3a0d8406c80d101aa03fc24c87bb0e7e1ef42b382ab044a21cc508436189320d8426c8a6d89221eda1b0c66300b2167423b87bb0f6a152c24887b7144e0ef44d48361101a118c2da85b70f26191438f8175069a1cdc1ff89d513fa20a21b0c305016a06241b04a278f6a1ec43db83bd101a24da1b0c24d06620d84038418980820624083487790ee0b824f1c6211505222e13b89e28f5301e4103405980b21eca1f9c63b0c72165c33e40598f721efc3cd866900b2036405e8a9f0b3a11dc3dd87b70a9a136430c87630e3e11a41de84990f6901663dc80590f7d06b60d68aaa80b319a454f859d08ee124402c82bf09321e8c30c87b70ec6207449b87b080b301642488669153e167423b84990f4618643b1876b0e3e1cf43db84d9020a0d341a587bb0f6a1e4c4d483bd13fa05d42da87650d0e0ffc1f941058ec620740ab405b86560a444704059892219a454f859d08ee12643d1861900b21e6c3b687f90ec6207409087a880b3133c05a8499066e016455b8105027e016c02681071116289a3d4c6690f521f943d84121899e1884198863b0c7219f40c7858d15720cec536812107f52ae63b1881d02ae1eda55bc5f3144d2ad655086389567165c2b285209563168c4b241ad85d606b418d4aaf92ae1ec23c8c791155b1e9c195879295570bac18d827703e12aa61408890954f0bec148838c8f230e141c3829102ea1e422cec59d03d218442488499154b0f1c4ce4a63866e298a2cec59d0f6527f60b989fc8b3b16743dc4aa3865e051a2cec4990b39239642b83ff09fe0a7447247fb869a26322cec59d0cd22a7c23b87fb06461efc3cd87b50f26155c0ba8619132a1db414887f90f4e0e1c19789b386861ec23fdc59d0cd22a7c23b89b30f7e1e6c3da87b10f26155c1a186190ff6255a4d9c59d153e184415f86210f361ed43c9855713661e9c1958291132926ce2238a26927b1a3449e828b85160e2a223c4c10996111c4d983fa944f2a8c31c459d8cd22a7c23b859d066e0cc43df879b0f6a1ec43d385570fca) (ReplayFast.packedGroup 6 0x10e02183e292df160431d41498dbe052416b48b391661e9a448c55f112122ce2a1854511650d8623f836090af0bec42b47fb8c221fea116c5830459255e3068a7e929b070c558487b8c3621ea3ffc3530ffd215e3338856927b1844539492b887626c23fdc55f137d08ae17f822a837f0bbc0df46638cc61fea174c61105d124a63358a7a87e719ac52140db8586036a197c32f07e502b628580ac921b12644d648c78cd2231a47dc48f131120062ad880091df156c52b48ed8322261a467c50f119d037630980dc8ae718342b948e58c222a02461c277146d22ce3dd88918a1621ba447c0d90f6d21ce020821a90db24ec31d484d8aa60812151c5df0bc210042144171854605c41c648258c26230a2cfc59f13c51e463308790834306840ee47d7805e081208ec29f1251036e06d811d014d137e20d84de8eeb010408840838e16020a3a9c09d0641110e36f881d0d1e253432140dd888603742374207805e155c103471d955617ba38bc5970ace17b22c4c69b0e39103e03c80f087e7165411c825687bb143429043818b4e18ea01ec03d0f7d0d2e05b883e837f075c4eb403d807a1ee2090c81d11d904162868a78807b00f43d940cf887a26ba056c55f0a4500f601e810507e6033c33187af05e20d24056879302ea21341c387b70dea1bdc21d86df103a206c09087b5135a0ec42c4883f0e2e063e260893a824310ec1a48663090a18642a8854b0f7a1eec32284d10a160edc30784d310fe1e3c30340ad807a1ebc178810507e6033c05a87751382048405687b70f4e0cc423d87b106961e043fc8a4d0f7a0ec41ee40cf864602b43c9891b065618843d38aa10982132c1fd85950472278c33e82b304b2095c0df81c50016018406783810ea502b605684cf081e17f421e867d0c76063c3eb43f3807a12443d787b707e605d4412884d85e22132412c3f3092200f423b87af0f6e05d426c83490cc6246c31089e715410fce4128793007a1ebc17880b5020a124424c803d08ee1ebc3db87b507ba19f43de840f0aa20cc455f43dd89b20d241e386630ba60fcc19887b10696289c1ee87ff0f021dfc3dd8543039e1bc436d895b133a119418989f3113a17e408989fb001521361a48663146a0e1a412c84d0f25103e26780b5104a18f42fe861f0c3a103c1fd484d864602d41f9c4cf07e502060bd838b01021402410c1c70edd1f060ba832b070d041608287b88f230bbc1a489728dc711e409a458f89b211e44e9415d93361912082c1050f65055e28982c5156d04163cd8157020a00f451583490cc61edc23d86930f021dec374881b117a231c30c87bb0f6a150c2a983b112b621c20abc03d0f5d04163cd81050eea118401e8a2b0f5e0d240ae884d0cc6055a0aec3490cc6075c2a6815d117a231c3c986e50dbe1b8c0ba86bd0dea1dec29987c10c8a0efc26e870512790e06036838082af163c46387bb02ae1ed22c7c1750eea198c3b687f9070e0e2c191876d0ff2198c3dd88210f2228942858621028e13442c788698982229a426c7750f2520de2d78100901f16b432147ff8d1e203c32247e7858e1ffa19bc3370f4d1f5e2c683fa8f2f075c2a685308f2b075c347478f8bf2181447d82d68d5700440194157878a183c2ae850b0fce110455941058f721ecc3cd803d08ee124424c86ab0cb604143d78a2b069205d432d87b709b2055c4178781096e1fe41c38aaf0c422a82082c7950f1e1e643cb8349020a231a3e0c29d02e20e2a3cec29106560e123b0c16b145d1aae3dc87b3007a1e6c5158499016a133c1f9833114da1ed43d8855707b90fce1f989410bfa187c453845c8b3b28ac3ce44418a7a14dc0d2897887d3168c4f141b180fa24320aec34902b9066e1a483430f8105763b186df117900f601e87be82a31aac3b441018e8214c201ec03d0f7102ce41b803f816e002a01ec7b3016600fc01e40578abe054201fc057020200fc33187b709b211ec3c9817502ba181416182c1057e002c3d88a530686279a0aec1e90c220c14173815d05c603440cd803b0082002c03885131551066e182861103d20b9c0688aa50ac605464ec88688167015c080803d007e07a43088305016a133c05688810c0a22440ae82e3050201c40208a7c807f07a4308830501b2236c546885b13b6002a01ec0b3007a184c1e5810100ae00fc084c047076215a41f3403f8c2600fa059c03d0bee015c056c0b511dd00f60808057007a02b405983cb008e0c142b4887307d20f9c1da800b130a03440878093109902ce02b8305008e036408780b30336213c4f68837036102ce182804701b2043c17282e10c0a26140f3846f116627b2056c101060a015c1e48441007f1edc26c86630f761ed43c987d70a960ef41b08175135216742da85b70e6e19144fe834d021100f608080570ec20c1402380ad0ad221cc005803d01660f2c0a8803e815b0344056810c807b2a6401e476180ae0404447886d0cfa02d426789c108b21d8421e86350b22229a436c0b5099e27cc22c8881087e214c436488f80ae040418283c90882159c54187ba901314342bf47c9865e1e9a3d4c29f1255110606c844082031ee408087b28df3089c0da4121816a0cdc2678abb0ec22ad2080c79b05f6048433186f9020202d43d8879306960d0c3d441018df204843318101057e1f2446380b5016e)))) (q (q (ReplayFast.packedGroup 6 0x194a0d0c301034113e624a8892807b01b401e44738ace11ca0ccc4f90331067627c819c893713e424d467d89f219f221ac4f9086910ce27c843289e713e427944f189f213c227ac4f909e9141628287b88a0f141c3dc45038a061ee2284c5090f71064e0c987b8832f065c3dc4185830a1ee20c3c1870f71139627287b8897f12fc3dc4195832a1ee2246c48d0f71124e24987b889cf139c3dc44e989d21ee2217c42f0f71131e26387b8831b06343dc44c989921ee224bc4970f71131626287b88cef19dc3dc466f8cde1ee233ac6750f7119ee33d87b8892b12543dc48a38b7a228a2b1c59111110ebe2d083ae86eb158c1ba4a37865a19e415b8a36954b15945518888926311fc09a44438a6e24c42bc887087cf0d4c22140498aca0ec443983e7009225fc00b8aa38762126441f40078012001c05d4aa1877614f207cca8903ce03e442a4a9b8c1e0f140704a33858628ca104c611041123262b488c88eeb06443ba427184e207ba1a5c3b1069604240e081c90796002c21d80af08b52606287800a904f0ec44c0882708b92a56285860694970c9c5254a938aae23024f0c59711bd238e19588e290cb123c43248b18602188419689e106ba22dc1cf82a911610eb63fb83ac951f0ec42684a8d8b2203aa2b0c5610cf20adc2c685bd0bd52a06020810e91e70e6c31883a290a7126442947bb8cf223ca2f4c5130c220b04303437d81660f244e7437589321eea0b2c34102ca0e1a139c64d0c9617ac2f4816106ea09cc47f837c94ff0cb451b4a7d86ca0e8a433c59110cd29ee1838393108e26ee06a82e0925b1d042d78545077a26ec496411f87360c7408f88468ca70ad4329424b8406092c1024a618876183c3034533877e14ca4dcc1e50a7515ae247846a808b15ac2188044925b212405e865914c20482294c52912591eee4dc87ba91a7234c3dd49358a5224d2435c86b0f75055e0ab87ba8887110c3dd48e591ca1eea502ca050f75224644887ba815b02b43dd4447888e1eea02bc0570f75110622087ba91f723ec3dd49dd93ba1eea174c2e90f7529de53b87ba900320043dd4a79951a1eea539ca8f0f7524f649e87ba8ff71fec3dd488b8a52222a477c8ef0f75088611087ba94a329443dd4a238a52288a4cec99d0f7524c649887ba90e321c43dd48df91be1eea268c4d10f7527164e287ba9317262c3dd43af875e1eea4b6c96d0f75242e48587ba8f4714a43d1489d913a1eea455c8ab0f7522ee45d87ba90cb21943dd41ed83da1eea0f2c1e50f7507ae0f587ba878b0f143dd45c98b921eea2e2c5c50f7516f62de87ba8a27144c3dd41e983d21eea304c6090f75183e30787ba8ac315843dd455f8abe1eea2b1c5630f75184630887ba8abb15743dd41f18a5207c22e5c5290b9507ce29481f28a8315043dd453b8a761eea29cc5390f7514f629e87ba8a6f14dc3dd45c18b821eea2e7c5290b9d144628887ba8a17142c3dd43cb8a520f2a2e8c5290ba10f2629483c88ab7156c3dd456d8a5215b24fdc2b70ace17c2490c02f1241103e0bb840e86bf0c1c19689fb073e0ad41af4a6d88f62af252bc35d057e0c6a491c333124516b63b88776897710844e5858f09b212ec27f89fd02ce16b4320485983822162527ca8901fa2152084c4990211290e1998146946f0c1c4fd49e1865a27824f5c03b13d508760f1821c946b10ec248845893e319b443348738aca2222236c81908d91b26305864c83430e944f8839e82870c1416081e310e6255a03ec33d05e21fe437486f114960e1c16a83110286098403e81fb0d920682517c7630c31277e1d884cf13bd28ae45683fa944f115c4b28105087a2572509c6790c6d234e28588d28167011c24883050c26036442d80b3021927ee1d2839d03220d7a373c6e70db61b8a437c56710dd214e1a58569114a214a351c2990cce186439085e282bb0a8410240f186a60572015c02b02ee03c2234c4db022a11a440586a28faf153c3eb499b8c52266a4dcc50b11561fa445281c114711be630689b886af1bc437482d50622073c37c414b86ae0c4c0a5864493e70cb454d49ed8b5614ba18cc17506560e320d5c1ab0a4909e618c8279047d09a61aa831104d2190a4f3c6210c71275e2328463018e2332153c1e3054d26964d2810c93830cf445e47a585221e923c2c7b305fa0bec3c2480f834a06a4171403d83262a2401e4755877a152c299441b8836109440745b98eaa16e24dfc43d07f50f762c983dc923b17fc32a4753858e1d4a42fc2c312391eb62b581c7076224222ccc8a70b3108760e0821c80730e9c01c43e592be217c2c687ac807300e40e28024808b01141f249b986e60b8a3d5c29f0aa61eac1c2486b90d6168443849b38a8a14c24c1c4270a0117962f28634902f06dc11541db8f760f143db41d985aa0b5c0ed81d90d0911f623e881687c3030c23e8982875b115c1d683fa80930ec41f383e1011e012400c801713011e9614c87a4935f229c20a813908b9260e4c188dc82af055c4d7478f89a61e3a4d8c4c107f526be55b82c7001516662cc851e935b18ac303499b8c56229a446c6f5070d057640e86df02ba22322c5c50d0b150d2e1d8856910ba0d2c4c049898c422a8a4c3c3b9016e117a2a3c5af0a8e14ba472c50b0ab6237c28f88e512e7008c0054037816e00da1f1c6df11b9) (ReplayFast.packedGroup 6 0xbc4013404f808e1264088402785da136423d865b0c2e1a4c3bf877d0d8a1b6c39e86bf08ca118c05e83bb0f0e1e6c3d9850b0abe042445287b5009e002c21f80af0f6a157c28588ed004e1ef44ad8561075a19e415b84350be1009e26c89b70b1e10840b184b7020e11740138a5e809f157c44e89b90b02256c2d4879e802b136423d865b07c2013c39b87630c321a4c3c0877f0dd21b6c16a8463002a14b40558131096e01dc0b989fd09fe0f0421386fb00a102ae32d83e1009e1d8c23d86930f021ba416a8619002a13643bf86db08c614b4055812f096e12e403bc79300ee04ca097c0ab07da196c1f0804f0ec611ec34987810dd20b540e7861909b21dfc36d8463077614b42a1853b05ae031c37887790e6e1b5c31f882f09f612841e789d70782097413382610e0e1c14361871b0856174c2ec85cd0c3a15e4288857d0a7a17e40be832300ee0c443c987b1025e093c3e4417d822618dc18f867d0f620e0c08c817c8157196c23d804f0ec61a4c3c086e905aa073c30c854309b21dfc36d84630a5a0eec29d85a9002a1df439b80ab09f60f3c4eb83c104ce1c0c37d874b0ab2176420e86a70e1d02ae32d83e1009e1d8c23d86930f021ba416a8619002a13643bf86db08c614b437a84b7015604ce3c3879b06ea001c3da80750aa21ef2055c65b00ee1e4c3c3879b06ea22443da87a70aa21f043de87b300fb19e42fd407786460cd419887b100fa1eca03ac5970c7501463a58558809f196c4d1401583a2074c0eb81cf0cb60bd41f084d908f6150c2a9855703f607dc0fe86930f021dfc3be881d0de21b6436d873d08ca03144eb846307760f0429d87030b521bf4356800300a20ea4098804f097202ac00a807500ee13fa027c7010daa1c34027870e826320bc03fc07f09f5013e25e804f0d1204cc0988313046208bc1f786a680a3107c1ff805109f605cc20180ab0d11065e102824b0549061e180867b0342065c0c388470739082618081e9041114ce06180c10d1a1c14299415d80520572395c0470fb91c561ae88b7147a028237fc56910b91ade30983650fb2282a35ac03d00e11a16262863480af1fec068805685df0bbc19e89c10ffa1e2a33fc4c70c69065e1b281970341191e1928a4886830d044c6463d89d211aa316c60f078a12922fec9210c3117ee00389608be712f433f872a8b2b19b452a428583ae00bc24387d70ee606ec14282930d0915ae03684348a370bd43d744cd8b1629ba259c43d097e1fa2256c60f087615aa217c6ff0e29095e11b859504ad0f7e33588fc86ab29ac26288670a06139c1fd432794d61314173c86707f509f61de86db08cd09b62d4853684ab06940f84009800a00240e6422b87fa07a446d83c6845315443d042178cb20bd44ba420d852a09520eac2f50f29040e0378766817708a414281d506aa16dc13640078c3e18742fd88a7042e08343cd827d0a3621fc26580070c7a195c30e861f114e10542fe845d015202ec36882e70cf619e43de8103001602c405787930f0e037c35a41038c3a187c453887f0bfa132c22e820d05ce09f428d80070c7a19e43de84ad0c421ec433d8657115206dc05d83cd0da217cc2fd894d034a1e9c14a822b0f0e040c24880f7078e1edc4ee854109b21ebc2d483530c8d0b9e43f84cb115211dc13e85430a36001c31e86570f660bec30c876d0ff209f428d887f0996001c31e86570c3a187c45385fd08ba105436886210f621f943d3894d001602c40578793127e1e1a003c87f099622a423b827d0a36150c3688621064618b400387b31452197430c87630eda20743fc87b106861f943d583870c860e1419b87bd0b520a0c3c985ef02ea10ba003c61d0c3e229c2fe887f099611744548477082a09f42a1820d0da218842f985ff066a0ccc35b87b1039a196c0d280070206124407b87b705ce13643d7882d05ea06b212ac659045502ee30e861f114e2a4c25987b50c3a187c45385fb0a4a1054106861b0bfa15742b2832704aa00241fd84cb1152117424c83df0176133448b44158c3e18742fe801f07f6132c22e42558c3e17f430e83270aca15742fd88a70a4a083430d887f099622a41ef8415039a095448bc63d095a19f2259c61f0c3a2572106c20d04fa15a43da427d8c3a187c45384b2841b187430f88a70bf6083413e4841825a02ea106c61d0c3e229c2fd820d042f2574292420d8ace157c0e481c1041a085c48b88411555245e30e87f70a86187430f88a70da218842f985fd0bfe11743d887bd00161e1c2d7865901360b9c3d78a0912d6245c4604aab8c3a187c45385fd106a117235bc4c50d6e125c45446b78c3a187c45385fd0bf6131433d845d07f6001c2d085250c7a007c19981cc8d6b1adc35a876b11252aa62c089bc9527187c30e84b38bf6257428f44ad8da2187c30e854307f6132c454863d08ee195c33d86790f7a15b42d78a5909321edc3c3897b13d206b2255c4ab095912c625884b30c0d26be2d882890bc1248640684fc9223124c488489385fe2a4a22bc4a30956115a3dcc55d0a1622222b5c3c50ad5024e28380930a051986333829f0455166627c854f898a18e2266c4cd135d11a60b38468823b198408e44878a9e24821d6c3f50b3103e618380f8869712641a54327892a0eb20b2c32702c900ae243802a8eeb0c1c3ba46538322)) (q (ReplayFast.packedGroup 6 0x149201cc1a10fbe29e418287bf007a13644d4887707fe27f42db85b5028220a2010c305008e079c0f18039012e04b448d8aad0ae601640028020812f0c143c9818902fe02c4038800b087e036a03bc119022a20a201cc305008e078c03b88ff031205d402080730ae61ec40f481cf0676068407382cb03ea044c005800d016e041c086808708ee12643da83bd0cd2025c0d582130dee0e240a98115022e032435886af0eaa1a640fb874700621e9c362803907ad054e10986ef0625044e182804703c601dc47f818902ea04b402080730ae61ec41bd81a103d20b6c0e7833b01ce0b2c04c80af10662744086811302561ed423b84a90cd206ac0a984db01921ac4352820f04271d0c3aa420f8dee1bbc1c4825f061d054e4e887b5077a02bc31f81530cda265a0a9c7bd136e1ce438588d1115901de02382db03ce00741098021808e07a40f181e7060a002c010803b016e0dc435a8106808f0684230830501ce07d4107815306de0de43d887bf126e1364023800b13ba0f2c03b404783420c14519861106c21ed402389d082a7083c00e830502a6002c1618a330c1a084e057883302b201c4109837e82a70cec0d0830510b6277430687bf0cd21364010837100e2010401e810f09321ed41b08692804306843df84d9003a0c143d8837f126e054c1b080210f69016618280590f6215cc11a8371001601c4109c03d0ebd083e182803b016e041c42781c9043506863db84910f6e0c1410781a11049083e10787b701b20c1416d89db130908460208193021d083e3db80d906fa29e2105c163136d06861be81e883131e4c54c818881ff10441fd40e381c60a9c0054091848602442bd8a7501fe1492091c44f0221029e161824d024601c405383710bee0b92091c123049a01c207fc44f0892044204bc54b0f69015e18282c103c6070448f821d04de0aac15980d505c20dc42c58242803b00740e0801d012e015c0688019001503e61b389ba81ef13dc2824097803a025c50881c10039025e06880af060a2154544810680af0074182820b00820d94170403f8ace1ef2010c0471075007601f801d060a008412783a303c60d9416f819f11d9008600e803f034208641828847056a0e3c06a88f705c217d4108820f13920084083403f804e03e200ec219003a03dc0f38a8900ae025c01f86710fc5015e18280d915021ada01fc097003a03dc0f380ff1512078c10c8057007e0c141bb872b021d015e04b805701ee073c10c8305035602f41bb87be83570ef423f89a10ea9025e07b81e7012e00740d5409781ee079c5448305003a043c023821308c2025c02b4213803a03dc0f38a8904320c14109810f00821adc3db4213803a03dc0f381ab81fe078c01fc0d1007d03fe54483050eea228408540f78432015c1828a7b104a086c023804112ae1efc04bc679150619ea00ec497149e0864182801d108e0ad453d839301aa23dc108820f020e17d4010c4530a45007633c849901ee293c182839b06ca010410d81e305be041c41a8021003a025c219840b0812221207bc391072e086418280f7044a010447b862f0edd03de10c83050722293c31780f705ca0b84340821308a6041a07bc62f060a0e441cb8a4f01a203fc07b885911e606aa12ec4a309e106ae0d5800a84330c14301821904ba086c07c82dd05b60e8c1cd810704ce18bc29242678042261212ec8470306086418280d5020e02dc4c2421985860b0401d800a80af0c140f482e911760ba418280570082086453b898a849f0c1410d80f9008229f2125c48d0876182c31e42318ad2209a0d5c1c9077206aa117c40508020f52084c193030a01c2059c047016604241e5805683ff091c19c41fd892e04cc21b850283ef0a5c143868c83bb116c0cfc0af007d04c624b84c5100501fe03f86c109f9009e1548a88802b00541ac835b06a60d2426c847b0cb6009c3d8862103ee1ecc196850b02620bdc06184650e4e1c7c40586910dd21cdc3b1877b081e0b6430c897b00d2073c2a185530aa216a42ea86cb0a721ed427d84ff03ba17dc45584b702de067c4c980b10f2504c600a83530f620d2432d847b004e07dc3d9832d0c420d641ad84d908c21e1c09884b70c7621b44c48581093a10f409287a702660f1c3da8551084225f42d481fb0f360bd414a86190e42244a0fdc50b0abe22944dc800a826712643f441318f0e00541a987b10692196c23d802703ee1ecc196835906b61364098879b0abe07ec0998619059e119438f873709f6274c20b87b5008e12641f54133826615443da41fb89b21d8c3b5871f0e7a118c03f89d3119904c632d847b002a0d241a980270f6207dc1ac835b09b20bd42a9861902621dac39e807e83ef1ecc31081d1865a063e3de895b142504ce28585430266063c444417d8392232203fc07f09f904c626c87630e3e275c26c87630ed61cf440e84bb0d8226da001c1ff054a06ec3b98002804f009c17b80c309b211ec32d84650e4e1c7c40586e90ec61dec16c86190a5625ea013c01506a60d2426c847b0cb6009c17a81d70a9a18643b1871f106e1b8c3d887b3025f04bc41887b4825f0cb43de80ab8cf21032013c01506a60d243d8879b08c20f2c3c387b300a228dc50387bc802b136432d8461002a0bd417b802707961a4c03bc36100a31e1c3cd81090f69009e00a82f705ea) (q (ReplayFast.packedGroup 6 0xd940b442178e821e5a0b4c4c506be05a40a48a5902a61f8c337832682a71e4410b87cd02a61f1a0b4c54d05ea0f243ea824b0fba196430c81690ec50d7e00381d705ea1f5c14a829f0f4e290c3d940e18f0e0bd40fa82cb06ca0d7c1e68487079206dc262800702fa1f842b6843b091a0534070876f1276139423686f286cb153436687410fe50d7e262800702fa1f8452c87da86731d2437480c305b10cbe14a87a6863f159410e42e994861e9a126caa90c75087633c85fb11321fda044c32d0111083e286887283b70a6c0c0416186461db43b587f90e7a0e341418160838f231c390892882fb19dc4b04147828e1e9a02bc43b087e28e41e389d900ad058625b86310e3904e62cd87a681d7131431d405f8c7e017a058c63f12b6017e5358a0307f501161af80eb0a861efc02287bd0aa615442a2879b0f6a142c3dc83af03b605f42b1893b043a083c0a44045800e165c02286770d0901162cb80070f7e19742a1835d070601143da854b0aae142c4f0879b10de23d40e0800b147224f43d7801506921edc307831f14c20b1c3d88a9d07ce2232022c597000e150c3dc83b110e6153444c8a170a4e143c3cd81c70392002c02283fb098222b403a8a590162111427a833900de05841208752808b0ec42cb87b9000e132c216807514b2117409c83cb008a017a075c63f049a15142a6854b0f7a256c3cd87b50cda280c075832f07f509362a1824d0a16154c2a8879b0f6a05f43dc83b1115624ec45681c1087a002c04f82e886bf0d7430c86570cd2199c26285fb0f790d7617e878705e22a7c1aac0210f5d0cbe26589f0849b186c3de895b0cda093218fc17902ea1e1c189ca850f250c3e2b3882085d3182430d8a9485cb16bc32f8741103a19042a485af0842109c26c84dd0d510b2604f82c885bf134443485fa85bb10f43f441c383861e9a07fc9710b0e10f407f4223838e1e9a047c435044601b4047887903e50ae633288070bb9076e1d887b703b6183c15c42db8912120c24587b7059f1ed42628a588457184c30787af069204820a9c32d02a5088648487a68397072c3d341e9845607a411042b98a16110a049c61b14d613141aa82ab086e139c049427d818609f2158c3bd13da271c26a8134855724ec34242a98b1a210a147c4cb0f7509ee4f187a682870a3c0a186f4848709ec11f82770a71082619987a6830f10ec12140a186021c443df4089830e0c04388801d057e22c41ae82090c42295c45b80a105520ae42c8850d011203ac3df867915050226180835d057e188445b88b10112184c48a885f096204a2154ca43055e071c0278413057e0d7419784a6854f10bc1d542a590fe1a12139c48d100909b6136850084df135c320426d893e13fa12fc66905e2263a127c3bd0ec909364e286090b8217ac15d8272848712340784235800e13245334095914616f404a8434821b042c4bb810c844b106c2f1421d800e18444c289bf152908660e08056842728243c342118f6e254c107c0150f5d047e19d88f281130c04044835d057e047a0fbc61d1419079e3d780150f6d06ae4f4878682ff11740bf845e8313184c0434181884a178a0bfc43b0935009e013835e82d3154c0eb8836822705a41ad811282f70bdc0b7871281cb10fc21d80e482b71b7c16c41538cf616620a7c4af02b613c20a6c43b091a11620a4c4950965050e3a087f0825705ec4c141238d56213208bc5b51051045631087c90c75044e060814909ba0532071c4b7120d036e3348a30819319bc53540b38a1e0b1430340a790321d3204bc5810a32145c13685dc8123155c17f8756811b001c54a408994ae0afc1cc818104ee1c52043c2c114d1019633d854e80b312344da40578a1e1bfa028c4c1113d013e1998438808f008c4fc403d8a2215fa01dc4b1096900e61e38540804b0bec33387aa8043008418280390076072424b80b7112a261c0888025087a296c26384c903260fec2c98064807300f406880d500721ef401f8046807300f405e80390342118405983c70f6a0ff423f83bd1342151a01ec0390cba00840d08461060a039c0fa87fb079600f402883bd0a8e04c43a1800b0ef622fc428403d807a008418287bd007e015c00582c3092e02bc21f883302161164053818d030a12fc095403d80420c1401e403980420c143df803903c6002c16180d112ae00f624b82108073008418287bf0c1a28cc00582c110b6070428789f712ae1be448f8041032600e4121857b092e29d40918524804306842308305004202f406880d501660f1c3da83fd0356073c027856715061efc306803d00160b040e0850f13ee255c37c8143123e010401c8090807b06842308305007602dc1dc81c9004a086c044807112ae09d401e853e809f068423083c707fa0c140238a830f7e013c005803b1169013e18282c1038202344ab4047860a0aac02b89eb001500f612e860d11fe24744ab403981aa0344182804101c50086182802110a20b840f380970342008453c830510a200e400582c3015e20cc172860d0f7e136401e8877014e053c3d8804f126e0d843da403d808200f4083403982ea06840108a79060a0b840f381cf007602dc083810d08ee12643da854b0cd2084c39c80390c1a0b9430185ff008e21dc04380258772072401240478c1a0c140aa82b10caa0ee40e4866d126a) (ReplayFast.packedGroup 6 0x162a13cc61d04f102c605887a6820304043d34247861e1e9a121c2470485013e02787a6846b08d43d3429387021e9a12bc2570f4d0a1654587a68207091c0814009848e002213cc9230f4d098e52887a684b723bc3d34259848e09e2128c95f0f4d092e43787a6818b03143d3424587ba1e9a120c4730f4d08fe3d687a6847726243d3423987d21e9a11bc8910f4d08ce1238a9c842f25343d3420f8b4a1e9a102c8010f4d080e46787a6824b091c092420190ea1e9a0f0c2330f4d019e123806683bb08e43d341d5846e1e9a0e6c5930f4d071615787a6837b091c0e64063848e018a0ddc247057906d612382408363091c11f41a3848a1e9a0cbc2590f4d017602e87a682fb169c3d3416984b61e9a0aec5a30f4d04be0e287a682470acc3d3411b8c420c6a087c4930a0d03a614085ca818b145448c40bf869e11a434640b1800e20e2045c51503c208ec0da407f860e01bc0c1875c8053124421d880314a6002a013c02714fd003e2d780008007000c262800f05ea07d43d989c105de001c0be86df0f4e289437a823514961e4a001c029001e0bd42a680030c3212143d987b513820cf44ef86df152e1e4a014c54d05ea000c0088618801f0bd42a680030c32003c008c2db0f0d003e23b8001001e065433d8007098a18d4155850712b6139c516400f88ee16a4242847b001e1ed43db800714b20ec4065843b099613043198971112a0fec29280af0afe069c005400f800e1ed43db818f14b216bc26087bf1276208a001c2f50ec61dac36f873d1382232c45e833b06a202c4001812f001e004401480e7000216a430d86710ca2134c03f84b700f318e402fc3350f2500a63b182f50dbe22f419d80010b5211ec30d86710d9221ec3cc400f825e186c00780110ce220e2008c76305ea1b7c4e087b2801f1d8c17a86df13821e9c19487b3025e186c2a681d70ec602c417a86df117a0d4419d82d90d1e232c3b5873d0eda1b4c36c80010b5219c432886c909a61edc23d80c50022080410181a30116024c1a785750ae21a0c007825080230d440dd81b90d0601e4149834e8007075c17a87630dbe1a3c3df801100061e0c17a87630dbe270443d8788800700442a681d70ec61d0405882f50dbe22f41a8833b05b21a3c46589c10ed61cf43b686d30dd600042d480bf0912048c32884d3005205dc07480690d42081410186dd00060a543d3861b0d92298c02f402983ae0d4436984ff07fe00a408780690d3e1a842dc86dd0e321ae41f885750856046c01781970629048e17a87630dbe27044a84029805206c4169410f83ae05744db8532802302c417a87630dbe22f41a8833b03ae0b6434788cb13821dac39e876d0da61d0400085a90a9a043c3c480110186122430d87cd0d92048c3e8410f825e0bd43b186df117a0cec0eb82d9000216a430d86710d92043a097c2f50ec61b7c0eb868f0f7d048e0b781d70b5605743f7853310521084136410f8f0e030c3db40b185ea1d8c36f81d70d1e02c43df4093852a024a058c2f50ec61b7c4e081d70d1e22f419d80010b521f3c32884e70f6619d41934093852616e202fc78301861e62008c33d10c1000600886570162196436885d30002017c26286850f7e24ec16e809280bf000424b805e80f7043c04d8110802302c40eb854d05ea0d9403d8011040901ee1b280b10002017c07381d70a9a0bd40b4812f0ec61da43a086bf0a6a01ec2f083d102461624151412f86ca000402f80e703ae153417a86190fe61d043ac807b0bbe178420083d3025d05a60588011853e1ecc05882950f4e0ccc02f8001032a0a0c008833b0cf60e82097c4290b12048a03dc2a100f504061d8814912be1492065c601121a2a8a060ca3903b902c63de8001006719dc26285fa8003030430a821700220cec0658001018211ec242847700be075c2a682f50d9a1d643f987470db600cc3db87bd0f6a10ec44a80c9076225c45518525015e06dc4cf832f040100ce2e980330f6207543e880b08067174c09787cb0f9a220c21d88951549004606582f51179000617a80cb117a19a4060848500be039c0eb854d05ea0d2419e8347068a000429a87490e821fe436987590f62004408087bc80230a7c2f08011040a109c01986970d19040608082910f4e03842cf410181c219a42cf8a550f4e0c643c940e18cda1efa000c0cb03ae153417a87f305b21d2436980008197153437286bd0fe50006060848508f60efc38386b3068e017c07380cb00020d1434382f50a9a075c14e801104021c0c363833d069219a43cb87490e821fe43ac80e10f6206f418c8793150a1f842ca87e28183075c2a68101018101e600882050d0601e4346415389c613fa070c6650aaa17841df84270e0e1a6c09140c98b02168c19785de8183153417a86190fe6195c33486650cb61d243a386e90db622f419d80b1800e1efc3de80b112b61ecc28685bf143a21cc36484d30f6a24c43db405f83ae153417a878702d20324244836501c218643f986570cd2199432d87490e8e1ba436288bd05b2017c3df87bd0f6a02c44ad820e80bf03040eb87d7090e098c0db8285005e25640a98577074e1494286805f0f7d0406080876282d3075c2a682f5067214c20a9c06912d1038610b876281931e1c0b4848b01c21314167875102a605243f1866f01920b9a0b4c0e10f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f41da848d0cba1e3c3224169867a1ec20a8c02f0cca0b4c0a88892827f0f4c20183cf06be150209ec13d08160e8c1f681ba827b0f841ed840a81370d74213845b0f0e017404e896306861ec4310809a813b0c8c51d823280bb109c1ae8383066e09ec31d87b110fe0d0c02e8427066e18ec1c1827b0cba1e1c0bc838b0506068c0cb816900da01bc0f08389033a002c09e809d027d0ce621383310c7109ee3e48115067209ea0d1c63b0c3a068a13dc621052609ec4d5837686d70cac3e0838500660a643de43658692197437a86f70dbe207440d889b0c31078e31681e2867304e420f427386ca0f0413942df877e1122157c36d06d601c2154c3bf06d2103213bc0af1159091628d879a8457123c2214145951e0512112c80d08f906be28981ae83c70abc21684ac836b21f426584c110fe0aa431b41458cf20252099c1ed03610256019800705be165c2ad886b01290496183818b0749045e32d807d0f7a151406f86188047008c3da409b866218ea011c09b0a16188409287bd006627842688023087a1c9408b8a6103cd049604d850b093a18841ae843d0982045c3d78133008a1da435f81248267142c23b801108fe261c3db872514c104961a48551053219743b1876d103a1fe445c838b064605144b78224822f18441a8409b893a18841ae865d01361ed41e4854b022e16bc14c84c1024a17842ef84250802160c4b785b306460c12092c65d0eb21d6c40e881b008a121423f89470f6e134c1158272822f026c3da854b0c420d7432e87bd00661214260804500ea1d8c3b6876b06460cc440e87f90e7a1f040ba8aa706921e6c3d7803f00421e1c0f181170392049204dc3f90c42197412287bd12b620c4019843d098204cc1d8888914b201d43c388ad0bea180c28787b70646269c00a833900161ca43d7833b01360c841758277036909161c185d30a8a10f4260813302921e1c20f88e70662279a092c4c1087a0ee45298527115a11dc4ad80b9016e0eac3c341178a96127432e800b0e52049437983230662134c12287bd00662654242866302ea0ffc1438297022e1902122c65d128d083e111820f048a0fec260823a88c70b6c14c83ab0bbe109c198862112dd0b3e1c182390476107c26241e384321ed416d80450382078c492850f0a461484453899b087a06243db83bd059e256a1dac43b091a0f041b283b50e99116e05a8a3488a712fc422444986e6102a18ec0b505de117a077c48101dd053e0a7831c88230eec1b98410888710ec15784ad1536057c21cc0cf083910d62d484d3081d10be238842d82be1072215c5a9080910a6269840c81d3103c074840c83ff197c25d412d825a07fa0ccc12d0331019e096806680c304b40304129825a04a2093c12d024d04f609e8792827704ec3c94337866e1e4a05cc0b90f25062e0c58792884f133c3c9433186621e4a02ec05d0f25107e31f867c883b18fc279441b8c7e173a20ac63f0ba1104e31f85cc882319543df440f8c961efa206c64f0f7d102e32687be880b19443df44038b8a1efa1fec4ed0f7d0fde2e387be86db0db43df436b86d61efa1f8c4eb0f7d0fbe27787be87db17243df436386c61efa1b4c3690f7d0fae2e187be87d316fc3df43e18b821efa1eec6490f7d0dce1b987be87b719cc3df43d58ce21efa1e9c6090f7d0f4631287be879f188c3df43c18c161efa1dfc60d0f7d0eee31387be876b123c408416182c200ca16ec2dd0065048632c812081ef03dc284426588fe24b2068c00501a1024e132809283d306840f443ad8912191a1d5c16d11c50bee17d87aa860b197440942ab800e0aaa169c55105a504261828108825719ac09542f18272045206dc2f101b50ea6003886c840f0bfc10343a18cba24fa1cec35d0f650e6631587e6807b18a401e43978cba252a1c9c50d0ac50e26011841486ff18741bf42478272091a174c00705d103e618180f88703184c42f42f785fa0bdc3e1415b8186056a1bfc59110110df601987bc85eb032c17a41a183420ff423083c681a302bc068437b84a20a121bcc4e70f7d0dde0e683fa8527132c14943758cde1efa1b8c3f707590dbe2ad850d0b7a14e201ec1dd00790d160a484950762159444c83fb075a18041a2436589d21efa07bc66f01ed0a8e21e8497097e1162138ca1b0f2504fe09f879283df09c415181ee86bf230c2bf40d381a604321a8c2bf135904462618792806f007c0de401b803606444c586051129006e05b8303006e04444c5801b11d1029e27280a709690d3e2728444868f03c43b14345898e22ba0e5c3b503950ce617e848902f20e1c37b881b0089043e272810e866b0d4c520433389f21a12197c28313850ca62ff8634864f108435140d181a2043218dc43b091e25c2187c68b08c506360c6879280f7010403d8896816b02d43c94147800e051a17ac3b110a602bc21f899080af0ff42af850b127a229402b42ef89921e4a084c1090222042c02088a0846b11e452240e5846a1e4a026c04d00d6039204bc3a70ed21afc3b586c51206025a12cc1b304b10b9e33d868485bb19a417e848902f2058216cc81d13de2312169c421090a0f6a167c7630e82151a15ec13911bd0ace262814c855f10ec432406980d22552055c56701550a8e2b585ec844304e4110851f12fe007c41f41d58a2a07542bf429d8ace) (ReplayFast.packedGroup 6 0x12440cf8a87001506761aa879a83030a840c0418b9332099c4da417d86aa1edc1a4801682d31f0c0b487c482e71ec41a187b282db1294217846a82d31b7c19a81870f99059646288290c8a13fc4e5833b02c6017c1cd410382060e8a0b0c3c50881042e23b847b111e042a0afc3c107a20fc420640e9894603a2002c005016e1cb20a0c22d0e8627b205cc5eb00ba02e2092c3c10da20f5415a8847055e0502021c18b060e0f5402f839f008604920a0c3ef081904f605e89cc807b073401e4137884226dc21a85dc825713ec09584d4823f1b443de813901c2017431a811f099604be00083fa823f0cdc31b863902220f9201ec403007900e6300843b007104761e884bf087a114c2228127096901ee183807a82330f4c1e784030815045e1e982af027903e636883750d0a05f40e6811707f60de437984c5092e04c407c411787761f242a74101880615fa07ec3bb05bd03e62838185024d03ce21d8491068d024e07e8a72810712fc0ca810e80bb187c500405386f20aa2021c2b5055d00d6102879a802f010c01a801108fe005c3da4043808600cc3de86590b5e190c3bd881b0efa1af42a28045000e1ecc29782e7077a24ec0a487b4808700d423d865b09b21a4c1b0877f0ef61ed439e881b002e01143c387b3022e12dc27e816f084d00d62a68053006a1e1c17f805d0cb606b4349403581ce014c2a681f508c20f2c02e80150cb613643d7869306c21dfc3be877b0f6a1b6c35e86bf103618641768a2908ca00d424c83b1017a1ef42d789b3039e07e407c884b0bc2105c021405d800e153401987bd0b5e1964321877d0ef61afc40d80c90c320b9c514405388ee004423d847f0f6a0d141d887bd063a16bc32c86430f021fe402987b314521e7408e82cf1235014e1a287bd0cb216bc2a68053052a0bcc2c0867b0665014e1d880cb029204040e18251050a030200bc34b0f350006000865b002d00b64d487b6800303cc2c6861d0cf218dc1f48001005a102c2fa8872805b0abc1c784310bdd000607981450c3a19e41f480bb0f5e075c000858d13e61ec40fa82450c6e0c8c2a6805d0ba615bc3da848506fe089c016833b05aa1b843768310805b102c20283c109a609743db86e702820ef446580930b7200b421188eb02e6014c04140bb86d202ea00bc58d0a1a21cc079867913e61ec40a2805d0c3a15bc00187af002e0da41f480bb877e102a00bc14500061ebc1e487b50cf212dc05d816302de1e1c18189cf0f6e136400b8361023e191205dc0030f5e1ed424283c90176224c3c389cf0f6e0ef426c830e81771dac40d873d0a0213f405d892681e7163425b856f0f6628a433481750a1a21cc3da8485118e1db43b587f90e7a27fc28084fd083203cc07089d5124e16cc14540f3896e1dac39e84fd0ec6163430e856f0c6e02540b082d907d1017633c827880ab112c1dc89850e890126332816f0bf9011e35085850b061c3a01ac5970f0e1ed424c8048802f165c31b85fb0a9a07d415d82ad072a0e3c00b888b04aa07c428789650a42179c260837f114d005e07c82e102be0aa43c3865b08f60bfc0b782250c310036023800d0bfe005c0ae8634802f003402e87bd0cce005c3d882db008a1dac39e876d0ff20d742ff85f9096e1314213817911b20e8427e833b08510036097805d0f7a199c02380170f620b6c02287690d7e1dac39e876d0d761fe41ae819d02da23641d0891b05f205c40b28169067e0dd41c6879b0d421ebc3f788b30d3a0b0c005800d00aa00d425b84cb0982140409b83fb0bb6175c08c856f057100d6097801706ba01743de86670f620b6c022876d0ff2067446c81690f5e0b0c005800d067e246c0b881650d0e1cd41d0837505f205b43b5873d0d2218140738a5303460f341d9803501e614fa0d1c7b5093610842308152833b011c0cbc427066e051a097c01705821ebc0b4819680bb011c00b87b105b601143b687f906ba039c0198139025e03841d0805c825f011c09c80170f620b6c022876d0ff20d740da8329066e0b7426584c1074202e61f483fa808f005c3d882db008a1db43fc835d070608cc02387bd006605e4334838702d20d0c3d780e105860b040da800b025a04ba023c01704661ec416d80450eda1fe41ae8667149a0a6452e87af0102131416182c1001602e450f40178e4a011c00b87bd0cce0a64040812f8172109c50f408185b601143b687f906ba0cac40a4017808e0e0c07382bf06161ebc39282c505b601143b5873d0eda1fe41ae85ff0bf200cc0bc8669002e0cec1a480e1067210342058ab90632134c1f583e10f360a0c27e81f3096e17944fa40478e4a180c11d84c106f5005e0cb82c700160bf416d80450ec61b7c46e87b70eda1fe400b838702f205b405c82b2802f065c163800b05fa0b6c02287630dbe23743db83830bfe180c19180170772011c02c8075083e279a023c4c1084e0cac1bd40178646065c163800b001a0b2c17e82db008a1d8c36f88dd0f6e0b5c05e82d5039e1dac39e876d0ff20e0c073830b0bfe180c1da81790716005c25b84cb0982109c04083fb0656076420181dd039a15fa00bc28313ce03843de8a25053204bc10d8047002e14fa0cbc2fd058a06a416d87b1008a1d8c3b686df103a1fe446e87b7032e05e4334838b070e0a0c191832504ae1fdc0a3419785ae)) (q (ReplayFast.packedGroup 6 0x9143cd8619052a1dac3b4873d0d7e178c2aa85810b5218d4071840e80cb0f540a280070abe010c43580670866194c157815f02320fea02cc1450706001c0178059098a125c048867b05ce065415585070a12043c2c8805109a6101c1e3851900da01ec20982450a76073c05387af0f7a19643ff405983ce00bc24881e300ca05140ec8059005e124421d82450cb61ebc3d887b501e2121451740658abe00bc0a281e70922183c03285911276130406780510052147450281e500ff104c13a821e80cb183c01784910abe142c469889d0a3e25cc0cf890500fe10e202cc007065a01940f3803d805e124421d8895018900ee02c819702ba1ee4017803b01b2025401e80f9046e05743dc87bd0f661ebc3cd87b50f620cf424280250646246c2138146807b036401e87f70475036611b803b0b3a05743dc800701b20394019868501d61ef432b83230f6603ce0cd87af0f361ed43d88a2505f622e423f86f5030e1eda072c03b01b208dc0ae87b9005e196c2ce87b30f5e1e6c3da87b1002a231c07987b681b3057400387c9047208ec14980eb083e130413183fa818b142c3078156807702c432b850b01de057400382e7028a0e0c14287b9046e00bc3d787b5042209140ec84850922183c21d861902ae0d1c3d84037806a0f4c017850b07c2156c4b6853700760f1c4558037037500ee0178491007502ce21e839901662254005409786f212fc28340578a1614f44bc85368077156c2858371006a184401780d9087611bc44a8985095613341fd81bd03d60dba01ac02f05ea0682004c8df00122392017c035005e1e1c02b86110075015e01a802f0f0e184407280570b4216440624057806a00bc3c380e5000e015c28587b9012a1ed40f8879b0f661ef41d380970cc103962448059000e015c1ea81150f3627a405d8665052a154c2d486190ed21afc2aa80c90f721ed204fc007084e017c31d402f806a18443c38059013e03942d08591005e03161fd843d011a00343d9402f818a0bfc2c08033000e015c04881d905960e0c03280a712b61ed41918659052a00bc449820d0ec61db43b481b90dd6207436986bf04d2052c426818103bd0396019800700ae02440ec82db00b203ac17386850f361ecc3de83230cae0eac17d833102e5027e01a86110f0e01642858489013e031417f85810cb6256c49d82950aa612740e686190f621d8c3b4881d0d7e253c4a28912818b001c02b879a813f00d43c384890cb6016400380570f72027c0e9879b0f6a1ecc2ab81790522016c43180ad884e027204fc7870a1605143cd87b503e21ef41d3820d012f06dc2924059800e016410182c103d6070c06289bf0bd10166285815d050a184451c800b0586023201ac03500b21e1c1e9803b8a16001c1ba86850a9e24ec1bc803b081a1bcc006831702b202943d9812700bd01663c383d3022605a433285d3015a07bc28582130f6a10842a886190ed21afc02c879b01ca0a5440b40598ed2001c1e9850b0abe229402c81c1121628e40058299011a254c392809f10d6090c080809714e10406003850b140604041fd416987a6044c3de809581c2025208ac1450f79044e1d887b9115624ec21e88ad011a007c0d48725059103be1ea80b0815b05743dc8237036a0764285821303de1ef433286190ed61cf4362876d0da61a4414287af0f6a1e6c0f88421005e1ddc1d38967035a05dc10b846101de28e424d881e80b3157c28581e0806b00d404880590f0e084c3d78091006602b43de40918f7205241d7893880b31e1c26280070a16298402c8091001a229c2c882e70f6502b632c82db0f6a154430c87630dbe1edc1f183350692029e00387b10f660cb40324091887a123405340358122044c05680350f5e1e1c00a80070a16045453087b6822b00240d481bd12e6007c268853f096e109c3de817b0f69044e04888ab13c207640f7865b006a142c10986190ed21afc072c1d903e21ed43de879b074e0a54210878d0a4902460f78091042602b43c387af0cb600540e0850b0abe229400387b500161edc3078a61058e00343d887b307ce05143b187bd0aa21862056c22b03cd0246056855f0a1614844f087bd115607bc32d82130f5e1ed400a855108421edc30c860f012d00d6109815d0f7208dc0038035098a1e1c019868501d60b9c08a82db03b2195c19187bd0c321d8c3b681690ff21ebc51288b8806b039410981b70f0e05743dc82370cb61ebc3cd87b5002a224c3db87630eda1dac30781130da61b1401a8091040e1ef413082a10b590396285815d042614842a187b9000e07cc262878701ca1a1407582e7022a0b6c32b83230c321d8c3b681690ff2066c46b41f38a16057429289e1046e05743dc83a703e31e6c3c387b502a21ef20f7c4770fda1d3c21d8a9b063507a62108551012d078e0f18a5883b307643de41e191a6025c29140b38c5602ca0ecca650451074e17681e90f0906ee2ad83b10f72126407fc89901fd00d60dd803480a71f4c1e88052839b10f41a841bb8ed61b143b686d30ab600443c3850b04b604e415e87b510e206dc0178557074e02441eb81cf1541034e24880d2836b0f4c285855b02720f8415e837103de14e201dc3d106f212fc21e803a82ef0f0c3b8870502ee1cbc0a941ad83a60a3442640d1803a0c0c24888fb01b203444ee892a8347) (q (ReplayFast.packedGroup 6 0xb9414a85e080f702ac3de406b80d601c403d801f00121ef432f85450fda06ac30c87630ed61da439e86bf0109023625b8146810b002432f85af0f0e1edc3cd82e509b2032427f816f013d007e1d880070876296418d86130982132c01d83fb0c0e041400f898480f701c403580798f7a003e007800880e30ec418f406b876215a410e87bd00ca01ac06f878680d700243f685450cbe16bc30c8763103a25ec3db4069898200ea032ca8d0fee2962007c79b001e1eba031c499076215941104059870203741b3836908ae107202bc9e50011010e2b283b1093202d407f8252800700243d7879b00061ec201ec0090f5e1e1c3cd87b703ae056a01dc50d07f500e610c83b1046211740e48a38806f001c2d0867e806b19ec19689f313ce12fc49d402f8cf6001c1778078805319ec0584025800e017c510800700be07dc31c811107f500663d780f10f61002601d8007005e00943088035007a00a40328009098a125c09880330556261c32b867b0f7a24ec07583230f661e9400582c103d617a401c85a9006607643db87b50f3611fc17d8857008a0cec0b1876905d61afc06a85e1082e03da004c007004a00a401e86110076142c032800900320f1c265803705820afc1fd8591080615fc0998540806f132c0038029007a184401d850b011a24ec1fd8a5b080615fc2a081a703da06c41b980fd082218c40a74029805e142c248843b14c222544c24019804a00ec004803700321ef4032803503b200f400380430cca1ecc3db87b50f3624ec00d8a9f013a11ec21082fb10ae09ac35187610b0616ea00cc03d006a00ec003802f060603441ea82a909e20554035811680130194012803d0c22001c00484b7084e015426880190f7a1ecc1ce8a470f69006e3d987b5038e1e6a00cc065004a001c01e8611001201542688427099600bc18180d10036181416082c30f7a002c05b889507f611dc04981050032041c05e805880370194017802501a20c0c01a8007007a1844004805509a2109c4c58447011a064400d844d021a02f43de810b00b10026012802f00120b040144009805e0094308803d007600d4032800700860f1c0048057028a0c0c04683a9127618d41c882e3143207ac05e8a39003611dc3de80598f6e1ed4536871f10161cdc3bd81fe80af017c1d44009800e24ec31a8009083d010e017850b0922062c530403d8c22001c017843d098217a40468029858601640054025805e142c01283d30052125c1ba82ab012e0de40598185023a0632014c029004a01941e3803d00c6010c26583fb0a16164409f404380c601940128095007a0764021859d005200ec1d483230f661e9402b88e1132a11ec3ea4057804a019404a803b007a010c031805707521ecc3d28323087e0764184859d0f7a1994014802f016a013423b86190eda1da43fc86bf07e6218c1c2816b0f6a10841ef85e10b0609ac034405780c60194012803d008600a41e383d30076001c017808d00ae0164392807108ba02d409683a880e3142c4538519027d018e0328025012a00f40ec80430b3a1ef43328029078e0f4c01d8007005e142c21e84c1011a1fac30c87690d7e0164392805700c604b431d851904ee002c0d785410b5203243cd4063800e00941e9802900ca0f1c01e843d00ae0fe41fa802f016a018c28c8a2a80af142c02b4063805e02d4260802507a610f4046805900ca025401e81d9008616743de866500521fac30c87690d7e0fd418483c70076001c285863b06461ecc3d2886302c6018c00581af0a8216a42f084210f69018e05280a30276041c042806280b302dc50f403d804a019401483c707a6142c2af8537080600f4453895d10e100f601283d30a16157c452802900ca0f1c4ce81e51472023429b8043012a1ef401784c100161fac13b80a50de60f7406287b30cca1ed40f48044805300bc189850b004a0f4c01e8029092210ec44a800714c2010c01d8725025a016426583fb0b22100c2bf807103660c2400580af01a501c6285855f113a090a02cc9b51282229a01ec43b092213041f880b308b6200c02c86f2805300bc17a807a804b00f40488033008600a41e38071000e1ef4053893b01d60c8c01287b2809b261c22c89a5009a0432012c7b70f5e1ed43cd847f06920092053c043007a024401483c700e2167401987bd0cb200ec3d9807f046603ca03fc30d0046029a038c02f098a125c4c380330262142c2af80711276234c44e89730a3d01c62af802f092e0fe4229800b03f607940e0807e805300bc0988497098a00ec003850b0c1e10ec530845b00520b1409680eb1276139425a805988de035c093403d83ce00f4017849103c610ec021839d0cb61ecc3d787b10f6a03c424287630089010e017805907aa010c24b819500cf025c15540578a7a06bc02b4065805e0ec424c855d075e0e4c02883fa808701640328043048a0f541e981450076001c28581150f6e044c3da879b0cca11ec0ec83c708420a5430c87690d7e178c2c08635140604fc3fa404387aa0f4c0a2803b000e00bc28582f50abe229402183c710d614f40338537086609fc3298403055e01c41fd83fd0819031601d80070a1618d4501863709960fec201811904b215fa03dc50b0aba05844554065805e124421d889500b20f541e9803b000e045408986650f6a1214210855100ca) (ReplayFast.packedGroup 6 0x1400987d3079209cc17387b712760ef4061837908ce1c9c39186e90d7a23742978017867610aa009c009079209cc3a8400580060014009800906fa19642d7854d03ea00e41e487b5001e001c18180170eb2032417340178012196440e8265128e1edc269891080270024002854d03ea000c0d5878705b6009c2d786590c321da435f8029052a177c2c0800705cd00160018013000a1e6c00e80090f5e00d43d88353002d00160098003000a009c00486590a8a16bc01c84610ea21ed401283bd000e00d43ac87b102820b9c49785810bbe17740ed828909bd009e001837c804b002401c84610ea21ed43cd87871092030c3d7830104c9004e00187b7005e004c33d80830555004e3db8003000e123426282e70876294c22c893b069e2102002c029000700ac0018039000a0da41df800707aa03bc20680bb09a616a4009801d0012151433283c90f6a1e6c2428421052a17843ac804f139e1eda009c009000a000c00383d5017616a41df8369081a134c01585450cca00e43a780910f0e05bc00981ab0c3201243b58769096e1cf435f8635136e03243d040138f0e05bc00383d5017616a41df8369081a134c07780390142022419180090a8a19943da87b1084226dc39b873b0dd61afc4d785dd0bc216142c1829b049201dc18a4005805619942e9800300f200240fa800301de0f5401585450cca00e43da87af004a1214210802d01ce0c1c01387b1009601541b682af108e01cc0208191000a01643db83bd00ae1c243ac823507b226bc00980310d2a1a5c34f80c7017d016600383c10876068c0e084e10435015600483d5004e1ec418380390f6a1084242802501de151433280550f6e0ef40a080570e121cdc3ac823507b20e9c00980590746058c3f7826d054d016600382830bc2178c2d48581081617d434082150a3d015e00483bd0e3e1d0423382d10ea9015618383d5000e0f04092815f08160e8c49d8a890c6a0fdc3fa404b80121ebc00183d5005600e43da8025005a009c3d88307090a03bc2a286650c321d8c40d86df045a012c19d836d055e0b5416b88470082073c05e821b11da07040cf404b80121dac39e86c50ec61c7c01c87b5084212141ea80250cca012c3db823507b20ef40098765054e00243b486bf0ed61cf43628421090a1514332822f0fde0cbc2f1404b87aa001c1e08125081a0e8c269820a805b002424287af000e151433282130f0e23040bd816f0ed61da425b873d04fa1afc31a87b70b020f0409b402b8f7a00ac016879a805701f400183d50b2e00fc15b89fb081202e2001c003009600aa027c0090e3e04d2025c00900720f244e7801d001200e43cd873f005900ae004865b00721d3c001802b0f4606ac30c87690d7e1d8c00387b50f0e1e6c01685d30b5e0544042856d01920e9c10482e90a3e0a4c034402d800e063c4ad87bd00be19e403e828f00ba04ba015c00901120c0432d800700720f243da87870f62152c01685d30b5e108439f80df0876184c0c486190ec61db43b5876910362074348873d0d7e288c4a78945128e221c2f0833b09a61604141838108ea027c00580bd02de072450a802b0fde08241168164805b002401c87b5000e1ef401f895b0cf201f415b821d0bd6017402a85a90c2600b201ec50f0386148200cc009044609041008139053a0ee402584151521000e00c800900721ebc3da81e70006196c242854b06260c1c01e85af0842013c02b80590e6e1d644e589bd0bc226bc2c28583053623144148167136d016600485af0ba6152c32d8741103a288c166853080af002421085af0a96121432d86190ec61da440e81210d7e09bc1ad8359137a17842c28a0e809f002421d8491112a0c4c00380390792057410482e905260714111816d009e1a0403084550ee900f600480070072256c3de803f0cf20adc147808f13f5006600c8003800e196c00781d100050066109803d0012001c01c87af0f6a1e1c00881e70cb6152c30c87630ed2207435f801902f6015c4de84b70f620cb44b740198876001c01c818f0f7a00fc196807d043a114400c403d80be01ec004865f00be084c01c874f0a8a18643b486bf0012001c3da8427049900e601e8039000e01ac00e830300e2174c04983d501de0da415480950762126422b805909e102560c1810280b30c0c003843b00b20624495409380e200e4035801f001216bc332854506061edc26c8947002e1dfc3be833b0db61af45368a3f0a6101c603887bc80f30f54003800300f20cb41b189e709521ccc00483f901d1021600485af010901ae004803907620d2c24c807100a201ac1ea87bd0cca01e649d89f3000501ae004803900e20d2c03c4039807200f2032c0070a9d00f633d8037000e052449c82e680731e1c004806b012201c43de83b107aa001c032846100720da405d82a909a600f417681ab151a14a42e583a300da01bc0cc403d801216a424486650a8a001c30c80490ed212dc35f86350b4216440648935145601bc49988550f3500e60048065091201ac04880710f7a19942a282130c321d8c3b6869108c20ec43d7803d12022a3405488ad0fea00e2032c00900d6024403887bd0cca15141ea800701260aa426987b7001212242a28a5900ca12dc0d58048812712240b782130c321dac3db843b14b20c6c1e0848f11f102461ea8024810b)))) (q (q (ReplayFast.packedGroup 5 0xcac1ae86690f3600641a5803f0f6a152c24289950c320a0c3b687f90f820d240124015800a1ef400989590f36008401f8241049600f41db803b033e130451a81e7004500460048005016a004c1ae80150a8a065c0038313084e005c008832312de1ed424283268023004400cc19d000900463da8011090a011200bc0050932161a008c0090ed21afc3b687f90ec61c7c1ae85450cd2050c3da87b70022121412740158f7a00140098313084e008c3cd87b7002a0d52008c00905321514334825f07e6011c415400d80320022002c01306ba0024006801f00260014003837500ca0044022837d0d0a0c8c3b687690a8a0a64333858112761fe435f83850bbe0de400b400d803e004c334800d0f0e004c002808105060a4414c879b0f7a256c01f802581c2008c26580b8801b004c00f8005084e008c3de878700120a642a28669001a12240bc80450eda1fe41d68a5d07161ec4191833b04e20ea2011c0e10bf5007e002801f06ea00dc0ae82a4803f065c009866902ea001c0ae878700220114006876d0ff2008c01287b5003e1e6c17c883d0646246c19d8293028e046c26081dd07f5007e111801e804b00240098669002205d4022876b0e7a1fbc2a2876d0ff21d8c3a0871f000a235421084b70476246c3d88171070e0e341a0833f0d4a1cc41588152803f0ec400f40238026001c3c3800d02ba00143de811f01c21e6c2fd8a03044609041238a5b0e89007e2b48526800b00143c3801f00461ef432c801305320202011c0050f7a00240098005002201143b1881d12920b3c3d8401f801200143de85450cb216bc0cb878700260bf400886190ec61da440e86bf1292118c3d840198a9a016a002c0090f0e00cc2cb865b0912004c0bc82fd008a1db43fc80050f36153400c805b015a2a9a00cc00300661224022876d0ff20bf40cb83a10f6209ec000c0010fed00163c380330912004c022876b0e7a1db43fc8763103a0bf40bc865b0b2e00142e9803f0032007c3db84d908fa13fc25b8417013a0e3414186410b521c5a00fc787091201143b687f900321a4417e800d02f2196c00382cb08c2007c309843b0136021c30383a101020dac3d88287052e0d3401187450076149c26581c902fe002c0548099019a03b200cc2fd032e083c1d087b0800b00cc00480030f0e004c3d783490b2e001c18582f70cb612241b281e70136036c3e089630f620014191827b0f360a4c00089b08027000c3d940058ba600fc1208123040208fc1dc89430031000e0018005002606543e9801d892e019a009c0050026000c029800712760b9a009c0090f5e000c00380390f6a009c2a282130f0e) (ReplayFast.packedGroup 4 0x6942bf841b050201b4037880f05d610dc07d80f68007000c184800c80231e6c004800500021314151849708be229c4a0832300661ef415583750b5e11644cc893b0262261c005800700260d740e0808b0212106c48781d5047a0a640cd8304801b00140008497100605340264001800600140048011145200043328015003e0a54009800d0632001c23b847b090a1bdc36787b50f6e0ec421d831b00a2067c49d8965031206dc0df87ae803f0024001801500020044514854d00260a7c00f801b0f69007e0ba89950e260c8c046401b800a05741d884990196072c10b80c0802b00140018009002602d40008665002228a42a681f5032e0c4c21387b7002e11ec3da801b008a10841de85b10b561d8c3b586a30e3e1cf42c287650be604aa000c003002228a43de8013002a007c006847b090a1edc3da800114b1007e00287bd0086004c00887b5000e0c4c21388c70f6e008c03a876309b20cc440e83970f610056002800300261ef4031819702ea19a40088a290f6a047c463876d0ff20004178891b02e60e1a000c001002300240028011002a1514009835d003e0a6419589950f6a0bd43cd401f800a0024008801302ea0d7400a86650f3600641a587b5090a1c4c02284b70eda08ec3fc8a310f61005600280090f7a165c00880150026)) (q (ReplayFast.packedGroup 3 0xcec00c83b1076e01fc1fd893b047a15fc190841b00de04a200cc00505820004262849711e2289c0d2880f01ea0baa00bc00902ba006c2b6803c802b00041be400d800a0024009800100661ef433384c5000602bc05b8981016a0d7424b879b0032002c0e08a27076e113c008834902421bd41b5823b12360032008c005000213140198375055600741bc819303f90036004800506960f240e0802100021314019823b01f2066c3d8817d14461e04374835705ae17e409e4003801200140008497054600440fa8007006604c426282ab002e261c0a6845f08b22664440800306ea15b400583b7114e17dc49d8521034e) (q (ReplayFast.packedGroup 1 0xc1ba82ab006e10f40084003800a002400180b5002600340fa80150ba602bc05b800b002e0cac003829f13020d7400085af001e1ea418282c10f62) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470875 : (runProg 6 (evenMask 217) (s2470875,get4 s2470875 0) p2470875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h60 h90
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u106 := (R (R (R Z4025 u26 26) u42 42) u90 90)
  have u114 := (R (R (R Z4028 u26 26) u50 50) u90 90)
  have u126 := (R (R (R Z4032 u26 26) u62 62) u90 90)
  have good : Claims4 f s2470875 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z992,(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨(R u7 Z344 7),(R u71 Z1175 71),Z2232,Z3319⟩,⟨Z586,Z1425,Z2461,Z3642⟩,⟨Z787,Z1604,Z2753,Z3886⟩⟩,⟨⟨(R u65 Z70 65),Z1020,Z2028,(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u65 Z424 65),Z1201,(R (R Z2299 u41 41) u61 61),Z3384⟩,⟨Z635,Z1499,(R (R u114 Z2589 114) u122 122),Z3719⟩,⟨(R u1 Z823 1),Z1656,(R u126 (R u114 Z2796 114) 126),Z3987⟩⟩,⟨⟨Z184,(R Z1072 u69 69),(R u121 Z2102 121),(R (R Z3232 u59 59) u61 61)⟩,⟨Z499,(R u121 Z1276 121),(R u126 (R u106 Z2361 106) 126),Z3469⟩,⟨Z705,Z1556,Z2646,Z3784⟩,⟨(R u114 Z894 114),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2837,Z4034⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1135 7),Z2170,Z3273⟩,⟨(R Z540 u67 67),Z1388,Z2401,Z3574⟩,⟨(R u71 Z751 71),Z1582,Z2680,Z3854⟩,⟨Z944,Z1865,Z2884,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z997,(R u101 Z1933 101),(R u121 Z3036 121)⟩,⟨(R u71 Z363 71),Z1186,(R u60 Z2242 60),Z3329⟩,⟨Z594,(R (R Z1442 u90 90) u124 124),Z2487,Z3652⟩,⟨Z795,Z1630,(R (R Z2779 u50 50) u62 62),Z3945⟩⟩,⟨⟨Z158,Z1025,(R Z2033 u39 39),(R u121 Z3149 121)⟩,⟨Z440,Z1213,(R u101 Z2311 101),Z3390⟩,⟨(R Z647 u69 69),Z1508,Z2594,Z3735⟩,⟨(R u65 Z845 65),(R (R (R Z1733 u33 33) u42 42) u50 50),Z2806,Z4001⟩⟩,⟨⟨(R Z188 u67 67),Z1080,(R u106 Z2145 106),Z3245⟩,⟨(R Z514 u3 3),(R Z1282 u90 90),(R u126 Z2371 126),Z3501⟩,⟨(R u7 Z716 7),Z1560,Z2654,Z3792⟩,⟨(R u114 Z906 114),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2850,Z4060⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1145 7),(R Z2195 u59 59),(R u60 Z3283 60)⟩,⟨Z551,Z1392,Z2414,Z3579⟩,⟨Z765,Z1586,(R u114 Z2689 114),Z3862⟩,⟨Z952,Z1869,Z2906,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1003,(R u101 Z1939 101),(R u121 Z3040 121)⟩,⟨(R u71 Z368 71),Z1193,(R u106 Z2253 106),Z3339⟩,⟨Z598,(R (R Z1469 u25 25) u61 61),(R u121 Z2525 121),Z3661⟩,⟨Z801,Z1636,(R u126 (R u114 Z2784 114) 126),Z3961⟩⟩,⟨⟨(R Z162 u3 3),(R Z1049 u5 5),Z2056,(R u126 Z3200 126)⟩,⟨(R u106 Z473 106),Z1220,(R u101 Z2320 101),Z3427⟩,⟨Z659,(R u126 Z1536 126),(R (R Z2616 u49 49) u59 59),Z3754⟩,⟨(R u65 Z853 65),(R u114 (R u106 Z1752 106) 114),Z2813,(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨Z260,Z1101,(R u106 Z2154 106),Z3261⟩,⟨Z522,Z1349,(R u126 Z2375 126),Z3512⟩,⟨(R u71 Z736 71),Z1565,(R u60 Z2664 60),Z3811⟩,⟨Z919,Z1825,(R Z2858 u103 103),Z4075⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1161 71),Z2220,(R u126 Z3294 126)⟩,⟨Z571,(R u60 Z1401 60),(R Z2430 u103 103),Z3596⟩,⟨Z772,Z1591,(R u37 Z2703 37),Z3868⟩,⟨(R Z966 u67 67),(R u37 Z1885 37),Z2911,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1012,Z2022,(R u60 (R Z3077 u59 59) 60)⟩,⟨Z387,Z1197,(R u106 Z2264 106),Z3355⟩,⟨Z609,Z1475,(R u114 Z2579 114),Z3689⟩,⟨Z806,Z1652,(R u114 Z2791 114),Z3972⟩⟩,⟨⟨Z179,Z1058,(R Z2061 u103 103),(R u126 (R Z3207 u122 122) 126)⟩,⟨(R u106 Z484 106),Z1227,Z2333,Z3443⟩,⟨Z695,(R Z1547 u90 90),Z2642,Z3760⟩,⟨Z865,(R u114 (R u106 Z1758 106) 114),(R Z2830 u39 39),(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨Z287,Z1126,(R (R u106 Z2166 106) u122 122),(R u60 Z3269 60)⟩,⟨Z529,(R (R Z1365 u25 25) u59 59),Z2388,Z3534⟩,⟨(R u71 Z745 71),Z1571,(R Z2670 u50 50),Z3826⟩,⟨Z932,Z1843,Z2871,Z4109⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1169 71),Z2228,(R u126 Z3305 126)⟩,⟨Z577,Z1411,Z2435,Z3619⟩,⟨Z777,Z1597,(R u101 Z2729 101),Z3882⟩,⟨Z975,(R u101 Z1901 101),(R u121 Z2938 121),Z975⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z994,(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨Z360,Z1182,(R u60 Z2233 60),Z3321⟩,⟨Z588,Z1426,Z2482,Z3644⟩,⟨Z790,Z1606,Z2757,Z3939⟩⟩,⟨⟨(R u65 Z71 65),Z1021,Z2029,(R u121 Z3142 121)⟩,⟨(R u65 Z427 65),Z1202,(R u101 Z2304 101),Z3385⟩,⟨Z637,Z1500,(R (R u114 Z2591 114) u122 122),Z3721⟩,⟨(R (R Z833 u25 25) u49 49),Z1657,(R u126 (R u114 Z2797 114) 126),Z3994⟩⟩,⟨⟨Z185,(R Z1073 u69 69),(R u121 Z2106 121),(R (R Z3233 u59 59) u61 61)⟩,⟨Z503,(R u121 Z1277 121),(R u106 Z2362 106),Z3475⟩,⟨(R u7 Z707 7),Z1557,Z2647,Z3787⟩,⟨(R u114 Z897 114),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2841,Z4035⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1137 7),(R (R Z2191 u41 41) u59 59),Z3274⟩,⟨(R Z541 u67 67),Z1389,(R Z2408 u39 39),Z3575⟩,⟨Z758,Z1583,Z2683,Z3858⟩,⟨Z945,Z1866,Z2885,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z999,(R u101 Z1934 101),(R u121 Z3037 121)⟩,⟨(R u71 Z365 71),Z1187,(R u60 Z2243 60),Z3333⟩,⟨Z595,(R (R Z1443 u90 90) u124 124),(R u121 (R u114 Z2516 114) 121),Z3654⟩,⟨Z796,Z1631,(R u114 Z2780 114),Z3948⟩⟩,⟨⟨Z159,Z1028,(R Z2034 u39 39),(R u121 Z3150 121)⟩,⟨(R (R Z463 u26 26) u42 42),Z1215,(R u101 Z2313 101),Z3394⟩,⟨(R Z649 u69 69),Z1514,Z2601,Z3742⟩,⟨(R u65 Z847 65),(R (R (R Z1737 u33 33) u42 42) u50 50),Z2807,Z4009⟩⟩,⟨⟨(R Z189 u67 67),Z1087,(R u106 Z2148 106),Z3258⟩,⟨(R Z515 u3 3),Z1341,(R u126 (R u106 Z2372 106) 126),Z3505⟩,⟨(R u7 Z720 7),Z1562,(R u60 Z2655 60),Z3793⟩,⟨(R u114 Z909 114),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2855 u103 103),Z4067⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1149 7),Z2217,Z3284⟩,⟨Z563,Z1393,Z2420,Z3589⟩,⟨Z768,Z1588,Z2692,Z3863⟩,⟨Z958,Z1870,Z2907,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1006,(R u101 Z1940 101),(R u121 Z3041 121)⟩,⟨(R u71 Z369 71),Z1194,Z2256,Z3341⟩,⟨Z599,(R (R Z1470 u25 25) u61 61),(R u121 Z2529 121),Z3663⟩,⟨Z802,Z1641,(R u114 Z2786 114),(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨(R Z163 u3 3),Z1050,(R Z2058 u103 103),(R u126 Z3204 126)⟩,⟨Z477,Z1221,(R u101 Z2322 101),Z3430⟩,⟨Z664,(R u126 Z1541 126),(R (R Z2618 u49 49) u59 59),Z3756⟩,⟨(R u65 Z854 65),(R u106 Z1753 106),Z2815,(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨Z261,Z1102,(R u106 Z2158 106),Z3262⟩,⟨Z523,Z1358,Z2382,Z3515⟩,⟨(R u71 Z739 71),Z1566,(R u60 Z2665 60),Z3823⟩,⟨Z922,Z1836,Z2859,Z4078⟩⟩,⟨⟨Z334,(R u71 Z1163 71),Z2221,Z3299⟩,⟨Z572,Z1402,(R Z2432 u103 103),Z3613⟩,⟨Z773,Z1592,(R u37 Z2710 37),Z3875⟩,⟨(R Z969 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2935 121),(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1017,Z2023,(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u65 Z415 65),Z1198,(R Z2274 u124 124),Z3359⟩,⟨(R Z621 u5 5),Z1495,(R u114 Z2580 114),Z3691⟩,⟨Z808,Z1653,(R u114 Z2792 114),(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨Z181,Z1062,(R u121 (R u106 Z2093 106) 121),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R Z487 u90 90),Z1228,Z2344,Z3458⟩,⟨Z700,Z1553,Z2643,Z3761⟩,⟨Z876,Z1765,(R Z2832 u39 39),(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨Z290,Z1128,(R (R u106 Z2167 106) u122 122),(R u60 Z3270 60)⟩,⟨Z531,Z1378,Z2389,Z3539⟩,⟨(R u71 Z746 71),Z1572,(R u114 Z2674 114),Z3828⟩,⟨Z935,Z1844,Z2875,Z4110⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1171 71),(R u60 Z2229 60),(R u126 Z3306 126)⟩,⟨Z578,(R u60 Z1412 60),Z2456,Z3620⟩,⟨Z778,Z1598,(R u101 Z2736 101),Z3883⟩,⟨Z977,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2939 121),Z977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z995,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨(R u71 Z361 71),Z1183,(R u60 Z2240 60),Z3322⟩,⟨Z591,Z1428,Z2483,Z3645⟩,⟨Z791,Z1628,Z2769,Z3940⟩⟩,⟨⟨Z87,Z1022,Z2030,(R u121 Z3143 121)⟩,⟨(R u65 Z430 65),Z1206,(R u101 Z2307 101),Z3386⟩,⟨Z644,Z1502,(R (R u114 Z2592 114) u122 122),Z3722⟩,⟨(R u65 Z840 65),Z1658,(R u114 Z2798 114),Z3995⟩⟩,⟨⟨Z186,(R Z1075 u69 69),(R u121 Z2109 121),(R (R Z3234 u59 59) u61 61)⟩,⟨Z509,(R u121 Z1279 121),(R u126 (R u106 Z2367 106) 126),Z3477⟩,⟨(R u7 Z713 7),Z1558,(R u60 Z2652 60),Z3789⟩,⟨Z902,Z1799,Z2843,Z4050⟩⟩,⟨⟨(R Z297 u69 69),(R u7 Z1139 7),(R (R Z2193 u41 41) u59 59),(R u60 Z3281 60)⟩,⟨(R Z545 u67 67),Z1390,Z2409,Z3577⟩,⟨Z761,Z1584,(R u114 Z2685 114),Z3860⟩,⟨Z947,Z1867,Z2886,Z4152⟩⟩⟩,⟨⟨⟨Z35,Z1000,(R u101 Z1936 101),(R u121 Z3038 121)⟩,⟨(R u71 Z366 71),Z1189,(R u106 Z2250 106),Z3334⟩,⟨Z596,Z1447,(R u121 (R u114 Z2519 114) 121),Z3656⟩,⟨Z797,Z1632,(R u126 Z2781 126),Z3952⟩⟩,⟨⟨Z160,Z1032,Z2049,(R u126 Z3188 126)⟩,⟨Z467,Z1217,(R u101 Z2316 101),Z3413⟩,⟨Z652,(R u126 Z1530 126),Z2604,Z3743⟩,⟨(R u65 Z849 65),(R u106 Z1749 106),Z2808,Z4013⟩⟩,⟨⟨(R Z190 u67 67),Z1097,(R u106 Z2150 106),Z3259⟩,⟨(R Z519 u3 3),Z1346,(R u106 Z2373 106),Z3508⟩,⟨Z728,Z1563,(R u60 Z2656 60),Z3805⟩,⟨(R Z911 u90 90),Z1818,(R Z2856 u103 103),Z4071⟩⟩,⟨⟨(R u71 Z321 71),Z1151,Z2218,(R u126 Z3292 126)⟩,⟨Z569,Z1394,Z2424,Z3591⟩,⟨Z770,Z1589,(R Z2698 u124 124),Z3864⟩,⟨Z961,(R u37 Z1875 37),Z2908,Z961⟩⟩⟩,⟨⟨⟨Z61,Z1009,Z1957,(R u60 (R u58 Z3064 58) 60)⟩,⟨(R u71 Z370 71),Z1195,(R u106 Z2260 106),Z3351⟩,⟨Z602,(R (R Z1472 u25 25) u61 61),(R u121 Z2532 121),Z3665⟩,⟨Z803,Z1643,(R u126 Z2788 126),Z3963⟩⟩,⟨⟨(R Z164 u3 3),Z1054,(R Z2059 u103 103),(R u126 (R Z3205 u122 122) 126)⟩,⟨(R u106 Z479 106),Z1225,Z2325,Z3437⟩,⟨Z671,(R u126 Z1542 126),(R Z2619 u59 59),Z3757⟩,⟨Z859,(R u114 Z1754 114),Z2817,(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨(R Z270 u5 5),Z1119,(R u106 Z2161 106),Z3263⟩,⟨Z525,(R (R Z1363 u25 25) u59 59),Z2383,Z3519⟩,⟨(R u71 Z740 71),Z1568,Z2666,Z3824⟩,⟨Z924,Z1839,Z2865,Z4106⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z1165 71),Z2222,Z3300⟩,⟨Z575,(R u60 Z1403 60),(R Z2433 u103 103),Z3614⟩,⟨Z774,Z1594,(R u37 Z2716 37),Z3880⟩,⟨Z970,(R u101 Z1891 101),(R u121 Z2936 121),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1018,Z2025,(R u126 (R u121 Z3136 121) 126)⟩,⟨(R u65 Z418 65),Z1199,Z2276,Z3373⟩,⟨Z626,Z1496,(R u114 Z2586 114),Z3696⟩,⟨Z809,Z1654,(R u126 Z2793 126),Z3982⟩⟩,⟨⟨Z182,Z1067,(R u121 (R u106 Z2096 106) 121),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z493,Z1231,(R (R Z2354 u42 42) u62 62),Z3463⟩,⟨Z702,Z1554,Z2644,Z3762⟩,⟨(R (R Z889 u26 26) u50 50),Z1773,Z2833,(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨Z293,Z1129,(R (R u106 Z2168 106) u122 122),(R u60 Z3271 60)⟩,⟨Z535,Z1381,Z2392,Z3550⟩,⟨(R u71 Z748 71),Z1580,(R u114 Z2676 114),Z3829⟩,⟨(R Z940 u3 3),Z1848,Z2880,Z4113⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1172 71),Z2230,(R Z3315 u124 124)⟩,⟨Z579,(R u60 Z1413 60),Z2458,Z3633⟩,⟨Z779,Z1600,(R u101 Z2742 101),Z3884⟩,⟨Z980,Z1905,(R u121 Z2940 121),Z980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z996,(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z362 71),Z1184,Z2241,Z3328⟩,⟨Z593,Z1437,Z2484,Z3651⟩,⟨Z794,Z1629,(R (R Z2775 u50 50) u62 62),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨Z141,Z1023,Z2031,(R u121 Z3144 121)⟩,⟨Z436,Z1209,(R u101 Z2310 101),Z3388⟩,⟨(R Z646 u69 69),Z1503,(R (R u114 Z2593 114) u122 122),Z3724⟩,⟨(R u65 Z843 65),Z1712,(R u126 Z2799 126),(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨Z187,Z1076,(R u106 Z2144 106),(R Z3236 u59 59)⟩,⟨Z512,(R u121 Z1280 121),(R u126 Z2369 126),Z3489⟩,⟨(R u7 Z714 7),Z1559,Z2653,Z3791⟩,⟨(R u114 Z903 114),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2847,Z4057⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1141 7),(R (R Z2194 u41 41) u59 59),(R u60 Z3282 60)⟩,⟨Z546,Z1391,Z2411,Z3578⟩,⟨Z762,Z1585,(R u114 Z2686 114),Z3861⟩,⟨Z948,Z1868,Z2892,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1002,(R u101 Z1937 101),(R u121 Z3039 121)⟩,⟨(R u71 Z367 71),Z1191,(R u106 Z2251 106),Z3335⟩,⟨Z597,(R Z1468 u25 25),(R u121 (R u114 Z2523 114) 121),Z3658⟩,⟨Z798,Z1634,Z2783,Z3960⟩⟩,⟨⟨Z161,(R Z1044 u5 5),Z2051,(R u126 Z3199 126)⟩,⟨(R u106 Z470 106),Z1219,(R u101 Z2317 101),Z3425⟩,⟨Z654,(R u126 Z1535 126),(R (R Z2615 u49 49) u59 59),Z3753⟩,⟨(R u65 Z851 65),(R u114 Z1750 114),Z2811,(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨Z258,Z1100,(R u106 Z2152 106),Z3260⟩,⟨Z520,Z1347,(R u126 (R u106 Z2374 106) 126),Z3510⟩,⟨(R u71 Z733 71),Z1564,Z2657,Z3806⟩,⟨Z917,Z1824,(R Z2857 u103 103),Z4072⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1158 71),Z2219,(R u126 Z3293 126)⟩,⟨Z570,Z1399,Z2427,Z3593⟩,⟨Z771,Z1590,Z2700,Z3866⟩,⟨(R Z964 u67 67),(R u37 Z1876 37),Z2909,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1011,Z2011,(R u60 (R u58 Z3067 58) 60)⟩,⟨Z386,Z1196,(R u106 Z2262 106),Z3353⟩,⟨Z605,Z1474,(R u114 Z2573 114),Z3670⟩,⟨Z804,Z1647,(R u126 (R u114 Z2790 114) 126),Z3968⟩⟩,⟨⟨Z178,Z1056,(R Z2060 u103 103),(R u126 (R Z3206 u122 122) 126)⟩,⟨(R u106 Z481 106),Z1226,Z2329,Z3439⟩,⟨Z676,(R u126 Z1546 126),Z2641,Z3758⟩,⟨Z864,(R u114 (R u106 Z1755 106) 114),Z2824,(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨Z284,Z1124,(R (R u106 Z2164 106) u122 122),Z3264⟩,⟨Z526,(R (R Z1364 u25 25) u59 59),Z2385,Z3527⟩,⟨(R u71 Z742 71),Z1569,(R u60 Z2667 60),Z3825⟩,⟨Z926,Z1842,Z2869,Z4107⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z1167 71),Z2223,(R u126 Z3304 126)⟩,⟨Z576,(R u60 Z1404 60),(R Z2434 u103 103),Z3616⟩,⟨Z776,Z1595,(R (R Z2722 u49 49) u61 61),Z3881⟩,⟨Z974,(R u101 Z1892 101),(R u121 Z2937 121),Z974⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1019,Z2026,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u65 Z421 65),Z1200,(R u37 Z2278 37),Z3382⟩,⟨Z628,Z1498,(R (R u114 Z2588 114) u122 122),Z3716⟩,⟨Z811,Z1655,(R u126 Z2794 126),Z3984⟩⟩,⟨⟨Z183,(R Z1070 u69 69),(R u121 (R u106 Z2100 106) 121),Z3211⟩,⟨Z496,(R u121 Z1274 121),(R u106 Z2356 106),Z3467⟩,⟨Z704,Z1555,Z2645,Z3763⟩,⟨Z891,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2834,(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨(R Z294 u69 69),(R u7 Z1132 7),(R (R u106 Z2169 106) u122 122),Z3272⟩,⟨Z538,Z1384,Z2394,Z3572⟩,⟨(R u71 Z749 71),Z1581,(R u114 Z2677 114),Z3830⟩,⟨(R Z943 u3 3),Z1861,Z2881,Z4140⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1174 71),(R u60 Z2231 60),Z3318⟩,⟨Z581,(R u60 Z1414 60),Z2460,Z3635⟩,⟨Z785,Z1603,Z2748,Z3885⟩,⟨Z982,(R u37 Z1907 37),(R u121 Z2941 121),Z982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470875 ok2470875)
